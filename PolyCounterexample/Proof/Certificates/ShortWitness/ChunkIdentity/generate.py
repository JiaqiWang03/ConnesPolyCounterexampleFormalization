#!/usr/bin/env python3
"""Generate chunked kernel certificates from the original exact certificate packet."""

import argparse
import hashlib
import json
import os
import subprocess
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREFIX = "PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity"
NAMESPACE = "PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity"
SQUARE_LEAF_SIZE = 16
SQUARE_LEAF_WORK = 20_000
RESIDUAL_LEAF_SIZE = 32
# Large literal lists exhaust the elaborator before it gets to table_eq.
LITERAL_TERM_LIMIT = 1000
LITERAL_CHUNK_SIZE = 500
CERTIFICATE_CHUNK_SIZE = 1000
CERTIFICATE_BLOCK_SIZE = 100
DIRECT_SQUARE_TERM_LIMIT = 6000

Word = tuple[int, ...]
Poly = list[tuple[Word, Fraction]]


def inverse(word: Word) -> Word:
    return tuple(-x for x in reversed(word))


def reduce_word(word: Word) -> Word:
    reduced = []
    for letter in word:
        if reduced and reduced[-1] == -letter:
            reduced.pop()
        else:
            reduced.append(letter)
    return tuple(reduced)


def add_poly(left: Poly, right: Poly) -> Poly:
    coefficients = dict(left)
    for word, coefficient in right:
        value = coefficients.get(word, Fraction(0)) + coefficient
        if value:
            coefficients[word] = value
        else:
            coefficients.pop(word, None)
    return sorted(coefficients.items())


def sum_polys(polys: list[Poly]) -> Poly:
    result = []
    for poly in reversed(polys):
        result = add_poly(poly, result)
    return result


def product(left: Poly, right: Poly) -> Poly:
    coefficients = {}
    for u, c in left:
        for v, d in right:
            word = reduce_word(u + v)
            value = coefficients.get(word, Fraction(0)) + c * d
            if value:
                coefficients[word] = value
            else:
                coefficients.pop(word, None)
    return sorted(coefficients.items())


def scale(coefficient: Fraction, poly: Poly) -> Poly:
    return [(word, coefficient * value) for word, value in poly if coefficient * value]


def square_factor(factor: dict) -> Poly:
    terms = [(tuple(word), Fraction(coefficient)) for word, coefficient in factor["terms"]]
    adjoint = [(inverse(word), coefficient) for word, coefficient in terms]
    square = product(adjoint, terms)
    return scale(Fraction(*factor["weight"]), square)


def residual_class(terms: list) -> Poly:
    return sum_polys([
        [(tuple(word), Fraction(*coefficient))]
        for word, coefficient in terms
    ])


def rational(value: Fraction) -> str:
    return f"(({value.numerator} : ℚ) / {value.denominator})"


def word_literal(word: Word) -> str:
    return "[" + ", ".join(str(letter) for letter in word) + "]"


def poly_literal(poly: Poly) -> str:
    if not poly:
        return "[]"
    entries = [f"    ({word_literal(word)}, {rational(coefficient)})" for word, coefficient in poly]
    return "[\n" + ",\n".join(entries) + "]"


def table_definition(poly: Poly) -> str:
    if len(poly) <= LITERAL_TERM_LIMIT:
        return f"def table : RawPoly :=\n  {poly_literal(poly)}"
    chunks = [poly[i:i + LITERAL_CHUNK_SIZE] for i in range(0, len(poly), LITERAL_CHUNK_SIZE)]
    definitions = [
        f"def tablePart{index:03d} : RawPoly :=\n  {poly_literal(chunk)}"
        for index, chunk in enumerate(chunks)
    ]
    names = [f"tablePart{index:03d}" for index in range(len(chunks))]
    append_groups = [names[i:i + 3] for i in range(0, len(names), 3)]
    expression = " ++\n    ".join(" ++ ".join(group) for group in append_groups)
    definitions.append(f"def table : RawPoly :=\n  {expression}")
    return "\n\n".join(definitions)


def streaming_table_proof(rewrites: list[str]) -> str:
    lines = [", ".join(rewrites[i:i + 2]) for i in range(0, len(rewrites), 2)]
    return "  simp only [" + ",\n    ".join(lines) + "]\n  decide +kernel"


def module_text(namespace: str, imports: list[str], body: str) -> str:
    lines = ["module", ""]
    lines.extend(f"public import {module}" for module in imports)
    lines.extend([
        "",
        "@[expose] public section",
        "set_option maxHeartbeats 100000000",
        "set_option maxRecDepth 1000000",
        "",
        f"namespace {namespace}",
        "",
        "open PolyCounterexample.Blueprint.ShortWitness",
        "",
        body.strip(),
        "",
        f"end {namespace}",
        "",
    ])
    return "\n".join(lines)


@dataclass
class Node:
    namespace: str
    table: Poly
    children: tuple["Node", ...] = ()
    chunk: int = -1
    start: int = 0
    count: int = 0
    chunks: tuple[int, ...] = ()
    checkpoint: bool = False

    @property
    def leaf(self) -> bool:
        return not self.children

    @property
    def module(self) -> str:
        group = "Squares" if self.namespace.startswith("Square") else "Residuals"
        return f"{PREFIX}.{group}.{self.namespace}"

    @property
    def path(self) -> Path:
        group = "Squares" if self.namespace.startswith("Square") else "Residuals"
        return ROOT / group / f"{self.namespace}.lean"


def mark_top_checkpoint_depth(node: Node, depth: int) -> None:
    if depth == 0:
        node.checkpoint = True
        return
    for child in node.children:
        mark_top_checkpoint_depth(child, depth - 1)


def mark_data_checkpoints(node: Node) -> None:
    if not node.leaf and len(node.table) > LITERAL_TERM_LIMIT:
        node.checkpoint = True
    for child in node.children:
        mark_data_checkpoints(child)


def computed_nodes(node: Node) -> list[Node]:
    result = []
    for child in node.children:
        if len(child.table) <= LITERAL_TERM_LIMIT or child.checkpoint:
            continue
        if child.namespace.startswith("SquareLeaf"):
            continue
        result.append(child)
        result.extend(computed_nodes(child))
    return result


def node_rewrites(node: Node, square: bool) -> list[str]:
    computed = computed_nodes(node)
    rewrites = [child.namespace + ".table" for child in computed]
    if not node.leaf or computed:
        rewrites.append("RawPoly.fastMerge_eq_streamMerge")
    if (node.leaf and not node.namespace.startswith("SquareLeaf")) or any(
            child.leaf for child in computed):
        rewrites.append("RawPoly.balancedSum_eq_streamBalancedSum")
        if square:
            rewrites.append("RawPoly.weightedSquare_eq_blockWeightedSquare")
    return rewrites


def part_modules(files: dict[Path, str], namespace: str, module_prefix: str,
        path: Path, poly: Poly) -> tuple[list[str], str]:
    chunks = [poly[i:i + CERTIFICATE_CHUNK_SIZE] for i in range(0, len(poly), CERTIFICATE_CHUNK_SIZE)]
    modules = []
    for index, chunk in enumerate(chunks):
        part_name = f"Part{index:03d}"
        part_module = f"{module_prefix}.{part_name}"
        block_modules = []
        blocks = [chunk[i:i + CERTIFICATE_BLOCK_SIZE]
            for i in range(0, len(chunk), CERTIFICATE_BLOCK_SIZE)]
        for block_index, block in enumerate(blocks):
            block_namespace = f"{namespace}.{part_name}.Block{block_index:03d}"
            block_module = f"{part_module}.Block{block_index:03d}"
            body = f"def blockPart{block_index:03d} : RawPoly :=\n  {poly_literal(block)}"
            files[path / part_name / f"Block{block_index:03d}.lean"] = module_text(
                block_namespace, [f"{PREFIX}.Common"], body
            )
            block_modules.append(block_module)
        names = [f"{part_name}.Block{index:03d}.blockPart{index:03d}" for index in range(len(blocks))]
        groups = [" ++ ".join(names[i:i + 3]) for i in range(0, len(names), 3)]
        expression = " ++\n    ".join(groups)
        body = f"def tablePart{index:03d} : RawPoly :=\n  {expression}"
        files[path / f"{part_name}.lean"] = module_text(
            namespace, [f"{PREFIX}.Common", *block_modules], body
        )
        modules.append(part_module)
    names = [f"tablePart{index:03d}" for index in range(len(chunks))]
    groups = [" ++ ".join(names[i:i + 3]) for i in range(0, len(names), 3)]
    return modules, " ++\n    ".join(groups) if groups else "[]"


def square_literal(factor: dict) -> str:
    weight = rational(Fraction(*factor["weight"]))
    terms = ", ".join(
        f"({word_literal(word)}, {coefficient})" for word, coefficient in factor["terms"]
    )
    return f"{{ weight := {weight}, terms := [{terms}] }}"


def factor_certificate(files: dict[Path, str], node: Node, index: int, factor: dict) -> str:
    leaf_path = node.path.parent / node.namespace
    namespace = f"{NAMESPACE}.{node.namespace}"
    factor_namespace = f"{namespace}.Factor{index:03d}"
    factor_module = f"{node.module}.Factor{index:03d}"
    split = """theorem blockProduct_split (p q : RawPoly) :
    RawPoly.blockProduct p q = RawPoly.streamMerge
      (RawPoly.blockSum (fun a ↦ RawPoly.blockSum (fun b ↦ RawPoly.normalize [RawPoly.productTerm a b]) 8 q) 7
        (p.take (p.length / 2)))
      (RawPoly.blockSum (fun a ↦ RawPoly.blockSum (fun b ↦ RawPoly.normalize [RawPoly.productTerm a b]) 8 q) 7
        (p.drop (p.length / 2))) := by
  cases p with
  | nil => simp [RawPoly.blockProduct, RawPoly.blockSum, RawPoly.streamMerge]
  | cons a p =>
    cases p with
    | nil => simp [RawPoly.blockProduct, RawPoly.blockSum, RawPoly.streamMerge]
    | cons b rest => rfl"""
    files[leaf_path / f"Factor{index:03d}.lean"] = module_text(factor_namespace, [
        f"{PREFIX}.Common",
        "PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize",
    ], f"def q : RawSquare :=\n    {square_literal(factor)}\n\n{split}")

    full = square_factor(factor)
    product_namespace = f"{namespace}.Product{index:03d}"
    product_module = f"{node.module}.Product{index:03d}"
    product_path = leaf_path / f"Product{index:03d}"
    if len(full) <= DIRECT_SQUARE_TERM_LIMIT:
        modules, expression = part_modules(files, product_namespace, product_module, product_path, full)
        body = f"""def table : RawPoly :=
  {expression}

theorem table_eq : RawPoly.blockWeightedSquare Factor{index:03d}.q = table := by
  simp only [RawPoly.blockWeightedSquare]
  decide +kernel"""
        files[leaf_path / f"Product{index:03d}.lean"] = module_text(
            product_namespace, [factor_module, *modules], body
        )
        return product_module

    terms = [(tuple(word), Fraction(coefficient)) for word, coefficient in factor["terms"]]
    adjoint = [(inverse(word), coefficient) for word, coefficient in terms]
    half = len(adjoint) // 2
    partial = []
    for side, rows in [("Left", adjoint[:half]), ("Right", adjoint[half:])]:
        poly = product(rows, terms)
        side_namespace = f"{namespace}.Product{side}{index:03d}"
        side_module = f"{node.module}.Product{side}{index:03d}"
        modules, expression = part_modules(
            files, side_namespace, side_module, leaf_path / f"Product{side}{index:03d}", poly
        )
        operation = "take" if side == "Left" else "drop"
        body = f"""def input : RawPoly :=
  (RawPoly.adjointFactor Factor{index:03d}.q).{operation} ((RawPoly.adjointFactor Factor{index:03d}.q).length / 2)

def table : RawPoly :=
  {expression}

theorem table_eq :
    RawPoly.blockSum (fun a ↦ RawPoly.blockSum (fun b ↦ RawPoly.normalize [RawPoly.productTerm a b]) 8
      (RawPoly.ofFactor Factor{index:03d}.q)) 7 input = table := by
  decide +kernel"""
        files[leaf_path / f"Product{side}{index:03d}.lean"] = module_text(
            side_namespace, [factor_module, *modules], body
        )
        partial.append(poly)

    weight = Fraction(*factor["weight"])
    assert scale(weight, add_poly(partial[0], partial[1])) == full
    modules, expression = part_modules(files, product_namespace, product_module, product_path, full)
    body = f"""def table : RawPoly :=
  {expression}

theorem table_eq : RawPoly.blockWeightedSquare Factor{index:03d}.q = table := by
  rw [RawPoly.blockWeightedSquare, Factor{index:03d}.blockProduct_split,
    ← ProductLeft{index:03d}.input, ← ProductRight{index:03d}.input,
    ProductLeft{index:03d}.table_eq, ProductRight{index:03d}.table_eq]
  decide +kernel"""
    side_modules = [
        f"{node.module}.ProductLeft{index:03d}",
        f"{node.module}.ProductRight{index:03d}",
    ]
    files[leaf_path / f"Product{index:03d}.lean"] = module_text(
        product_namespace, [factor_module, *side_modules, *modules], body
    )
    return product_module


def square_leaf_files(node: Node, factors: list[dict]) -> dict[Path, str]:
    files = {}
    products = [
        factor_certificate(files, node, index, factor)
        for index, factor in enumerate(factors)
    ]
    polys = [square_factor(factor) for factor in factors]
    assert sum_polys(polys) == node.table
    namespace = f"{NAMESPACE}.{node.namespace}"
    source = f"squares{node.chunk:02d}"
    names = [f"Factor{index:03d}.q" for index in range(len(factors))]
    proof = f"""  have split : input = [{", ".join(names)}] := by
    rfl
  rw [split]
  simp only [List.map_cons, List.map_nil, RawPoly.balancedSum_eq_streamBalancedSum,
    RawPoly.streamBalancedSum, List.foldr, RawPoly.weightedSquare_eq_blockWeightedSquare,"""
    if len(factors) == 1:
        definition = "def table : RawPoly := Product000.table"
        proof += """
    Product000.table_eq, RawPoly.streamMerge]
  rfl"""
        imports = products
    else:
        modules, expression = part_modules(files, namespace, node.module, node.path.parent / node.namespace, node.table)
        definition = f"def table : RawPoly :=\n  {expression}"
        proof += "\n    " + ", ".join(
            f"Product{index:03d}.table_eq" for index in range(len(factors))
        ) + "]\n  decide +kernel"
        imports = products + modules
    body = f"""def input : List RawSquare :=
  slice {source} {node.start} {node.count}

{definition}

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
{proof}

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)"""
    imports = [
        f"{PREFIX}.Common",
        "PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize",
        *imports,
    ]
    files[node.path] = module_text(namespace, imports, body)
    return files


class Builder:
    def __init__(self, square_chunks: list[list[dict]], residual_chunks: list[list[Poly]]):
        self.square_chunks = square_chunks
        self.residual_chunks = residual_chunks
        self.counters = {"Square": 0, "Residual": 0, "SquareTop": 0, "ResidualTop": 0}
        self.nodes: list[Node] = []

    def fresh(self, kind: str, root: bool = False, leaf: bool = False) -> str:
        if root:
            return f"{kind.removesuffix('Top')}Root"
        index = self.counters[kind]
        self.counters[kind] += 1
        suffix = ("Leaf" if leaf else "Node") if kind in ("Square", "Residual") else "Node"
        return f"{kind}{suffix}{index:03d}"

    def data_tree(self, kind: str, chunk: int, start: int, count: int, root: bool = False) -> Node:
        is_square = kind == "Square"
        items = self.square_chunks[chunk] if is_square else self.residual_chunks[chunk]
        leaf_size = SQUARE_LEAF_SIZE if is_square else RESIDUAL_LEAF_SIZE
        work = sum(len(item["terms"]) ** 2 for item in items[start:start + count]) if is_square else 0
        is_leaf = count <= leaf_size and (not is_square or work <= SQUARE_LEAF_WORK)
        namespace = self.fresh(kind, leaf=is_leaf)
        if is_leaf:
            selected = items[start:start + count]
            polys = [square_factor(item) for item in selected] if is_square else selected
            node = Node(namespace, sum_polys(polys), chunk=chunk, start=start, count=count,
                chunks=(chunk,))
        else:
            left_count = count // 2
            left = self.data_tree(kind, chunk, start, left_count)
            right = self.data_tree(kind, chunk, start + left_count, count - left_count)
            node = Node(
                namespace, add_poly(left.table, right.table), (left, right), chunk, start, count,
                chunks=(chunk,)
            )
        self.nodes.append(node)
        return node

    def top_tree(self, children: list[Node], kind: str, root: bool = False) -> Node:
        if len(children) == 1:
            return children[0]
        namespace = self.fresh(kind, root)
        left_count = len(children) // 2
        left = self.top_tree(children[:left_count], kind)
        right = self.top_tree(children[left_count:], kind)
        chunks = tuple(chunk for child in (left, right) for chunk in child.chunks)
        node = Node(namespace, add_poly(left.table, right.table), (left, right), chunks=chunks)
        self.nodes.append(node)
        return node


def common_text() -> str:
    return module_text(NAMESPACE, [
        "PolyCounterexample.Proof.Certificates.ShortWitness.KernelEvaluation",
    ], """
/-- Take `count` entries after dropping `start` entries. -/
def slice {α : Type*} (xs : List α) (start count : ℕ) : List α :=
  (xs.drop start).take count
""")


def data_node_text(node: Node, square: bool, chunk_root: bool,
        files: dict[Path, str] | None = None) -> str:
    kind = "Square" if square else "Residual"
    source = f"squares{node.chunk:02d}" if square else f"residualClasses{node.chunk:02d}"
    value = "RawSquare.semantics" if square else "fun c ↦ (RawPoly.ofResidualClass c).eval"
    transform = "RawPoly.weightedSquare" if square else "fun c ↦ (RawPoly.ofResidualClass c).normalize"
    count = str(node.count) if node.leaf else f"({node.children[0].count} + {node.children[1].count})"
    computation = (
        f"RawPoly.balancedSum 0 (input.map {transform})" if node.leaf else
        f"RawPoly.fastMerge {node.children[0].namespace}.table {node.children[1].namespace}.table"
    )
    derived = len(node.table) > LITERAL_TERM_LIMIT
    certified = derived and node.checkpoint
    definition = table_definition(node.table) if not derived or certified else (
        f"def table : RawPoly :=\n  {computation}"
    )
    proof = streaming_table_proof(node_rewrites(node, square)) if certified else (
        "  rfl" if derived else "  decide +kernel"
    )
    certificate_modules = []
    if certified and square and files is not None:
        certificate_modules, expression = part_modules(
            files, f"{NAMESPACE}.{node.namespace}", node.module,
            node.path.parent / node.namespace, node.table
        )
        definition = f"def table : RawPoly :=\n  {expression}"
    body = [
        f"def input : List {'RawSquare' if square else 'RawResidualClass'} :=",
        f"  slice {source} {node.start} {count}",
        "",
        definition,
        "",
    ]
    if node.leaf:
        body.extend([
            f"theorem table_eq : RawPoly.balancedSum 0 (input.map {transform}) = table := by",
            proof,
            "",
        ])
    else:
        left, right = node.children
        body.extend([
            "theorem table_eq :",
            f"    RawPoly.fastMerge {left.namespace}.table {right.namespace}.table = table := by",
            proof,
            "",
        ])
    body.append(f"theorem eval_table : table.eval = (input.map {value}).sum := by")
    if node.leaf:
        body.extend([
            "  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]",
        ])
        if square:
            body.extend([
                "  exact congrArg List.sum",
                "    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)",
            ])
        else:
            body.append("  simp only [Function.comp_def, RawPoly.eval_normalize]")
    else:
        left, right = node.children
        body.extend([
            f"  rw [← table_eq, RawPoly.eval_fastMerge, {left.namespace}.eval_table,",
            f"    {right.namespace}.eval_table]",
            f"  have split : input = {left.namespace}.input ++ {right.namespace}.input := by",
            f"    unfold input {left.namespace}.input {right.namespace}.input slice",
            "    rw [List.take_add, List.drop_drop]",
            "  rw [split, List.map_append, List.sum_append]",
        ])
    if chunk_root:
        body.extend([
            "",
            f"theorem input_eq : input = {source} := by",
            "  simp [input, slice]",
            "  decide +kernel",
        ])
    imports = [f"{PREFIX}.Common"] if node.leaf else [child.module for child in node.children]
    if certified:
        imports.append("PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize")
    imports.extend(certificate_modules)
    return module_text(f"{NAMESPACE}.{node.namespace}", imports, "\n".join(body))


def top_node_text(node: Node, square: bool, root: bool,
        files: dict[Path, str] | None = None) -> str:
    left, right = node.children
    derived = len(node.table) > LITERAL_TERM_LIMIT
    certified = derived and node.checkpoint
    computation = f"RawPoly.fastMerge {left.namespace}.table {right.namespace}.table"
    definition = table_definition(node.table) if not derived or certified else (
        f"def table : RawPoly :=\n  {computation}"
    )
    proof = streaming_table_proof(node_rewrites(node, square)) if certified else (
        "  rfl" if derived else "  decide +kernel"
    )
    certificate_modules = []
    if certified and square and files is not None:
        certificate_modules, expression = part_modules(
            files, f"{NAMESPACE}.{node.namespace}", node.module,
            node.path.parent / node.namespace, node.table
        )
        definition = f"def table : RawPoly :=\n  {expression}"
    value = "RawSquare.semantics" if square else "fun c ↦ (RawPoly.ofResidualClass c).eval"
    body = [
        "def input :=",
        f"  {left.namespace}.input ++ {right.namespace}.input",
        "",
        definition,
        "",
        "theorem table_eq :",
        f"    RawPoly.fastMerge {left.namespace}.table {right.namespace}.table = table := by",
        proof,
        "",
        f"theorem eval_table : table.eval = (input.map {value}).sum := by",
        f"  rw [← table_eq, RawPoly.eval_fastMerge, {left.namespace}.eval_table,",
        f"    {right.namespace}.eval_table]",
        "  simp only [input, List.map_append, List.sum_append]",
        "",
    ]
    sources = [f"squares{chunk:02d}" if square else f"residualClasses{chunk:02d}" for chunk in node.chunks]
    groups = [" ++ ".join(sources[i:i + 4]) for i in range(0, len(sources), 4)]
    target = " ++\n    ".join(groups)
    body.extend([
        "theorem input_eq : input =",
        f"    {target} := by",
        f"  simp only [input, {left.namespace}.input_eq, {right.namespace}.input_eq,",
        "    List.append_assoc]",
    ])
    if root:
        raw = "rawSquares" if square else "rawResidualClasses"
        body.extend([
            "",
            f"theorem eval_raw : table.eval = ({raw}.map {value}).sum := by",
            "  rw [eval_table, input_eq]",
            f"  rfl",
        ])
    imports = [left.module, right.module]
    if certified:
        imports.append("PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize")
    imports.extend(certificate_modules)
    return module_text(f"{NAMESPACE}.{node.namespace}", imports, "\n".join(body))


def base_table() -> Poly:
    raw_delta = [((), Fraction(12))]
    raw_delta.extend(((letter,), Fraction(-1)) for letter in range(1, 7))
    raw_delta.extend(((-letter,), Fraction(-1)) for letter in range(1, 7))
    normalized_delta = sum_polys([[(word, coefficient)] for word, coefficient in raw_delta])
    delta_squared = product(raw_delta, raw_delta)
    return add_poly(
        scale(Fraction(1, 576), delta_squared),
        scale(Fraction(-1, 3456), normalized_delta),
    )


def aggregate_text(base: Poly) -> str:
    body = f"""
def base : RawPoly :=
  {poly_literal(base)}

theorem base_eq :
    RawPoly.fastMerge (RawPoly.scale (1 / 576) rawDeltaSquared)
      (RawPoly.scale (-1 / 3456) rawDelta.normalize) = base := by
  decide +kernel

theorem eval_base : base.eval = rawBase.eval := by
  rw [← base_eq]
  simp only [RawPoly.eval_fastMerge, rawBase, RawPoly.eval_merge, RawPoly.eval_scale,
    RawPoly.eval_normalize]

theorem eval_squares : SquareRoot.table.eval = rawSquaresPolynomial.eval := by
  rw [SquareRoot.eval_raw]
  exact RawPoly.eval_rawSquaresPolynomial_list.symm

theorem eval_residual : ResidualRoot.table.eval = rawResidualRing := by
  rw [ResidualRoot.eval_raw, rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize,
    rawOriginalPolynomial, RawPoly.eval_flatMap]

theorem packet_identity :
    RawPoly.fastMerge base (RawPoly.scale (-1) SquareRoot.table) = ResidualRoot.table := by
  simp only [RawPoly.fastMerge_eq_streamMerge]
  decide +kernel

open PolyCounterexample.Blueprint
open scoped BigOperators

theorem eval_rawSquaresPolynomial :
    rawSquaresPolynomial.eval = ∑ i, weight i • certificateSquare (factor i) :=
  RawPoly.eval_rawSquaresPolynomial

/-- The chunked kernel certificate identifies the base-minus-squares and raw residuals. -/
theorem chunked_certificateResidual_eq_rawResidual :
    certificateResidual weight factor = rawResidualRing :=
  residual_of_packet eval_base eval_squares eval_residual packet_identity

#print axioms chunked_certificateResidual_eq_rawResidual
"""
    imports = [
        f"{PREFIX}.Squares.SquareRoot",
        f"{PREFIX}.Residuals.ResidualRoot",
        "PolyCounterexample.Proof.Certificates.ShortWitness.ResidualAssembly",
        "PolyCounterexample.Proof.Certificates.ShortWitness.SortedNormalize",
        "Mathlib.Tactic",
    ]
    lines = ["module", ""]
    lines.extend(f"public import {module}" for module in imports[:-1])
    lines.append(f"import {imports[-1]}")
    lines.extend([
        "",
        "@[expose] public section",
        "set_option maxHeartbeats 100000000",
        "set_option maxRecDepth 1000000",
        "",
        f"namespace {NAMESPACE}",
        "",
        "open PolyCounterexample.Blueprint.ShortWitness",
        "",
        body.strip(),
        "",
        f"end {NAMESPACE}",
        "",
    ])
    return "\n".join(lines)


def generate(programs: Path) -> dict[Path, str]:
    data = programs.resolve() / "data"
    compressed_bytes = (data / "K_compressed_certificate.json").read_bytes()
    positive_bytes = (data / "K_positive_certificate.json").read_bytes()
    compressed = json.loads(compressed_bytes)
    positive = json.loads(positive_bytes)
    squares = compressed["square_factors"]
    residuals = positive["free_residual_classes"]
    assert len(squares) == 3263
    assert len(residuals) == 2928
    assert sum(len(item["terms"]) for item in residuals) == 9692
    words = [word for item in squares for word, _ in item["terms"]]
    words += [word for item in residuals for word, _ in item["terms"]]
    assert {letter for word in words for letter in word} <= set(range(-6, 0)) | set(range(1, 7))

    square_chunk_size = (len(squares) + 15) // 16
    square_chunks = [squares[i:i + square_chunk_size] for i in range(0, len(squares), square_chunk_size)]
    residual_polys = [residual_class(item["terms"]) for item in residuals]
    residual_chunk_size = (len(residual_polys) + 15) // 16
    residual_chunks = [
        residual_polys[i:i + residual_chunk_size]
        for i in range(0, len(residual_polys), residual_chunk_size)
    ]
    assert len(square_chunks) == len(residual_chunks) == 16

    builder = Builder(square_chunks, residual_chunks)
    square_roots = [builder.data_tree("Square", i, 0, len(chunk)) for i, chunk in enumerate(square_chunks)]
    residual_roots = [
        builder.data_tree("Residual", i, 0, len(chunk))
        for i, chunk in enumerate(residual_chunks)
    ]
    square_root = builder.top_tree(square_roots, "SquareTop", True)
    residual_root = builder.top_tree(residual_roots, "ResidualTop", True)
    for node in [*square_roots, *residual_roots, square_root, residual_root]:
        node.checkpoint = True
    for node in builder.nodes:
        if node.namespace.startswith("ResidualLeaf") and len(node.table) > LITERAL_TERM_LIMIT:
            node.checkpoint = True
    mark_top_checkpoint_depth(square_root, 3)
    mark_data_checkpoints(square_roots[0])
    base = base_table()
    assert add_poly(base, scale(Fraction(-1), square_root.table)) == residual_root.table

    files = {
        ROOT / "Common.lean": common_text(),
        ROOT.parent / "ChunkIdentity.lean": aggregate_text(base),
    }
    for node in builder.nodes:
        if node.namespace.startswith("SquareTop") or node.namespace == "SquareRoot":
            files[node.path] = top_node_text(node, True, node is square_root, files)
        elif node.namespace.startswith("ResidualTop") or node.namespace == "ResidualRoot":
            files[node.path] = top_node_text(node, False, node is residual_root)
        elif node.namespace.startswith("SquareLeaf") and len(node.table) > LITERAL_TERM_LIMIT:
            files.update(square_leaf_files(node, square_chunks[node.chunk][node.start:node.start + node.count]))
        elif node.namespace.startswith("Square"):
            files[node.path] = data_node_text(node, True, node in square_roots, files)
        else:
            files[node.path] = data_node_text(node, False, node in residual_roots)

    summary = {
        "compressed_sha256": hashlib.sha256(compressed_bytes).hexdigest(),
        "positive_sha256": hashlib.sha256(positive_bytes).hexdigest(),
        "square_nodes": sum(node.namespace.startswith("Square") for node in builder.nodes),
        "residual_nodes": sum(node.namespace.startswith("Residual") for node in builder.nodes),
        "square_table_terms": len(square_root.table),
        "residual_table_terms": len(residual_root.table),
        "generated_files": len(files),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return files


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("programs", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    if args.check and args.build:
        parser.error("--check and --build are incompatible")
    files = generate(args.programs)
    if args.check:
        mismatches = [str(path) for path, text in files.items() if not path.exists() or path.read_text() != text]
        if mismatches:
            raise SystemExit("generated files differ:\n" + "\n".join(mismatches))
        print(f"Verified {len(files)} reproducible files.")
        return
    for path, text in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    print(f"Wrote {len(files)} files under {ROOT}.", flush=True)
    if args.build:
        project = ROOT.parents[4]
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        modules = [f"{PREFIX}.Common"]
        node_modules = []
        for path in files:
            if path.parent in (ROOT / "Squares", ROOT / "Residuals"):
                node_modules.append(f"{PREFIX}.{path.parent.name}.{path.stem}")
        modules += node_modules
        modules.append("PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity")
        for index, module in enumerate(modules, 1):
            print(f"[{index}/{len(modules)}] {module}", flush=True)
            subprocess.run(["lake", "build", module], cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()
