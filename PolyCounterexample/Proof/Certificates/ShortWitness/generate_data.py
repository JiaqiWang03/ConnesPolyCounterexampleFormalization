#!/usr/bin/env python3
"""Generate Lean literals from the author's exact K certificate packet."""

import argparse
import json
from pathlib import Path


def inverse(w):
    return tuple(-x for x in reversed(w))


def reduce_word(w):
    out = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))] if w else [()]


def canonical(w):
    w = reduce_word(w)
    while len(w) > 1 and w[0] == -w[-1]:
        w = w[1:-1]
    return min(rotations(w) + rotations(inverse(w)))


def cyclic_split(w):
    w = reduce_word(w)
    prefix = []
    while len(w) > 1 and w[0] == -w[-1]:
        prefix.append(w[0])
        w = w[1:-1]
    return tuple(prefix), w


def match_rotation(core, target):
    for candidate, sign in ((core, 1), (inverse(core), -1)):
        for k, rotated in enumerate(rotations(candidate)):
            if rotated == target:
                return candidate[:k], sign
    raise ValueError("canonical word is not a rotation or inverse")


def relation_factor(lhs, rhs, relator):
    prefix, core = cyclic_split(lhs + inverse(rhs))
    for inverted in (False, True):
        oriented = inverse(relator) if inverted else relator
        for k, rotated in enumerate(rotations(oriented)):
            if rotated == core:
                conjugator = prefix + inverse(oriented[:k])
                return [conjugator, relator, inverted]
    raise ValueError("rewrite is not a conjugate of the relator")


def invert_path(path):
    return [[c, r, not inverted] for c, r, inverted in reversed(path)]


def conjugate_path(path, prefix):
    if not prefix:
        return path
    return [[list(prefix) + c, r, inverted] for c, r, inverted in path]


def solve_steps(current, steps, relators):
    if not steps:
        assert current == ()
        return []
    step = steps[0]
    assert tuple(step["word"]) == current
    shift, length = step["shift"], step["lhs_length"]
    prefix, rhs = current[:shift], tuple(step["rhs"])
    rotated = current[shift:] + prefix
    lhs, tail = rotated[:length], rotated[length:]
    factor = relation_factor(lhs, rhs, relators[step["relation_id"]])
    factor[1] = step["relation_id"]
    outer, core = cyclic_split(rhs + tail)
    rotation, sign = match_rotation(core, tuple(step["next"]))
    conjugator = outer + rotation
    following = solve_steps(tuple(step["next"]), steps[1:], relators)
    if sign < 0:
        following = invert_path(following)
    following = conjugate_path(following, conjugator)
    factor[0] = list(prefix) + list(factor[0])
    return [factor] + conjugate_path(following, prefix)


def raw_path(word, canonical_proofs):
    outer, core = cyclic_split(word)
    source = canonical(word)
    rotation, sign = match_rotation(core, source)
    path = canonical_proofs[source]
    if sign < 0:
        path = invert_path(path)
    path = conjugate_path(path, outer + rotation)
    assert len(path) <= 13
    return path


def path_word(path, relators):
    out = []
    for conjugator, relator, inverted in path:
        r = relators[relator]
        r = inverse(r) if inverted else r
        out.extend(list(conjugator) + list(r) + list(inverse(conjugator)))
    return tuple(out)


def int_list(values):
    return "[" + ", ".join(str(x) for x in values) + "]"


def rational(value):
    n, d = value
    return f"(({n} : ℚ) / {d})"


def render_factor(factor):
    terms = ", ".join(f"({int_list(w)}, {c})" for w, c in factor["terms"])
    return f"  {{ weight := {rational(factor['weight'])}\n    terms := [{terms}] }}"


def render_path(path):
    if not path:
        return "[]"
    entries = []
    for conjugator, relator, inverted in path:
        entries.append(
            f"⟨{int_list(conjugator)}, {relator}, {str(inverted).lower()}⟩")
    return "[" + ", ".join(entries) + "]"


def render_residual(classes, paths):
    output = []
    for cl, class_paths in zip(classes, paths):
        terms = []
        for (word, coefficient), path in zip(cl["terms"], class_paths):
            terms.append(
                f"    {{ word := {int_list(word)}\n"
                f"      coefficient := {rational(coefficient)}\n"
                f"      path := {render_path(path)} }}")
        output.append(
            f"  {{ matrix := {int_list(cl['matrix'])}\n"
            f"    representative := {int_list(cl['representative'])}\n"
            f"    terms := [\n" + ",\n".join(terms) + "] }")
    return ",\n".join(output)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("programs", type=Path)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    data = args.programs.resolve() / "data"
    compressed = json.loads((data / "K_compressed_certificate.json").read_text())
    source = json.loads((data / "K_positive_certificate.json").read_text())
    packet = json.loads((data / "K_15_expanding_relations_proofs.json").read_text())
    assert len(compressed["square_factors"]) == 3263
    assert len(source["free_residual_classes"]) == 2928
    assert len(source["residual_relations"]) == 6764

    relators = [tuple(w) for w in packet["relators"]]
    canonical_proofs = {}
    for proof in packet["proofs"]:
        target = tuple(proof["target"])
        canonical_proofs[target] = solve_steps(target, proof["steps"], relators)
        assert reduce_word(path_word(canonical_proofs[target], relators)) == reduce_word(target)

    paths = []
    for cl in source["free_residual_classes"]:
        rep = tuple(cl["representative"])
        class_paths = []
        for word, _ in cl["terms"]:
            word = tuple(word)
            if word == rep:
                class_paths.append([])
            else:
                target = inverse(rep) + word
                path = raw_path(target, canonical_proofs)
                assert reduce_word(path_word(path, relators)) == reduce_word(target)
                class_paths.append(path)
        paths.append(class_paths)
    assert sum(len(p) - 1 for p in paths) == 6764

    header = "module\n\npublic import PolyCounterexample.Proof.Certificates.ShortWitness.Basic\n\n"
    header += "@[expose] public section\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n"
    header += "namespace PolyCounterexample.Blueprint.ShortWitness\n\n"
    footer = "\nend PolyCounterexample.Blueprint.ShortWitness\n"
    square_dir = args.output / "Squares"
    square_dir.mkdir(parents=True, exist_ok=True)
    square_chunk_count = 16
    square_chunk_size = (len(compressed["square_factors"]) + square_chunk_count - 1) // square_chunk_count
    square_names = []
    for i in range(square_chunk_count):
        start = i * square_chunk_size
        end = min(start + square_chunk_size, len(compressed["square_factors"]))
        name = f"squares{i:02d}"
        square_names.append(name)
        chunk = header + f"def {name} : List RawSquare := [\n"
        chunk += ",\n".join(render_factor(f) for f in compressed["square_factors"][start:end])
        chunk += "]\n\n"
        chunk += f"theorem {name}_length : {name}.length = {end - start} := by\n  decide\n\n"
        chunk += (f"theorem {name}_weights_positive :\n"
                  f"    {name}.all (fun q ↦ decide (0 < q.weight)) = true := by\n"
                  "  decide +kernel\n")
        chunk += footer
        (square_dir / f"Chunk{i:02d}.lean").write_text(chunk)
    squares = "module\n\n"
    for i in range(square_chunk_count):
        squares += (f"public import PolyCounterexample.Proof.Certificates.ShortWitness."
                    f"Squares.Chunk{i:02d}\n")
    squares += "\n@[expose] public section\nnamespace PolyCounterexample.Blueprint.ShortWitness\n\n"
    squares += "def rawSquares : List RawSquare :=\n  "
    squares += " ++\n  ".join(square_names) + "\n" + footer
    (args.output / "Squares.lean").write_text(squares)
    residual_dir = args.output / "Residual"
    residual_dir.mkdir(exist_ok=True)
    chunk_count = 16
    chunk_size = (len(paths) + chunk_count - 1) // chunk_count
    names = []
    for i in range(chunk_count):
        start = i * chunk_size
        end = min(start + chunk_size, len(paths))
        name = f"residualClasses{i:02d}"
        names.append(name)
        chunk = header + f"def {name} : List RawResidualClass := [\n"
        chunk += render_residual(source["free_residual_classes"][start:end], paths[start:end])
        chunk += "]\n" + footer
        (residual_dir / f"Classes{i:02d}.lean").write_text(chunk)
    residual = "module\n\n"
    for i in range(chunk_count):
        residual += (f"public import PolyCounterexample.Proof.Certificates.ShortWitness."
                     f"Residual.Classes{i:02d}\n")
    residual += "\n@[expose] public section\nnamespace PolyCounterexample.Blueprint.ShortWitness\n\n"
    residual += "def rawResidualClasses : List RawResidualClass :=\n  "
    residual += " ++ ".join(names) + "\n" + footer
    (args.output / "Residual.lean").write_text(residual)
    print(f"generated {len(canonical_proofs)} canonical paths and 6764 residual paths in {chunk_count} chunks")


if __name__ == "__main__":
    main()
