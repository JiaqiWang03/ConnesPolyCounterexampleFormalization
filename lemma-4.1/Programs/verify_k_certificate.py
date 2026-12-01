#!/usr/bin/env python3
"""Exact rational certificate check for the integer certificate lemma (lem:Kshort).

Restored from connes_embedding_audited_bundle/data/verify_k_certificate.py.
The original arithmetic checks are retained, with current-manuscript checks
and a command-line output option. No floating point or SDP test occurs.
Run verify_k_relations.py as well to check the fifteen-relation transfer.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import argparse, hashlib, json, time
F = Fraction
I = (1, 0, 0, 0, 1, 0, 0, 0, 1)

def mm(a, b):
    return tuple((sum((a[3 * i + k] * b[3 * k + j] for k in range(3))) for i in range(3) for j in range(3)))

def inverse(a):
    a00, a01, a02, a10, a11, a12, a20, a21, a22 = a
    return (a11 * a22 - a12 * a21, a02 * a21 - a01 * a22, a01 * a12 - a02 * a11, a12 * a20 - a10 * a22, a00 * a22 - a02 * a20, a02 * a10 - a00 * a12, a10 * a21 - a11 * a20, a01 * a20 - a00 * a21, a00 * a11 - a01 * a10)

def invword(w):
    return tuple((-s for s in reversed(w)))

def reduceword(w):
    v = []
    for s in w:
        if v and v[-1] == -s:
            v.pop()
        else:
            v.append(s)
    return tuple(v)

def add(p, w, c):
    w = reduceword(w)
    p[w] += c
    if p[w] == 0:
        del p[w]

def square(p):
    q = defaultdict(int)
    for u, c in p.items():
        for v, d in p.items():
            add(q, invword(u) + v, c * d)
    return q

def verify(path, output=None, legacy_relations_output=None):
    tick = time.monotonic()
    p = json.loads(path.read_text())
    generators = list(map(tuple, p['generators']))
    if not len(generators) == 6:
        raise ValueError('Exact certificate check failed: len(generators) == 6')
    root_order = [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]
    if list(map(tuple, p['root_order'])) != root_order:
        raise ValueError('Generator order differs from the manuscript.')
    for (i, j), g in zip(root_order, generators):
        expected = list(I)
        expected[3 * (i - 1) + j - 1] = 1
        if g != tuple(expected):
            raise ValueError('A generator differs from the specified elementary matrix.')
    gs = {i + 1: g for i, g in enumerate(generators)}
    gs.update({-i: inverse(g) for i, g in list(gs.items())})
    for i in range(1, 7):
        if not mm(gs[i], gs[-i]) == I:
            raise ValueError('Exact certificate check failed: mm(gs[i], gs[-i]) == I')

    def evalword(w):
        g = I
        for s in w:
            if not s in gs:
                raise ValueError('Exact certificate check failed: s in gs')
            g = mm(g, gs[s])
        return g
    delta = {(): 12}
    for i in range(1, 7):
        delta[i,] = delta[-i,] = -1
    lam = F(*p['lambda'])
    if not lam == F(1, 144):
        raise ValueError('Exact certificate check failed: lam == F(1, 144)')
    z = defaultdict(F)
    for w, c in square(delta).items():
        add(z, w, F(c, 576))
    for w, c in delta.items():
        add(z, w, -lam * F(c, 24))
    n = 0
    for obj in p['square_factors']:
        weight = F(*obj['weight'])
        if not weight > 0:
            raise ValueError('Exact certificate check failed: weight > 0')
        terms = {tuple(w): int(c) for w, c in obj['terms']}
        if not len(terms) == len(obj['terms']):
            raise ValueError("Exact certificate check failed: len(terms) == len(obj['terms'])")
        if not (terms and sum(terms.values()) == 0):
            raise ValueError('Exact certificate check failed: terms and sum(terms.values()) == 0')
        for w, c in square(terms).items():
            add(z, w, -weight * c)
        n += 1
    declared = {}
    rels = []
    budget = F(0)
    matrices = set()
    for cl in p['free_residual_classes']:
        matrix = tuple(cl['matrix'])
        if not matrix not in matrices:
            raise ValueError('Exact certificate check failed: matrix not in matrices')
        matrices.add(matrix)
        terms = [(tuple(w), F(*c)) for w, c in cl['terms']]
        if not terms == sorted(terms, key=lambda v: (len(v[0]), v[0])):
            raise ValueError('Exact certificate check failed: terms == sorted(terms, key=lambda v: (len(v[0]), v[0]))')
        rep = tuple(cl['representative'])
        if not rep == terms[0][0]:
            raise ValueError('Exact certificate check failed: rep == terms[0][0]')
        if not sum((c for _, c in terms), F(0)) == 0:
            raise ValueError('Exact certificate check failed: sum((c for _, c in terms), F(0)) == 0')
        for w, c in terms:
            if not (w == reduceword(w) and c != 0 and (w not in declared)):
                raise ValueError('Exact certificate check failed: w == reduceword(w) and c != 0 and (w not in declared)')
            if not evalword(w) == matrix:
                raise ValueError('Exact certificate check failed: evalword(w) == matrix')
            declared[w] = c
            if w != rep:
                r = invword(rep) + w
                if not evalword(r) == I:
                    raise ValueError('Exact certificate check failed: evalword(r) == I')
                rels.append(list(r))
                budget += 2 * abs(c)
    if not dict(z) == declared:
        raise ValueError('Exact certificate check failed: dict(z) == declared')
    if not rels == p['residual_relations']:
        raise ValueError("Exact certificate check failed: rels == p['residual_relations']")
    if not budget == F(*p['Ccert']):
        raise ValueError("Exact certificate check failed: budget == F(*p['Ccert'])")
    if (n, len(z), len(matrices), len(rels)) != (18326, 9692, 2928, 6764):
        raise ValueError('Certificate counts differ from the integer certificate lemma (lem:Kshort).')
    if budget != F(238056328850089, 144000000000000):
        raise ValueError('The exact residual budget differs from the integer certificate lemma (lem:Kshort).')
    P = (0, -1, 0, -1, 0, 0, 0, 0, -1)
    Q = (-1, 0, 0, 0, 0, -1, 0, -1, 0)
    D = (-1, 0, 0, 0, 1, 0, 0, 0, -1)
    T = (1, 1, 0, 0, 1, 0, 0, 0, 1)
    orig = {7: P, 8: Q, 9: D, 10: mm(T, D)}
    for j in list(orig):
        orig[-j] = inverse(orig[j])
    compressor = [(10, 9), (8, 10, 9, 8), (7, 10, 9, 7), (7, 8, 10, 9, 8, 7), (8, 7, 10, 9, 7, 8), (7, 8, 7, 10, 9, 7, 8, 7)]
    for w, g in zip(compressor, generators):
        out = I
        for s in w:
            out = mm(out, orig[s])
        if not out == g:
            raise ValueError('Exact certificate check failed: out == g')
    expanded = []
    for r in rels:
        word = tuple((j for s in r for j in (compressor[s - 1] if s > 0 else invword(compressor[-s - 1]))))
        g = I
        for s in word:
            g = mm(g, orig[s])
        if not g == I:
            raise ValueError('Exact certificate check failed: g == I')
        expanded.append(list(word))
    if legacy_relations_output is not None:
        legacy_relations_output.parent.mkdir(parents=True, exist_ok=True)
        legacy_relations_output.write_text(json.dumps(expanded, separators=(',', ':')) + '\n')
    result = {'verified': True, 'normalized_laplacian_gap': str(lam), 'number_of_rational_squares': n, 'nonzero_free_residual_terms': len(z), 'exact_zero_sum_classes': len(matrices), 'residual_relations': len(rels), 'max_relation_length_six_letters': max(map(len, rels)), 'max_relation_length_original14': max(map(len, expanded)), 'Ccert': str(budget), 'packet_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'verification_uses_floating_point': False, 'elapsed_seconds': round(time.monotonic() - tick, 3)}
    print(json.dumps(result, indent=2))
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(result, indent=2) + '\n')
    return result
if __name__ == '__main__':
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', nargs='?', type=Path,
                        default=here / 'data/K_positive_certificate.json')
    parser.add_argument('--output', type=Path,
                        default=here.parent / 'verification_results/K_certificate_audit.json')
    parser.add_argument('--export-legacy-relations', type=Path,
                        help='Optionally export relations in the historical fourteen-letter dictionary.')
    args = parser.parse_args()
    verify(args.certificate, args.output, args.export_legacy_relations)
