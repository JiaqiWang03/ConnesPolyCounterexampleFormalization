#!/usr/bin/env python3
"""Exact verification of the fifteen-relation transfer in the integer certificate lemma (lem:Kshort).

The rewrite checks are extracted from the recovered verify_simplification.py.
This version also matches the generators, permitted relations and step counts
to the current manuscript, without requiring the historical polynomial models.
Run verify_k_certificate.py as well to verify the rational certificate itself.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path

ROOT_ORDER = [(1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]
HISTOGRAM = dict(enumerate([15, 165, 183, 195, 148, 109, 78, 22, 17, 8, 2, 1, 2], 1))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def word(values):
    require(all(type(x) is int and 1 <= abs(x) <= 6 for x in values),
            'A word contains a letter outside the six-generator dictionary.')
    return tuple(values)


def inverse_word(w):
    return tuple(-x for x in reversed(w))


def canonical(w):
    """Free/cyclic reduction, then least rotation of the word or its inverse."""
    reduced = []
    for x in w:
        if reduced and reduced[-1] == -x:
            reduced.pop()
        else:
            reduced.append(x)
    while len(reduced) > 1 and reduced[0] == -reduced[-1]:
        reduced = reduced[1:-1]
    w = tuple(reduced)
    if not w:
        return ()
    return min(v[i:] + v[:i] for v in (w, inverse_word(w)) for i in range(len(v)))


def manuscript_relators():
    """LR^{-1} for the 3+3+6+3 equations in eq:integerrelations."""
    v = {ij: i + 1 for i, ij in enumerate(ROOT_ORDER)}
    relators = []
    for i in (1, 2, 3):
        j, k = sorted({1, 2, 3} - {i})
        a, b = v[i, j], v[i, k]
        relators.append((a, b, -a, -b))
    for i in (1, 2, 3):
        j, k = sorted({1, 2, 3} - {i})
        a, b = v[j, i], v[k, i]
        relators.append((a, b, -a, -b))
    for i, j, k in permutations((1, 2, 3)):
        a, b, c = v[i, j], v[j, k], v[i, k]
        relators.append((a, b, -a, -b, -c))
    for i, j in combinations((1, 2, 3), 2):
        a, b = v[i, j], v[j, i]
        relators.append((a, -b, a, b, -a, b))
    return relators


def verify(certificate_path, paths_path):
    certificate = json.loads(certificate_path.read_text())
    packet = json.loads(paths_path.read_text())
    for data in (certificate, packet):
        require(list(map(tuple, data['root_order'])) == ROOT_ORDER,
                'Generator order differs from the manuscript.')
    require(not packet['failed'], 'The packet reports unfinished reductions.')
    relators = [word(w) for w in packet['relators']]
    require(Counter(map(canonical, relators)) == Counter(map(canonical, manuscript_relators())),
            'The packet does not use exactly the fifteen manuscript relations.')
    residuals = [word(w) for w in certificate['residual_relations']]
    require(len(residuals) == 6764, 'The number of residual comparisons differs from the integer certificate lemma (lem:Kshort).')
    targets = set(map(canonical, residuals)) - {()}
    proofs = {word(p['target']): p['steps'] for p in packet['proofs']}
    require(len(proofs) == len(packet['proofs']), 'Duplicate proof targets.')
    require(targets == set(proofs) and len(targets) == 945,
            'The paths do not cover exactly the canonical residual targets.')
    require(set(map(word, packet['targets'])) == targets, 'Declared target list disagrees.')
    count = 0
    histogram = Counter()
    for source, steps in proofs.items():
        current = source
        histogram[len(steps)] += 1
        for step in steps:
            require(word(step['word']) == current, 'A step starts at the wrong word.')
            shift, length, rid = step['shift'], step['lhs_length'], step['relation_id']
            rhs = word(step['rhs'])
            require(all(type(x) is int for x in (shift, length, rid)), 'Noninteger step index.')
            require(0 <= shift < len(current) and 0 < length <= len(current) and 0 <= rid < 15,
                    'A step index is outside its allowed range.')
            rotated = current[shift:] + current[:shift]
            lhs = rotated[:length]
            require(canonical(lhs + inverse_word(rhs)) == canonical(relators[rid]),
                    'A substitution is not a conjugate or inverse of its permitted relator.')
            current = canonical(rhs + rotated[length:])
            require(current == word(step['next']), 'Incorrect word after a substitution.')
            count += 1
        require(current == (), 'A reduction does not finish at the empty word.')
    require(dict(histogram) == HISTOGRAM, 'Step histogram differs from the integer certificate lemma (lem:Kshort).')
    require(count == 4083 and max(histogram) == 13, 'Incorrect total or maximum step count.')
    require(Fraction(*certificate['Ccert']) == Fraction(238056328850089, 144000000000000),
            'The declared coefficient budget differs from the manuscript.')
    return {
        'verified': True,
        'scope': 'Exact word reductions; pair with verify_k_certificate.py for the integer certificate lemma (lem:Kshort).',
        'manuscript_relations_matched': True,
        'permitted_relations': len(relators),
        'residual_comparisons': len(residuals),
        'canonical_targets': len(targets),
        'individual_rewrite_steps': count,
        'maximum_steps': max(histogram),
        'step_histogram': dict(sorted(histogram.items())),
        'certificate_sha256': hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        'paths_sha256': hashlib.sha256(paths_path.read_bytes()).hexdigest(),
        'floating_point_used': False,
    }


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path, default=here / 'data/K_positive_certificate.json')
    parser.add_argument('--paths', type=Path, default=here / 'data/K_15_expanding_relations_proofs.json')
    parser.add_argument('--output', type=Path,
                        default=here.parent / 'verification_results/K_relations_audit.json')
    args = parser.parse_args()
    report = verify(args.certificate, args.paths)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(report, indent=2) + '\n'
    args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
