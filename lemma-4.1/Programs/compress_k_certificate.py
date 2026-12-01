#!/usr/bin/env python3
"""Balance square count, word count, and coefficient length in the K certificate.

Build:  python3 Programs/compress_k_certificate.py build
Verify: python3 Programs/compress_k_certificate.py verify

First use (g*q)^*(g*q)=q^*q and merge proportional factors. Then try small
rational Gram decompositions. Accept a block ONLY if it has fewer squares,
no more total support terms, no larger compact JSON representation, and
integer coefficients of at most 12 decimal digits. Three passes through
block dimensions 3, 4, 6 give a deterministic compromise, not an optimum.
The verifier independently expands both square sums in Q[F_6] exactly.
Only Python's standard library is needed; no floating point or SDP solver.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path

from verify_k_certificate import invword, reduceword, square

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'data/K_positive_certificate.json'
OUTPUT = HERE / 'data/K_compressed_certificate.json'
MAX_DIGITS = 12
ROUNDS = 3
CAPS = (3, 4, 6)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_factor(obj):
    terms = {}
    for w, c in obj['terms']:
        require(type(c) is int and c != 0, 'Invalid integer coefficient.')
        require(all(type(x) is int and 1 <= abs(x) <= 6 for x in w),
                'Invalid free-group letter.')
        w = tuple(w)
        require(w == reduceword(w) and w not in terms, 'Invalid support word.')
        terms[w] = c
    require(terms and sum(terms.values()) == 0, 'Factor has nonzero augmentation.')
    weight = F(*obj['weight'])
    require(weight > 0, 'Nonpositive square weight.')
    return tuple(terms.items()), weight


def primitive(terms):
    divisor = math.gcd(*(c for w, c in terms))
    ordered = sorted(terms)
    sign = 1 if ordered[0][1] > 0 else -1
    return tuple((w, sign*c//divisor) for w, c in ordered), divisor


def serialize(factors):
    return [{'weight': [a.numerator, a.denominator], 'terms': t} for t, a in factors]


def compact(value):
    return json.dumps(value, separators=(',', ':'))


def size(factors):
    return len(compact(serialize(factors)))


def merge(factors):
    merged = defaultdict(F)
    for terms, weight in factors:
        key, divisor = primitive(terms)
        merged[key] += weight*divisor**2
    return list(merged.items())


def short_factors(factors):
    """Choose a short translate for sparse factors; retain the 66 dense ones."""
    dense, sparse = [], []
    for terms, weight in factors:
        if len(terms) > 4:
            dense.append((terms, weight))
            continue
        anchors = {w[:k] for w, _ in terms for k in range(len(w)+1)}
        candidates = []
        for u in anchors:
            translated = [(reduceword(invword(u)+w), c) for w, c in terms]
            key, divisor = primitive(translated)
            candidates.append((max(len(w) for w, c in key),
                               sum(len(w) for w, c in key), key, divisor))
        radius, _, key, divisor = min(candidates)
        require(radius <= 2, 'Factor cannot be centered on words of length two.')
        sparse.append((key, weight*divisor**2))
    return dense, merge(sparse)


def partition(factors, cap):
    """Deterministic greedy partition, favoring overlapping supports."""
    groups = []
    for terms, weight in sorted(factors, key=lambda x: (-len(x[0]), x[0])):
        support = {w for w, c in terms}
        best = None
        for i, (words, items) in enumerate(groups):
            union = words | support
            if len(union) > cap+1:
                continue
            score = (len(support & words), -len(union), -i)
            if best is None or score > best[0]:
                best = score, i, union
        if best is None:
            groups.append((support, [(terms, weight)]))
        else:
            _, i, union = best
            groups[i] = union, groups[i][1]
            groups[i][1].append((terms, weight))
    return groups


def block_factorize(support, factors):
    """Exact PSD Gram decomposition in the local basis w-base.

    At each step the Schur complement is gram/(scale*previous).
    Bareiss elimination keeps gram integral. Zero pivots have zero rows
    because the matrix is PSD and contribute no square.
    """
    ordered = sorted(support, key=lambda w: (len(w), w))
    base, words = ordered[0], ordered[1:]
    index = {w: i for i, w in enumerate(words)}
    scale = math.lcm(*(a.denominator for t, a in factors))
    gram = [[0]*len(words) for _ in words]
    for terms, weight in factors:
        entries = [(index[w], c) for w, c in terms if w != base]
        multiplier = weight.numerator*(scale//weight.denominator)
        for i, c in entries:
            for j, d in entries:
                gram[i][j] += multiplier*c*d
    result, previous = [], 1
    for k in range(len(words)):
        pivot = gram[k][k]
        if pivot == 0:
            require(not any(gram[k][k:]), 'Zero pivot has a nonzero row.')
            continue
        require(pivot > 0, 'Negative Gram pivot.')
        divisor = math.gcd(*gram[k][k:])
        coefficients = [x//divisor for x in gram[k][k:]]
        terms = [(w, c) for w, c in zip(words[k:], coefficients) if c]
        if sum(coefficients):
            terms.append((base, -sum(coefficients)))
        result.append((tuple(terms), F(divisor**2, scale*previous*pivot)))
        for i in range(k+1, len(words)):
            for j in range(i, len(words)):
                numerator = pivot*gram[i][j] - gram[i][k]*gram[k][j]
                value, remainder = divmod(numerator, previous)
                require(remainder == 0, 'Fraction-free division was not exact.')
                gram[i][j] = gram[j][i] = value
        previous = pivot
    return result


def term_count(factors):
    return sum(len(t) for t, a in factors)


def coefficient_digits(factors):
    return max(len(str(abs(c))) for t, a in factors for w, c in t)


def compress(factors):
    dense, sparse = short_factors(factors)
    stages = [{'method': 'translate_and_merge', 'squares': len(dense)+len(sparse)}]
    for round_index in range(ROUNDS):
        for cap in CAPS:
            output, accepted = [], 0
            for support, group in partition(sparse, cap):
                if len(group) == 1 or len(support) > cap+1:
                    output.extend(group)
                    continue
                candidate = block_factorize(support, group)
                if (len(candidate) < len(group)
                        and term_count(candidate) <= term_count(group)
                        and size(candidate) <= size(group)
                        and coefficient_digits(candidate) <= MAX_DIGITS):
                    output.extend(candidate)
                    accepted += 1
                else:
                    output.extend(group)
            sparse = merge(output)
            stages.append({'round': round_index+1, 'block_dimension': cap,
                           'accepted_blocks': accepted, 'squares': len(dense)+len(sparse)})
    return dense+sparse, stages


def expand(factors):
    polynomial = defaultdict(F)
    for terms, weight in factors:
        for w, c in square(dict(terms)).items():
            polynomial[w] += weight*c
    return {w: c for w, c in polynomial.items() if c}


def verify(source=SOURCE, compressed=OUTPUT, *, verify_baseline=True):
    if verify_baseline:
        import verify_k_certificate
        import verify_k_relations
        verify_k_certificate.verify(source)
        verify_k_relations.verify(source, HERE/'data/K_15_expanding_relations_proofs.json')
    packet = json.loads(source.read_text())
    saved = json.loads(compressed.read_text())
    require(saved['schema'] == 'K-COMPRESSED-v2', 'Unknown compression schema.')
    require(saved['source_sha256'] == hashlib.sha256(source.read_bytes()).hexdigest(),
            'Compressed data refer to a different source certificate.')
    original = [read_factor(o) for o in packet['square_factors']]
    factors = [read_factor(o) for o in saved['square_factors']]
    require(expand(original) == expand(factors), 'Square sums differ in Q[F_6].')
    require(len(factors) < len(original), 'No square-count reduction.')
    require(coefficient_digits(factors) <= MAX_DIGITS, 'Integer coefficient is too long.')
    require(term_count(factors) <= term_count(original), 'Total support size increased.')
    require(size(factors) <= size(original), 'Serialized square data grew.')
    max_word = max(len(w) for t, a in factors for w, c in t)
    require(max_word <= 2, 'A compressed factor has a word longer than two.')
    return {'verified': True, 'original_squares': len(original),
            'compressed_squares': len(factors),
            'original_total_support_terms': term_count(original),
            'compressed_total_support_terms': term_count(factors),
            'maximum_word_length': max_word,
            'maximum_integer_coefficient_digits': coefficient_digits(factors),
            'maximum_weight_numerator_or_denominator_digits': max(
                max(len(str(a.numerator)), len(str(a.denominator))) for t, a in factors),
            'original_square_data_bytes': size(original),
            'compressed_square_data_bytes': size(factors),
            'equal_in_free_group_algebra': True, 'residual_polynomial_unchanged': True,
            'Ccert': str(F(*packet['Ccert'])),
            'source_sha256': saved['source_sha256'],
            'compressed_sha256': hashlib.sha256(compressed.read_bytes()).hexdigest(),
            'verification_uses_floating_point': False,
            'scope': 'Exact balanced compression; no claim of globally minimal SOS length.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['build', 'verify'])
    parser.add_argument('--source', type=Path, default=SOURCE)
    parser.add_argument('--output', type=Path, default=OUTPUT)
    parser.add_argument('--report', type=Path,
                        default=HERE.parent/'verification_results/K_compression_audit.json')
    args = parser.parse_args()
    if args.action == 'build':
        packet = json.loads(args.source.read_text())
        factors, stages = compress([read_factor(o) for o in packet['square_factors']])
        saved = {'schema': 'K-COMPRESSED-v2',
                 'source_sha256': hashlib.sha256(args.source.read_bytes()).hexdigest(),
                 'settings': {'rounds': ROUNDS, 'block_dimensions': CAPS,
                              'maximum_coefficient_digits': MAX_DIGITS},
                 'stages': stages, 'square_factors': serialize(factors)}
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(compact(saved)+'\n')
    report = verify(args.source, args.output)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
