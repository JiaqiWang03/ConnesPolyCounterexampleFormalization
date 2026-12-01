# Verification

Lean formalization of *An explicit polynomial counterexample to Connes’
embedding conjecture* by Jiaqi Wang (corresponding author) and Lihong Zhi:
the main text, Appendices A–C, and the mathematical dependencies used by the
proof chain.

This source-only bundle retains the complete local import closure needed
for verification. Internal review records are not included.
[ALIGNMENT.md](ALIGNMENT.md) maps every manuscript lemma, proposition and
theorem to its Lean declarations.
The Lean build uses the checked-in sources.
Mathlib and verification tools are
downloaded at the pinned revisions below.

## Contents

| Entry | Purpose |
| --- | --- |
| `PolyCounterexample.lean` | Complete proof-library root |
| `PolyCounterexample/Spec/` | Mathematical objects and statements |
| `PolyCounterexample/Solution/` | Proofs of the same public theorem names |
| `PolyCounterexample/Proof/` | Proofs and exact Lean certificate data |
| `ThomGame/` | Required foundation modules, with their source closure |
| `Verification.lean` | Transitive axiom whitelist audit |
| `ALIGNMENT.md` | Mapping of manuscript lemmas, propositions and theorems to Lean declarations |
| `verify.sh` | Sequential certificate build, solution/library build and axiom audit |

Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The checked
proof sources use no `sorry`, `admit`, or `native_decide`.

## Build and audit

Install Lean through [elan](https://github.com/leanprover/elan). The included
`lean-toolchain` selects Lean 4.35.0-rc3. From this directory:

```sh
lake exe cache get
./verify.sh
```

Keep `lake-manifest.json`; do not run `lake update` when reproducing this
snapshot. The manifest fixes every library revision.

The large certificate computations can take considerable time and memory.
The script compiles them one at a time. Allow at least 32 GiB of memory for
a comfortable full rebuild. The accepted run used
a 24 GiB Linux VM; concurrent certificate builds exceeded that limit.

This build/audit checks the bundled solution proofs using the installed Lean
toolchain. `Solution/` and its proof dependencies are the checked formalization
entry points.

## Reproducing the computation for Lemma 4.1

The [Lemma 4.1 package](lemma-4.1/) includes the original and compressed
sum-of-squares certificates, the word reductions, and the Python checkers.
To reproduce the calculation from the repository root, run

```sh
python3 lemma-4.1/check_short_certificate.py
```

The checker uses exact arithmetic to verify that compressing 18,326 squares
to 3,263 preserves their sum in the free group algebra. It then checks 6,764
residual comparisons using the 15 relations from the paper, with at most 13
rewrite steps per comparison. The command regenerates the [verification
report](lemma-4.1/verification.json). The Lean build checks the corresponding
[formal proof](PolyCounterexample/Proof/Certificates/ShortWitness/Finish.lean)
independently.

## Mathematical scope

The original six-variable degree-72 polynomial and its 33 terms are retained.
The quartic constructions retain 914 / 387 terms, and the two-variable
construction retains its original constants. The proof includes matrix
positivity, the negative group von Neumann witnesses, the specified II₁
factor, analytic weak separation, degree-three and one-variable minimality.
The Connes obstruction uses an explicit hyperfinite II₁ factor and its
actual bounded-sequence trace quotient. Matrix approximability is not the
definition of embeddability; the needed trace-positivity implication is proved.

The unpublished integer certificate was independently reconstructed and
kernel checked. Its original unpublished statistics are not asserted.
An internal root-family bound is 140ε, while the original final 331ε and
2^13 bounds are preserved. The original Appendix B norm bound 7921/65536
is proved using the stronger intermediate bound 7222/65536. Large constants
`J`, `M`, `omegaFlat`, `formalScale`, and `K` remain symbolic.

## Pinned versions and provenance

| Component | Revision |
| --- | --- |
| Lean | `v4.35.0-rc3` |
| mathlib | `16efc2c756299924184fe015f6384ad6538d42c7` |

The current source snapshot passed the solution build and an audit of 35,473
project declarations. See `NOTICE.md` for source and licensing information.
