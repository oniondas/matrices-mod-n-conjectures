# Matrix Groups Modulo n and Other Conjectures from the OEIS

Lean 4 formalization and numerical checks for the paper

> Shounak Das, *Matrix Groups Modulo n and Other Conjectures from the OEIS*.

The paper source and PDF are in [`paper/`](paper/).

## What is proved in Lean

| File | OEIS | Main statements |
|------|------|-----------------|
| `OeisConjectures/ExpGL2.lean` | [A327568](https://oeis.org/A327568) | `A327568`: the exponent of `GL(2, ℤ/p^e)` is `(p^2 - 1) p^e` |
| `OeisConjectures/ExpSL2.lean` | [A327569](https://oeis.org/A327569) | `A327569_odd`: exponent of `SL(2, ℤ/p^e)` is `(p^2 - 1)/2 · p^e` for odd `p`; `A327569_two`: `3 · 2^e` for `p = 2` |
| `OeisConjectures/A227784.lean` | [A227784](https://oeis.org/A227784) | `level_eq_fifteen_iff`, `level_eq_seven_iff`, `level_le_four` (fourth powers summing to `-1` mod `n`) |
| `OeisConjectures/SignedSums.lean` | [A300307](https://oeis.org/A300307), [A300190](https://oeis.org/A300190) | `card_signed`; `A300307`, `A300190`: `a(2^n) = b(2^n) = 2^(2^n - n)` |

The conjugacy-class formula for [A364847](https://oeis.org/A364847) and the divisibility corollary
are proved in the paper but not formalized; they are checked numerically (see below).

The formal proofs contain no `sorry`. Every main theorem depends only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`); `Axioms.lean` prints this for each one.

## Rebuilding the Lean proofs

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain manager) and git.
The toolchain (Lean 4.36.0) and Mathlib version are pinned in `lean-toolchain` and
`lakefile.toml`, so elan fetches the right versions automatically.

```sh
git clone <this repository>
cd <repository folder>
lake exe cache get   # download prebuilt Mathlib (a few GB, saves hours of compiling)
lake build           # check all proofs
```

A successful `lake build` ends with `Build completed successfully` and reports no errors and no
`declaration uses 'sorry'` warnings.

To confirm the axioms used by each main theorem:

```sh
lake env lean Axioms.lean
```

Each line of output should read
`'<theorem>' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Numerical checks

The scripts in `scripts/` recompute the statements by brute force directly from the OEIS
definitions, independently of the Lean code. They need only Python 3.

```sh
python3 scripts/a364847.py 40      # A364847: conjugacy classes, n = 1..40 (slow for large n)
python3 scripts/paper2_misc.py     # A327568/A327569 exponents, A227784 for n <= 1000
python3 scripts/paper2_cycletypes.py   # cycle structures of SL(2, Z/N) acting on (Z/N)^2
```

`a364847.py` prints `mismatches []` at the end when every value agrees with the formula.

## Building the paper

```sh
cd paper
pdflatex paper.tex && pdflatex paper.tex
```
