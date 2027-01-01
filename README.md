# Counterexamples to the Dixmier conjecture for the second Weyl algebra of arbitrarily large index

Paper, Lean 4 formalization and verification scripts.

Archived on Zenodo: [doi:10.5281/zenodo.25389946](https://doi.org/10.5281/zenodo.25389946) (all versions).
Version 1.0.0 (doi:10.5281/zenodo.25389947, tag `v1.0.0`) is the first version of the paper, under the
title "Differential operators with commutator 1 attached to a polynomial, fold maps of the plane, and
endomorphisms of the second Weyl algebra". It contains additional sections (the characteristic curve,
the classical lifting to affine 4-space, matrix pairs) and their scripts, which are not part of this version.

## Results

Let `g` be a polynomial of degree `d ≥ 1` over a field `K` of characteristic zero. In the ring
`K[z, z⁻¹][∂]` of differential operators with Laurent polynomial coefficients put

    W = z⁻¹ g(∂),      P = W² + ∂ + 1/(2z),      Q = z + Σ_j h_j(∂) · W · P^j,

where `Σ_j h_j(s) λ^j = 2 ∫₀¹ g'(λ + t²(s − λ)) dt`.

1. `[P, Q] = 1`, and `P`, `Q` have orders `2d` and `d(2d−1)` (Theorem 1.1).
2. For every `d ≥ 2` there is an injective, non-surjective endomorphism of the second Weyl algebra
   `A_2(ℚ)` under which `x_1, ∂_2, x_2, ∂_1` are sent to differential operators of orders
   `0, 2d, d(2d−1), d(2d+1)` (Theorems 1.2 and 7.8). It is built from the pair for
   `g = s + (−1)^d (2d−1) s^d`. These are counterexamples to the Dixmier conjecture for `A_2`.
3. The left and the right index of the image are exactly `2d`: the lower bound is Proposition 7.11, the
   upper bound is Theorem 1.1 of A. Maeda, *Index and classical degree for endomorphisms of the second
   Weyl algebra* (doi:10.5281/zenodo.25416466).

The first counterexample to the Dixmier conjecture for `A_2` is due to D. Kiselev
(doi:10.5281/zenodo.24897505, 6 December 2026); see also S. Petkov (Hexagon 2612.01605). Kiselev's
endomorphism is an instance of Theorem 7.6 with `d = 2`, for `g = s(s+1)/√3` (Remark 7.10); its index
is 4 by his paper. We make no priority claim for `d = 2`.

## Status

The mathematical text has not been refereed by a human expert.

| Statement | Status |
|---|---|
| `[P, Q] = 1` for every `g` (Theorem 2.1) | formalized in Lean 4 with Mathlib, no `sorry`, standard axioms only |
| deformations of `g` are inner (Propositions 7.1, 7.2) | formalized in Lean 4 |
| orders and leading coefficients of `P`, `Q` | written proof; exact computation for 17 polynomials with `d ≤ 6` |
| the lifting theorem for `A_2` (Theorem 7.6) | written proof only |
| existence for every `d ≥ 2`, the orders, the lower bound for the index (7.7, 7.8, 7.11) | written proofs, resting on Theorem 7.6 |
| the upper bound for the index | written proof in the companion paper (doi:10.5281/zenodo.25416466), not formalized |
| the endomorphisms for `d = 2`, `3` and `4` (seven polynomials `g`) | all six relations of `A_2` verified by exact rational arithmetic (`scripts/dc2/gen.py`); three of the cases, with `d = 2` and `d = 3`, also by an independent implementation (`scripts/dc2/verify_A2.py`) |

Endomorphisms for different degrees `d` are not related by composition with automorphisms of `A_2`
(Corollary 1.4 of the companion paper). When version 2.1 was written (19 December 2026) we had not found
the pairs of orders `(2d, d(2d−1))` or endomorphisms of `A_2` of index greater than 4 in the literature we
consulted; the search was not exhaustive. Kuptsov and Khapilov (arXiv:2612.43062, 26 December 2026) have
since given a construction which, as they state, contains the family of Theorem 7.8.

The proofs, the computations and the formalization were developed with the assistance of Claude (Anthropic).

## Contents

| Path | Content |
|---|---|
| `paper/paper.pdf`, `paper/paper.tex` | the paper |
| `AiryFamily/Gen*.lean` | Lean formalization of `[P, Q] = 1` and of the deformation identity |
| `AiryFamily/Fam*.lean`, `Sigma*.lean` | an earlier, independent Lean formalization of the case `g = s^d` and of two explicit pairs (described in version 1.0.0) |
| `scripts/` | Python scripts for the exact computations |

## The Lean statement

`AiryFamily/GenMain.lean`:

```lean
variable {K : Type*} [Field K] [CharZero K] {A : Type*} [Ring A] [Algebra K A]

/-- `W = z⁻¹ g(∂)` -/
noncomputable def Wop (D c : A) (g : K[X]) : A := c * aeval D g

/-- `P = W² + ∂ + 1/(2z)` -/
noncomputable def Pop (D c : A) (g : K[X]) : A := Wop D c g * Wop D c g + D + (1 / 2 : K) • c

/-- `ad(x) = ∂ x - x P` -/
noncomputable def adU (D c : A) (g : K[X]) (x : A) : A := D * x - x * Pop D c g

/-- `Q = z + ∑_k (2(k+1)/(2k+1)) ad^k(W) g^{[k+1]}(P)` -/
noncomputable def Qop (D z c : A) (g : K[X]) : A :=
  z + ∑ k ∈ Finset.range g.natDegree,
    (bcoef k : K) • ((adU D c g)^[k] (Wop D c g) * aeval (Pop D c g) (hasseDeriv (k + 1) g))

theorem main (D z c : A) (g : K[X]) (hzc : z * c = 1) (hcz : c * z = 1)
    (hDz : D * z = z * D + 1) :
    Pop D c g * Qop D z c g - Qop D z c g * Pop D c g = 1
```

(The definitions are shown here with their arguments written out; in the file they use `variable`
and `Qop` is `z + Rop`.) Here `bcoef k = 2(k+1)/(2k+1)` and `hasseDeriv m g = g^{(m)}/m!`. This `Q`
is the one displayed above: expanding `2∫₀¹ g'(λ + t²(s−λ)) dt = Σ_k bcoef k · g^{[k+1]}(λ)(s−λ)^k`
and reading `s` as left multiplication by `∂` and `λ` as right multiplication by `P` turns
`(s − λ)^k` into `ad^k`.

`AiryFamily/GenModel.lean` (`GenG.Model.pair`) instantiates the theorem in `End_ℚ(ℚ(X))` with
`z` = multiplication by `X`, `c` = multiplication by `X⁻¹`, `D = d/dX`, so the hypotheses are
satisfied by actual differential operators.

Module order: `GenCore → GenPoly → GenPhi → GenMain → GenModel`.

| File | Content |
|---|---|
| `GenCore` | a ring identity (`core`), Proposition 3.1 of the paper |
| `GenPoly` | the polynomials `G(u) = g(λ+u)` and `H`, and `H = 2G' − 2uH'` |
| `GenPhi` | evaluation `K[λ][u] → B` at a commuting pair; it turns `[·, z]` into `∂_u`; Taylor's formula |
| `GenMain` | the main theorem: apply `core` in `End_K(A)` with `λ` = right multiplication by `P`, evaluate at `1` |
| `GenModel` | the model in `End_ℚ(ℚ(X))` |

Further modules: `GenDeformCore` (`core_deform`) and `GenDeform` (`deform`) prove
`[Γ_γ, P] = W W_γ + W_γ W` (Propositions 7.1 and 7.2 of the paper).

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is fixed by `lean-toolchain`
and Mathlib is pinned in `lakefile.toml` / `lake-manifest.json`.

    lake exe cache get     # download prebuilt Mathlib
    lake build

If Mathlib is already built in another lake project with the same toolchain and Mathlib revision,
`sh build_local.sh <path to that project>` compiles the files one by one without `lake build`.

The build prints `#print axioms` for the main theorems; each should list only
`propext`, `Classical.choice`, `Quot.sound`.

## Scripts

Python 3 with `sympy` and `python-flint`.

- `scripts/closed.py`: builds `P` and `Q` from the closed formula and checks `[P, Q] = 1`, the orders
  and the leading coefficients (17 polynomials, `d ≤ 6`; about 3 minutes). `psdo.py`, `gtest.py` are its
  helper modules.
- `scripts/univ.py d`: the identity `[P, Q] = 1` with the jets of `g` as indeterminates.
- `scripts/classical_check.py`: the Poisson analogue and its match with Remark 2.7 of
  Guccione, Guccione and Valqui, arXiv:1401.1784.
- `scripts/dc2/gen.py v s1 c2 ...`: for `g = s + c2 s² + …` (the last coefficient is solved for) it
  builds all operators over `ℚ` and checks every relation. `gen.py 1 0` is `d = 2`, `g = s + 3s²`
  (about 1 s); `gen.py 1 0 0` is `d = 3`, `g = s − 5s³` (about 100 s); `gen.py 2 0 1` is
  `g = s + s² + (5/48)s³` (about 80 s); `gen.py 1 0 0 0` is `d = 4`, `g = s + 7s⁴` (about 2 hours).
  `gen_div.py` checks the divisibility statements only. Output of the two long runs is in `scripts/dc2/logs/`.
- `scripts/dc2/verify_A2.py`: an independent implementation of the six relations in `A_2`; it reads a
  file written by `gen.py … --dump` (for `g = s − 5s³` about 100 minutes, log in `scripts/dc2/logs/`).
- `scripts/dc2/kis_compare.py`: checks `A = 48 P + 24`, `B = 216 Q` for Kiselev's pair (`fh.py` is its
  operator library).

## Licence

The paper (`paper/`) is licensed under CC BY 4.0 (`LICENSE-PAPER`); the source code (Lean files and
scripts) under the MIT licence (`LICENSE`).
