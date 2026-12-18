# Differential operators with commutator 1 attached to a polynomial, fold maps of the plane, and endomorphisms of the second Weyl algebra

Archived on Zenodo: [doi:10.5281/zenodo.25389946](https://doi.org/10.5281/zenodo.25389946) (all versions); version 1.0.0 is doi:10.5281/zenodo.25389947.

Let `g` be any polynomial of degree `d ≥ 1` over a field `K` of characteristic zero. In the ring
`K[z, z⁻¹][∂]` of differential operators with Laurent polynomial coefficients put

    W = z⁻¹ g(∂),      P = W² + ∂ + 1/(2z),      Q = z + Σ_j h_j(∂) · W · P^j,

where `Σ_j h_j(s) λ^j = 2 ∫₀¹ g'(λ + t²(s − λ)) dt`. Then

    [P, Q] = 1,

and `P`, `Q` have orders `2d` and `d(2d−1)`. For `d ≥ 2` the orders have gcd `d` and neither
divides the other: `d = 2` gives orders (4, 6), `d = 3` gives (6, 15).

Examples: `g = s` gives `Q = z + 2W`; `g = s² + a` gives `Q = z + (4/3) ∂W + (8/3) WP`.
For `g = s^d`, `W = z⁻¹∂^d` is a higher Airy operator. For `g = 3s² − 1/12` the pair quantizes the
Poisson pair of Guccione–Guccione–Valqui, arXiv:1401.1784, Remark 2.7.

The identity `[P, Q] = 1` is formalized in Lean 4 with Mathlib (no `sorry`, standard axioms only).

## Contents

| Path | Content |
|---|---|
| `paper/paper.pdf`, `paper/paper.tex`, `paper/sec_*.tex` | The paper (English): the pairs for arbitrary `g` (Sections 1–7), endomorphisms of `A_2` (8), the classical lifting and fold maps (9), exact WKB and matrix pairs (10) |
| `paper/monomial_case.pdf`, `.tex` | Earlier write-up of the case `g = s^d`, with a different and longer proof |
| `AiryFamily/Gen*.lean` | Lean formalization of the theorem for arbitrary `g` |
| `AiryFamily/Fam*.lean`, `Sigma*.lean` | Earlier, independent Lean formalization of the case `g = s^d`, and of two explicit pairs |
| `scripts/` | Python scripts for exact computer-algebra checks |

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

Not formalized: the orders and leading coefficients of `P` and `Q` (proved in the paper by a symbol
computation, and checked by exact computation in 17 examples with `d ≤ 6`), the integral form of
`h`, the uniqueness of `Q` up to polynomials in `P` and the relation to fractional powers
(Propositions 4.1 and 4.2), and Sections 5–7 of the paper (classical analogue, eigenfunction of `P`, the connection in λ and its characteristic curve).

### The earlier formalization (`g = s^d`)

`AiryFamily/Fam47.lean` proves `Family.family_commutator`: for every `d ≥ 1` there are polynomials
`π_0, …, π_d` such that `P = u^{2d+2} λ(φ) + u (1/2 − φ)` and `Q = Σ_j u^{σ_j} π_j(φ)` satisfy
`[P, Q] = κ_d ≠ 0` in every `ℚ`-algebra with a unit `u` and an element `φ` with `φ u = u (φ + 1)`.
This is the case `g = s^d` in other coordinates, with `Q` normalized differently
(`κ_d = (−1)^d C(2d,d)/4^d`), and it is proved by a different method: a chain of difference
equations whose solvability is shown with explicit cokernel functionals and a trace identity. The
statement and proof are in `paper/monomial_case.pdf`. `FamModel.lean` gives a model, and
`Sigma46All.lean`, `Sigma615All.lean` verify one explicit pair of orders (4,6) and one of orders
(6,15) by direct expansion. None of this is used by the `Gen*` files, except that `GenModel`
reuses the derivation `X d/dX` on `ℚ(X)` constructed in `FamModel`.

Module order: `FamTelescope → Fam41 → Fam42 → Fam44 → Fam46 → Fam45a → Fam45b → Fam45c → Fam47 →
FamModel`.

## Endomorphisms of the second Weyl algebra (added 19 December 2026)

Section 8 of the paper (`paper/sec_weyl2.tex`): if `g` has a simple root, the pair `(P, Q)` gives an
injective, non-surjective endomorphism of `A_2` under explicit conditions on an auxiliary polynomial
(Theorem 8.6). For `d = 2` this is a reformulation of Kiselev's construction
(doi:10.5281/zenodo.24897505); for `d = 3` it gives endomorphisms built on a pair of orders `(6, 15)`.

- Lean: `GenDeformCore.core_deform` and `GenDeform.deform` (deformations of `g` are inner:
  `[Gam, P] = W W' + W' W`), no `sorry`, standard axioms. The theorem on `A_2` itself is NOT formalized.
- Exact checks: `python scripts/dc2/gen.py v s1 c2 ... ` builds all operators over Q and checks every
  relation (`gen.py 1 0` : d = 2, about 1 s; `gen.py 2 0 1` : d = 3, about 80 s).
  `scripts/dc2/kis_compare.py` checks `A = 48 P + 24`, `B = 216 Q` for Kiselev's pair.
- Not done: Lean for Theorem 8.6, the index of the image, a review by a human expert (an independent
  machine read of the proof found three gaps, now filled, and no error).

Section 9 (`paper/sec_classical_lift.tex`): the classical version. Any polynomial map of the plane with
Jacobian determinant `z` gives, under three conditions, a polynomial symplectic map of affine 4-space that
is not an automorphism (Theorem 9.3). The core of Long's map (arXiv:2608.23777) is the case `c = w^3`,
`g = s` of the family `p = zy + c(w)` (Proposition 9.5); Kiselev's is `c = w^2`, `deg g = 2`.
Check: `python scripts/dc2/classical_lift.py "w**3" 1` (about 3 s).

Section 10 (`paper/sec_matrix.tex`): exact WKB. For `w^k` in place of `w^2` one gets `(k-1) x (k-1)`
matrices `Pi`, `Q` over `K[z, 1/z]<d>` with `Pi Q - Q Pi = 1` (Theorem 10.2).
Check: `python scripts/dc2/kmat.py 3 1 2`, `python scripts/dc2/phase_check.py`.
Sections 9 and 10 are not formalized.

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

Python 3 with `sympy`; run from `scripts/`.

For arbitrary `g`:

- `closed.py` — builds `P` and `Q` from the closed formula and checks `[P, Q] = 1` and the orders
  by exact rational arithmetic (17 polynomials, `d ≤ 6`; about 3 minutes).
- `univ.py d` — the same statement with the jets of `g` as indeterminates, hence for all `g` of
  degree `≤ d` at once (a different route: a chain `Q_0 = z`, `[ξ, Q_K] = −[W², Q_{K−1}]`).
- `frac_check.py 1 2 3 4` — for `g = s^d`, checks `(P^{(2d−1)/2})_+ = C(2d,d)/4^d · Q`. (proved for all `d` in the paper, Proposition 4.2)
- `k3d1.py` — shows that the analogous construction with `W³` in place of `W²` has no solution for `g = s` (paper, Section 6).
- `classical_check.py` — the Poisson analogue and its match with the example of
  Guccione–Guccione–Valqui.
- `psdo.py`, `gtest.py` — helper modules (graded operator arithmetic in `ℚ[X^{±1}][θ]`).

Section 7 of the paper (`scripts/spectral/`, needs `python-flint` as well; run from that folder):
`run2.py` (curves for `d = 2, 3` and the classical comparison), `run5.py` (singular base points),
`run4.py`, `run8.py` (divisor), `run6.py`, `run7.py` (corrections by powers of ħ, `d ≤ 4`),
`bmat.py` (comparison with the earlier series computation), `gm_check.py` (Gauss–Manin description).
`fb.py` and `fh.py` are the operator libraries (without and with ħ).

For the case `g = s^d` (companion text): `paper_check.py 2 3 4`, `pifactor.py 2 3`, and the
remaining scripts, which were used for the working notes (not included here).

## Status

The mathematical text has not been refereed by a human expert.

- Counterexamples to the Dixmier conjecture for the second Weyl algebra are due to D. Kiselev
  (doi:10.5281/zenodo.24897505, 6 December 2026) and S. Petkov (Hexagon 2612.01605). The case `d = 2`
  of Section 8 is a reformulation of Kiselev's construction; we make no priority claim for it.
- Polynomial symplectic maps of affine 4-space that are not automorphisms are due to C. D. Long
  (arXiv:2608.23777), building on Alpöge's three-dimensional map. Section 9 relates the core of Long's
  map to the family studied here; we have not checked that Long's map itself is an instance of Theorem 9.3.
- Formalized in Lean: the identity `[P, Q] = 1` for arbitrary `g` and the identity of Proposition 8.2.
  Not formalized: Theorems 8.6, 9.3, 10.2. These were checked by exact computation in the examples listed
  in the paper (`scripts/dc2/`). An independent machine read of the proof of Theorem 8.6 found three gaps,
  which are filled in the present text, and no error.
- We did not find the pairs of orders `(2d, d(2d−1))`, the general-`d` endomorphisms of `A_2`, or the
  matrix pairs in the literature we consulted; the search was not exhaustive.

The proofs, the computations and the formalization were developed with the assistance of Claude (Anthropic).

## Licence

The paper (`paper/`) is licensed under CC BY 4.0 (`LICENSE-PAPER`); the source code (Lean files and
scripts) under the MIT licence (`LICENSE`).
