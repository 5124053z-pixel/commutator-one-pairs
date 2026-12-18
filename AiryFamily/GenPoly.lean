import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The polynomials `G` and `H`

Work in `K[lam][u]` (inner variable `lam`, outer variable `u = s - lam`).
`G(u) = g(lam + u)` and `H(u) = sum_k (2(k+1)/(2k+1)) g^{[k+1]}(lam) u^k`, where `g^{[m]} = g^{(m)}/m!`.
Then `H = 2 G' - 2 u H'`.
-/

open Polynomial

namespace GenG

variable {K : Type*} [Field K] [CharZero K]

/-- `G(u) = g(lam + u)`. -/
noncomputable def Gpoly (g : K[X]) : K[X][X] := taylor X (g.map C)

omit [CharZero K] in
theorem Gpoly_coeff (g : K[X]) (n : ℕ) : (Gpoly g).coeff n = hasseDeriv n g := by
  rw [Gpoly, taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]

/-- the coefficient `2(k+1)/(2k+1)` -/
noncomputable def bcoef (k : ℕ) : K := (2 * ((k : K) + 1)) / (2 * (k : K) + 1)

theorem bcoef_mul (k : ℕ) : (bcoef k : K) * (2 * (k : K) + 1) = 2 * ((k : K) + 1) := by
  have h : (2 * (k : K) + 1) ≠ 0 := by
    have : ((2 * k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this
  rw [bcoef]; field_simp

/-- `H(u) = sum_k (2(k+1)/(2k+1)) g^{[k+1]}(lam) u^k`. -/
noncomputable def Hpoly (g : K[X]) : K[X][X] :=
  ∑ k ∈ Finset.range g.natDegree, monomial k ((bcoef k : K) • hasseDeriv (k + 1) g)

omit [CharZero K] in
theorem Hpoly_coeff (g : K[X]) (n : ℕ) :
    (Hpoly g).coeff n = (bcoef n : K) • hasseDeriv (n + 1) g := by
  rw [Hpoly, finsetSum_coeff]
  by_cases h : n < g.natDegree
  · rw [Finset.sum_eq_single n]
    · rw [coeff_monomial]; exact Finsupp.single_eq_same
    · intro b _ hb
      rw [coeff_monomial]; exact Finsupp.single_eq_of_ne (Ne.symm hb)
    · intro hn
      exact absurd (Finset.mem_range.2 h) hn
  · rw [hasseDeriv_eq_zero_of_lt_natDegree g (n + 1) (by omega), smul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : n ≠ b := by
      have := Finset.mem_range.1 hb
      omega
    rw [coeff_monomial]; exact Finsupp.single_eq_of_ne hbn

theorem Hpoly_eq (g : K[X]) :
    Hpoly g = 2 * derivative (Gpoly g) - 2 * X * derivative (Hpoly g) := by
  ext1
  ext1 n
  have e2 : (2 : K[X][X]) = C (C (2 : K)) := by rw [C_ofNat, C_ofNat]
  rw [e2, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_derivative, Gpoly_coeff,
    Hpoly_coeff]
  have hb := congrArg (C : K → K[X]) (bcoef_mul (K := K) n)
  simp only [map_mul, map_add, map_one, map_natCast, map_ofNat] at hb
  rcases n with _ | n
  · simp only [coeff_X_mul_zero, mul_zero, sub_zero]
    rw [smul_eq_C_mul]
    simp only [Nat.cast_zero, zero_add, mul_one, mul_zero] at hb ⊢
    simp only [map_ofNat]
    linear_combination (hasseDeriv 1 g) * hb
  · rw [coeff_X_mul, coeff_derivative, Hpoly_coeff, smul_eq_C_mul]
    push_cast at hb ⊢
    simp only [map_ofNat]
    linear_combination (hasseDeriv (n + 1 + 1) g) * hb

theorem Hpoly_eq' (g : K[X]) :
    2 * X * derivative (derivative (Hpoly g))
      = 2 * derivative (derivative (Gpoly g)) - 3 * derivative (Hpoly g) := by
  have h := congrArg derivative (Hpoly_eq g)
  simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_X, zero_mul, zero_add,
    mul_one] at h
  linear_combination h

end GenG
