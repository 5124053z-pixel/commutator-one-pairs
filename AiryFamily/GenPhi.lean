import AiryFamily.GenPoly
import Mathlib.Tactic.NoncommRing

/-!
# Evaluating `K[lam][u]` at a commuting pair

For commuting elements `lam`, `U` of a `K`-algebra `B` there is a ring homomorphism
`phi : K[X][X] → B` with `lam ↦ lam`, `u ↦ U`.  If moreover `lam` commutes with `z` and
`U z = z U + 1`, then `phi p * z = z * phi p + phi p'`.
-/

open Polynomial

namespace GenG

variable {K : Type*} [Field K] {B : Type*} [Ring B] [Algebra K B]

theorem commute_aeval (x y : B) (h : Commute x y) (p : K[X]) : Commute (aeval x p) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a y).mul_left (h.pow_left n)

/-- `phi p = p(lam, U)`. -/
noncomputable def phi (lam U : B) (h : Commute lam U) : K[X][X] →+* B :=
  eval₂RingHom' (aeval lam : K[X] →ₐ[K] B).toRingHom U (fun a => commute_aeval lam U h a)

variable (lam U : B) (h : Commute lam U)

theorem phi_monomial (n : ℕ) (q : K[X]) :
    phi lam U h (monomial n q) = aeval lam q * U ^ n := by
  simp [phi, eval₂RingHom', eval₂_monomial]

theorem phi_X : phi lam U h (X : K[X][X]) = U := by
  simp [phi, eval₂RingHom']

theorem phi_C (q : K[X]) : phi lam U h (C q) = aeval lam q := by
  simp [phi, eval₂RingHom']

theorem phi_comm (p q : K[X][X]) : phi lam U h p * phi lam U h q = phi lam U h q * phi lam U h p := by
  rw [← map_mul, ← map_mul, mul_comm]

/-- Taylor: `phi (g(lam + u)) = g(U + lam)`. -/
theorem phi_Gpoly [CharZero K] (g : K[X]) : phi lam U h (Gpoly g) = aeval (U + lam) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [Gpoly, Polynomial.map_add, map_add, map_add, map_add]; exact congrArg₂ _ hp hq
  | monomial n a =>
    rw [Gpoly, map_monomial, taylor_monomial, map_mul, map_pow, map_add, phi_X, phi_C, phi_C,
      aeval_C, aeval_X, aeval_monomial]

theorem pow_succ_z (z : B) (hUz : U * z = z * U + 1) (n : ℕ) :
    U ^ (n + 1) * z = z * U ^ (n + 1) + ((n : B) + 1) * U ^ n := by
  induction n with
  | zero => simpa using hUz
  | succ n ih =>
    have e : U ^ (n + 1 + 1) = U ^ (n + 1) * U := pow_succ _ _
    have e' : U ^ (n + 1) = U ^ n * U := pow_succ _ _
    have hc : ((n : B) + 1) * U ^ n * U = ((n : B) + 1) * U ^ (n + 1) := by rw [mul_assoc, ← e']
    rw [e]
    push_cast
    linear_combination (norm := noncomm_ring) U ^ (n + 1) * hUz + ih * U + hc

/-- `phi` turns `[·, z]` into the `u`-derivative. -/
theorem phi_deriv (z : B) (hlz : Commute lam z) (hUz : U * z = z * U + 1) (p : K[X][X]) :
    phi lam U h p * z = z * phi lam U h p + phi lam U h (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_mul, mul_add, hp, hq]; abel
  | monomial n q =>
    have hq : aeval lam q * z = z * aeval lam q := (commute_aeval lam z hlz q).eq
    rcases n with _ | n
    · rw [derivative_monomial, phi_monomial, phi_monomial]
      simp [hq]
    · rw [derivative_monomial, phi_monomial, phi_monomial, Nat.add_sub_cancel, map_mul]
      have hn : aeval lam (((n + 1 : ℕ) : K[X])) = ((n : B) + 1) := by simp
      rw [hn]
      linear_combination (norm := noncomm_ring)
        aeval lam q * pow_succ_z U z hUz n + hq * U ^ (n + 1)

end GenG
