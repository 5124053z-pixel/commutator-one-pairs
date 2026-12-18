import AiryFamily.GenCore
import AiryFamily.GenPhi
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Main theorem: every polynomial `g` gives a pair with `[P, Q] = 1`

`A` is an algebra over a field `K` of characteristic zero with elements `D`, `z`, `c` such that
`z c = c z = 1` and `D z = z D + 1` (think of `A = K[z, z⁻¹][∂]`, `D = ∂`, `c = z⁻¹`).
For a polynomial `g` put

* `W = c g(D)`,
* `P = W² + D + c/2`,
* `Q = z + ∑_{k < deg g} (2(k+1)/(2k+1)) · ad^k(W) · g^{[k+1]}(P)`,

where `ad(x) = D x - x P` and `g^{[m]} = g^{(m)}/m!` (Hasse derivative).  Then `P Q - Q P = 1`.
-/

open Polynomial

namespace GenG

variable {K : Type*} [Field K] [CharZero K] {A : Type*} [Ring A] [Algebra K A]

section Defs

variable (D z c : A) (g : K[X])

/-- `W = z⁻¹ g(∂)` -/
noncomputable def Wop : A := c * aeval D g

/-- `P = W² + ∂ + 1/(2z)` -/
noncomputable def Pop : A := Wop D c g * Wop D c g + D + (1 / 2 : K) • c

/-- `ad(x) = ∂ x - x P` -/
noncomputable def adU (x : A) : A := D * x - x * Pop D c g

/-- `Q - z` -/
noncomputable def Rop : A :=
  ∑ k ∈ Finset.range g.natDegree,
    (bcoef k : K) • ((adU D c g)^[k] (Wop D c g) * aeval (Pop D c g) (hasseDeriv (k + 1) g))

/-- `Q = z + ∑_k (2(k+1)/(2k+1)) ad^k(W) g^{[k+1]}(P)` -/
noncomputable def Qop : A := z + Rop D c g

end Defs

/-- left multiplication -/
noncomputable abbrev Lm : A →ₐ[K] Module.End K A := Algebra.lmul K A

/-- right multiplication -/
noncomputable abbrev Rm (P : A) : Module.End K A := LinearMap.mulRight K P

omit [CharZero K] in
theorem Lm_apply (a x : A) : Lm (K := K) a x = a * x := rfl

omit [CharZero K] in
theorem Rm_apply (P x : A) : Rm (K := K) P x = x * P := rfl

omit [CharZero K] in
theorem comm_Rm_Lm (P a : A) : Commute (Rm (K := K) P) (Lm a) := by
  show Rm (K := K) P * Lm a = Lm a * Rm P
  refine LinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp, Lm_apply, Rm_apply, mul_assoc]

omit [CharZero K] in
theorem Rm_pow_apply (P : A) (n : ℕ) (x : A) : (Rm (K := K) P ^ n) x = x * P ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, Rm_apply, pow_succ', mul_assoc]

omit [CharZero K] in
theorem aeval_Rm_apply (P x : A) (q : K[X]) : (aeval (Rm (K := K) P) q) x = x * aeval P q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, mul_add]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Rm_pow_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]

theorem half_cancel (F : Type*) [Field F] [CharZero F] {M : Type*} [Ring M] [Algebra F M]
    (a b : M) (h : a + a = b + b) : a = b := by
  have h2 : (2 : F) • a = (2 : F) • b := by rw [two_smul, two_smul, h]
  exact smul_right_injective M (two_ne_zero (α := F)) h2

theorem main (D z c : A) (g : K[X]) (hzc : z * c = 1) (hcz : c * z = 1)
    (hDz : D * z = z * D + 1) :
    Pop D c g * Qop D z c g - Qop D z c g * Pop D c g = 1 := by
  -- notation
  obtain ⟨P, hP⟩ : ∃ P, P = Pop D c g := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Wop D c g := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : A, e = (1 / 2 : K) • c := ⟨_, rfl⟩
  have hPW : P = W * W + D + e := by rw [hP, hW, he, Pop]
  have hee : e + e = c := by rw [he, ← add_smul]; norm_num
  obtain ⟨lam, hlam⟩ : ∃ l : Module.End K A, l = Rm P := ⟨_, rfl⟩
  obtain ⟨LD, hLD⟩ : ∃ l : Module.End K A, l = Lm D := ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ l : Module.End K A, l = Lm z := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ l : Module.End K A, l = Lm c := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ l : Module.End K A, l = LD - lam := ⟨_, rfl⟩
  have hlamz : Commute lam Lz := by rw [hlam, hLz]; exact comm_Rm_Lm P z
  have hlamU : Commute lam U := by
    rw [hU, hlam, hLD]; exact (comm_Rm_Lm P D).sub_right (Commute.refl _)
  have hzc' : Lz * Lc = 1 := by rw [hLz, hLc, ← map_mul, hzc, map_one]
  have hcz' : Lc * Lz = 1 := by rw [hLz, hLc, ← map_mul, hcz, map_one]
  have hUz : U * Lz = Lz * U + 1 := by
    have h1 : LD * Lz = Lz * LD + 1 := by
      rw [hLD, hLz, ← map_mul, ← map_mul, hDz, map_add, map_one]
    rw [hU, sub_mul, mul_sub, h1, hlamz.eq]; abel
  have hUx : ∀ x, U x = D * x - x * P := by
    intro x; rw [hU, hlam, hLD]; rfl
  -- the homomorphism and the six elements
  obtain ⟨φ, hφ⟩ : ∃ f : K[X][X] →+* Module.End K A, f = phi lam U hlamU := ⟨_, rfl⟩
  have hX : φ X = U := by rw [hφ]; exact phi_X lam U hlamU
  have hcomm : ∀ p q, φ p * φ q = φ q * φ p := by
    intro p q; rw [hφ]; exact phi_comm lam U hlamU p q
  have hder : ∀ p, φ p * Lz = Lz * φ p + φ (derivative p) := by
    intro p; rw [hφ]; exact phi_deriv lam U hlamU Lz hlamz hUz p
  have hG : φ (Gpoly g) = Lm (aeval D g) := by
    rw [hφ, phi_Gpoly, hU, sub_add_cancel, hLD]
    exact aeval_algHom_apply (Lm (K := K) (A := A)) D g
  obtain ⟨gB, hgB⟩ : ∃ l, l = φ (Gpoly g) := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ l, l = φ (derivative (Gpoly g)) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ l, l = φ (derivative (derivative (Gpoly g))) := ⟨_, rfl⟩
  obtain ⟨hB, hhB⟩ : ∃ l, l = φ (Hpoly g) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ l, l = φ (derivative (Hpoly g)) := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ l, l = φ (derivative (derivative (Hpoly g))) := ⟨_, rfl⟩
  have hA : hB = 2 * g1 - 2 * U * h1 := by
    have := congrArg φ (Hpoly_eq g)
    rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, hX] at this
    rw [hhB, hg1, hh1]; exact this
  have hA' : 2 * U * h2 = 2 * g2 - 3 * h1 := by
    have := congrArg φ (Hpoly_eq' g)
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_ofNat, hX] at this
    rw [hg2, hh1, hh2]; exact this
  have hgz : gB * Lz = Lz * gB + g1 := by rw [hgB, hg1]; exact hder _
  have key := core U Lz Lc gB g1 g2 hB h1 h2 hzc' hcz' hUz hgz
    (by rw [hg1, hg2]; exact hder _) (by rw [hhB, hh1]; exact hder _)
    (by rw [hh1, hh2]; exact hder _)
    (by rw [hgB, ← hX]; exact hcomm _ _) (by rw [hhB, ← hX]; exact hcomm _ _)
    (by rw [hh1, ← hX]; exact hcomm _ _)
    (by rw [hgB, hg1]; exact hcomm _ _) (by rw [hh1, hgB]; exact hcomm _ _)
    (by rw [hgB, hhB]; exact hcomm _ _) hA hA'
  -- `T = 2 (L_P - R_P)`
  obtain ⟨LW, hLW⟩ : ∃ l, l = Lc * gB := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ l, l = U + U + Lc + (LW * LW + LW * LW) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ l, l = LW * (Lc * g1) + (Lc * g1) * LW := ⟨_, rfl⟩
  have hLWx : ∀ x, LW x = W * x := by
    intro x; rw [hLW, hgB, hG, hLc, mul_apply_eq_comp, Lm_apply, Lm_apply, hW, Wop, mul_assoc]
  have hTx : ∀ x, T x = (P * x - x * P) + (P * x - x * P) := by
    intro x
    rw [hT]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hLWx, hUx]
    rw [hLc, Lm_apply, hPW, ← hee]
    noncomm_ring
  have key' : T * (hB * LW) + (S + S) = (hB * LW + LW * Lc * h1 + Lc * h1 * LW) * T := by
    rw [hT, hS, hLW]
    linear_combination (norm := noncomm_ring) key
  have hWz : LW * Lz = Lz * LW + Lc * g1 := by
    rw [hLW]
    linear_combination (norm := noncomm_ring) Lc * hgz + hcz' * gB - hzc' * gB
  have keyz : T * Lz = Lz * T + ((1 + 1) + (S + S)) := by
    rw [hT, hS]
    linear_combination (norm := noncomm_ring)
      2 * hUz + (hcz' - hzc') + 2 * LW * hWz + 2 * hWz * LW
  -- evaluate at `1`
  obtain ⟨R, hR⟩ : ∃ r : A, r = (hB * LW) 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ r : A, r = S 1 := ⟨_, rfl⟩
  have hT1 : T 1 = 0 := by rw [hTx]; simp
  have e1 : (P * R - R * P) + (P * R - R * P) + (w + w) = 0 := by
    have := congrArg (fun f : Module.End K A => f 1) key'
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hT1, map_zero] at this
    rw [hR, hw, mul_apply_eq_comp, ← hTx]
    exact this
  have e2 : (P * z - z * P) + (P * z - z * P) = (1 + 1) + (w + w) := by
    have := congrArg (fun f : Module.End K A => f 1) keyz
    simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self] at this
    rw [hT1, map_zero, zero_add] at this
    have hz1 : Lz (1 : A) = z := by rw [hLz, Lm_apply, mul_one]
    rw [hz1, hTx] at this
    rw [hw]; exact this
  -- identify `R` with the explicit sum
  have hRop : R = Rop D c g := by
    rw [hR, mul_apply_eq_comp, hLWx, mul_one, hhB, hφ, Hpoly, map_sum, LinearMap.sum_apply, Rop]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phi_monomial, mul_apply_eq_comp, hlam, aeval_Rm_apply, pow_apply_eq_iterate, map_smul,
      mul_smul_comm, ← hP, ← hW]
    have hfun : (⇑U : A → A) = adU D c g := by
      funext x; rw [hUx, adU, hP]
    rw [hfun]
  rw [Qop, ← hRop, ← hP]
  apply half_cancel K
  linear_combination (norm := noncomm_ring) e1 + e2

end GenG

#print axioms GenG.main
