import AiryFamily.GenMain
import AiryFamily.GenDeformCore

/-!
# Deformations of `g` are inner

In the setting of `GenG.main`, let `gam` be a second polynomial (a direction in which `g` is
deformed) and `W' = c gam(D)`, so that `W W' + W' W` is the derivative of `P = W² + D + c/2` in the
direction `gam`.  Put

  `Gam = ∑_k (2/(2k+1)) · ad^k(W) · gam^{[k]}(P)`,   `ad(x) = D x - x P`.

Then `Gam P - P Gam = W W' + W' W`: the derivative of `P` is the commutator with `Gam`.
-/

open Polynomial

namespace GenG

variable {K : Type*} [Field K] [CharZero K]

/-- the coefficient `2/(2k+1)` -/
noncomputable def ecoef (k : ℕ) : K := 2 / (2 * (k : K) + 1)

theorem ecoef_mul (k : ℕ) : (ecoef k : K) * (2 * (k : K) + 1) = 2 := by
  have h : (2 * (k : K) + 1) ≠ 0 := by
    have : ((2 * k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this
  rw [ecoef]; field_simp

/-- `E(u) = sum_k (2/(2k+1)) gam^{[k]}(lam) u^k`. -/
noncomputable def Epoly (gam : K[X]) : K[X][X] :=
  ∑ k ∈ Finset.range (gam.natDegree + 1), monomial k ((ecoef k : K) • hasseDeriv k gam)

omit [CharZero K] in
theorem Epoly_coeff (gam : K[X]) (n : ℕ) :
    (Epoly gam).coeff n = (ecoef n : K) • hasseDeriv n gam := by
  rw [Epoly, finsetSum_coeff]
  by_cases h : n < gam.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · rw [coeff_monomial]; exact Finsupp.single_eq_same
    · intro b _ hb
      rw [coeff_monomial]; exact Finsupp.single_eq_of_ne (Ne.symm hb)
    · intro hn
      exact absurd (Finset.mem_range.2 h) hn
  · rw [hasseDeriv_eq_zero_of_lt_natDegree gam n (by omega), smul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : n ≠ b := by
      have := Finset.mem_range.1 hb
      omega
    rw [coeff_monomial]; exact Finsupp.single_eq_of_ne hbn

theorem Epoly_eq (gam : K[X]) :
    Epoly gam = 2 * Gpoly gam - 2 * X * derivative (Epoly gam) := by
  ext1
  ext1 n
  have e2 : (2 : K[X][X]) = C (C (2 : K)) := by rw [C_ofNat, C_ofNat]
  rw [e2, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, Gpoly_coeff, Epoly_coeff]
  have hb := congrArg (C : K → K[X]) (ecoef_mul (K := K) n)
  simp only [map_mul, map_add, map_one, map_natCast, map_ofNat] at hb
  rcases n with _ | n
  · simp only [coeff_X_mul_zero, mul_zero, sub_zero]
    rw [smul_eq_C_mul]
    simp only [Nat.cast_zero, zero_add, mul_one, mul_zero] at hb ⊢
    simp only [map_ofNat]
    linear_combination (hasseDeriv 0 gam) * hb
  · rw [coeff_X_mul, coeff_derivative, Epoly_coeff, smul_eq_C_mul]
    push_cast at hb ⊢
    simp only [map_ofNat]
    linear_combination (hasseDeriv (n + 1) gam) * hb

theorem Epoly_eq' (gam : K[X]) :
    2 * X * derivative (derivative (Epoly gam))
      = 2 * derivative (Gpoly gam) - 3 * derivative (Epoly gam) := by
  have h := congrArg derivative (Epoly_eq gam)
  simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_X, zero_mul, zero_add,
    mul_one] at h
  linear_combination h

variable {A : Type*} [Ring A] [Algebra K A]

/-- `Gam = ∑_k (2/(2k+1)) ad^k(W) gam^{[k]}(P)` -/
noncomputable def Gamop (D c : A) (g gam : K[X]) : A :=
  ∑ k ∈ Finset.range (gam.natDegree + 1),
    (ecoef k : K) • ((adU D c g)^[k] (Wop D c g) * aeval (Pop D c g) (hasseDeriv k gam))

theorem deform (D z c : A) (g gam : K[X]) (hzc : z * c = 1) (hcz : c * z = 1)
    (hDz : D * z = z * D + 1) :
    Gamop D c g gam * Pop D c g - Pop D c g * Gamop D c g gam
      = Wop D c g * (c * aeval D gam) + (c * aeval D gam) * Wop D c g := by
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
  obtain ⟨φ, hφ⟩ : ∃ f : K[X][X] →+* Module.End K A, f = phi lam U hlamU := ⟨_, rfl⟩
  have hX : φ X = U := by rw [hφ]; exact phi_X lam U hlamU
  have hcomm : ∀ p q, φ p * φ q = φ q * φ p := by
    intro p q; rw [hφ]; exact phi_comm lam U hlamU p q
  have hder : ∀ p, φ p * Lz = Lz * φ p + φ (derivative p) := by
    intro p; rw [hφ]; exact phi_deriv lam U hlamU Lz hlamz hUz p
  have hG : ∀ q : K[X], φ (Gpoly q) = Lm (aeval D q) := by
    intro q
    rw [hφ, phi_Gpoly, hU, sub_add_cancel, hLD]
    exact aeval_algHom_apply (Lm (K := K) (A := A)) D q
  obtain ⟨gB, hgB⟩ : ∃ l, l = φ (Gpoly g) := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ l, l = φ (derivative (Gpoly g)) := ⟨_, rfl⟩
  obtain ⟨gm, hgm⟩ : ∃ l, l = φ (Gpoly gam) := ⟨_, rfl⟩
  obtain ⟨gm1, hgm1⟩ : ∃ l, l = φ (derivative (Gpoly gam)) := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ l, l = φ (Epoly gam) := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ l, l = φ (derivative (Epoly gam)) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ l, l = φ (derivative (derivative (Epoly gam))) := ⟨_, rfl⟩
  have hA : eB = 2 * gm - 2 * U * e1 := by
    have := congrArg φ (Epoly_eq gam)
    rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, hX] at this
    rw [heB, hgm, he1]; exact this
  have hA' : 2 * U * e2 = 2 * gm1 - 3 * e1 := by
    have := congrArg φ (Epoly_eq' gam)
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_ofNat, hX] at this
    rw [hgm1, he1, he2]; exact this
  have hgz : gB * Lz = Lz * gB + g1 := by rw [hgB, hg1]; exact hder _
  have key := core_deform U Lz Lc gB g1 gm gm1 eB e1 e2 hzc' hcz' hUz hgz
    (by rw [hgm, hgm1]; exact hder _) (by rw [heB, he1]; exact hder _)
    (by rw [he1, he2]; exact hder _)
    (by rw [hgB, ← hX]; exact hcomm _ _) (by rw [heB, ← hX]; exact hcomm _ _)
    (by rw [he1, ← hX]; exact hcomm _ _)
    (by rw [hgB, hgm]; exact hcomm _ _) (by rw [he1, hgB]; exact hcomm _ _)
    (by rw [hgB, heB]; exact hcomm _ _) hA hA'
  obtain ⟨LW, hLW⟩ : ∃ l, l = Lc * gB := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ l, l = U + U + Lc + (LW * LW + LW * LW) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ l, l = LW * (Lc * gm) + (Lc * gm) * LW := ⟨_, rfl⟩
  have hLWx : ∀ x, LW x = W * x := by
    intro x; rw [hLW, hgB, hG, hLc, mul_apply_eq_comp, Lm_apply, Lm_apply, hW, Wop, mul_assoc]
  have hTx : ∀ x, T x = (P * x - x * P) + (P * x - x * P) := by
    intro x
    rw [hT]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hLWx, hUx]
    rw [hLc, Lm_apply, hPW, ← hee]
    noncomm_ring
  have key' : T * (eB * LW) + (S + S) = (eB * LW + LW * Lc * e1 + Lc * e1 * LW) * T := by
    rw [hT, hS, hLW]
    linear_combination (norm := noncomm_ring) key
  obtain ⟨R, hR⟩ : ∃ r : A, r = (eB * LW) 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ r : A, r = S 1 := ⟨_, rfl⟩
  have hT1 : T 1 = 0 := by rw [hTx]; simp
  have e1' : (P * R - R * P) + (P * R - R * P) + (w + w) = 0 := by
    have := congrArg (fun f : Module.End K A => f 1) key'
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hT1, map_zero] at this
    rw [hR, hw, mul_apply_eq_comp, ← hTx]
    exact this
  have hwx : w = W * (c * aeval D gam) + (c * aeval D gam) * W := by
    rw [hw, hS]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hLWx, hgm, hG, hLc, Lm_apply, mul_one]
    noncomm_ring
  have hRop : R = Gamop D c g gam := by
    rw [hR, mul_apply_eq_comp, hLWx, mul_one, heB, hφ, Epoly, map_sum, LinearMap.sum_apply, Gamop]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phi_monomial, mul_apply_eq_comp, hlam, aeval_Rm_apply, pow_apply_eq_iterate, map_smul,
      mul_smul_comm, ← hP, ← hW]
    have hfun : (⇑U : A → A) = adU D c g := by
      funext x; rw [hUx, adU, hP]
    rw [hfun]
  rw [← hRop, ← hP, ← hW, ← hwx]
  apply half_cancel K
  linear_combination (norm := noncomm_ring) (-1 : A) * e1'

end GenG

#print axioms GenG.deform
