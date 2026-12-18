import AiryFamily.Fam45b
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# §4.5 of PROOF_FAMILY_ja.md, part (c): completeness

If `ρ` lies in the parity class `(-1)^ε` (`ε = (d+j+1) mod 2`) and all chain functionals of the
representatives vanish on `ρ`, then `ρ = T_j f` for a polynomial `f`.

Proof: `Φ = (ℓ_s)_s` kills `T_j(ℚ[φ])` (§4.4) and is onto on the parity class (part b); by the
division (part a) the composite `Φ ∘ Elin : ℚ^{d-ε} → ℚ^{Idx}` is onto; the two dimensions agree
(`card_S`), so it is injective, and the remainder of `ρ` vanishes.
-/

open Polynomial Finset

namespace Family

/-- The chain functional as a linear map. -/
noncomputable def ellL (p : ℚ[X]) (N σ t : ℤ) (m : ℕ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun := ell p N σ t m
  map_add' f g := by simp [ell, mul_add, sum_add_distrib]
  map_smul' c g := by simp [ell, mul_sum, mul_left_comm]

/-- All chain functionals of the representatives. -/
noncomputable def Phi (d j : ℕ) : ℚ[X] →ₗ[ℚ] (Idx d j → ℚ) :=
  LinearMap.pi fun s => ellL (lam d) (NN d) (sig d j) (-(cK1 d j s : ℤ) - sig d j) (cM d j s)

theorem Phi_apply (d j : ℕ) (g : ℚ[X]) (s : Idx d j) :
    Phi d j g s = ellc d j (cK1 d j s) (cM d j s) g := rfl

variable {d j ε : ℕ}

/-- §4.5 (b): `Φ` is onto already on the parity class. -/
theorem phi_surj (hj1 : 1 ≤ j) (hjd : j ≤ d) (hε : ε = (d + j + 1) % 2) (y : Idx d j → ℚ) :
    ∃ g : ℚ[X], refl (aC d j) g = C ((-1) ^ ε) * g ∧ Phi d j g = y := by
  refine ⟨∑ s : Idx d j,
    (y s / ellc d j (cK1 d j s) (cM d j s) (gs d j ε s)) • gs d j ε s, ?_, ?_⟩
  · apply Polynomial.funext
    intro x
    simp only [eval_refl, eval_mul, eval_C, eval_finsetSum, eval_smul, smul_eq_mul, gs_mirror]
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  · funext s'
    rw [map_sum, Finset.sum_apply, sum_eq_single s']
    · rw [map_smul, Pi.smul_apply, Phi_apply, smul_eq_mul,
        div_mul_cancel₀ _ (phi_diag hj1 hjd hε s')]
    · intro s _ hne
      rw [map_smul, Pi.smul_apply, Phi_apply, phi_offdiag hj1 hjd hne.symm, smul_zero]
    · intro h; exact absurd (mem_univ _) h

/-- §4.5: completeness of the chain functionals on the parity class. -/
theorem completeness (hj1 : 1 ≤ j) (hjd : j ≤ d) (ρ : ℚ[X])
    (hpar : refl (2 - sig d j - NN d) ρ = C ((-1) ^ ((d + j + 1) % 2)) * ρ)
    (hρ : ∀ s : Idx d j, ellc d j (cK1 d j s) (cM d j s) ρ = 0) :
    ∃ f : ℚ[X], T (lam d) (NN d) (sig d j) f = ρ := by
  have hε1 : (d + j + 1) % 2 ≤ 1 := by omega
  have hΦT : ∀ f, Phi d j (T (lam d) (NN d) (sig d j) f) = 0 := fun f =>
    funext fun s => ellc_T (idx_chain hj1 hjd s) f
  have hsurj : Function.Surjective
      ((Phi d j).comp (Elin (2 - sig d j - NN d) ((d + j + 1) % 2) (d - (d + j + 1) % 2))) := by
    intro y
    obtain ⟨g, hg1, hg2⟩ := phi_surj hj1 hjd (ε := (d + j + 1) % 2) rfl y
    obtain ⟨f, c, hfc⟩ := division d j hj1 hjd _ hε1 (natDegree g + 1) g (Nat.lt_succ_self _) hg1
    refine ⟨c, ?_⟩
    rw [hfc, map_add, hΦT, zero_add] at hg2
    exact hg2
  have hfr : Module.finrank ℚ (Fin (d - (d + j + 1) % 2) → ℚ)
      = Module.finrank ℚ (Idx d j → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_S hj1 hjd]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsurj
  obtain ⟨f, c, hfc⟩ := division d j hj1 hjd _ hε1 (natDegree ρ + 1) ρ (Nat.lt_succ_self _) hpar
  have h0 : Phi d j ρ = 0 := funext hρ
  rw [hfc, map_add, hΦT, zero_add] at h0
  have hc0 : c = 0 := hinj (by rw [LinearMap.comp_apply, h0, map_zero])
  exact ⟨f, by rw [hfc, hc0, map_zero, add_zero]⟩

end Family

#print axioms Family.completeness
