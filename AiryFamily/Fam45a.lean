import AiryFamily.Fam46
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# §4.5 of PROOF_FAMILY_ja.md, part (a): division with remainder in a parity class

Every `g` with `g(a - φ) = (-1)^ε g(φ)` (`a = 2 - σ_j - N`, `ε ≤ 1`) can be written as
`g = T_j f + Σ_{i < d - ε} c_i (2φ - a)^{2i + ε}`.
(The remainder lives in the parity class of degree `≤ 2d - 2`, of dimension `d - ε`.)
-/

open Polynomial Finset

namespace Family

theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℚ) ^ a = (-1) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := Nat.even_iff.2 (by have := Nat.even_iff.1 ha; omega)
    rw [ha.neg_one_pow, hb.neg_one_pow]
  · have hb : Odd b := Nat.odd_iff.2 (by have := Nat.odd_iff.1 ha; omega)
    rw [ha.neg_one_pow, hb.neg_one_pow]

theorem neg_one_pow_inj {a b : ℕ} (h : (-1 : ℚ) ^ a = (-1) ^ b) : a % 2 = b % 2 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [Nat.even_iff.1 ha, Nat.even_iff.1 hb]
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h; norm_num at h
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h; norm_num at h
  · rw [Nat.odd_iff.1 ha, Nat.odd_iff.1 hb]

theorem deg_drop (p : ℚ[X]) (M : ℕ) (h : natDegree p ≤ M) (hc : p.coeff M = 0) :
    p = 0 ∨ natDegree p < M := by
  by_cases hp : p = 0
  · exact Or.inl hp
  · refine Or.inr (lt_of_le_of_ne h fun e => hp ?_)
    apply leadingCoeff_eq_zero.1
    rw [leadingCoeff, e]; exact hc

theorem leadingCoeff_refl (a : ℤ) (g : ℚ[X]) :
    (refl a g).leadingCoeff = g.leadingCoeff * (-1) ^ g.natDegree := by
  have hq : C (a : ℚ) - X = C (-1 : ℚ) * X + C (a : ℚ) := by simp; ring
  rw [refl, hq, leadingCoeff_comp (by rw [natDegree_linear (by norm_num)]; norm_num),
    leadingCoeff_linear (by norm_num)]

/-- A nonzero polynomial with parity `(-1)^ε` about `a/2` has degree `≡ ε (mod 2)`. -/
theorem parity_natDegree (a : ℤ) (ε : ℕ) (g : ℚ[X]) (hg : g ≠ 0)
    (h : refl a g = C ((-1) ^ ε) * g) : natDegree g % 2 = ε % 2 := by
  have h1 := leadingCoeff_refl a g
  rw [h, leadingCoeff_mul, leadingCoeff_C, mul_comm] at h1
  exact neg_one_pow_inj (mul_left_cancel₀ (leadingCoeff_ne_zero.2 hg) h1).symm

/-- `2φ - a`. -/
noncomputable def cmP (a : ℤ) : ℚ[X] := C 2 * X + C (-(a : ℚ))

theorem natDegree_cmP_pow (a : ℤ) (n : ℕ) : natDegree (cmP a ^ n) = n := by
  rw [natDegree_pow, cmP, natDegree_linear (by norm_num), mul_one]

theorem coeff_cmP_pow (a : ℤ) (n : ℕ) : (cmP a ^ n).coeff n = 2 ^ n := by
  have h := leadingCoeff_pow (p := cmP a) n
  rw [leadingCoeff, natDegree_cmP_pow] at h
  rw [h, cmP, leadingCoeff_linear (by norm_num)]

theorem eval_cmP (a : ℤ) (x : ℚ) : (cmP a).eval x = 2 * x - a := by
  simp [cmP]; ring

theorem refl_cmP_pow (a : ℤ) (n : ℕ) : refl a (cmP a ^ n) = C ((-1) ^ n) * cmP a ^ n := by
  apply Polynomial.funext
  intro x
  simp only [eval_refl, eval_mul, eval_C, eval_pow, eval_cmP]
  rw [← mul_pow]; congr 1; ring

/-- The low-degree part of a parity class: `c ↦ Σ_{i<D} c_i (2φ - a)^{2i+ε}`. -/
noncomputable def Elin (a : ℤ) (ε D : ℕ) : (Fin D → ℚ) →ₗ[ℚ] ℚ[X] :=
  Fintype.linearCombination ℚ (fun i : Fin D => cmP a ^ (2 * i.val + ε))

theorem Elin_single (a : ℤ) (ε D : ℕ) (i : ℕ) (hi : i < D) (α : ℚ) :
    Elin a ε D (Pi.single ⟨i, hi⟩ α) = C α * cmP a ^ (2 * i + ε) := by
  rw [Elin, Fintype.linearCombination_apply_single, smul_eq_C_mul]

/-- §4.5 (a): division with remainder inside the parity class. -/
theorem division (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) (ε : ℕ) (hε : ε ≤ 1) :
    ∀ n : ℕ, ∀ g : ℚ[X], natDegree g < n →
      refl (2 - sig d j - NN d) g = C ((-1) ^ ε) * g →
      ∃ f : ℚ[X], ∃ c : Fin (d - ε) → ℚ,
        g = T (lam d) (NN d) (sig d j) f + Elin (2 - sig d j - NN d) ε (d - ε) c := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  intro n
  induction n with
  | zero => intro g hg; exact absurd hg (Nat.not_lt_zero _)
  | succ n ih =>
    intro g hg hpar
    by_cases hg0 : g = 0
    · exact ⟨0, 0, by rw [hg0, T_zero, map_zero, add_zero]⟩
    have hMpar : natDegree g % 2 = ε % 2 := parity_natDegree _ ε g hg0 hpar
    have hlc : g.coeff (natDegree g) ≠ 0 := leadingCoeff_ne_zero.2 hg0
    generalize hM : natDegree g = M at hMpar hlc hg
    rcases Nat.lt_or_ge M (2 * d + 1) with hlow | hhigh
    · -- low degree: peel off the top centered monomial
      have h2 : (2 : ℚ) ^ M ≠ 0 := by positivity
      have hi : M / 2 < d + 1 - ε := by omega
      have hMi : 2 * (M / 2) + ε = M := by omega
      have hv := Elin_single (2 - sig (d + 1) j - NN (d + 1)) ε (d + 1 - ε) (M / 2) hi
        (g.coeff M / 2 ^ M)
      rw [hMi] at hv
      have hd' : natDegree
          (g - C (g.coeff M / 2 ^ M) * cmP (2 - sig (d + 1) j - NN (d + 1)) ^ M) ≤ M :=
        (natDegree_sub_le _ _).trans (max_le hM.le
          ((natDegree_C_mul_le _ _).trans (natDegree_cmP_pow _ _).le))
      have hc' : (g - C (g.coeff M / 2 ^ M) * cmP (2 - sig (d + 1) j - NN (d + 1)) ^ M).coeff M
          = 0 := by
        rw [coeff_sub, coeff_C_mul, coeff_cmP_pow, div_mul_cancel₀ _ h2, sub_self]
      have hpar' : refl (2 - sig (d + 1) j - NN (d + 1))
            (g - C (g.coeff M / 2 ^ M) * cmP (2 - sig (d + 1) j - NN (d + 1)) ^ M)
          = C ((-1) ^ ε)
            * (g - C (g.coeff M / 2 ^ M) * cmP (2 - sig (d + 1) j - NN (d + 1)) ^ M) := by
        rw [refl_sub, refl_mul, refl_C, refl_cmP_pow, hpar, neg_one_pow_congr hMpar]; ring
      rcases deg_drop _ M hd' hc' with h0 | hlt
      · refine ⟨0, Pi.single ⟨M / 2, hi⟩ (g.coeff M / 2 ^ M), ?_⟩
        rw [T_zero, zero_add, hv]; exact sub_eq_zero.1 h0
      · obtain ⟨f', c', h'⟩ := ih _ (by omega) hpar'
        refine ⟨f', c' + Pi.single ⟨M / 2, hi⟩ (g.coeff M / 2 ^ M), ?_⟩
        rw [map_add, hv, ← add_assoc, ← h', sub_add_cancel]
    · -- high degree: subtract a multiple of `T_j ((2φ - c)^e)`
      obtain ⟨e, he⟩ : ∃ e, 2 * d + 1 + e = M := ⟨M - (2 * d + 1), by omega⟩
      obtain ⟨hT1, hT2⟩ := Tj_coeff d j e (cmP (2 - sig (d + 1) j) ^ e) (natDegree_cmP_pow _ _).le
      rw [he] at hT1 hT2
      rw [coeff_cmP_pow] at hT2
      have hκ0 : (2 * ((d : ℚ) + 1)) * sig (d + 1) j - e * NN (d + 1) ≠ 0 := by
        intro h; apply sig_ns d j hj1 hjd e; rw [← h]; push_cast; ring
      have hκ : ((2 * ((d : ℚ) + 1)) * sig (d + 1) j - e * NN (d + 1)) * 2 ^ e ≠ 0 :=
        mul_ne_zero hκ0 (by positivity)
      generalize ((2 * ((d : ℚ) + 1)) * sig (d + 1) j - e * NN (d + 1)) * 2 ^ e = κ at hT2 hκ
      generalize hfe : cmP (2 - sig (d + 1) j) ^ e = fe at hT1 hT2
      have hrfe : refl (2 - sig (d + 1) j) fe = C ((-1) ^ e) * fe := by
        rw [← hfe]; exact refl_cmP_pow _ _
      have hTr := Tlam_refl (d + 1) (sig (d + 1) j) fe
      rw [hrfe, T_C_mul] at hTr
      have hrT : refl (2 - sig (d + 1) j - NN (d + 1)) (T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) j) fe)
          = C ((-1) ^ ε) * T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) j) fe := by
        rw [neg_one_pow_congr (show ε % 2 = (e + 1) % 2 by omega), pow_succ, mul_neg_one, C_neg,
          neg_mul, hTr, neg_neg]
      generalize hTf : T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) j) fe = Tf at hT1 hT2 hrT
      have hd' : natDegree (g - C (g.coeff M / κ) * Tf) ≤ M :=
        (natDegree_sub_le _ _).trans (max_le hM.le ((natDegree_C_mul_le _ _).trans hT1))
      have hc' : (g - C (g.coeff M / κ) * Tf).coeff M = 0 := by
        rw [coeff_sub, coeff_C_mul, hT2, div_mul_cancel₀ _ hκ, sub_self]
      have hpar' : refl (2 - sig (d + 1) j - NN (d + 1)) (g - C (g.coeff M / κ) * Tf)
          = C ((-1) ^ ε) * (g - C (g.coeff M / κ) * Tf) := by
        rw [refl_sub, refl_mul, refl_C, hrT, hpar]; ring
      rcases deg_drop _ M hd' hc' with h0 | hlt
      · refine ⟨C (g.coeff M / κ) * fe, 0, ?_⟩
        rw [T_C_mul, hTf, map_zero, add_zero]; exact sub_eq_zero.1 h0
      · obtain ⟨f', c', h'⟩ := ih _ (by omega) hpar'
        refine ⟨f' + C (g.coeff M / κ) * fe, c', ?_⟩
        rw [T_add, T_C_mul, hTf, add_right_comm, ← h', sub_add_cancel]

end Family

#print axioms Family.division
