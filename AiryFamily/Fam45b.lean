import AiryFamily.Fam45a

/-!
# §4.5 of PROOF_FAMILY_ja.md, part (b): the chain functionals are independent on the parity class

Index type `Idx d j` = representatives of the mirror orbits of chains (`S1 ⊕ S2`).
For each representative `s` we build `gs s` in the parity class with
`ℓ_{s'}(gs s) = 0` for `s' ≠ s` and `ℓ_s(gs s) ≠ 0`.
-/

open Polynomial Finset

namespace Family

abbrev Idx (d j : ℕ) := {k // k ∈ S1 d j} ⊕ {k // k ∈ S2 d j}

def cK1 (d j : ℕ) : Idx d j → ℕ := Sum.elim (fun k => k.1 + (d + 1 - j)) (fun k => k.1)
def cK2 (d j : ℕ) : Idx d j → ℕ := Sum.elim (fun k => k.1) (fun k => k.1 + (d + 1 + j))
def cM (d j : ℕ) : Idx d j → ℕ := Sum.elim (fun _ => d - j) (fun _ => d - 1 - j)

variable {d j : ℕ}

theorem idx_chain (hj1 : 1 ≤ j) (hjd : j ≤ d) (s : Idx d j) :
    IsChain d j (cK1 d j s) (cK2 d j s) (cM d j s) := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact S1_chain hj1 hjd hk
  · exact S2_chain hk

theorem cK2_ne (hj1 : 1 ≤ j) (_hjd : j ≤ d) {s s' : Idx d j} (h : s ≠ s') :
    cK2 d j s ≠ cK2 d j s' := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases s' with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
    simp only [cK2, Sum.elim_inl, Sum.elim_inr]
  · have hkk : k ≠ k' := fun e => h (by subst e; rfl)
    exact hkk
  · have h1 := mem_S1.1 hk; have h2 := mem_S2.1 hk'; omega
  · have h1 := mem_S2.1 hk; have h2 := mem_S1.1 hk'; omega
  · have hkk : k ≠ k' := fun e => h (by subst e; rfl)
    omega

theorem mirror_ne (hj1 : 1 ≤ j) (hjd : j ≤ d) {s s' : Idx d j} (h : s ≠ s') :
    cK1 d j s + cK2 d j s' ≠ 2 * d := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases s' with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
    simp only [cK1, cK2, Sum.elim_inl, Sum.elim_inr]
  · have hkk : k ≠ k' := fun e => h (by subst e; rfl)
    have h1 := mem_S1.1 hk; have h2 := mem_S1.1 hk'; omega
  · have h1 := mem_S1.1 hk; have h2 := mem_S2.1 hk'; omega
  · have h1 := mem_S2.1 hk; have h2 := mem_S1.1 hk'; omega
  · have hkk : k ≠ k' := fun e => h (by subst e; rfl)
    have h1 := mem_S2.1 hk; have h2 := mem_S2.1 hk'; omega

theorem self_mirror_eps (hj1 : 1 ≤ j) (hjd : j ≤ d) (s : Idx d j)
    (h : cK1 d j s + cK2 d j s = 2 * d) : (d + j + 1) % 2 = 0 := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp only [cK1, cK2, Sum.elim_inl, Sum.elim_inr] at h
  · have h1 := mem_S1.1 hk; omega
  · have h1 := mem_S2.1 hk; omega

theorem small_multiple (d : ℕ) (u z : ℤ) (h : u = z * (2 * d + 2)) (h1 : -(2 * (d : ℤ)) ≤ u)
    (h2 : u ≤ 2 * d) : u = 0 ∧ z = 0 := by
  have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hz : z = 0 := by
    rcases lt_trichotomy z 0 with hz | hz | hz
    · exfalso
      have : z ≤ -1 := by omega
      nlinarith
    · exact hz
    · exfalso
      have : 1 ≤ z := by omega
      nlinarith
  subst hz
  exact ⟨by simpa using h, rfl⟩

/-! ### Points -/

def tpt (d j : ℕ) (s : Idx d j) : ℤ := -(cK1 d j s : ℤ) - sig d j
def pt (d j : ℕ) (s : Idx d j) (k : ℕ) : ℤ := tpt d j s + k * NN d
def aC (d j : ℕ) : ℤ := 2 - sig d j - NN d

theorem pt_eq (hj1 : 1 ≤ j) (hjd : j ≤ d) (s : Idx d j) (k : ℕ) :
    pt d j s k = -(cK2 d j s : ℤ) - (cM d j s : ℤ) * NN d + k * NN d := by
  have := (idx_chain hj1 hjd s).rel
  unfold pt tpt; linarith

theorem aC_sub_tpt (s : Idx d j) : aC d j - tpt d j s = (cK1 d j s : ℤ) - 2 * d := by
  unfold aC tpt NN; ring

def pts (d j : ℕ) (s : Idx d j) : Finset ℤ := (range (cM d j s + 1)).image (pt d j s)
def allPts (d j : ℕ) : Finset ℤ := univ.biUnion (pts d j)
def Ys (d j : ℕ) (s : Idx d j) : Finset ℤ :=
  ((allPts d j).erase (tpt d j s)).erase (aC d j - tpt d j s)

theorem pt_mem_Ys (hj1 : 1 ≤ j) (hjd : j ≤ d) {s s' : Idx d j} (hne : s' ≠ s) (k : ℕ)
    (hk : k ≤ cM d j s') : pt d j s' k ∈ Ys d j s := by
  have c1 := idx_chain hj1 hjd s
  have c2 := idx_chain hj1 hjd s'
  unfold Ys
  rw [mem_erase, mem_erase]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [aC_sub_tpt, pt_eq hj1 hjd] at h
    simp only [NN] at h
    have := small_multiple d (2 * d - cK1 d j s - cK2 d j s') ((cM d j s' : ℤ) - k)
      (by linear_combination h) (by have := c1.h1; have := c2.h2; omega) (by omega)
    exact mirror_ne hj1 hjd hne.symm (by omega)
  · intro h
    have e1 := pt_eq hj1 hjd s' k
    have e2 := pt_eq hj1 hjd s 0
    have e3 : pt d j s 0 = tpt d j s := by simp [pt]
    rw [h, ← e3, e2] at e1
    simp only [NN] at e1
    have := small_multiple d ((cK2 d j s : ℤ) - cK2 d j s')
      ((cM d j s' : ℤ) - k - cM d j s) (by push_cast at e1 ⊢; linear_combination -e1)
      (by have := c1.h2; have := c2.h2; omega) (by have := c1.h2; have := c2.h2; omega)
    exact cK2_ne hj1 hjd hne.symm (by omega)
  · unfold allPts pts
    rw [mem_biUnion]
    exact ⟨s', mem_univ _, mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩⟩

theorem pt_mem_Ys_self (hj1 : 1 ≤ j) (hjd : j ≤ d) (s : Idx d j) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k ≤ cM d j s) (h : cK1 d j s + cK2 d j s ≠ 2 * d ∨ k ≠ cM d j s) :
    pt d j s k ∈ Ys d j s := by
  have c1 := idx_chain hj1 hjd s
  unfold Ys
  rw [mem_erase, mem_erase]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [aC_sub_tpt, pt_eq hj1 hjd] at e
    simp only [NN] at e
    have := small_multiple d (2 * d - cK1 d j s - cK2 d j s) ((cM d j s : ℤ) - k)
      (by linear_combination e) (by have := c1.h1; have := c1.h2; omega) (by omega)
    rcases h with h | h
    · exact h (by omega)
    · exact h (by omega)
  · intro e
    unfold pt at e
    have h0 : (k : ℤ) * NN d = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · omega
    · unfold NN at h1; omega
  · unfold allPts pts
    rw [mem_biUnion]
    exact ⟨s, mem_univ _, mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩⟩

/-! ### The interpolating polynomials -/

noncomputable def gs (d j ε : ℕ) (s : Idx d j) : ℚ[X] :=
  cmP (aC d j) ^ ε * ∏ y ∈ Ys d j s, ((X - C (y : ℚ)) * (X - C ((aC d j - y : ℤ) : ℚ)))

variable {ε : ℕ}

theorem eval_gs (s : Idx d j) (x : ℚ) : (gs d j ε s).eval x
    = (2 * x - aC d j) ^ ε * ∏ y ∈ Ys d j s, ((x - y) * (x - ((aC d j - y : ℤ) : ℚ))) := by
  simp [gs, eval_prod, eval_cmP]

theorem gs_parity (s : Idx d j) : refl (aC d j) (gs d j ε s) = C ((-1) ^ ε) * gs d j ε s := by
  apply Polynomial.funext
  intro x
  rw [eval_refl, eval_mul, eval_C, eval_gs, eval_gs]
  have h1 : (2 * ((aC d j : ℚ) - x) - aC d j) ^ ε = (-1) ^ ε * (2 * x - aC d j) ^ ε := by
    rw [← mul_pow]; congr 1; ring
  have h2 : ∏ y ∈ Ys d j s, (((aC d j : ℚ) - x - y) * ((aC d j : ℚ) - x - ((aC d j - y : ℤ) : ℚ)))
      = ∏ y ∈ Ys d j s, ((x - y) * (x - ((aC d j - y : ℤ) : ℚ))) :=
    prod_congr rfl fun y _ => by push_cast; ring
  rw [h1, h2, mul_assoc]

theorem gs_mirror (s : Idx d j) (x : ℚ) :
    (gs d j ε s).eval ((aC d j : ℚ) - x) = (-1) ^ ε * (gs d j ε s).eval x := by
  have h := congrArg (eval x) (gs_parity (ε := ε) s)
  rwa [eval_refl, eval_mul, eval_C] at h

theorem gs_zero (s : Idx d j) {z : ℤ} (hz : z ∈ Ys d j s) : (gs d j ε s).eval (z : ℚ) = 0 := by
  rw [eval_gs, prod_eq_zero hz (by rw [sub_self, zero_mul]), mul_zero]

theorem gs_ne (s : Idx d j) (hε : ε = 0 ∨ 2 * tpt d j s ≠ aC d j) :
    (gs d j ε s).eval (tpt d j s : ℚ) ≠ 0 := by
  rw [eval_gs]
  refine mul_ne_zero ?_ ?_
  · rcases hε with h | h
    · rw [h, pow_zero]; exact one_ne_zero
    · apply pow_ne_zero
      intro h0
      apply h
      have : (2 * (tpt d j s : ℚ) - aC d j) = ((2 * tpt d j s - aC d j : ℤ) : ℚ) := by push_cast; ring
      rw [this] at h0
      have := Int.cast_eq_zero.1 h0
      omega
  · rw [prod_ne_zero_iff]
    intro y hy
    have hy1 : y ≠ aC d j - tpt d j s := (mem_erase.1 hy).1
    have hy2 : y ≠ tpt d j s := (mem_erase.1 (mem_erase.1 hy).2).1
    refine mul_ne_zero ?_ ?_
    · rw [sub_ne_zero]; exact_mod_cast hy2.symm
    · rw [sub_ne_zero]
      intro h
      apply hy1
      have : tpt d j s = aC d j - y := by exact_mod_cast h
      omega

/-! ### Values of the chain functionals on `gs` -/

theorem ellc_eq (s : Idx d j) (g : ℚ[X]) : ellc d j (cK1 d j s) (cM d j s) g
    = ∑ k ∈ range (cM d j s + 1),
        cw (lam d) (NN d) (sig d j) (tpt d j s) (cM d j s) k * g.eval ((pt d j s k : ℤ) : ℚ) := by
  unfold ellc ell
  refine sum_congr rfl fun k _ => ?_
  have : ((pt d j s k : ℤ) : ℚ) = ((tpt d j s : ℤ) : ℚ) + (k : ℚ) * ((NN d : ℤ) : ℚ) := by
    unfold pt; push_cast; ring
  rw [this]; rfl

theorem phi_offdiag (hj1 : 1 ≤ j) (hjd : j ≤ d) {s s' : Idx d j} (hne : s' ≠ s) :
    ellc d j (cK1 d j s') (cM d j s') (gs d j ε s) = 0 := by
  rw [ellc_eq]
  refine sum_eq_zero fun k hk => ?_
  rw [gs_zero s (pt_mem_Ys hj1 hjd hne k (by have := mem_range.1 hk; omega)), mul_zero]

theorem phi_diag (hj1 : 1 ≤ j) (hjd : j ≤ d) (hε : ε = (d + j + 1) % 2) (s : Idx d j) :
    ellc d j (cK1 d j s) (cM d j s) (gs d j ε s) ≠ 0 := by
  have hc := idx_chain hj1 hjd s
  have hw : cw (lam d) (NN d) (sig d j) (tpt d j s) (cM d j s) 0 ≠ 0 := cw_zero_ne hc
  have hp0 : ((pt d j s 0 : ℤ) : ℚ) = (tpt d j s : ℚ) := by simp [pt]
  rw [ellc_eq]
  by_cases hsm : cK1 d j s + cK2 d j s = 2 * d
  · have hε0 : ε = 0 := by rw [hε]; exact self_mirror_eps hj1 hjd s hsm
    subst hε0
    have hg := gs_ne (ε := 0) s (Or.inl rfl)
    rcases Nat.eq_zero_or_pos (cM d j s) with hm0 | hmpos
    · rw [hm0] at hw ⊢
      rw [sum_range_one, hp0]
      exact mul_ne_zero hw hg
    · rw [sum_eq_add (0 : ℕ) (cM d j s) (by omega)
        (fun k hk hk2 => by
          rw [gs_zero s (pt_mem_Ys_self hj1 hjd s k (by omega)
            (by have := mem_range.1 hk; omega) (Or.inr hk2.2)), mul_zero])
        (fun h => absurd (mem_range.2 (Nat.succ_pos _)) h)
        (fun h => absurd (mem_range.2 (Nat.lt_succ_self _)) h)]
      have hsym : cw (lam d) (NN d) (sig d j) (tpt d j s) (cM d j s) (cM d j s)
          = cw (lam d) (NN d) (sig d j) (tpt d j s) (cM d j s) 0 := cw_symm hc hsm
      have e : ((pt d j s (cM d j s) : ℤ) : ℚ) = (aC d j : ℚ) - (tpt d j s : ℚ) := by
        have h1 := pt_eq hj1 hjd s (cM d j s)
        have h2 := aC_sub_tpt s
        have h3 : pt d j s (cM d j s) = aC d j - tpt d j s := by rw [h2, h1]; omega
        rw [h3]; push_cast; ring
      rw [hsym, e, gs_mirror, pow_zero, one_mul, hp0]
      have := mul_ne_zero hw hg
      intro h
      apply this
      linarith
  · have h2t : 2 * tpt d j s ≠ aC d j := by
      intro e
      have h1 := pt_eq hj1 hjd s 0
      have h2 := aC_sub_tpt s
      have e3 : pt d j s 0 = tpt d j s := by simp [pt]
      rw [e3] at h1
      simp only [NN] at h1
      have := small_multiple d (2 * d - cK1 d j s - cK2 d j s) (cM d j s)
        (by push_cast at h1 ⊢; linear_combination h2 + e - h1)
        (by have := hc.h1; have := hc.h2; omega) (by omega)
      exact hsm (by omega)
    rw [sum_eq_single 0
      (fun k hk hk0 => by
        rw [gs_zero s (pt_mem_Ys_self hj1 hjd s k (by omega)
          (by have := mem_range.1 hk; omega) (Or.inl hsm)), mul_zero])
      (fun h => absurd (mem_range.2 (Nat.succ_pos _)) h), hp0]
    exact mul_ne_zero hw (gs_ne s (Or.inr h2t))

end Family

#print axioms Family.phi_offdiag
#print axioms Family.phi_diag
#print axioms Family.gs_parity
