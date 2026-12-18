import AiryFamily.Fam45c

/-!
# §4.7 and §3 of PROOF_FAMILY_ja.md: the induction and the main theorem

`Good d j π`: `π_0, …, π_j` are polynomials satisfying the recursion (1.2), with the parity
(§4.2) and the degree / top coefficient (§1.3).  `good_succ` is the induction step (Lemma), using
completeness (§4.5) and the trace lemma (§4.6).  `family_commutator` is the theorem:
for every `d ≥ 1`, `[P, Q] = κ_d ≠ 0` with `P = u^{2d+2} λ(φ) + u r(φ)` and
`Q = Σ_{j ≤ d} u^{σ_j} π_j(φ)`, of orders `2d` and `d(2d-1)` in `φ`.
-/

open Polynomial Finset

namespace Family

/-- `b_i = (d - i)(2d - 1)`, the degree of `π_i`. -/
def Bd (d i : ℕ) : ℕ := (d - i) * (2 * d - 1)

/-- The top coefficient of `π_i`: `(-1)^i C(n/2, i)`, `n = 2d - 1`. -/
noncomputable def Ad (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | i + 1 => -((2 * (d : ℚ) - 1 - 2 * i) / (2 * ((i : ℚ) + 1))) * Ad d i

theorem Ad_ne_zero (d : ℕ) : ∀ i, i ≤ d → Ad d i ≠ 0
  | 0, _ => one_ne_zero
  | i + 1, hi => by
    have hid : (i : ℚ) + 1 ≤ d := by exact_mod_cast hi
    have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
    have h1 : (2 * (d : ℚ) - 1 - 2 * i) ≠ 0 := by intro h; linarith
    have h2 : (2 * ((i : ℚ) + 1)) ≠ 0 := by intro h; linarith
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero h1 h2)) (Ad_ne_zero d i (by omega))

theorem Bd_succ (d j : ℕ) (hj : j < d + 1) :
    Bd (d + 1) j = Bd (d + 1) (j + 1) + (2 * d + 1) := by
  unfold Bd
  rw [show d + 1 - j = (d + 1 - (j + 1)) + 1 by omega, show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
    Nat.add_mul, one_mul]

theorem Bd_cast (d i : ℕ) (hi : i ≤ d + 1) :
    ((Bd (d + 1) i : ℕ) : ℚ) = ((d : ℚ) + 1 - i) * (2 * d + 1) := by
  unfold Bd
  rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega]
  push_cast [Nat.cast_sub hi]
  ring

theorem ellc_neg (d j k1 m : ℕ) (g : ℚ[X]) : ellc d j k1 m (-g) = -ellc d j k1 m g := by
  simp [ellc, ell, sum_neg_distrib]

theorem pi0_monic (d : ℕ) : (pi0 d).Monic := by
  unfold pi0 sh
  exact monic_prod_of_monic _ _ fun k _ => (bet_monic d).comp_X_add_C _

theorem natDegree_pi0 (d : ℕ) : natDegree (pi0 d) = Bd d 0 := by
  have hm : ∀ k ∈ range (2 * d - 1), (sh (k * (d + 1)) (bet d)).Monic := fun k _ => by
    unfold sh; exact (bet_monic d).comp_X_add_C _
  unfold pi0 Bd
  rw [natDegree_prod_of_monic _ _ hm,
    sum_congr rfl fun k _ => (natDegree_sh _ _).trans (natDegree_bet d)]
  simp [mul_comm]

structure Good (d j : ℕ) (π : ℕ → ℚ[X]) : Prop where
  zero : π 0 = pi0 d
  hrec : ∀ i, i < j →
    T (lam d) (NN d) (sig d (i + 1)) (π (i + 1)) + T rr 1 (sig d i) (π i) = 0
  par : ∀ i, i ≤ j → refl (2 - sig d i) (π i) = C ((-1) ^ (d + i)) * π i
  deg : ∀ i, i ≤ j → natDegree (π i) ≤ Bd d i ∧ (π i).coeff (Bd d i) = Ad d i

theorem good_zero (d : ℕ) (hd : 1 ≤ d) : Good d 0 (fun _ => pi0 d) where
  zero := rfl
  hrec i hi := absurd hi (Nat.not_lt_zero _)
  par i hi := by
    obtain rfl : i = 0 := by omega
    exact pi0_refl d hd
  deg i hi := by
    obtain rfl : i = 0 := by omega
    refine ⟨(natDegree_pi0 d).le, ?_⟩
    rw [← natDegree_pi0]
    exact (pi0_monic d).coeff_natDegree

/-- The induction step (the Lemma of §2): `π_{j+1}` exists as a polynomial. -/
theorem good_succ (d j : ℕ) (hj : j < d) (π : ℕ → ℚ[X]) (G : Good d j π) :
    ∃ π' : ℕ → ℚ[X], Good d (j + 1) π' := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hc : (2 - sig (d + 1) j - 1 : ℤ) = 2 - sig (d + 1) (j + 1) - NN (d + 1) := by
    have := sig_succ (d + 1) j; omega
  have hUpar := U_parity (sig (d + 1) j) ((-1) ^ (d + 1 + j)) (π j) (G.par j le_rfl)
  rw [hc] at hUpar
  -- ρ_{j+1} = -U π_j
  have hρpar : refl (2 - sig (d + 1) (j + 1) - NN (d + 1)) (-T rr 1 (sig (d + 1) j) (π j))
      = C ((-1) ^ (d + 1 + j)) * (-T rr 1 (sig (d + 1) j) (π j)) := by
    rw [refl_neg, hUpar]; ring
  have hρpar2 : refl (2 - sig (d + 1) (j + 1) - NN (d + 1)) (-T rr 1 (sig (d + 1) j) (π j))
      = C ((-1) ^ ((d + 1 + (j + 1) + 1) % 2)) * (-T rr 1 (sig (d + 1) j) (π j)) := by
    rw [hρpar, neg_one_pow_congr (show (d + 1 + j) % 2 = (d + 1 + (j + 1) + 1) % 2 % 2 by omega)]
  have h0 : T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) 0) (π 0) = 0 := by
    rw [G.zero]; exact T_pi0 (d + 1) (by omega)
  have hfun : ∀ s : Idx (d + 1) (j + 1),
      ellc (d + 1) (j + 1) (cK1 (d + 1) (j + 1) s) (cM (d + 1) (j + 1) s)
        (-T rr 1 (sig (d + 1) j) (π j)) = 0 := fun s => by
    have h := ellc_rho (idx_chain (by omega) (by omega) s) (by omega) π h0
      (fun i hi => G.hrec i (by omega))
    rw [Nat.add_sub_cancel] at h
    rw [ellc_neg, h, neg_zero]
  obtain ⟨f, hf⟩ := completeness (by omega) (by omega) _ hρpar2 hfun
  -- degree and top coefficient of `f`
  obtain ⟨hU1, hU2⟩ := U_coeff (sig (d + 1) j) (Bd (d + 1) j) (π j) (G.deg j le_rfl).1
  rw [(G.deg j le_rfl).2] at hU2
  have hB := Bd_succ d j hj
  have hdegf : natDegree f ≤ Bd (d + 1) (j + 1) := by
    by_cases hf0 : f = 0
    · rw [hf0, natDegree_zero]; exact Nat.zero_le _
    · have h2 := (Tj_coeff d (j + 1) (natDegree f) f le_rfl).2
      have hne : (T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) (j + 1)) f).coeff
          (2 * d + 1 + natDegree f) ≠ 0 := by
        rw [h2]
        refine mul_ne_zero ?_ (leadingCoeff_ne_zero.2 hf0)
        intro h; apply sig_ns d (j + 1) (by omega) (by omega) (natDegree f)
        rw [← h]; push_cast; ring
      have h3 := le_natDegree_of_ne_zero hne
      rw [hf, natDegree_neg] at h3
      omega
  have hcoef : f.coeff (Bd (d + 1) (j + 1)) = Ad (d + 1) (j + 1) := by
    have h2 := (Tj_coeff d (j + 1) (Bd (d + 1) (j + 1)) f hdegf).2
    rw [hf, show 2 * d + 1 + Bd (d + 1) (j + 1) = Bd (d + 1) j by omega, coeff_neg, hU2,
      Bd_cast d j (by omega), Bd_cast d (j + 1) (by omega)] at h2
    have hσ1 : ((sig (d + 1) j : ℤ) : ℚ) = ((d : ℚ) + 2) * (2 * d + 1) - j * (2 * d + 3) := by
      simp only [sig]; push_cast; ring
    have hσ2 : ((sig (d + 1) (j + 1) : ℤ) : ℚ)
        = ((d : ℚ) + 2) * (2 * d + 1) - (j + 1) * (2 * d + 3) := by
      simp only [sig]; push_cast; ring
    have hN : ((NN (d + 1) : ℤ) : ℚ) = 2 * d + 4 := by simp only [NN]; push_cast; ring
    rw [hσ1, hσ2, hN] at h2
    push_cast at h2
    have hj2 : (2 * ((j : ℚ) + 1)) ≠ 0 := by
      have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      intro h; linarith
    show f.coeff (Bd (d + 1) (j + 1))
      = -((2 * ((d + 1 : ℕ) : ℚ) - 1 - 2 * j) / (2 * ((j : ℚ) + 1))) * Ad (d + 1) j
    have e2 : (2 * ((j : ℚ) + 1)) * (-((2 * ((d + 1 : ℕ) : ℚ) - 1 - 2 * j) / (2 * ((j : ℚ) + 1)))
        * Ad (d + 1) j) = -(2 * ((d + 1 : ℕ) : ℚ) - 1 - 2 * j) * Ad (d + 1) j := by
      field_simp
    refine mul_left_cancel₀ hj2 ?_
    rw [e2]; push_cast; linear_combination h2
  refine ⟨Function.update π (j + 1) f, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact G.zero
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact G.hrec i h
    · rw [Function.update_self, Function.update_of_ne (by omega), hf]
      exact neg_add_cancel _
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | rfl
    · rw [Function.update_of_ne (by omega)]; exact G.par i (by omega)
    · rw [Function.update_self]
      have := parity_solution (d + 1) (j + 1) (by omega) (by omega) _ f _ hf hρpar
      rw [this, show d + 1 + (j + 1) = d + 1 + j + 1 from rfl, pow_succ, mul_neg_one]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | rfl
    · rw [Function.update_of_ne (by omega)]; exact G.deg i (by omega)
    · rw [Function.update_self]; exact ⟨hdegf, hcoef⟩

/-- The Lemma (§2) for all `j ≤ d`. -/
theorem good_all (d : ℕ) (hd : 1 ≤ d) : ∀ j, j ≤ d → ∃ π : ℕ → ℚ[X], Good d j π
  | 0, _ => ⟨_, good_zero d hd⟩
  | j + 1, hj => by
    obtain ⟨π, G⟩ := good_all d hd j (by omega)
    exact good_succ d j (by omega) π G

theorem sig_self (d : ℕ) : sig d d = -1 := by simp only [sig]; ring

theorem T_rr_const (κ : ℚ) : T rr 1 (-1) (C κ) = C κ := by
  apply Polynomial.funext
  intro x
  simp only [eval_T, eval_rr, eval_C]
  push_cast; ring

universe v

/-- **Main theorem.**  For every `d ≥ 1` there are polynomials `π_0, …, π_d ∈ ℚ[φ]`, with
`deg π_0 = d(2d-1)`, such that in every `ℚ`-algebra `A` with a unit `u` and an element `φ`
satisfying `φ u = u (φ + 1)`, the elements
`P = u^{2d+2} λ(φ) + u (1/2 - φ)` and `Q = Σ_{j ≤ d} u^{σ_j} π_j(φ)`
satisfy `P Q - Q P = κ_d`, where `κ_d = Ad d d ≠ 0`. -/
theorem family_commutator (d : ℕ) (hd : 1 ≤ d) :
    ∃ π : ℕ → ℚ[X], natDegree (π 0) = d * (2 * d - 1) ∧ Ad d d ≠ 0 ∧
      ∀ (A : Type v) [Ring A] [Algebra ℚ A] (u : Aˣ) (φ : A), Rel u φ →
        (m u φ (NN d) (lam d) + m u φ 1 rr) * (∑ j ∈ range (d + 1), m u φ (sig d j) (π j))
          - (∑ j ∈ range (d + 1), m u φ (sig d j) (π j)) * (m u φ (NN d) (lam d) + m u φ 1 rr)
          = algebraMap ℚ A (Ad d d) := by
  obtain ⟨π, G⟩ := good_all d hd d le_rfl
  refine ⟨π, ?_, Ad_ne_zero d d le_rfl, ?_⟩
  · rw [G.zero, natDegree_pi0]; simp [Bd]
  · intro A _ _ u φ h
    have h0 : T (lam d) (NN d) (sig d 0) (π 0) = 0 := by rw [G.zero]; exact T_pi0 d hd
    have hπd : π d = C (Ad d d) := by
      obtain ⟨h1, h2⟩ := G.deg d le_rfl
      have hB : Bd d d = 0 := by simp [Bd]
      rw [hB] at h1 h2
      rw [eq_C_of_natDegree_le_zero h1, h2]
    rw [telescope h (lam d) rr (NN d) (sig d) π d (fun j _ => sig_succ d j) h0 (fun j hj => G.hrec j hj),
      sig_self, hπd, T_rr_const]
    simp [m]

end Family

#print axioms Family.family_commutator
