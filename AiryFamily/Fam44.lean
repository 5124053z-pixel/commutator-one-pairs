import AiryFamily.Fam42

/-!
# §4.4 of PROOF_FAMILY_ja.md: chain functionals

Generic part: for a polynomial `p` and integers `N σ t`, `m : ℕ` with `p(t + σ) = 0 = p(t + mN)`,
the functional `ell g = Σ_{k ≤ m} w_k g(t + kN)` kills the image of `T p N σ`.

Family part (`φ` coordinate, roots of `λ` are `-k`, `k ∈ {0..2d} \ {d}`): a chain is
`(k1, k2, m)` with `k1 - k2 + σ_j = mN`; then `t = -k1 - σ_j`, `s = t + mN = -k2`.
Representatives of the mirror orbits: `S1` (type 1, indexed by `k2`), `S2` (type 2, by `k1`).
-/

open Polynomial Finset

namespace Family

/-! ### Generic chain functional -/

noncomputable def cA (p : ℚ[X]) (N t : ℤ) (k : ℕ) : ℚ :=
  ∏ l ∈ range k, p.eval ((t : ℚ) + l * N)

noncomputable def cB (p : ℚ[X]) (N σ t : ℤ) (m i : ℕ) : ℚ :=
  ∏ l ∈ range i, p.eval ((t : ℚ) + σ + ((m : ℚ) - l) * N)

noncomputable def cw (p : ℚ[X]) (N σ t : ℤ) (m k : ℕ) : ℚ := cA p N t k * cB p N σ t m (m - k)

noncomputable def ell (p : ℚ[X]) (N σ t : ℤ) (m : ℕ) (g : ℚ[X]) : ℚ :=
  ∑ k ∈ range (m + 1), cw p N σ t m k * g.eval ((t : ℚ) + k * N)

theorem cw_step (p : ℚ[X]) (N σ t : ℤ) (m k : ℕ) (hk : k < m) :
    cw p N σ t m (k + 1) * p.eval ((t : ℚ) + ((k + 1 : ℕ) : ℚ) * N + σ)
      = cw p N σ t m k * p.eval ((t : ℚ) + k * N) := by
  have hmk : m - k = (m - (k + 1)) + 1 := by omega
  unfold cw
  rw [hmk, cA, cA, cB, cB, prod_range_succ, prod_range_succ]
  have e1 : (t : ℚ) + σ + ((m : ℚ) - ((m - (k + 1) : ℕ) : ℚ)) * N
      = (t : ℚ) + ((k + 1 : ℕ) : ℚ) * N + σ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1]; ring

theorem ell_T (p : ℚ[X]) (N σ t : ℤ) (m : ℕ) (h0 : p.eval ((t : ℚ) + σ) = 0)
    (hm : p.eval ((t : ℚ) + m * N) = 0) (f : ℚ[X]) : ell p N σ t m (T p N σ f) = 0 := by
  unfold ell
  set u : ℕ → ℚ := fun k =>
    cw p N σ t m k * p.eval ((t : ℚ) + (k : ℚ) * N + σ) * f.eval ((t : ℚ) + (k : ℚ) * N) with hu
  set v : ℕ → ℚ := fun k =>
    cw p N σ t m k * p.eval ((t : ℚ) + (k : ℚ) * N) * f.eval ((t : ℚ) + ((k + 1 : ℕ) : ℚ) * N)
    with hv
  have hterm : ∀ k ∈ range (m + 1),
      cw p N σ t m k * (T p N σ f).eval ((t : ℚ) + k * N) = u k - v k := by
    intro k _
    simp only [hu, hv, eval_T]
    have : (t : ℚ) + (k : ℚ) * N + N = (t : ℚ) + ((k + 1 : ℕ) : ℚ) * N := by push_cast; ring
    rw [this]; ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_range_succ' u m, sum_range_succ v m]
  have hu0 : u 0 = 0 := by
    simp only [hu]
    have : (t : ℚ) + ((0 : ℕ) : ℚ) * N + σ = (t : ℚ) + σ := by push_cast; ring
    rw [this, h0]; ring
  have hvm : v m = 0 := by simp only [hv]; rw [hm]; ring
  have hstep : ∑ k ∈ range m, u (k + 1) = ∑ k ∈ range m, v k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [hu, hv]
    rw [cw_step p N σ t m k (mem_range.1 hk)]
  rw [hu0, hvm, hstep]; ring

/-! ### Roots and non-roots of `λ` -/

theorem bet_root (d k : ℕ) (hk : k < d) : (bet d).eval (-(k : ℚ)) = 0 := by
  rw [eval_bet]
  exact prod_eq_zero (mem_range.2 hk) (by ring)

theorem lam_root (d k : ℕ) (hk : k ≤ 2 * d) (hkd : k ≠ d) : (lam d).eval (-(k : ℚ)) = 0 := by
  rw [eval_lam]
  rcases Nat.lt_or_ge k d with h | h
  · rw [bet_root d k h, mul_zero]
  · have h2 : k - (d + 1) < d := by omega
    have e : -(k : ℚ) + (d + 1) = -((k - (d + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, bet_root d _ h2, zero_mul]

theorem bet_ne_zero_of_pos (d : ℕ) (x : ℚ) (hx : 0 < x) : (bet d).eval x ≠ 0 := by
  rw [eval_bet, prod_ne_zero_iff]
  intro k _
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  linarith

theorem bet_ne_zero_of_lt (d : ℕ) (x : ℚ) (hx : x + d < 1) : (bet d).eval x ≠ 0 := by
  rw [eval_bet, prod_ne_zero_iff]
  intro k hk
  have hk' : (k : ℚ) + 1 ≤ d := by exact_mod_cast mem_range.1 hk
  linarith

theorem lam_ne_zero_of_pos (d : ℕ) (x : ℚ) (hx : 0 < x) : (lam d).eval x ≠ 0 := by
  rw [eval_lam]
  have : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  exact mul_ne_zero (bet_ne_zero_of_pos d _ (by linarith)) (bet_ne_zero_of_pos d _ hx)

theorem lam_ne_zero_of_lt (d : ℕ) (x : ℚ) (hx : x < -(2 * d)) : (lam d).eval x ≠ 0 := by
  rw [eval_lam]
  have : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  exact mul_ne_zero (bet_ne_zero_of_lt d _ (by linarith)) (bet_ne_zero_of_lt d _ (by linarith))

/-! ### Chains of the family -/

theorem sig_eq (d j : ℕ) : sig d j = NN d * ((d : ℤ) - 1 - j) + d + 1 + j := by
  simp only [sig, NN]; ring

/-- `(k1, k2, m)` is a chain for `(d, j)`: `-k1`, `-k2` are roots of `λ` and
`k1 - k2 + σ_j = m N`. -/
structure IsChain (d j k1 k2 m : ℕ) : Prop where
  rel : (k1 : ℤ) - k2 + sig d j = m * NN d
  h1 : k1 ≤ 2 * d
  h1' : k1 ≠ d
  h2 : k2 ≤ 2 * d
  h2' : k2 ≠ d

/-- The chain functional of the chain starting at `t = -k1 - σ_j`, of length `m`. -/
noncomputable def ellc (d j k1 m : ℕ) (g : ℚ[X]) : ℚ :=
  ell (lam d) (NN d) (sig d j) (-(k1 : ℤ) - sig d j) m g

variable {d j k1 k2 m : ℕ}

theorem IsChain.t_add_sig (_hc : IsChain d j k1 k2 m) :
    ((-(k1 : ℤ) - sig d j : ℤ) : ℚ) + (sig d j : ℚ) = -(k1 : ℚ) := by push_cast; ring

theorem IsChain.t_add_mN (hc : IsChain d j k1 k2 m) :
    ((-(k1 : ℤ) - sig d j : ℤ) : ℚ) + (m : ℚ) * (NN d : ℚ) = -(k2 : ℚ) := by
  have h : ((k1 : ℤ) : ℚ) - k2 + sig d j = m * NN d := by exact_mod_cast hc.rel
  push_cast at h ⊢
  linarith

/-- §4.4: `ℓ_c ∘ T_j = 0`. -/
theorem ellc_T (hc : IsChain d j k1 k2 m) (f : ℚ[X]) :
    ellc d j k1 m (T (lam d) (NN d) (sig d j) f) = 0 := by
  refine ell_T _ _ _ _ _ ?_ ?_ f
  · rw [hc.t_add_sig]; exact lam_root d k1 hc.h1 hc.h1'
  · rw [hc.t_add_mN]; exact lam_root d k2 hc.h2 hc.h2'

/-- `w_0 ≠ 0`. -/
theorem cw_zero_ne (hc : IsChain d j k1 k2 m) :
    cw (lam d) (NN d) (sig d j) (-(k1 : ℤ) - sig d j) m 0 ≠ 0 := by
  unfold cw cA cB
  rw [prod_range_zero, one_mul, Nat.sub_zero, prod_ne_zero_iff]
  intro l hl
  have hl' : (l : ℚ) + 1 ≤ m := by exact_mod_cast mem_range.1 hl
  have hk : (k1 : ℚ) ≤ 2 * d := by exact_mod_cast hc.h1
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  rw [hc.t_add_sig]
  apply lam_ne_zero_of_pos
  have hN : ((NN d : ℤ) : ℚ) = 2 * d + 2 := by simp [NN]
  rw [hN]
  nlinarith

/-- For a self-mirror chain (`k1 + k2 = 2d`), `w_m = w_0`. -/
theorem cw_symm (hc : IsChain d j k1 k2 m) (hs : k1 + k2 = 2 * d) :
    cw (lam d) (NN d) (sig d j) (-(k1 : ℤ) - sig d j) m m
      = cw (lam d) (NN d) (sig d j) (-(k1 : ℤ) - sig d j) m 0 := by
  unfold cw cA cB
  rw [Nat.sub_self, Nat.sub_zero, prod_range_zero, prod_range_zero, mul_one, one_mul]
  refine prod_congr rfl fun l _ => ?_
  rw [← lam_symm]
  congr 1
  have h : ((k1 : ℤ) : ℚ) - k2 + sig d j = m * NN d := by exact_mod_cast hc.rel
  have hs' : (k1 : ℚ) + k2 = 2 * d := by exact_mod_cast hs
  push_cast at h ⊢
  linarith

/-! ### Representatives of the mirror orbits -/

/-- Type 1 representatives, indexed by `k2`; the chain is `(k2 + (d+1-j), k2, d-j)`. -/
def S1 (d j : ℕ) : Finset ℕ := (range ((d - 1 + j) / 2 + 1)).erase (j - 1)

/-- Type 2 representatives, indexed by `k1`; the chain is `(k1, k1 + d+1+j, d-1-j)`. -/
def S2 (d j : ℕ) : Finset ℕ := if j < d then range ((d - 1 - j) / 2 + 1) else ∅

theorem mem_S1 {d j k : ℕ} : k ∈ S1 d j ↔ k ≠ j - 1 ∧ k < (d - 1 + j) / 2 + 1 := by
  simp [S1]

theorem mem_S2 {d j k : ℕ} : k ∈ S2 d j ↔ j < d ∧ k < (d - 1 - j) / 2 + 1 := by
  unfold S2; split_ifs with h <;> simp [h]

theorem S1_chain {d j k : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) (hk : k ∈ S1 d j) :
    IsChain d j (k + (d + 1 - j)) k (d - j) := by
  obtain ⟨h1, h2⟩ := mem_S1.1 hk
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rw [sig_eq, Nat.cast_sub hjd, Nat.cast_add, Nat.cast_sub (by omega)]
  simp only [NN]; push_cast; ring

theorem S2_chain {d j k : ℕ} (hk : k ∈ S2 d j) :
    IsChain d j k (k + (d + 1 + j)) (d - 1 - j) := by
  obtain ⟨h1, h2⟩ := mem_S2.1 hk
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rw [sig_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp only [NN]; push_cast; ring

/-- The number of representatives equals the dimension of the low-degree parity class:
`d` if `d + j` is odd, `d - 1` if `d + j` is even. -/
theorem card_S {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    (S1 d j).card + (S2 d j).card = d - (d + j + 1) % 2 := by
  have h1 : (S1 d j).card = (d - 1 + j) / 2 := by
    unfold S1
    rw [card_erase_of_mem (by rw [mem_range]; omega), card_range]; omega
  have h2 : (S2 d j).card = if j < d then (d - 1 - j) / 2 + 1 else 0 := by
    unfold S2; split_ifs <;> simp
  rw [h1, h2]
  split_ifs <;> omega

end Family

#print axioms Family.ellc_T
#print axioms Family.cw_zero_ne
#print axioms Family.cw_symm
#print axioms Family.card_S
#print axioms Family.S1_chain
#print axioms Family.S2_chain
