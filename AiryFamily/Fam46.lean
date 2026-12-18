import AiryFamily.Fam44

/-!
# §4.6 of PROOF_FAMILY_ja.md: the trace lemma `ℓ_c(ρ_j) = 0`

The paper uses `v` (downward series, `P^{m+1} v = 0`), `φ` (upward covector, `φ P^{m+1} = 0`)
and `τ(Y) = Σ_k ⟨φ P^{m-k}, Y P^k v⟩`, with `τ([P, Z]) = 0`.

Here the same computation is done on the finite grid of coefficients.  With
`aa k K` = coefficient of `P^k v` at position `gX k K = t + kN - (K-1)(N-1)` (`K ≥ 1`, `aa k 0 = 0`),
`bb i J` = coefficient of `φ P^i` at position `gY i J = t + σ + (m+1-i)N + (J-1)(N-1)`,
the homogeneous parts of `τ` are the convolutions
`tau E g = Σ_{k ≤ m} Σ_{K ≤ E} aa k K * bb (m-k) (E-K) * g(gX k K)`.
`tau 1 = 0`, `tau 2 = ell` (the chain functional), and (`tau_rec`)
`tau (E+2) (T_{σ + E(N-1)} f) + tau (E+1) (U_{σ + E(N-1)} f) = 0`.
-/

open Polynomial Finset

namespace Family

/-- The telescoping step at fixed `k`, written for abstract coefficient sequences. -/
theorem conv_step (E : ℕ) (A A' B B' pX rX pY rY F FN : ℕ → ℚ)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) (hA'0 : A' 0 = 0) (hB'0 : B' 0 = 0)
    (hA : ∀ K, A' (K + 1) = pX (K + 1) * A (K + 1) + rX K * A K)
    (hB : ∀ K, K ≤ E → B' (E - K + 1) = pY K * B (E - K + 1) + rY K * B (E - K)) :
    (∑ K ∈ range (E + 1 + 1), B' (E + 1 - K) * F K * A K)
        - ∑ K ∈ range (E + 1 + 1), B (E + 1 - K) * FN K * A' K
      = (∑ K ∈ range (E + 1 + 1), A K * B (E + 1 - K) * (pY K * F K - FN K * pX K))
        + ∑ K ∈ range (E + 1), A K * B (E - K) * (rY K * F K - FN (K + 1) * rX K) := by
  have s1 : ∑ K ∈ range (E + 1 + 1), B' (E + 1 - K) * F K * A K
      = ∑ K ∈ range (E + 1), (pY K * B (E - K + 1) + rY K * B (E - K)) * F K * A K := by
    rw [sum_range_succ, Nat.sub_self, hB'0, zero_mul, zero_mul, add_zero]
    refine sum_congr rfl fun K hK => ?_
    have hK' := mem_range.1 hK
    rw [show E + 1 - K = E - K + 1 by omega, hB K (by omega)]
  have s2 : ∑ K ∈ range (E + 1 + 1), B (E + 1 - K) * FN K * A' K
      = ∑ K ∈ range (E + 1), B (E - K) * FN (K + 1) * (pX (K + 1) * A (K + 1) + rX K * A K) := by
    rw [sum_range_succ', hA'0, mul_zero, add_zero]
    refine sum_congr rfl fun K _ => ?_
    rw [show E + 1 - (K + 1) = E - K by omega, hA K]
  have t1 : ∑ K ∈ range (E + 1 + 1), A K * B (E + 1 - K) * (pY K * F K)
      = ∑ K ∈ range (E + 1), A K * B (E - K + 1) * (pY K * F K) := by
    rw [sum_range_succ, Nat.sub_self, hB0, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun K hK => ?_
    have hK' := mem_range.1 hK
    rw [show E + 1 - K = E - K + 1 by omega]
  have t2 : ∑ K ∈ range (E + 1 + 1), A K * B (E + 1 - K) * (FN K * pX K)
      = ∑ K ∈ range (E + 1), A (K + 1) * B (E - K) * (FN (K + 1) * pX (K + 1)) := by
    rw [sum_range_succ', hA0, zero_mul, zero_mul, add_zero]
    refine sum_congr rfl fun K _ => ?_
    rw [show E + 1 - (K + 1) = E - K by omega]
  have s3 : ∑ K ∈ range (E + 1 + 1), A K * B (E + 1 - K) * (pY K * F K - FN K * pX K)
      = (∑ K ∈ range (E + 1), A K * B (E - K + 1) * (pY K * F K))
        - ∑ K ∈ range (E + 1), A (K + 1) * B (E - K) * (FN (K + 1) * pX (K + 1)) := by
    rw [← t1, ← t2, ← sum_sub_distrib]
    exact sum_congr rfl fun K _ => by ring
  rw [s1, s2, s3, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun K _ => by ring

/-! ### The grid -/

/-- Position of the `(k, K)` coefficient of `P^k v`. -/
def gX (N t : ℤ) (k K : ℕ) : ℚ := (t : ℚ) + k * N - ((K : ℚ) - 1) * ((N : ℚ) - 1)

/-- Position of the `(i, J)` coefficient of `φ P^i`. -/
def gY (N σ t : ℤ) (m i J : ℕ) : ℚ :=
  (t : ℚ) + σ + ((m : ℚ) + 1 - i) * N + ((J : ℚ) - 1) * ((N : ℚ) - 1)

theorem gX_succ (N t : ℤ) (k K : ℕ) : gX N t (k + 1) K = gX N t k K + N := by
  unfold gX; push_cast; ring

theorem gX_succ' (N t : ℤ) (k K : ℕ) : gX N t k (K + 1) + N = gX N t k K + ((1 : ℤ) : ℚ) := by
  unfold gX; push_cast; ring

noncomputable def tau (aa bb : ℕ → ℕ → ℚ) (N t : ℤ) (m E : ℕ) (g : ℚ[X]) : ℚ :=
  ∑ k ∈ range (m + 1), ∑ K ∈ range (E + 1), aa k K * bb (m - k) (E - K) * g.eval (gX N t k K)

structure Grid (p r : ℚ[X]) (N σ t : ℤ) (m : ℕ) (aa bb : ℕ → ℕ → ℚ) : Prop where
  a0 : ∀ k, aa k 0 = 0
  b0 : ∀ i, bb i 0 = 0
  a1 : ∀ k, aa k 1 = cA p N t k
  b1 : ∀ i, bb i 1 = cB p N σ t m i
  ha : ∀ k, k ≤ m → ∀ K, aa (k + 1) (K + 1)
    = p.eval (gX N t k (K + 1)) * aa k (K + 1) + r.eval (gX N t k K) * aa k K
  hb : ∀ i, i ≤ m → ∀ J, bb (i + 1) (J + 1)
    = p.eval (gY N σ t m (i + 1) (J + 1)) * bb i (J + 1)
      + r.eval (gY N σ t m (i + 1) (J + 1)) * bb i J
  az : ∀ K, aa (m + 1) K = 0
  bz : ∀ J, bb (m + 1) J = 0

variable {p r : ℚ[X]} {N σ t : ℤ} {m : ℕ} {aa bb : ℕ → ℕ → ℚ}

theorem tau_zero (E : ℕ) : tau aa bb N t m E 0 = 0 := by simp [tau]

theorem tau_neg (E : ℕ) (g : ℚ[X]) : tau aa bb N t m E (-g) = -tau aa bb N t m E g := by
  simp [tau, sum_neg_distrib]

theorem tau_one (G : Grid p r N σ t m aa bb) (g : ℚ[X]) : tau aa bb N t m 1 g = 0 := by
  unfold tau
  refine sum_eq_zero fun k _ => ?_
  simp [sum_range_succ, G.a0, G.b0]

theorem tau_two (G : Grid p r N σ t m aa bb) (g : ℚ[X]) :
    tau aa bb N t m 2 g = ell p N σ t m g := by
  unfold tau ell cw
  refine sum_congr rfl fun k _ => ?_
  simp [sum_range_succ, G.a0, G.b0, G.a1, G.b1, gX]

/-- The graded form of `τ([P, Z]) = 0`. -/
theorem tau_rec (G : Grid p r N σ t m aa bb) (E0 : ℕ) (f : ℚ[X]) :
    tau aa bb N t m (E0 + 1 + 1) (T p N (σ + E0 * (N - 1)) f)
      + tau aa bb N t m (E0 + 1) (T r 1 (σ + E0 * (N - 1)) f) = 0 := by
  set σ' : ℤ := σ + E0 * (N - 1) with hσ'
  set c : ℕ → ℚ := fun k =>
    ∑ K ∈ range (E0 + 1 + 1 + 1), bb (m + 1 - k) (E0 + 1 + 1 - K) * f.eval (gX N t k K) * aa k K
    with hc
  have hc0 : c 0 = 0 := by
    simp only [hc]
    exact sum_eq_zero fun K _ => by rw [Nat.sub_zero, G.bz]; ring
  have hcm : c (m + 1) = 0 := by
    simp only [hc]
    exact sum_eq_zero fun K _ => by rw [G.az]; ring
  have key : ∀ k ∈ range (m + 1), c k - c (k + 1)
      = (∑ K ∈ range (E0 + 1 + 1 + 1),
          aa k K * bb (m - k) (E0 + 1 + 1 - K) * (T p N σ' f).eval (gX N t k K))
        + ∑ K ∈ range (E0 + 1 + 1),
          aa k K * bb (m - k) (E0 + 1 - K) * (T r 1 σ' f).eval (gX N t k K) := by
    intro k hk
    have hk' : k ≤ m := by have := mem_range.1 hk; omega
    have h := conv_step (E0 + 1) (aa k) (aa (k + 1)) (bb (m - k)) (bb (m - k + 1))
      (fun K => p.eval (gX N t k K)) (fun K => r.eval (gX N t k K))
      (fun K => p.eval (gX N t k K + σ')) (fun K => r.eval (gX N t k K + σ'))
      (fun K => f.eval (gX N t k K)) (fun K => f.eval (gX N t k K + N))
      (G.a0 k) (G.b0 _) (G.a0 _) (G.b0 _) (fun K => G.ha k hk' K)
      (fun K hK => by
        have e : gY N σ t m (m - k + 1) (E0 + 1 - K + 1) = gX N t k K + σ' := by
          unfold gY gX
          rw [hσ']
          push_cast [Nat.cast_sub hk', Nat.cast_sub hK]
          ring
        have := G.hb (m - k) (by omega) (E0 + 1 - K)
        rw [e] at this
        exact this)
    have e1 : c k = ∑ K ∈ range (E0 + 1 + 1 + 1),
        bb (m - k + 1) (E0 + 1 + 1 - K) * f.eval (gX N t k K) * aa k K := by
      simp only [hc]; rw [show m + 1 - k = m - k + 1 by omega]
    have e2 : c (k + 1) = ∑ K ∈ range (E0 + 1 + 1 + 1),
        bb (m - k) (E0 + 1 + 1 - K) * f.eval (gX N t k K + N) * aa (k + 1) K := by
      simp only [hc]; rw [show m + 1 - (k + 1) = m - k by omega]
      exact sum_congr rfl fun K _ => by rw [gX_succ]
    have e3 : ∑ K ∈ range (E0 + 1 + 1 + 1),
          aa k K * bb (m - k) (E0 + 1 + 1 - K) * (T p N σ' f).eval (gX N t k K)
        = ∑ K ∈ range (E0 + 1 + 1 + 1), aa k K * bb (m - k) (E0 + 1 + 1 - K)
            * (p.eval (gX N t k K + σ') * f.eval (gX N t k K)
              - f.eval (gX N t k K + N) * p.eval (gX N t k K)) :=
      sum_congr rfl fun K _ => by rw [eval_T]
    have e4 : ∑ K ∈ range (E0 + 1 + 1),
          aa k K * bb (m - k) (E0 + 1 - K) * (T r 1 σ' f).eval (gX N t k K)
        = ∑ K ∈ range (E0 + 1 + 1), aa k K * bb (m - k) (E0 + 1 - K)
            * (r.eval (gX N t k K + σ') * f.eval (gX N t k K)
              - f.eval (gX N t k (K + 1) + N) * r.eval (gX N t k K)) :=
      sum_congr rfl fun K _ => by rw [eval_T, gX_succ']
    rw [e1, e2, e3, e4]
    exact h
  have hsum := sum_range_sub' c (m + 1)
  unfold tau
  rw [← sum_add_distrib, ← sum_congr rfl key, hsum, hc0, hcm, sub_zero]

/-- §4.6 (e), generic form: if `π_0, …, π_{j-1}` satisfy the recursion, the chain functional
kills `U π_{j-1}`. -/
theorem ell_U_zero (G : Grid p r N σ t m aa bb) (j : ℕ) (hj : 1 ≤ j) (σs : ℕ → ℤ)
    (hσs : ∀ e : ℕ, e ≤ j → σs (j - e) = σ + e * (N - 1)) (π : ℕ → ℚ[X])
    (h0 : T p N (σs 0) (π 0) = 0)
    (hrec : ∀ i, i + 1 < j → T p N (σs (i + 1)) (π (i + 1)) + T r 1 (σs i) (π i) = 0) :
    ell p N σ t m (T r 1 (σs (j - 1)) (π (j - 1))) = 0 := by
  have claim : ∀ n e : ℕ, 1 ≤ e → e ≤ j → j - e = n →
      tau aa bb N t m (e + 1) (T r 1 (σs (j - e)) (π (j - e))) = 0 := by
    intro n
    induction n with
    | zero =>
      intro e _ he2 hn
      have h := tau_rec G e (π (j - e))
      rw [← hσs e he2, hn, h0, tau_zero, zero_add] at h
      rw [hn]; exact h
    | succ n ih =>
      intro e he1 he2 hn
      have h := tau_rec G e (π (j - e))
      rw [← hσs e he2] at h
      have hr := hrec (j - (e + 1)) (by omega)
      rw [show j - (e + 1) + 1 = j - e by omega] at hr
      have hT : T p N (σs (j - e)) (π (j - e))
          = -T r 1 (σs (j - (e + 1))) (π (j - (e + 1))) := eq_neg_of_add_eq_zero_left hr
      rw [hT, tau_neg, ih (e + 1) (by omega) (by omega) (by omega)] at h
      simpa using h
  rw [← tau_two G]
  exact claim (j - 1) 1 le_rfl hj rfl

/-! ### Existence of the grid -/

/-- Backward solution of `c (k+1) = P k * c k + R k` (`k ≤ m`) with `c (m+1) = 0`. -/
noncomputable def backG (m : ℕ) (P R : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => (backG m P R i - R (m - i)) / P (m - i)

noncomputable def backSolve (m : ℕ) (P R : ℕ → ℚ) (k : ℕ) : ℚ := backG m P R (m + 1 - k)

theorem backSolve_top (m : ℕ) (P R : ℕ → ℚ) : backSolve m P R (m + 1) = 0 := by
  simp [backSolve, backG]

theorem backSolve_step (m : ℕ) (P R : ℕ → ℚ) (hP : ∀ k, k ≤ m → P k ≠ 0) (k : ℕ) (hk : k ≤ m) :
    backSolve m P R (k + 1) = P k * backSolve m P R k + R k := by
  unfold backSolve
  rw [show m + 1 - k = (m - k) + 1 by omega, show m + 1 - (k + 1) = m - k by omega, backG,
    show m - (m - k) = k by omega]
  field_simp [hP k hk]
  ring

noncomputable def colA (p r : ℚ[X]) (N t : ℤ) (m : ℕ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | 1 => fun k => cA p N t k
  | K + 2 => backSolve m (fun k => p.eval (gX N t k (K + 2)))
      (fun k => r.eval (gX N t k (K + 1)) * colA p r N t m (K + 1) k)

noncomputable def colB (p r : ℚ[X]) (N σ t : ℤ) (m : ℕ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | 1 => fun i => cB p N σ t m i
  | J + 2 => backSolve m (fun i => p.eval (gY N σ t m (i + 1) (J + 2)))
      (fun i => r.eval (gY N σ t m (i + 1) (J + 2)) * colB p r N σ t m (J + 1) i)

theorem grid_exists (p r : ℚ[X]) (N σ t : ℤ) (m : ℕ) (h0 : p.eval ((t : ℚ) + σ) = 0)
    (hm : p.eval ((t : ℚ) + m * N) = 0)
    (hPa : ∀ K k : ℕ, k ≤ m → p.eval (gX N t k (K + 2)) ≠ 0)
    (hPb : ∀ J i : ℕ, i ≤ m → p.eval (gY N σ t m (i + 1) (J + 2)) ≠ 0) :
    Grid p r N σ t m (fun k K => colA p r N t m K k) (fun i J => colB p r N σ t m J i) where
  a0 _ := rfl
  b0 _ := rfl
  a1 _ := rfl
  b1 _ := rfl
  ha k hk K := by
    cases K with
    | zero =>
      show cA p N t (k + 1) = p.eval (gX N t k (0 + 1)) * cA p N t k + r.eval (gX N t k 0) * 0
      have e : gX N t k (0 + 1) = (t : ℚ) + k * N := by unfold gX; push_cast; ring
      rw [e]; unfold cA
      rw [prod_range_succ]; ring
    | succ K =>
      exact backSolve_step m _ _ (fun k hk => hPa K k hk) k hk
  hb i hi J := by
    cases J with
    | zero =>
      show cB p N σ t m (i + 1) = p.eval (gY N σ t m (i + 1) (0 + 1)) * cB p N σ t m i
        + r.eval (gY N σ t m (i + 1) (0 + 1)) * 0
      have e : gY N σ t m (i + 1) (0 + 1) = (t : ℚ) + σ + ((m : ℚ) - i) * N := by
        unfold gY; push_cast; ring
      rw [e]; unfold cB
      rw [prod_range_succ]; ring
    | succ J =>
      exact backSolve_step m _ _ (fun i hi => hPb J i hi) i hi
  az K := by
    match K with
    | 0 => rfl
    | 1 =>
      show cA p N t (m + 1) = 0
      exact prod_eq_zero (mem_range.2 (Nat.lt_succ_self m)) hm
    | K + 2 => exact backSolve_top m _ _
  bz J := by
    match J with
    | 0 => rfl
    | 1 =>
      show cB p N σ t m (m + 1) = 0
      refine prod_eq_zero (mem_range.2 (Nat.lt_succ_self m)) ?_
      rw [sub_self, zero_mul, add_zero]; exact h0
    | J + 2 => exact backSolve_top m _ _

/-! ### The family -/

/-- §4.6: `ℓ_c(ρ_j) = 0` (stated for `U π_{j-1} = -ρ_j`). -/
theorem ellc_rho {d j k1 k2 m : ℕ} (hc : IsChain d j k1 k2 m) (hj1 : 1 ≤ j) (π : ℕ → ℚ[X])
    (h0 : T (lam d) (NN d) (sig d 0) (π 0) = 0)
    (hrec : ∀ i, i + 1 < j →
      T (lam d) (NN d) (sig d (i + 1)) (π (i + 1)) + T rr 1 (sig d i) (π i) = 0) :
    ellc d j k1 m (T rr 1 (sig d (j - 1)) (π (j - 1))) = 0 := by
  have hN : ((NN d : ℤ) : ℚ) = 2 * d + 2 := by simp [NN]
  have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have hk1 : (k1 : ℚ) ≤ 2 * d := by exact_mod_cast hc.h1
  have hk2 : (0 : ℚ) ≤ k2 := Nat.cast_nonneg k2
  have G := grid_exists (lam d) rr (NN d) (sig d j) (-(k1 : ℤ) - sig d j) m
    (by rw [hc.t_add_sig]; exact lam_root d k1 hc.h1 hc.h1')
    (by rw [hc.t_add_mN]; exact lam_root d k2 hc.h2 hc.h2')
    (fun K k hk => by
      apply lam_ne_zero_of_lt
      have hkm : (k : ℚ) ≤ m := by exact_mod_cast hk
      have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg K
      have ht := hc.t_add_mN
      unfold gX
      rw [hN] at ht ⊢
      push_cast at ht ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hkm) (by linarith : (0 : ℚ) ≤ 2 * d + 2),
        mul_nonneg hK (by linarith : (0 : ℚ) ≤ 2 * d + 1)])
    (fun J i hi => by
      apply lam_ne_zero_of_pos
      have him : (i : ℚ) ≤ m := by exact_mod_cast hi
      have hJ : (0 : ℚ) ≤ J := Nat.cast_nonneg J
      have ht := hc.t_add_sig
      unfold gY
      rw [hN]
      push_cast at ht ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 him) (by linarith : (0 : ℚ) ≤ 2 * d + 2),
        mul_nonneg hJ (by linarith : (0 : ℚ) ≤ 2 * d + 1)])
  refine ell_U_zero G j hj1 (sig d) (fun e he => ?_) π h0 hrec
  simp only [sig, NN]
  push_cast [Nat.cast_sub he]
  ring

end Family

#print axioms Family.tau_rec
#print axioms Family.ell_U_zero
#print axioms Family.grid_exists
#print axioms Family.ellc_rho
