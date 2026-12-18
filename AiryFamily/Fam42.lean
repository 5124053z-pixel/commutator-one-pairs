import AiryFamily.Fam41
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite

/-!
# §4.2 of PROOF_FAMILY_ja.md: parity

`refl c f (φ) = f(c - φ)`.  In the `φ` coordinate: `λ(-2d - φ) = λ(φ)`, `r(1 - φ) = -r(φ)`, hence
`T_σ ι_c = -ι_{c-N} T_σ` and `U_σ ι_c = ι_{c-1} U_σ` for `c = 2 - σ`.
Instead of the uniqueness of the square root (paper), the parity of `π_j` is obtained from the
injectivity of `T_j` (§4.1): `parity_solution`.
-/

open Polynomial Finset

namespace Family

/-- `f(φ) ↦ f(c - φ)`. -/
noncomputable def refl (c : ℤ) (f : ℚ[X]) : ℚ[X] := f.comp (C (c : ℚ) - X)

@[simp] theorem eval_refl (c : ℤ) (f : ℚ[X]) (x : ℚ) :
    (refl c f).eval x = f.eval ((c : ℚ) - x) := by simp [refl, eval_comp]

@[simp] theorem refl_add (c : ℤ) (f g : ℚ[X]) : refl c (f + g) = refl c f + refl c g := by
  simp [refl]
@[simp] theorem refl_sub (c : ℤ) (f g : ℚ[X]) : refl c (f - g) = refl c f - refl c g := by
  simp [refl]
@[simp] theorem refl_mul (c : ℤ) (f g : ℚ[X]) : refl c (f * g) = refl c f * refl c g := by
  simp [refl]
@[simp] theorem refl_neg (c : ℤ) (f : ℚ[X]) : refl c (-f) = -refl c f := by simp [refl]
@[simp] theorem refl_C (c : ℤ) (a : ℚ) : refl c (C a) = C a := by simp [refl]

/-! ### Symmetries of `β`, `λ`, `r` -/

theorem eval_bet (d : ℕ) (x : ℚ) : (bet d).eval x = ∏ k ∈ range d, (x + k) := by
  simp [bet, eval_prod]

theorem bet_symm (d : ℕ) (x : ℚ) : (bet d).eval (1 - d - x) = (-1) ^ d * (bet d).eval x := by
  rw [eval_bet, eval_bet]
  calc ∏ k ∈ range d, (1 - (d : ℚ) - x + k)
      = ∏ k ∈ range d, ((-1) * (fun j : ℕ => x + (j : ℚ)) (d - 1 - k)) := by
        refine prod_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        show (1 : ℚ) - d - x + k = (-1) * (x + ((d - 1 - k : ℕ) : ℚ))
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
    _ = (-1) ^ d * ∏ k ∈ range d, (fun j : ℕ => x + (j : ℚ)) (d - 1 - k) := by
        rw [prod_mul_distrib, prod_const, card_range]
    _ = (-1) ^ d * ∏ k ∈ range d, (x + k) :=
        congrArg _ (Finset.prod_range_reflect (fun j : ℕ => x + (j : ℚ)) d)

theorem eval_lam (d : ℕ) (x : ℚ) :
    (lam d).eval x = (bet d).eval (x + (d + 1)) * (bet d).eval x := by
  simp [lam]

theorem lam_symm (d : ℕ) (x : ℚ) : (lam d).eval (-(2 * d) - x) = (lam d).eval x := by
  rw [eval_lam, eval_lam]
  have h1 := bet_symm d (x + (d + 1))
  have h2 := bet_symm d x
  have hs : ((-1 : ℚ) ^ d) * ((-1) ^ d) = 1 := by rw [← mul_pow]; simp
  rw [show (-(2 * (d : ℚ)) - x + (d + 1)) = 1 - d - x by ring,
    show (-(2 * (d : ℚ)) - x) = 1 - d - (x + (d + 1)) by ring, h1, h2]
  linear_combination ((bet d).eval x * (bet d).eval (x + (d + 1))) * hs

theorem eval_rr (x : ℚ) : rr.eval x = 1 / 2 - x := by simp [rr]

theorem rr_symm (x : ℚ) : rr.eval (1 - x) = (-1) * rr.eval x := by
  rw [eval_rr, eval_rr]; ring

/-! ### `T` and reflections -/

/-- If `p(A - x) = ε p(x)` with `ε² = 1`, then `T_s ι_c = -ε ι_{c-M} T_s` for `c = A + M - s`. -/
theorem T_refl (p : ℚ[X]) (A : ℚ) (ε : ℚ) (hε : ε * ε = 1)
    (hp : ∀ x, p.eval (A - x) = ε * p.eval x) (M s c : ℤ) (hc : (c : ℚ) = A + M - s)
    (f : ℚ[X]) : T p M s (refl c f) = C (-ε) * refl (c - M) (T p M s f) := by
  apply Polynomial.funext
  intro x
  simp only [eval_T, eval_refl, eval_mul, eval_C]
  have a1 : (((c - M : ℤ) : ℚ) - x) + (s : ℚ) = A - x := by push_cast; rw [hc]; ring
  have a2 : ((c - M : ℤ) : ℚ) - x = A - (x + s) := by push_cast; rw [hc]; ring
  have a3 : (((c - M : ℤ) : ℚ) - x) + (M : ℚ) = (c : ℚ) - x := by push_cast; ring
  have a4 : (c : ℚ) - (x + M) = ((c - M : ℤ) : ℚ) - x := by push_cast; ring
  rw [a1, a3, a4, hp x, a2, hp (x + s)]
  linear_combination
    (-(p.eval (x + s) * f.eval ((c : ℚ) - x) - f.eval (A - (x + s)) * p.eval x)) * hε

theorem Tlam_refl (d : ℕ) (s : ℤ) (f : ℚ[X]) :
    T (lam d) (NN d) s (refl (2 - s) f) = -refl (2 - s - NN d) (T (lam d) (NN d) s f) := by
  have h := T_refl (lam d) (-(2 * d)) 1 (by norm_num) (fun x => by rw [lam_symm, one_mul])
    (NN d) s (2 - s) (by simp only [NN]; push_cast; ring) f
  rw [h]; simp

theorem U_refl (s : ℤ) (f : ℚ[X]) :
    T rr 1 s (refl (2 - s) f) = refl (2 - s - 1) (T rr 1 s f) := by
  have h := T_refl rr 1 (-1) (by norm_num) (fun x => rr_symm x) 1 s (2 - s)
    (by push_cast; ring) f
  rw [h]; simp

/-- Parity passes from `π_{j-1}` to `ρ_j = -U π_{j-1}`. -/
theorem U_parity (s : ℤ) (ε : ℚ) (f : ℚ[X]) (hf : refl (2 - s) f = C ε * f) :
    refl (2 - s - 1) (T rr 1 s f) = C ε * T rr 1 s f := by
  rw [← U_refl, hf, T_C_mul]

/-- Parity passes from `ρ_j` to the polynomial solution of `T_j π_j = ρ_j` (by injectivity). -/
theorem parity_solution (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) (ε : ℚ) (f ρ : ℚ[X])
    (hT : T (lam d) (NN d) (sig d j) f = ρ)
    (hρ : refl (2 - sig d j - NN d) ρ = C ε * ρ) :
    refl (2 - sig d j) f = C (-ε) * f := by
  have h0 : T (lam d) (NN d) (sig d j) (refl (2 - sig d j) f - C (-ε) * f) = 0 := by
    rw [T_sub, Tlam_refl, T_C_mul, hT, hρ]; simp
  exact sub_eq_zero.1 (Tj_inj d j hj1 hjd h0)

/-! ### `π_0 = ∏_{k<n} β(φ + k(d+1))`, `n = 2d - 1` -/

noncomputable def pi0 (d : ℕ) : ℚ[X] := ∏ k ∈ range (2 * d - 1), sh (k * (d + 1)) (bet d)

theorem eval_pi0 (d : ℕ) (x : ℚ) :
    (pi0 d).eval x = ∏ k ∈ range (2 * d - 1), (bet d).eval (x + k * (d + 1)) := by
  simp [pi0, eval_prod]

theorem sig_zero_cast (d : ℕ) : ((sig (d + 1) 0 : ℤ) : ℚ) = ((2 * d + 1 : ℕ) : ℚ) * (d + 2) := by
  simp only [sig]; push_cast; ring

/-- `[L², L^n] = 0`. -/
theorem T_pi0 (d : ℕ) (hd : 1 ≤ d) : T (lam d) (NN d) (sig d 0) (pi0 d) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  apply Polynomial.funext
  intro x
  rw [eval_T, eval_zero, eval_pi0, eval_pi0, eval_lam, eval_lam,
    show 2 * (d + 1) - 1 = 2 * d + 1 by omega, sig_zero_cast]
  set G : ℕ → ℚ := fun k => (bet (d + 1)).eval (x + (k : ℚ) * (d + 2)) with hG
  have b1 : (bet (d + 1)).eval (x + ((2 * d + 1 : ℕ) : ℚ) * (d + 2) + (((d + 1 : ℕ) : ℚ) + 1))
      = G (2 * d + 1 + 1) := by
    simp only [hG]; congr 1; push_cast; ring
  have b2 : (bet (d + 1)).eval (x + ((2 * d + 1 : ℕ) : ℚ) * (d + 2)) = G (2 * d + 1) := rfl
  have b3 : ∀ k : ℕ, (bet (d + 1)).eval (x + ((NN (d + 1) : ℤ) : ℚ) + (k : ℚ) * (((d + 1 : ℕ) : ℚ) + 1))
      = G (k + 1 + 1) := by
    intro k; simp only [hG, NN]; congr 1; push_cast; ring
  have b4 : ∀ k : ℕ, (bet (d + 1)).eval (x + (k : ℚ) * (((d + 1 : ℕ) : ℚ) + 1)) = G k := by
    intro k; simp only [hG]; congr 1; push_cast; ring
  have b5 : (bet (d + 1)).eval (x + (((d + 1 : ℕ) : ℚ) + 1)) = G (0 + 1) := by
    simp only [hG]; congr 1; push_cast; ring
  have b6 : (bet (d + 1)).eval x = G 0 := by simp only [hG]; congr 1; push_cast; ring
  rw [b1, b2, prod_congr rfl fun k _ => b3 k, prod_congr rfl fun k _ => b4 k, b5, b6]
  have h1 : ∏ k ∈ range (2 * d + 1 + 1 + 1), G k
      = (∏ k ∈ range (2 * d + 1), G k) * G (2 * d + 1) * G (2 * d + 1 + 1) := by
    rw [prod_range_succ, prod_range_succ]
  have h2 : ∏ k ∈ range (2 * d + 1 + 1 + 1), G k
      = (∏ k ∈ range (2 * d + 1), G (k + 1 + 1)) * G (0 + 1) * G 0 := by
    rw [prod_range_succ', prod_range_succ']
  linear_combination (-1 : ℚ) * h1 + h2

/-- Parity of `π_0` about `c_0 = 2 - σ_0`. -/
theorem pi0_refl (d : ℕ) (hd : 1 ≤ d) : refl (2 - sig d 0) (pi0 d) = C ((-1) ^ d) * pi0 d := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  apply Polynomial.funext
  intro x
  rw [eval_refl, eval_mul, eval_C, eval_pi0, eval_pi0, show 2 * (d + 1) - 1 = 2 * d + 1 by omega]
  have hpow : (((-1 : ℚ) ^ (d + 1)) ^ (2 * d + 1)) = (-1) ^ (d + 1) := by
    rw [← pow_mul]
    have : Odd ((d + 1) * (2 * d + 1)) ↔ Odd (d + 1) := by
      rw [Nat.odd_mul]; simp
    rcases Nat.even_or_odd (d + 1) with h | h
    · rw [h.neg_one_pow, Even.neg_one_pow (by exact h.mul_right _)]
    · rw [h.neg_one_pow, Odd.neg_one_pow (this.2 h)]
  calc ∏ k ∈ range (2 * d + 1),
        (bet (d + 1)).eval (((2 - sig (d + 1) 0 : ℤ) : ℚ) - x + (k : ℚ) * (((d + 1 : ℕ) : ℚ) + 1))
      = ∏ k ∈ range (2 * d + 1), ((-1) ^ (d + 1) *
          (fun j : ℕ => (bet (d + 1)).eval (x + (j : ℚ) * (((d + 1 : ℕ) : ℚ) + 1)))
            (2 * d + 1 - 1 - k)) := by
        refine prod_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        show _ = (-1) ^ (d + 1) *
          (bet (d + 1)).eval (x + ((2 * d + 1 - 1 - k : ℕ) : ℚ) * (((d + 1 : ℕ) : ℚ) + 1))
        rw [← bet_symm]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast [sig]; ring
    _ = (-1) ^ (d + 1) * ∏ k ∈ range (2 * d + 1),
          (bet (d + 1)).eval (x + (k : ℚ) * (((d + 1 : ℕ) : ℚ) + 1)) := by
        rw [prod_mul_distrib, prod_const, card_range, hpow]
        exact congrArg _ (Finset.prod_range_reflect
          (fun j : ℕ => (bet (d + 1)).eval (x + (j : ℚ) * (((d + 1 : ℕ) : ℚ) + 1))) (2 * d + 1))

end Family

#print axioms Family.parity_solution
#print axioms Family.T_pi0
#print axioms Family.pi0_refl
#print axioms Family.U_parity
