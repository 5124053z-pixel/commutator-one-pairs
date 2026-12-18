import AiryFamily.FamTelescope
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# §4.1 of PROOF_FAMILY_ja.md: `T_j` is injective and raises the degree by exactly `2d - 1`

Coordinates: the polynomial variable is `φ = θ - (d-1)/2`, so that all roots are integers:
`bet d = ∏_{k<d} (φ + k)`, `lam d = bet(φ + d + 1) bet(φ)`, `rr = 1/2 - φ`,
`P = u^N lam(φ) + u rr(φ)` with `N = 2d + 2`, and `sig d j = (d+1)(2d-1) - j(2d+1)`.
-/

open Polynomial

namespace Family

/-! ### Shifts -/

theorem sh_eq_taylor (c : ℤ) (f : ℚ[X]) : sh c f = taylor (c : ℚ) f := by
  simp [sh, taylor_apply]

@[simp] theorem sh_add (c : ℤ) (f g : ℚ[X]) : sh c (f + g) = sh c f + sh c g := by simp [sh]
@[simp] theorem sh_sub (c : ℤ) (f g : ℚ[X]) : sh c (f - g) = sh c f - sh c g := by simp [sh]
@[simp] theorem sh_mul (c : ℤ) (f g : ℚ[X]) : sh c (f * g) = sh c f * sh c g := by simp [sh]
@[simp] theorem sh_neg (c : ℤ) (f : ℚ[X]) : sh c (-f) = -sh c f := by simp [sh]
@[simp] theorem sh_C (c : ℤ) (a : ℚ) : sh c (C a) = C a := by simp [sh]
@[simp] theorem sh_zero' (c : ℤ) : sh c 0 = 0 := by simp [sh]
@[simp] theorem sh_X (c : ℤ) : sh c X = X + C (c : ℚ) := by simp [sh]

@[simp] theorem eval_sh (c : ℤ) (f : ℚ[X]) (x : ℚ) : (sh c f).eval x = f.eval (x + c) := by
  simp [sh, eval_comp]

theorem natDegree_sh (c : ℤ) (f : ℚ[X]) : natDegree (sh c f) = natDegree f := by
  rw [sh_eq_taylor, natDegree_taylor]

theorem coeff_sh_top (c : ℤ) (p : ℚ[X]) (n : ℕ) (hp : natDegree p ≤ n) :
    (sh c p).coeff n = p.coeff n := by
  have hd : natDegree (hasseDeriv n p) < 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le p n) (by omega)
  rw [sh_eq_taylor, taylor_coeff, eval_eq_sum_range' hd]
  simp [hasseDeriv_coeff]

theorem coeff_sh_second (c : ℤ) (p : ℚ[X]) (n : ℕ) (hp : natDegree p ≤ n + 1) :
    (sh c p).coeff n = p.coeff n + ((n : ℚ) + 1) * c * p.coeff (n + 1) := by
  have hd : natDegree (hasseDeriv n p) < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le p n) (by omega)
  rw [sh_eq_taylor, taylor_coeff, eval_eq_sum_range' hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add, pow_zero,
    mul_one, pow_one, Nat.choose_self, Nat.cast_one, one_mul]
  rw [show 1 + n = n + 1 by omega, Nat.choose_succ_self_right]
  push_cast
  ring

theorem natDegree_sh_sub_le (c : ℤ) (p : ℚ[X]) (n : ℕ) (hp : natDegree p ≤ n + 1) :
    natDegree (sh c p - p) ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_sub]
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_sh]; omega),
      coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  · have : k = n + 1 := by omega
    subst this
    rw [coeff_sh_top c p _ hp, sub_self]

theorem coeff_sh_sub (c : ℤ) (p : ℚ[X]) (n : ℕ) (hp : natDegree p ≤ n + 1) :
    (sh c p - p).coeff n = ((n : ℚ) + 1) * c * p.coeff (n + 1) := by
  rw [coeff_sub, coeff_sh_second c p n hp]; ring

theorem sh_sub_eq_zero (c : ℤ) (p : ℚ[X]) (hp : natDegree p ≤ 0) : sh c p - p = 0 := by
  rw [eq_C_of_natDegree_le_zero hp]; simp

/-! ### The operator `T` -/

theorem T_sub (p : ℚ[X]) (M s : ℤ) (f g : ℚ[X]) : T p M s (f - g) = T p M s f - T p M s g := by
  simp only [T, sh_sub]; ring

theorem T_add (p : ℚ[X]) (M s : ℤ) (f g : ℚ[X]) : T p M s (f + g) = T p M s f + T p M s g := by
  simp only [T, sh_add]; ring

theorem T_neg (p : ℚ[X]) (M s : ℤ) (f : ℚ[X]) : T p M s (-f) = -T p M s f := by
  simp only [T, sh_neg]; ring

theorem T_C_mul (p : ℚ[X]) (M s : ℤ) (a : ℚ) (f : ℚ[X]) : T p M s (C a * f) = C a * T p M s f := by
  simp only [T, sh_mul, sh_C]; ring

theorem T_zero (p : ℚ[X]) (M s : ℤ) : T p M s 0 = 0 := by simp [T]

theorem eval_T (p : ℚ[X]) (M s : ℤ) (f : ℚ[X]) (x : ℚ) :
    (T p M s f).eval x = p.eval (x + s) * f.eval x - f.eval (x + M) * p.eval x := by
  simp [T]

/-- Degree and top coefficient of `T p M s f`: if `deg p ≤ D + 1` and `deg f ≤ e` then
`deg (T f) ≤ D + e`, with coefficient `((D+1) s - e M) p_{D+1} f_e`. -/
theorem T_coeff (p f : ℚ[X]) (M s : ℤ) (D e : ℕ) (hp : natDegree p ≤ D + 1)
    (hf : natDegree f ≤ e) :
    natDegree (T p M s f) ≤ D + e ∧
      (T p M s f).coeff (D + e) = (((D : ℚ) + 1) * s - e * M) * p.coeff (D + 1) * f.coeff e := by
  have hT : T p M s f = (sh s p - p) * f - (sh M f - f) * p := by simp only [T]; ring
  have h1 := natDegree_sh_sub_le s p D hp
  have h1c := coeff_sh_sub s p D hp
  cases e with
  | zero =>
    rw [hT, sh_sub_eq_zero M f hf, zero_mul, sub_zero]
    refine ⟨natDegree_mul_le_of_le h1 hf, ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h1 hf, h1c]; simp
  | succ e =>
    have h2 := natDegree_sh_sub_le M f e hf
    have h2c := coeff_sh_sub M f e hf
    have ha : natDegree ((sh s p - p) * f) ≤ D + (e + 1) := natDegree_mul_le_of_le h1 hf
    have hb : natDegree ((sh M f - f) * p) ≤ D + (e + 1) := by
      have := natDegree_mul_le_of_le h2 hp
      omega
    rw [hT]
    refine ⟨(natDegree_sub_le _ _).trans (max_le ha hb), ?_⟩
    rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le h1 hf, h1c,
      show D + (e + 1) = e + (D + 1) by omega, coeff_mul_add_eq_of_natDegree_le h2 hp, h2c]
    push_cast; ring

/-- Injectivity of `T` when the top coefficient factor never vanishes. -/
theorem T_inj (p : ℚ[X]) (M s : ℤ) (D : ℕ) (hp : natDegree p ≤ D + 1) (hlc : p.coeff (D + 1) ≠ 0)
    (hns : ∀ e : ℕ, ((D : ℚ) + 1) * s - e * M ≠ 0) {f : ℚ[X]} (h : T p M s f = 0) : f = 0 := by
  by_contra hf
  have h2 := (T_coeff p f M s D f.natDegree hp le_rfl).2
  rw [h, coeff_zero] at h2
  have h3 : f.coeff f.natDegree ≠ 0 := by simpa using hf
  exact (mul_ne_zero (mul_ne_zero (hns _) hlc) h3) h2.symm

/-! ### The family -/

/-- `β(φ) = ∏_{k<d} (φ + k)`. -/
noncomputable def bet (d : ℕ) : ℚ[X] := ∏ k ∈ Finset.range d, (X + C (k : ℚ))

/-- `λ(φ) = β(φ + d + 1) β(φ)`. -/
noncomputable def lam (d : ℕ) : ℚ[X] := sh (d + 1) (bet d) * bet d

/-- `r(φ) = 1/2 - φ`. -/
noncomputable def rr : ℚ[X] := C (1 / 2) - X

def NN (d : ℕ) : ℤ := 2 * d + 2

def sig (d j : ℕ) : ℤ := (d + 1) * (2 * d - 1) - j * (2 * d + 1)

theorem sig_succ (d j : ℕ) : sig d (j + 1) + NN d = sig d j + 1 := by
  simp only [sig, NN]; push_cast; ring

theorem bet_monic (d : ℕ) : (bet d).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_add_C _

theorem natDegree_bet (d : ℕ) : natDegree (bet d) = d := by
  rw [bet, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _,
    Finset.sum_congr rfl fun k _ => natDegree_X_add_C ((k : ℕ) : ℚ)]
  simp

theorem lam_monic (d : ℕ) : (lam d).Monic := by
  unfold lam sh
  exact ((bet_monic d).comp_X_add_C _).mul (bet_monic d)

theorem natDegree_lam (d : ℕ) : natDegree (lam d) = 2 * d := by
  have h1 : (sh (d + 1) (bet d)).Monic := by unfold sh; exact (bet_monic d).comp_X_add_C _
  rw [lam, h1.natDegree_mul (bet_monic d), natDegree_sh, natDegree_bet]; ring

theorem natDegree_rr : natDegree rr ≤ 0 + 1 := by
  unfold rr
  exact (natDegree_sub_le _ _).trans (by simp)

theorem coeff_rr_one : rr.coeff 1 = -1 := by simp [rr]

/-- The top-coefficient factor of `T_j` never vanishes for `1 ≤ j ≤ d`. -/
theorem sig_ns (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d + 1) (e : ℕ) :
    (((2 * d + 1 : ℕ) : ℚ) + 1) * (sig (d + 1) j) - e * (NN (d + 1)) ≠ 0 := by
  intro h
  have h' : ((2 * d + 1 : ℕ) + 1 : ℤ) * sig (d + 1) j - e * NN (d + 1) = 0 := by exact_mod_cast h
  simp only [sig, NN] at h'
  push_cast at h'
  have hz2 : 2 * (j : ℤ) = 2 * ((d + 2) * (j - e + (d + 1) * (2 * d + 1 - 2 * j))) := by
    linear_combination (-1 : ℤ) * h'
  have hz : (j : ℤ) = (d + 2) * (j - e + (d + 1) * (2 * d + 1 - 2 * j)) := by linarith
  have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hjd' : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjd
  have hd0 : (0 : ℤ) ≤ d := by positivity
  generalize (j : ℤ) - e + (d + 1) * (2 * d + 1 - 2 * j) = z at hz
  rcases le_or_gt z 0 with hz0 | hz0
  · nlinarith
  · nlinarith

/-- §4.1: `T_j` is injective on polynomials for `1 ≤ j ≤ d`. -/
theorem Tj_inj (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) {f : ℚ[X]}
    (h : T (lam d) (NN d) (sig d j) f = 0) : f = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hp : natDegree (lam (d + 1)) ≤ (2 * d + 1) + 1 := by rw [natDegree_lam]; omega
  have hlc : (lam (d + 1)).coeff ((2 * d + 1) + 1) ≠ 0 := by
    have := (lam_monic (d + 1)).coeff_natDegree
    rw [natDegree_lam] at this
    rw [show 2 * d + 1 + 1 = 2 * (d + 1) by ring, this]; exact one_ne_zero
  exact T_inj _ _ _ (2 * d + 1) hp hlc (sig_ns d j hj1 hjd) h

/-- §4.1: `T_j` raises the degree by exactly `2d - 1`, with top coefficient factor
`2dσ_j - (2d+2)e`. -/
theorem Tj_coeff (d j e : ℕ) (f : ℚ[X]) (hf : natDegree f ≤ e) :
    natDegree (T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) j) f) ≤ 2 * d + 1 + e ∧
      (T (lam (d + 1)) (NN (d + 1)) (sig (d + 1) j) f).coeff (2 * d + 1 + e)
        = ((2 * (d + 1) : ℚ) * sig (d + 1) j - e * NN (d + 1)) * f.coeff e := by
  have hp : natDegree (lam (d + 1)) ≤ (2 * d + 1) + 1 := by rw [natDegree_lam]; omega
  have hlc : (lam (d + 1)).coeff ((2 * d + 1) + 1) = 1 := by
    have := (lam_monic (d + 1)).coeff_natDegree
    rw [natDegree_lam] at this
    rw [show 2 * d + 1 + 1 = 2 * (d + 1) by ring, this]
  obtain ⟨h1, h2⟩ := T_coeff (lam (d + 1)) f (NN (d + 1)) (sig (d + 1) j) (2 * d + 1) e hp hf
  refine ⟨h1, ?_⟩
  rw [h2, hlc]; push_cast; ring

/-- Degree and top coefficient of `U_σ f = T rr 1 σ f`. -/
theorem U_coeff (s : ℤ) (e : ℕ) (f : ℚ[X]) (hf : natDegree f ≤ e) :
    natDegree (T rr 1 s f) ≤ e ∧ (T rr 1 s f).coeff e = ((e : ℚ) - s) * f.coeff e := by
  obtain ⟨h1, h2⟩ := T_coeff rr f 1 s 0 e natDegree_rr hf
  rw [zero_add] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, coeff_rr_one]; push_cast; ring

end Family

#print axioms Family.Tj_inj
#print axioms Family.Tj_coeff
