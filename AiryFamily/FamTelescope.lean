import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# The family (2d, d(2d-1)): "Lemma ⇒ Theorem" (PROOF_FAMILY_ja.md §1.4, §1.5, §3)

Abstract setting: a `ℚ`-algebra `A`, a unit `u` and an element `θ` with `θ u = u (θ + 1)`
(model: `A = D(G_m)`, `u = X`, `θ = X d/dX`).  Monomials `m s f = u^s f(θ)`.

`telescope`: if polynomials `π 0, …, π d` satisfy the recursion (1.2), then
`[P, Σ_{j ≤ d} m (σ j) (π j)] = m (σ d + 1) (U (σ d) (π d))`.
-/

open Polynomial

namespace Family

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- `f(t) ↦ f(t + c)`. -/
noncomputable def sh (c : ℤ) (f : ℚ[X]) : ℚ[X] := f.comp (X + C (c : ℚ))

theorem pow_mul_comm' {a b x : A} (h : a * x = x * b) (n : ℕ) : a ^ n * x = x * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

theorem aeval_mul_comm' {a b x : A} (h : a * x = x * b) (f : ℚ[X]) :
    aeval a f * x = x * aeval b f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial]
    rw [mul_assoc, pow_mul_comm' h, ← mul_assoc, Algebra.commutes c x, mul_assoc]

/-- The commutation hypothesis and its consequences. -/
structure Rel (u : Aˣ) (θ : A) : Prop where
  comm : θ * (u : A) = u * (θ + 1)

variable {u : Aˣ} {θ : A}

theorem Rel.nat (h : Rel u θ) (n : ℕ) : θ * ((u ^ n : Aˣ) : A) = (u ^ n : Aˣ) * (θ + (n : A)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n : A) * (u : A) = u * (n : A) := (Nat.cast_commute n (u : A)).eq
    rw [pow_succ, Units.val_mul, ← mul_assoc, ih, mul_assoc, add_mul, h.comm, hc]
    push_cast
    noncomm_ring

theorem Rel.int (h : Rel u θ) (s : ℤ) : θ * ((u ^ s : Aˣ) : A) = (u ^ s : Aˣ) * (θ + (s : A)) := by
  obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
  · simpa using h.nat n
  · have h1 := h.nat n
    have hc : ((n : A)) * ((u ^ n : Aˣ) : A) = (u ^ n : Aˣ) * (n : A) := (Nat.cast_commute n _).eq
    have h2 : (θ - (n : A)) * ((u ^ n : Aˣ) : A) = (u ^ n : Aˣ) * θ := by
      rw [sub_mul, h1, hc]; noncomm_ring
    rw [zpow_neg, zpow_natCast]
    have h3 : θ * (((u ^ n)⁻¹ : Aˣ) : A) = ((u ^ n)⁻¹ : Aˣ) * (θ - (n : A)) :=
      calc θ * (((u ^ n)⁻¹ : Aˣ) : A)
          = ((u ^ n)⁻¹ : Aˣ) * (((u ^ n : Aˣ) : A) * θ) * ((u ^ n)⁻¹ : Aˣ) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u ^ n)⁻¹ : Aˣ) * ((θ - (n : A)) * ((u ^ n : Aˣ) : A)) * ((u ^ n)⁻¹ : Aˣ) := by rw [h2]
        _ = ((u ^ n)⁻¹ : Aˣ) * (θ - (n : A)) := by
            rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rw [h3]; push_cast; noncomm_ring

/-- The monomial `u^s f(θ)`. -/
noncomputable def m (u : Aˣ) (θ : A) (s : ℤ) (f : ℚ[X]) : A := ((u ^ s : Aˣ) : A) * aeval θ f

theorem aeval_sh (θ : A) (s : ℤ) (f : ℚ[X]) : aeval θ (sh s f) = aeval (θ + (s : A)) f := by
  simp [sh, aeval_comp]

theorem m_mul (h : Rel u θ) (s t : ℤ) (f g : ℚ[X]) :
    m u θ s f * m u θ t g = m u θ (s + t) (sh t f * g) := by
  unfold m
  rw [mul_assoc, ← mul_assoc (aeval θ f), aeval_mul_comm' (h.int t) f, zpow_add, Units.val_mul,
    map_mul, aeval_sh]
  noncomm_ring

theorem m_add (s : ℤ) (f g : ℚ[X]) : m u θ s (f + g) = m u θ s f + m u θ s g := by
  simp [m, mul_add]

theorem m_sub (s : ℤ) (f g : ℚ[X]) : m u θ s (f - g) = m u θ s f - m u θ s g := by
  simp [m, mul_sub]

theorem m_zero (s : ℤ) : m u θ s 0 = 0 := by simp [m]

/-- `[u^N λ(θ), u^s f(θ)] = u^{s+N} T_s(f)(θ)`. -/
noncomputable def T (lam : ℚ[X]) (N s : ℤ) (f : ℚ[X]) : ℚ[X] := sh s lam * f - sh N f * lam

theorem comm_m (h : Rel u θ) (N s : ℤ) (lam f : ℚ[X]) :
    m u θ N lam * m u θ s f - m u θ s f * m u θ N lam = m u θ (s + N) (T lam N s f) := by
  rw [m_mul h, m_mul h, T, m_sub, add_comm N s]

/-- Telescoping identity (★) of §1.5, for `P = u^N λ(θ) + u r(θ)` and `Q_k = Σ_{j ≤ k} u^{σ j} π_j(θ)`. -/
theorem telescope (h : Rel u θ) (lam r : ℚ[X]) (N : ℤ) (σ : ℕ → ℤ) (π : ℕ → ℚ[X]) (d : ℕ)
    (hσ : ∀ j < d, σ (j + 1) + N = σ j + 1)
    (h0 : T lam N (σ 0) (π 0) = 0)
    (hrec : ∀ j < d, T lam N (σ (j + 1)) (π (j + 1)) + T r 1 (σ j) (π j) = 0) :
    (m u θ N lam + m u θ 1 r) * (∑ j ∈ Finset.range (d + 1), m u θ (σ j) (π j))
      - (∑ j ∈ Finset.range (d + 1), m u θ (σ j) (π j)) * (m u θ N lam + m u θ 1 r)
      = m u θ (σ d + 1) (T r 1 (σ d) (π d)) := by
  induction d with
  | zero =>
    have e1 := comm_m h N (σ 0) lam (π 0)
    have e2 := comm_m h 1 (σ 0) r (π 0)
    rw [h0, m_zero] at e1
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [← e2]
    have : (m u θ N lam + m u θ 1 r) * m u θ (σ 0) (π 0) - m u θ (σ 0) (π 0) * (m u θ N lam + m u θ 1 r)
        = (m u θ N lam * m u θ (σ 0) (π 0) - m u θ (σ 0) (π 0) * m u θ N lam)
          + (m u θ 1 r * m u θ (σ 0) (π 0) - m u θ (σ 0) (π 0) * m u θ 1 r) := by noncomm_ring
    rw [this, e1, zero_add]
  | succ d ih =>
    have ih' := ih (fun j hj => hσ j (Nat.lt_succ_of_lt hj)) (fun j hj => hrec j (Nat.lt_succ_of_lt hj))
    have e1 := comm_m h N (σ (d + 1)) lam (π (d + 1))
    have e2 := comm_m h 1 (σ (d + 1)) r (π (d + 1))
    have hs := hσ d (Nat.lt_succ_self d)
    have hr := hrec d (Nat.lt_succ_self d)
    have e3 : m u θ (σ (d + 1) + N) (T lam N (σ (d + 1)) (π (d + 1)))
        + m u θ (σ d + 1) (T r 1 (σ d) (π d)) = 0 := by
      rw [hs, ← m_add, hr, m_zero]
    rw [Finset.sum_range_succ]
    have : ∀ S x : A, (m u θ N lam + m u θ 1 r) * (S + x) - (S + x) * (m u θ N lam + m u θ 1 r)
        = ((m u θ N lam + m u θ 1 r) * S - S * (m u θ N lam + m u θ 1 r))
          + (m u θ N lam * x - x * m u θ N lam) + (m u θ 1 r * x - x * m u θ 1 r) := by
      intro S x; noncomm_ring
    rw [this, ih', e1, e2, add_comm (m u θ (σ d + 1) _), e3, zero_add]

end Family

#print axioms Family.telescope
