import AiryFamily.Fam47
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.LinearMap.End

/-!
# A concrete model: differential operators on `ℚ(X)`

`A = End_ℚ(ℚ(X))`, `u` = multiplication by `X`, `φ = X d/dX - c`.  Then `φ u = u (φ + 1)`, so the
main theorem applies: the explicit operators `P`, `Q` satisfy `[P, Q] = κ_d ≠ 0` as endomorphisms
of `ℚ(X)`.  (The model of the derivation is the one of `lean615/Sigma615All.lean`.)
-/

open Polynomial TrivSqZeroExt

namespace AiryModel

abbrev K := RatFunc ℚ
abbrev E := TrivSqZeroExt K K

noncomputable def c : K := RatFunc.X

noncomputable def φ : ℚ[X] →ₐ[ℚ] E := aeval (inl RatFunc.X + inr c)

theorem fst_φ (p : ℚ[X]) : (φ p).fst = algebraMap ℚ[X] K p := by
  have h : (fstHom ℚ K K).comp φ = IsScalarTower.toAlgHom ℚ ℚ[X] K := by
    apply Polynomial.algHom_ext
    simp [φ, RatFunc.algebraMap_X]
  exact congrArg (fun g : ℚ[X] →ₐ[ℚ] K => g p) h

theorem φ_unit (y : nonZeroDivisors ℚ[X]) : IsUnit (φ.toRingHom y) := by
  rw [isUnit_iff_isUnit_fst]
  change IsUnit (φ y).fst
  rw [fst_φ, isUnit_iff_ne_zero]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2)

noncomputable def L : K →+* E := IsLocalization.lift (M := nonZeroDivisors ℚ[X]) φ_unit

theorem fst_L (f : K) : (L f).fst = f := by
  have h : ((fstHom ℚ K K).toRingHom.comp L) = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [L, IsLocalization.lift_eq]
    exact fst_φ p
  exact congrArg (fun g : K →+* K => g f) h

theorem L_rat (q : ℚ) : (L (q : K)).snd = 0 := by
  have hd : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have h1 : (q : K) * ((q.den : ℕ) : K) = ((q.num : ℤ) : K) := by
    rw [Rat.cast_def]; field_simp
  have h2 := congrArg (fun z => (L z).snd) h1
  simp only [map_mul, snd_mul, map_natCast, map_intCast, snd_natCast, snd_intCast, fst_L,
    smul_zero, zero_add] at h2
  have h3 : (L (q : K)).snd * ((q.den : ℕ) : K) = 0 := by
    rw [← h2]
    simp [MulOpposite.smul_eq_mul_unop, fst_natCast]
  exact (mul_eq_zero.1 h3).resolve_right hd

noncomputable def D : Derivation ℚ K K where
  toFun f := (L f).snd
  map_add' a b := by simp
  map_smul' q a := by
    simp only [Rat.smul_def, map_mul, snd_mul, fst_L, L_rat, RingHom.id_apply]
    simp [smul_eq_mul]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, fst_L, smul_eq_mul]
    simp [MulOpposite.smul_eq_mul_unop, mul_comm]

theorem D_X : D RatFunc.X = RatFunc.X := by
  change (L RatFunc.X).snd = _
  rw [← RatFunc.algebraMap_X, L, IsLocalization.lift_eq]
  change (φ X).snd = _
  simp [φ, c]

theorem X_ne_zero : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero

end AiryModel

namespace Family

open Polynomial Finset

abbrev KK := RatFunc ℚ

/-- Multiplication by `X`, as a unit of `End_ℚ(ℚ(X))`. -/
noncomputable def uX : (Module.End ℚ KK)ˣ where
  val := LinearMap.mulLeft ℚ (RatFunc.X : KK)
  inv := LinearMap.mulLeft ℚ (RatFunc.X : KK)⁻¹
  val_inv := by
    ext f
    simp [AiryModel.X_ne_zero]
  inv_val := by
    ext f
    simp [AiryModel.X_ne_zero]

/-- `φ = X d/dX - c`. -/
noncomputable def phiOp (c : ℚ) : Module.End ℚ KK :=
  (AiryModel.D : KK →ₗ[ℚ] KK) - c • (1 : Module.End ℚ KK)

theorem rel_model (c : ℚ) : Rel uX (phiOp c) := by
  refine ⟨?_⟩
  ext f
  simp only [uX, phiOp, Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Derivation.coeFn_coe,
    Derivation.leibniz, AiryModel.D_X, smul_eq_mul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm]
  simp only [mul_sub, mul_add, mul_smul_comm]
  ring

/-- The family, realized by differential operators on `ℚ(X)`: for every `d ≥ 1`,
`[P, Q] = κ_d ≠ 0` in `End_ℚ(ℚ(X))`, with `u = X`, `φ = X d/dX - (d-1)/2`. -/
theorem family_model (d : ℕ) (hd : 1 ≤ d) :
    ∃ π : ℕ → ℚ[X], natDegree (π 0) = d * (2 * d - 1) ∧ Ad d d ≠ 0 ∧
      (m uX (phiOp (((d : ℚ) - 1) / 2)) (NN d) (lam d) + m uX (phiOp (((d : ℚ) - 1) / 2)) 1 rr)
          * (∑ j ∈ range (d + 1), m uX (phiOp (((d : ℚ) - 1) / 2)) (sig d j) (π j))
        - (∑ j ∈ range (d + 1), m uX (phiOp (((d : ℚ) - 1) / 2)) (sig d j) (π j))
          * (m uX (phiOp (((d : ℚ) - 1) / 2)) (NN d) (lam d)
            + m uX (phiOp (((d : ℚ) - 1) / 2)) 1 rr)
        = algebraMap ℚ (Module.End ℚ KK) (Ad d d) := by
  obtain ⟨π, h1, h2, h3⟩ := family_commutator.{0} d hd
  exact ⟨π, h1, h2, h3 _ uX _ (rel_model _)⟩

theorem Ad_two : Ad 2 2 = 3 / 8 := by norm_num [Ad]
theorem Ad_three : Ad 3 3 = -5 / 16 := by norm_num [Ad]

end Family

#print axioms Family.family_model
