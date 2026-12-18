import AiryFamily.GenMain
import AiryFamily.FamModel

/-!
# A concrete model for the general-`g` theorem

`A = End_ℚ(ℚ(X))`, `z` = multiplication by `X`, `c` = multiplication by `X⁻¹`, `D = d/dX`
(written as `X⁻¹ · (X d/dX)`, with the derivation `X d/dX` of `FamModel`).
The hypotheses of `GenG.main` hold, so for every `g ∈ ℚ[X]` the explicit operators `P`, `Q`
on `ℚ(X)` satisfy `[P, Q] = 1`.
-/

namespace GenG.Model

abbrev KK := RatFunc ℚ

/-- multiplication by `X` -/
noncomputable def zOp : Module.End ℚ KK := LinearMap.mulLeft ℚ (RatFunc.X : KK)

/-- multiplication by `X⁻¹` -/
noncomputable def cOp : Module.End ℚ KK := LinearMap.mulLeft ℚ (RatFunc.X : KK)⁻¹

/-- `d/dX = X⁻¹ · (X d/dX)` -/
noncomputable def DOp : Module.End ℚ KK := cOp * (AiryModel.D : KK →ₗ[ℚ] KK)

theorem zc : zOp * cOp = 1 := by
  ext f
  simp [zOp, cOp, AiryModel.X_ne_zero]

theorem cz : cOp * zOp = 1 := by
  ext f
  simp [zOp, cOp, AiryModel.X_ne_zero]

theorem Dz : DOp * zOp = zOp * DOp + 1 := by
  ext f
  have hX : (RatFunc.X : KK) ≠ 0 := AiryModel.X_ne_zero
  simp only [DOp, zOp, cOp, mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.add_apply,
    one_apply_eq_self, Derivation.coeFn_coe, Derivation.leibniz, AiryModel.D_X, smul_eq_mul]
  field_simp

/-- For every polynomial `g` over `ℚ`, the operators `P`, `Q` on `ℚ(X)` satisfy `[P, Q] = 1`. -/
theorem pair (g : Polynomial ℚ) :
    Pop DOp cOp g * Qop DOp zOp cOp g - Qop DOp zOp cOp g * Pop DOp cOp g = 1 :=
  main DOp zOp cOp g zc cz Dz

end GenG.Model

#print axioms GenG.Model.pair
