import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Core identity for deformations of `g`

The identity of `GenCore` with the derivative `g'` replaced by an arbitrary second function `gam`
of `U` (the direction of the deformation of `g`).  `g1` is the derivative of `g`, `gam1` the
derivative of `gam`, and `e, e1, e2` behave like a function of `U` and its first two derivatives
with `e = 2 gam - 2 U e1` (so `2 U e2 = 2 gam1 - 3 e1`).  With `W = c g`, `W' = c gam` and
`T = 2 U + c + 2 W^2` we get `T (e W) + 2 (W W' + W' W) = Y T`.
`GenCore.core` is the case `gam = g1`.
-/

namespace GenG

variable {B : Type*} [Ring B]

theorem core_deform (U z c g g1 gam gam1 e e1 e2 : B)
    (hzc : z * c = 1) (hcz : c * z = 1)
    (hUz : U * z = z * U + 1)
    (hgz : g * z = z * g + g1) (hgamz : gam * z = z * gam + gam1)
    (hez : e * z = z * e + e1) (he1z : e1 * z = z * e1 + e2)
    (hgU : g * U = U * g) (heU : e * U = U * e) (he1U : e1 * U = U * e1)
    (hggam : g * gam = gam * g) (he1g : e1 * g = g * e1) (hge : g * e = e * g)
    (hA : e = 2 * gam - 2 * U * e1) (hA' : 2 * U * e2 = 2 * gam1 - 3 * e1) :
    (2 * U + c + 2 * ((c * g) * (c * g))) * (e * (c * g))
        + 2 * ((c * g) * (c * gam) + (c * gam) * (c * g))
      = (e * (c * g) + (c * g) * c * e1 + c * e1 * (c * g))
          * (2 * U + c + 2 * ((c * g) * (c * g))) := by
  have c1 : c * g = g * c + c * g1 * c := by
    linear_combination (norm := noncomm_ring) c * hgz * c - c * g * hzc + hcz * g * c
  have c2 : c * gam = gam * c + c * gam1 * c := by
    linear_combination (norm := noncomm_ring) c * hgamz * c - c * gam * hzc + hcz * gam * c
  have c3 : c * e = e * c + c * e1 * c := by
    linear_combination (norm := noncomm_ring) c * hez * c - c * e * hzc + hcz * e * c
  have c4 : c * e1 = e1 * c + c * e2 * c := by
    linear_combination (norm := noncomm_ring) c * he1z * c - c * e1 * hzc + hcz * e1 * c
  have c5 : c * U = U * c + c * c := by
    linear_combination (norm := noncomm_ring) c * hUz * c - c * U * hzc + hcz * U * c
  have hUc : U * c = c * U - c * c := by
    linear_combination (norm := noncomm_ring) (-1 : B) * c5
  have hUg : U * g = g * U := hgU.symm
  have R1 : e1 * c * g * U = U * e1 * c * g + e1 * c * c * g := by
    linear_combination (norm := noncomm_ring) e1 * c * hgU + e1 * c5 * g + he1U * c * g
  have R2 : g * c * e1 * U = U * g * c * e1 + g * c * c * e1 := by
    linear_combination (norm := noncomm_ring) g * c * he1U + g * c5 * e1 + hgU * c * e1
  have R3 : g * c * gam - gam * c * g = (g * c * gam1 - gam * c * g1) * c := by
    linear_combination (norm := noncomm_ring) g * c2 - gam * c1 + hggam * c
  have R4 : e1 * c * g - g * c * e1 = (e1 * c * g1 - g * c * e2) * c := by
    linear_combination (norm := noncomm_ring) e1 * c1 - g * c4 + he1g * c
  have R5 : 2 * U * g * c * e2 * c = g * c * (2 * gam1 - 3 * e1) * c - 2 * g * c * c * e2 * c := by
    linear_combination (norm := noncomm_ring)
      2 * hUg * c * e2 * c + 2 * g * hUc * e2 * c + g * c * hA' * c
  have R6 : g * c * c * e1 = g * c * e1 * c + g * c * c * e2 * c := by
    linear_combination (norm := noncomm_ring) g * c * c4
  have R7 : c * c * g - c * g * c - c * c * g1 * c = 0 := by
    linear_combination (norm := noncomm_ring) c * c1
  have hS : 3 * e1 * c * c * g - 2 * e * c * g + e * c * g1 * c - e1 * c * c * g1 * c
      - 2 * g * c * e1 * U - g * c * e1 * c - 2 * e1 * c * g * U - e1 * c * g * c
      + 2 * g * c * gam + 2 * gam * c * g = 0 := by
    linear_combination (norm := noncomm_ring)
      hA * (-2 * c * g + c * g1 * c) - 2 * R1 - 2 * R2 + 2 * U * R4 + 2 * R3 - R5 - 2 * R6
        + e1 * R7
  have La : (c * g) * e = e * (c * g) + c * e1 * (c * g) := by
    linear_combination (norm := noncomm_ring) c * hge + c3 * g
  have Lb : (c * g) * (c * g) * e - e * ((c * g) * (c * g))
      = (c * g) * c * e1 * (c * g) + c * e1 * ((c * g) * (c * g)) := by
    linear_combination (norm := noncomm_ring) (c * g) * La + La * (c * g)
  linear_combination (norm := noncomm_ring)
    c * hS + c3 * (2 * c * g - c * g1 * c) + 2 * Lb * (c * g)
      - 2 * heU * c * g + 2 * e * hUc * g + 2 * e * c * hUg + c3 * c * g + e * c * c1

end GenG
