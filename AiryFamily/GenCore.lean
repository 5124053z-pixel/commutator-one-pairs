import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Core identity

A purely ring-theoretic identity.  `z` is invertible with inverse `c`, `U z = z U + 1`,
`g, g1, g2` and `h, h1, h2` behave like a function of `U` and its first two derivatives
(`a z = z a + a'`), and `h = 2 g1 - 2 U h1` (so `2 U h2 = 2 g2 - 3 h1`).
With `W = c g` and `T = 2 U + c + 2 W^2` we get `T (h W) + 2 (W W1 + W1 W) = Y T`.
-/

namespace GenG

variable {B : Type*} [Ring B]

theorem core (U z c g g1 g2 h h1 h2 : B)
    (hzc : z * c = 1) (hcz : c * z = 1)
    (hUz : U * z = z * U + 1)
    (hgz : g * z = z * g + g1) (hg1z : g1 * z = z * g1 + g2)
    (hhz : h * z = z * h + h1) (hh1z : h1 * z = z * h1 + h2)
    (hgU : g * U = U * g) (hhU : h * U = U * h) (hh1U : h1 * U = U * h1)
    (hgg1 : g * g1 = g1 * g) (hh1g : h1 * g = g * h1) (hgh : g * h = h * g)
    (hA : h = 2 * g1 - 2 * U * h1) (hA' : 2 * U * h2 = 2 * g2 - 3 * h1) :
    (2 * U + c + 2 * ((c * g) * (c * g))) * (h * (c * g))
        + 2 * ((c * g) * (c * g1) + (c * g1) * (c * g))
      = (h * (c * g) + (c * g) * c * h1 + c * h1 * (c * g))
          * (2 * U + c + 2 * ((c * g) * (c * g))) := by
  -- conjugated commutation rules
  have c1 : c * g = g * c + c * g1 * c := by
    linear_combination (norm := noncomm_ring) c * hgz * c - c * g * hzc + hcz * g * c
  have c2 : c * g1 = g1 * c + c * g2 * c := by
    linear_combination (norm := noncomm_ring) c * hg1z * c - c * g1 * hzc + hcz * g1 * c
  have c3 : c * h = h * c + c * h1 * c := by
    linear_combination (norm := noncomm_ring) c * hhz * c - c * h * hzc + hcz * h * c
  have c4 : c * h1 = h1 * c + c * h2 * c := by
    linear_combination (norm := noncomm_ring) c * hh1z * c - c * h1 * hzc + hcz * h1 * c
  have c5 : c * U = U * c + c * c := by
    linear_combination (norm := noncomm_ring) c * hUz * c - c * U * hzc + hcz * U * c
  have hUc : U * c = c * U - c * c := by
    linear_combination (norm := noncomm_ring) (-1 : B) * c5
  have hUg : U * g = g * U := hgU.symm
  -- small steps
  have R1 : h1 * c * g * U = U * h1 * c * g + h1 * c * c * g := by
    linear_combination (norm := noncomm_ring) h1 * c * hgU + h1 * c5 * g + hh1U * c * g
  have R2 : g * c * h1 * U = U * g * c * h1 + g * c * c * h1 := by
    linear_combination (norm := noncomm_ring) g * c * hh1U + g * c5 * h1 + hgU * c * h1
  have R3 : g * c * g1 - g1 * c * g = (g * c * g2 - g1 * c * g1) * c := by
    linear_combination (norm := noncomm_ring) g * c2 - g1 * c1 + hgg1 * c
  have R4 : h1 * c * g - g * c * h1 = (h1 * c * g1 - g * c * h2) * c := by
    linear_combination (norm := noncomm_ring) h1 * c1 - g * c4 + hh1g * c
  have R5 : 2 * U * g * c * h2 * c = g * c * (2 * g2 - 3 * h1) * c - 2 * g * c * c * h2 * c := by
    linear_combination (norm := noncomm_ring)
      2 * hUg * c * h2 * c + 2 * g * hUc * h2 * c + g * c * hA' * c
  have R6 : g * c * c * h1 = g * c * h1 * c + g * c * c * h2 * c := by
    linear_combination (norm := noncomm_ring) g * c * c4
  have R7 : c * c * g - c * g * c - c * c * g1 * c = 0 := by
    linear_combination (norm := noncomm_ring) c * c1
  have hS : 3 * h1 * c * c * g - 2 * h * c * g + h * c * g1 * c - h1 * c * c * g1 * c
      - 2 * g * c * h1 * U - g * c * h1 * c - 2 * h1 * c * g * U - h1 * c * g * c
      + 2 * g * c * g1 + 2 * g1 * c * g = 0 := by
    linear_combination (norm := noncomm_ring)
      hA * (-2 * c * g + c * g1 * c) - 2 * R1 - 2 * R2 + 2 * U * R4 + 2 * R3 - R5 - 2 * R6
        + h1 * R7
  have La : (c * g) * h = h * (c * g) + c * h1 * (c * g) := by
    linear_combination (norm := noncomm_ring) c * hgh + c3 * g
  have Lb : (c * g) * (c * g) * h - h * ((c * g) * (c * g))
      = (c * g) * c * h1 * (c * g) + c * h1 * ((c * g) * (c * g)) := by
    linear_combination (norm := noncomm_ring) (c * g) * La + La * (c * g)
  linear_combination (norm := noncomm_ring)
    c * hS + c3 * (2 * c * g - c * g1 * c) + 2 * Lb * (c * g)
      - 2 * hhU * c * g + 2 * h * hUc * g + 2 * h * c * hUg + c3 * c * g + h * c * c1

end GenG
