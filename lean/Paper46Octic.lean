import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A monic octic as a quartic square plus a cubic

The coefficients in degrees seven down to four determine those of the
quartic in that order. Each step divides by two, regardless of the octic.
-/

namespace Paper46Octic

open Polynomial

/-- Match the five leading coefficients of a monic octic by a square.
The four remaining coefficients need no sign or nonvanishing assumptions. -/
theorem monic_octic_decomposition (W : ℝ[X]) (hW : W.Monic) (hd : W.natDegree = 8) :
    ∃ a b c d e f g h : ℝ,
      W = (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ^ 2 +
          (C e * X ^ 3 + C f * X ^ 2 + C g * X + C h) := by
  let a := W.coeff 7 / 2
  let b := (W.coeff 6 - a ^ 2) / 2
  let c := (W.coeff 5 - 2 * a * b) / 2
  let d := (W.coeff 4 - 2 * a * c - b ^ 2) / 2
  have h7 : W.coeff 7 = 2 * a := by unfold a; ring
  have h6 : W.coeff 6 = 2 * b + a ^ 2 := by unfold b; ring
  have h5 : W.coeff 5 = 2 * c + 2 * a * b := by unfold c; ring
  have h4 : W.coeff 4 = 2 * d + 2 * a * c + b ^ 2 := by unfold d; ring
  refine ⟨a, b, c, d, W.coeff 3 - 2 * a * d - 2 * b * c,
    W.coeff 2 - 2 * b * d - c ^ 2, W.coeff 1 - 2 * c * d, W.coeff 0 - d ^ 2, ?_⟩
  have he := hW.as_sum
  rw [hd] at he
  norm_num [Finset.sum_range_succ] at he
  rw [h7, h6, h5, h4] at he
  refine he.trans ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

end Paper46Octic

#print axioms Paper46Octic.monic_octic_decomposition
