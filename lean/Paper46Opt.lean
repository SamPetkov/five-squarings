import Paper46OptCore
import Paper46Poly

/-!
# The six optimizer coordinates in the interpolation certificate

The public statement starts from the same root cube, contact system, degree
bound and polynomial representation as Paper46Factor.factorization. In the
two integer tests, the smaller numerator goes with the larger denominator,
and the larger numerator with the smaller one. All arithmetic here uses the
exact scaled root intervals, without a floating-point approximation.
-/

namespace Paper46Opt

open Polynomial Paper46Bridge Paper46Scalar Paper46Factor Paper46Bounds Paper46Poly
open Paper46Rows Paper46System Paper46Witness Paper46Origins Paper46OptCore

private theorem certificate_lower (k : Fin 6) :
    intRows baseLower k 0 * (denominator lo * D^k.val) ≤
      2^64 * (D^16 * elem lo k) := by
  fin_cases k <;> decide +kernel

private theorem certificate_upper (k : Fin 6) :
    2^64 * (D^16 * elem hi k) ≤
      intRows baseUpper k 0 * (denominator hi * D^k.val) := by
  fin_cases k <;> decide +kernel

private theorem bound_nonneg (m : Fin 6 → Fin 18 → ℕ) (k : Fin 6) :
    (0 : ℝ) ≤ intRows m k 0 := by
  rw [intRows, Int.cast_natCast]
  exact Nat.cast_nonneg _

private theorem coord_scale (c : ℝ) (p : ℝ[X]) (k : Fin 6) :
    coord (C c * p) k = c * coord p k := by
  rw [coord, coeff_C_mul, coord, mul_left_comm]

/-- Column zero of both tables in Paper46Origins, with all six alternating
signs and the exact common factor 2^64. -/
theorem optimizer {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ)^100))
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0)
    {h : ℝ[X]} (hd : h.natDegree ≤ 16)
    (he : ∀ x, (oddPoly h).eval x = Paper46Rows.value z x)
    (k : Fin 6) :
    (intRows baseLower k 0 : ℝ) ≤ 2 ^ 64 * coord h k ∧
    2 ^ 64 * coord h k ≤ (intRows baseUpper k 0 : ℝ) := by
  obtain ⟨_, c, _, hc, hnorm⟩ := factorization z hz hF h hd he
  have hdpos : (0 : ℝ) < D := by exact_mod_cast D_pos
  obtain ⟨hv, hvlo, hvhi⟩ := Paper46OptCore.normalization hz
  have hscale : c * ((D : ℝ)^16 * ((octic z).eval 1)^2) = (D : ℝ)^16 := by
    rw [mul_left_comm, hnorm, mul_one]
  have hnum := coord_bounds (f := fun i => root z (twice i))
    (hi := hi) D_pos lo_nonneg (fun i => (root_intervals hz i).1)
    (fun i => (root_intervals hz i).2) k
  rw [octic_twice] at hnum
  rw [hc, coord_scale]
  refine rescale (bound_nonneg baseLower k) (bound_nonneg baseUpper k)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 64) (pow_nonneg hdpos.le 16)
    hv (pow_pos hdpos k.val) hscale hvlo hvhi hnum.1 hnum.2 ?_ ?_
  · exact_mod_cast certificate_lower k
  · exact_mod_cast certificate_upper k

end Paper46Opt

#print axioms Paper46Opt.optimizer
