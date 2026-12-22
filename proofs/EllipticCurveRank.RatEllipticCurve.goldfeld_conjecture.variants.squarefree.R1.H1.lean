import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_squarefree_R1
import Mathlib

namespace GoldfeldSquarefreeR1H1

open Filter

private theorem solve_H1 :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_squarefree_R1.H1 := by
  intro hcore E r hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hcore E r hr k
  refine ⟨N, fun H hH => ?_⟩
  set c : ℕ := ({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d ∧ E.twistRank d = r}).ncard
  set d : ℕ := ({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d}).ncard
  have hint := hN H hH
  have hreal : ((k : ℝ) + 1) * |2 * (c : ℝ) - (d : ℝ)| < 2 * (d : ℝ) := by
    have h1 : ((((k : ℤ) + 1) * |2 * (c : ℤ) - 1 * (d : ℤ)| : ℤ) : ℝ) <
        ((2 * (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at h1
    simpa [one_mul] using h1
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have hnn : 0 ≤ ((k : ℝ) + 1) * |2 * (c : ℝ) - (d : ℝ)| := by positivity
    linarith
  rw [Real.dist_eq]
  have heq : (c : ℝ) / (d : ℝ) - 1 / 2 = (2 * (c : ℝ) - (d : ℝ)) / (2 * (d : ℝ)) := by
    field_simp [hd_pos.ne']
  rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (d : ℝ))]
  have hdiv_lt : |2 * (c : ℝ) - (d : ℝ)| / (2 * (d : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (d : ℝ)) hk1_pos]
    linarith
  linarith

end GoldfeldSquarefreeR1H1

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_squarefree_R1.H1 :=
  GoldfeldSquarefreeR1H1.solve_H1
