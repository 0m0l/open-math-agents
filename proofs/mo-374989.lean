import OMAStatements.S_mo_374989
import Mathlib
open Real

theorem OMA.solution : type_of% @OMA.S_mo_374989.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_id x).neg.add ((hasDerivAt_sin x).const_mul 2)
  · intro x y
    rw [show (-1 + 2 * cos x) - (-1 + 2 * cos y) = 2 * (cos x - cos y) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := lipschitzWith_cos.dist_le_mul x y
    simp only [dist_eq, NNReal.coe_one, one_mul] at h
    linarith
  · rw [sin_zero, sin_pi, sin_pi_div_two]
    linarith
  · rintro ⟨x, hx, hmin⟩
    have h := hmin (x + 5) (by linarith)
    linarith [neg_one_le_sin x, sin_le_one (x + 5)]
