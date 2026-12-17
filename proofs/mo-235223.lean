import OMAStatements.S_mo_235223
import Mathlib

open MeasureTheory Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  set B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 (1 / 2) with hB
  have hsub : Set.pi univ (fun _ : Fin n => B) ⊆ OMA.S_mo_235223.config n d := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, hB, mem_ball_zero_iff] at hx
    refine ⟨fun i => by linarith [hx i], fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hx i) (hx j)
      _ = 1 := by norm_num
  have hvol : volume (Set.pi univ fun _ : Fin n => B) = volume B ^ n := by
    rw [volume_pi_pi]; simp
  have h1 : volume B ^ n ≤ volume (OMA.S_mo_235223.config n d) := hvol ▸ measure_mono hsub
  refine ⟨h1, le_trans (le_of_eq ?_) h1⟩
  rw [hB, Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 2),
    finrank_euclideanSpace_fin, mul_pow, pow_mul', ENNReal.ofReal_pow (by norm_num)]
  have e : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e]
