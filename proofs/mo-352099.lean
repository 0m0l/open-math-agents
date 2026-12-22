import OMAStatements.S_mo_352099
import Mathlib

/-!
The radii i + 1 are positive. If two circles coincide, the point (r i, 0) lies on both,
so (i + 1)^2 = (j + 1)^2 with positive bases, hence i = j. The last part is dist_self.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n
  dsimp only
  refine ⟨fun i => by positivity, fun i j h => ?_, fun i j => by rw [dist_self, zero_div]⟩
  have hm : ((i.val : ℝ) + 1, (0 : ℝ)) ∈
      (fun i : Fin n => {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2}) i := by
    simp
  rw [h] at hm
  have hm2 : ((i.val : ℝ) + 1) ^ 2 + (0 : ℝ) ^ 2 = ((j.val : ℝ) + 1) ^ 2 := hm
  rw [zero_pow two_ne_zero, add_zero, pow_left_inj₀ (by positivity) (by positivity) two_ne_zero]
    at hm2
  apply Fin.ext
  exact_mod_cast add_right_cancel hm2
