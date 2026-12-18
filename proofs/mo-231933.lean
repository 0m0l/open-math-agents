import OMAStatements.S_mo_231933
import Mathlib

/-!
Direct computation: 6 / (m (m+1)) is positive, at most 1 for m ≥ 2, strictly
decreasing in m, and tends to 0 since m (m+1) ≥ m tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · norm_num [OMA.S_mo_231933.charge]
  · have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    simp only [OMA.S_mo_231933.charge]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    · exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)) 1
    · exact sub_lt_self 1 (by positivity)
  · have hg : Filter.Tendsto (fun m : ℕ => (m:ℝ) * ((m:ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun m => by
        have : (0:ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith) tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (6:ℝ))).div_atTop hg)
    rw [sub_zero] at h
    exact h
