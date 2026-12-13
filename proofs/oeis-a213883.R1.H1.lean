import OMAReductions.R_oeis_a213883_R1
import Mathlib

/-!
# Step `oeis-a213883.R1.H1`: the finite range 1 ≤ n ≤ 6

Witnesses with `k = 1`: `89`, `599`, `8999`, `79999`, `799999`, `4999999` are prime.
-/

theorem OMA.solution : OMA.R_oeis_a213883_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨1, 1, le_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 4, le_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 1, le_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 2, le_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 2, le_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, 5, le_rfl, by norm_num, by norm_num⟩
