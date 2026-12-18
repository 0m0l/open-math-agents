import OMAReductions.R_oeis_a099501_R1
import Mathlib

-- Step oeis-a099501.R1.H1: explicit sets for 1 <= n <= 30 (found by exhaustive search).

theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨{2}, by simp, by simp, by simp, 1, by simp⟩
  · exact ⟨{8}, by simp, by simp, by simp, 2, by simp⟩
  · exact ⟨{10, 12, 15}, by simp, by decide, by simp, 30, by simp⟩
  · exact ⟨{18}, by simp, by simp, by simp, 3, by simp⟩
  · exact ⟨{32}, by simp, by simp, by simp, 4, by simp⟩
  · exact ⟨{40, 45}, by simp, by decide, by simp, 30, by simp⟩
  · exact ⟨{50}, by simp, by simp, by simp, 5, by simp⟩
  · exact ⟨{72}, by simp, by simp, by simp, 6, by simp⟩
  · exact ⟨{98}, by simp, by simp, by simp, 7, by simp⟩
  · exact ⟨{104, 117}, by simp, by decide, by simp, 78, by simp⟩
  · exact ⟨{128}, by simp, by simp, by simp, 8, by simp⟩
  · exact ⟨{162}, by simp, by simp, by simp, 9, by simp⟩
  · exact ⟨{171, 180, 190}, by simp, by decide, by simp, 1710, by simp⟩
  · exact ⟨{200}, by simp, by simp, by simp, 10, by simp⟩
  · exact ⟨{242}, by simp, by simp, by simp, 11, by simp⟩
  · exact ⟨{288}, by simp, by simp, by simp, 12, by simp⟩
  · exact ⟨{294, 300}, by simp, by decide, by simp, 210, by simp⟩
  · exact ⟨{338}, by simp, by simp, by simp, 13, by simp⟩
  · exact ⟨{392}, by simp, by simp, by simp, 14, by simp⟩
  · exact ⟨{406, 420, 435}, by simp, by decide, by simp, 6090, by simp⟩
  · exact ⟨{450}, by simp, by simp, by simp, 15, by simp⟩
  · exact ⟨{512}, by simp, by simp, by simp, 16, by simp⟩
  · exact ⟨{539, 550}, by simp, by decide, by simp, 385, by simp⟩
  · exact ⟨{578}, by simp, by simp, by simp, 17, by simp⟩
  · exact ⟨{648}, by simp, by simp, by simp, 18, by simp⟩
  · exact ⟨{722}, by simp, by simp, by simp, 19, by simp⟩
  · exact ⟨{735, 750}, by simp, by decide, by simp, 525, by simp⟩
  · exact ⟨{800}, by simp, by simp, by simp, 20, by simp⟩
  · exact ⟨{882}, by simp, by simp, by simp, 21, by simp⟩
  · exact ⟨{931, 950}, by simp, by decide, by simp, 665, by simp⟩
