import OMAReductions.R_oeis_a099501_R1
import Mathlib

-- Step oeis-a099501.R1.H1: explicit sets for 1 <= n <= 30 (found by exhaustive search).

theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨{2}, by decide, by decide, by decide, 1, by decide⟩
  · exact ⟨{8}, by decide, by decide, by decide, 2, by decide⟩
  · exact ⟨{10, 12, 15}, by decide, by decide, by decide, 30, by decide⟩
  · exact ⟨{18}, by decide, by decide, by decide, 3, by decide⟩
  · exact ⟨{32}, by decide, by decide, by decide, 4, by decide⟩
  · exact ⟨{40, 45}, by decide, by decide, by decide, 30, by decide⟩
  · exact ⟨{50}, by decide, by decide, by decide, 5, by decide⟩
  · exact ⟨{72}, by decide, by decide, by decide, 6, by decide⟩
  · exact ⟨{98}, by decide, by decide, by decide, 7, by decide⟩
  · exact ⟨{104, 117}, by decide, by decide, by decide, 78, by decide⟩
  · exact ⟨{128}, by decide, by decide, by decide, 8, by decide⟩
  · exact ⟨{162}, by decide, by decide, by decide, 9, by decide⟩
  · exact ⟨{171, 180, 190}, by decide, by decide, by decide, 1710, by decide⟩
  · exact ⟨{200}, by decide, by decide, by decide, 10, by decide⟩
  · exact ⟨{242}, by decide, by decide, by decide, 11, by decide⟩
  · exact ⟨{288}, by decide, by decide, by decide, 12, by decide⟩
  · exact ⟨{294, 300}, by decide, by decide, by decide, 210, by decide⟩
  · exact ⟨{338}, by decide, by decide, by decide, 13, by decide⟩
  · exact ⟨{392}, by decide, by decide, by decide, 14, by decide⟩
  · exact ⟨{406, 420, 435}, by decide, by decide, by decide, 6090, by decide⟩
  · exact ⟨{450}, by decide, by decide, by decide, 15, by decide⟩
  · exact ⟨{512}, by decide, by decide, by decide, 16, by decide⟩
  · exact ⟨{539, 550}, by decide, by decide, by decide, 385, by decide⟩
  · exact ⟨{578}, by decide, by decide, by decide, 17, by decide⟩
  · exact ⟨{648}, by decide, by decide, by decide, 18, by decide⟩
  · exact ⟨{722}, by decide, by decide, by decide, 19, by decide⟩
  · exact ⟨{735, 750}, by decide, by decide, by decide, 525, by decide⟩
  · exact ⟨{800}, by decide, by decide, by decide, 20, by decide⟩
  · exact ⟨{882}, by decide, by decide, by decide, 21, by decide⟩
  · exact ⟨{931, 950}, by decide, by decide, by decide, 665, by decide⟩
