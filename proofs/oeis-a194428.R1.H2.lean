import OMAReductions.R_oeis_a194428_R1
import Mathlib

-- Step oeis-a194428.R1.H2: hypothesis H2 of reduction oeis-a194428.R1
-- Credit: @AuraFamerCode
-- The window 1..9 is eventually periodic: 1, 2, 3, 6, 9 lie on the 5-cycle
-- 1-6-2-9-3-1; 4 reaches 6 at step 2; 5 and 7 lie on the 16-cycle
-- 7-30-10-42-14-57-19-78-26-105-35-141-47-189-63-21-7; and 8 reaches 21.

theorem OMA.solution : OMA.R_oeis_a194428_R1.H2 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 5, by omega, by decide⟩
  · exact ⟨0, 5, by omega, by decide⟩
  · exact ⟨0, 5, by omega, by decide⟩
  · exact ⟨2, 7, by omega, by decide⟩
  · exact ⟨1, 17, by omega, by decide⟩
  · exact ⟨0, 5, by omega, by decide⟩
  · exact ⟨0, 16, by omega, by decide⟩
  · exact ⟨6, 22, by omega, by decide⟩
  · exact ⟨0, 5, by omega, by decide⟩
