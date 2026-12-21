import OMAReductions.R_oeis_a068704_R1
import Mathlib

-- Step oeis-a068704.R1.H1: for 1 <= n <= 10 a witness k with powerConcat n k prime.
-- Credit: @crapimge

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n hn1 hn10
  interval_cases n
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨2, by norm_num, by decide⟩
  · exact ⟨1, by norm_num, by decide⟩
