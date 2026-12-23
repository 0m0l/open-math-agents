import OMAReductions.R_erdos_132_R2_H2_R1
import Mathlib

/-!
# erdos-132, step R2.H2.R1.H2: a set with at least `2 k ^ 2 + 2` points has `k` distances

This is Erdős's 1946 counting bound `n - 2 ≤ 2 |D| ^ 2`: with at most `k - 1` distinct
distances a set has at most `2 (k - 1) ^ 2 + 2 < 2 k ^ 2 + 2` points. The reduction file
already proves it as `k_le_dist`, so the step follows by applying that lemma; the extra
hypothesis on the number of distances is not needed.
-/

theorem OMA.solution : OMA.R_erdos_132_R2_H2_R1.H2 := by
  intro k hk A hN _
  exact OMA.R_erdos_132_R2_H2_R1.k_le_dist k hk A hN
