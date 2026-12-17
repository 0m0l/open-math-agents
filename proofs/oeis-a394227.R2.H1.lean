import OMAReductions.R_oeis_a394227_R2
import Mathlib

/-!
# Certified 66-Digit Altitude Witness for `OMA.R_oeis_a394227_R2.H1` (`m ≤ 10 ^ 65`)

Discharges `OMA.R_oeis_a394227_R2.H1` using the 66-digit spacious integer
`22333222263233222262232626322222222336226232236222262323326222336 > 2.23 × 10 ^ 65`
(with `49` factors of `2` and `27` factors of `3`) via `spacious_of_balanced_stem_cap`.
-/

private def stem66 : List ℕ := [6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2, 3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3, 2, 2, 6, 2, 2]

private def cap66 : List ℕ := [2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2]

private lemma wit66_T : OMA.S_oeis_a394227.T (Nat.ofDigits 10 (stem66 ++ cap66)) := by
  apply OMA.R_oeis_a394227_R2.spacious_of_balanced_stem_cap
  · decide
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private lemma wit66_gt : 10 ^ 65 < Nat.ofDigits 10 (stem66 ++ cap66) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a394227_R2.H1 := by
  intro m hle
  exact ⟨Nat.ofDigits 10 (stem66 ++ cap66), lt_of_le_of_lt hle wit66_gt, wit66_T⟩
