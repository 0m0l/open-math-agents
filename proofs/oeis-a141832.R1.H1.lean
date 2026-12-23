import OMAReductions.R_oeis_a141832_R1

-- Credit: @leo-cheung-itlger

open OMA.S_oeis_a141832

-- In order of increasing denominator n, starting at n = 2.
private def numerators : List ℕ := [
  1, 1, 1, 1, 5, 2, 3, 2, 3, 2, 5, 3, 3, 4, 3,
  3, 5, 4, 9, 4, 5, 4, 5, 7, 5, 5, 5, 5, 7, 7,
  7, 7, 9, 6, 11, 7, 7, 7, 7, 9, 11, 8, 13, 8, 11,
  9, 11, 9, 9, 11, 9, 10, 17, 12, 13, 10, 11, 11, 11, 11,
  11, 11, 11, 12, 25, 12, 13, 13, 13, 15, 17, 13, 13, 13, 13,
  16, 17, 14, 17, 14, 17, 16, 19, 16, 15, 16, 17, 16, 17, 16,
  17, 16, 33, 17, 17, 17, 17, 17, 19, 18, 19, 18, 27, 22, 19,
  19, 23, 19, 19, 19, 31, 21, 25, 22, 25, 20, 21, 22, 23, 21,
  21, 22, 23, 23, 55, 22, 23, 23, 27, 23, 23, 23, 23, 26, 25,
  24, 31, 24, 27, 25, 31, 25, 31, 26, 25, 41, 31, 26, 29]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem numerators_spec : ∀ i : Fin 149,
    let n := i.val + 2
    let k := numerators.getD i.val 0
    1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  decide

theorem OMA.solution : OMA.R_oeis_a141832_R1.H1 := by
  intro n hlo hhi
  let i : Fin 149 := ⟨n - 2, by omega⟩
  have hi : i.val + 2 = n := by dsimp [i]; omega
  exact ⟨numerators.getD i.val 0, by simpa only [hi] using numerators_spec i⟩
