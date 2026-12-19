import OMAReductions.R_oeis_a350034_R1

open OMA.S_oeis_a350034 in
private theorem chk : ∀ n < 101, 1 ≤ n →
    a^[([0, 0, 1, 1, 2, 11, 1, 3, 3, 2, 12, 7, 2, 9, 4, 12, 4, 6, 2, 6, 13, 4, 8, 16, 3, 6, 10, 3, 5, 13, 12, 12, 5, 8, 7, 12, 2, 14, 7, 10, 14, 9, 4, 4, 9, 13, 17, 21, 4, 11, 7, 7, 11, 19, 3, 19, 6, 7, 14, 18, 13, 9, 13, 5, 6, 13, 8, 8, 8, 17, 13, 20, 3, 11, 15, 7, 8, 15, 10, 10, 15, 4, 10, 15, 5, 22, 5, 14, 10, 17, 13, 10, 18, 13, 22, 45, 5, 6, 12, 9, 8] : List ℕ).getD n 0] n = 1 := by
  decide +kernel


theorem OMA.solution : OMA.R_oeis_a350034_R1.H1 := by
  intro n hn h1
  exact ⟨_, chk n (by omega) h1⟩
