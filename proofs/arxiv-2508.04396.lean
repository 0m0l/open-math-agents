import OMAStatements.S_arxiv_2508_04396

open OMA.S_arxiv_2508_04396

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_04396.main := by
  intro n r ⟨⟨m, hm_le, hinc, hdec⟩, hsym⟩ i j hij hjn
  constructor
  · intro hsum
    by_cases hjm : j ≤ m
    · exact hinc i j hij hjm
    · exact (hsym i (by omega)).1.trans (hdec j (n - 1 - i) (by omega) (by omega) (by omega))
  · intro hsum
    by_cases hmi : m ≤ i
    · exact hdec i j hmi hij hjn
    · have := (hsym (n - j) (by omega)).2
      rw [show n - (n - j) = j by omega] at this
      exact this.trans (hinc _ i (by omega) (by omega))
