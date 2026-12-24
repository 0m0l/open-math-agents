import OMAStatements.S_mo_248678

open OMA.S_mo_248678

theorem OMA.solution : type_of% @OMA.S_mo_248678.main := by
  intro m count d hUnbounded hCount hd
  obtain ⟨n, hn⟩ := hUnbounded d
  refine ⟨n, ?_⟩
  intro e he hed
  constructor
  · exact lt_of_le_of_lt (le_trans (Nat.gcd_le_left (m n) he) hed) hn
  · rw [hCount n]
    exact lt_of_le_of_lt (Nat.gcd_le_left (m n) hd) hn
