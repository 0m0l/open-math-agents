import OMAStatements.S_oeis_a075568

open OMA.S_oeis_a075568
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075568.main) := by
  intro h
  have hle := (h 16 (by decide) 18 (by decide)).2
    (show 67 ∈ {p : ℕ | p.Prime ∧ value 18 < p} by decide)
  have h71 : value 19 = 71 := by decide
  rw [h71] at hle
  norm_num at hle
