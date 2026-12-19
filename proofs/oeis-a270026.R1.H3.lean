import OMAReductions.R_oeis_a270026_R1

open OMA.S_oeis_a270026 in
theorem OMA.solution : OMA.R_oeis_a270026_R1.H3 := by
  unfold OMA.R_oeis_a270026_R1.H3 a
  rw [dif_pos ⟨5, by decide⟩, Nat.find_eq_iff]
  refine ⟨by decide, ?_⟩
  intro b hb
  interval_cases b <;> decide
