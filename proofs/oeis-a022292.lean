import OMAStatements.S_oeis_a022292

open OMA.S_oeis_a022292 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a022292.main) := by
  intro h
  have r (n : ℕ) : runStart (fun _ => 0) n = 0 := by
    induction n <;> simp [runStart, *]
  apply (h (fun _ => 0) (by simp [IsKolakoski, r])).1
  apply Set.finite_empty.subset
  intro n hn
  simp [OMA.S_oeis_a022292.Balanced] at hn
  omega
