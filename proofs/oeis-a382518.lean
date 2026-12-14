import OMAStatements.S_oeis_a382518

open OMA.S_oeis_a382518

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382518.main) := by
  rintro ⟨bin, greedyBins, axes, _⟩
  have h9 : bin 9 = 1 := (axes 3 (by decide)).1
  have h16 : bin 16 = 1 := (axes 4 (by decide)).1
  have h25 : bin 25 = 1 := (axes 5 (by decide)).1
  have hLength : latticeLength 25 := ⟨5, 0, by decide⟩
  have hAllowed := ((greedyBins 25 (by decide)).1 hLength).1
  change admissible bin 25 (bin 25) at hAllowed
  rw [h25] at hAllowed
  exact hAllowed.2 ⟨9, 16, by decide, by decide, by decide, h9, h16,
    3, 0, 0, 4, by decide, by decide, by decide, by decide⟩
