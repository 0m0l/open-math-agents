import OMAStatements.S_oeis_a122957

open OMA.S_oeis_a122957 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a122957.main) := fun H => by
  have h : A066362 21 = 22 := by
    rw [A066362, dif_pos ⟨22, by decide⟩, Nat.find_eq_iff]
    exact ⟨by decide, fun _ hk ⟨h0, _⟩ => by omega⟩
  exact absurd (((H 22).2 ⟨by decide, 21, by decide, h⟩).1.2 30 (by decide)) (by decide)
