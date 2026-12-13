import OMAReductions.R_oeis_a352259_R1_H2_R1

-- Step oeis-a352259.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a352259.R1.H2.R1
-- Credit: @lennyRug

theorem OMA.solution : OMA.R_oeis_a352259_R1_H2_R1.H1 := by
  rintro n ⟨w, a, b, hw, h | ⟨hab, hba, h⟩ | ⟨hab, hba, h⟩ | ⟨hab, hba, hpar, h⟩⟩
  · -- z = 2 : (x+y)^2 + y^2 + 12
    rcases le_total a b with hab | hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact ⟨w, d, a, 2, hw, by rw [h]; ring⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact ⟨w, d, b, 2, hw, by rw [h]; ring⟩
  · -- z = 3 : (x+y)(x+2y) + 27
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hda : d ≤ a := by omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hda
    exact ⟨w, e, d, 3, hw, by rw [h]; ring⟩
  · -- x = 5 : 25 + (y+z)(2y+3z)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hda : d ≤ a := by omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hda
    exact ⟨w, 5, e, d, hw, by rw [h]; ring⟩
  · -- y = 4 : 32 + (x+z)(x+3z)
    obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
    have hka : k ≤ a := by omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hka
    exact ⟨w, e, 4, k, hw, by rw [h]; ring⟩
