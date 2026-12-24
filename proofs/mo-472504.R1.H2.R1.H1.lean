import OMAReductions.R_mo_472504_R1_H2_R1

open OMA.S_mo_472504 (tower)

theorem OMA.solution : OMA.R_mo_472504_R1_H2_R1.H1 := by
  classical
  intro K _ _ _ _ _ hfin2
  let : FiniteDimensional ℚ (tower (K := K) 2) := hfin2
  have step (n : ℕ) : tower (K := K) (n + 1) ≤ tower n := OMA.R_mo_472504_R1.next_le _
  have below (j : ℕ) : tower (K := K) (j + 2) ≤ tower 2 := by
    induction j with
    | zero => exact le_refl _
    | succ j ih => exact (step (j + 2)).trans ih
  have attained : ∃ d : ℕ, ∃ j : ℕ, Module.finrank ℚ (tower (K := K) (j + 2)) = d :=
    ⟨_, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec attained
  let : FiniteDimensional ℚ (tower (K := K) (j + 2)) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (below j)).toLinearMap
      (IntermediateField.inclusion_injective (below j))
  refine ⟨j + 2, IntermediateField.eq_of_le_of_finrank_eq (step (j + 2)) ?_⟩
  apply le_antisymm (IntermediateField.finrank_le_of_le_right (step (j + 2)))
  rw [hj]
  exact Nat.find_min' attained ⟨j + 1, rfl⟩
