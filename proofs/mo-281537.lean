import OMAStatements.S_mo_281537
open OMA.S_mo_281537
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281537.main) := by
  intro h
  have e := h 2 Finset.univ ⟨0, Finset.mem_univ _⟩ (fun _ _ y _ => Finset.mem_univ y)
  exact (by decide : ¬ (∏ x : Cell 2, hook Finset.univ x) ∣ Nat.factorial 8)
    (dvd_of_mul_left_eq _ e.symm)
