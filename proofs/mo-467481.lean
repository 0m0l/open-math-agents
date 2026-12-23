import OMAStatements.S_mo_467481

open OMA.S_mo_467481 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467481.main) := by
  classical
  rintro ⟨f, _, h⟩
  let D : PlaneDrawing (⊥ : SimpleGraph (Fin 1)) :=
    { pos := fun _ => 0
      pos_inj := fun a b _ => Subsingleton.elim a b
      arc := fun u v h => absurd h (by simp)
      arc_cont := fun u v h => absurd h (by simp)
      arc_inj := fun u v h => absurd h (by simp)
      arc_start := fun u v h => absurd h (by simp)
      arc_end := fun u v h => absurd h (by simp)
      arc_symm := fun u v h => absurd h (by simp)
      arc_avoid := fun u v h => absurd h (by simp) }
  obtain ⟨S, _, _, hS⟩ := h 1 ⊥ D
  have := hS 0
  rw [Finset.filter_true_of_mem (fun v _ => by rw [Fin.fin_one_eq_zero v])] at this
  simp at this
