import OMAStatements.S_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hs hsum
  have par : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (l.map (fun v => v.1+v.2)).sum % 2 = (l.length : ℤ) % 2 := by
    intro l hl
    induction l with
    | nil => simp
    | cons v rest ih =>
      have hv := hl v List.mem_cons_self
      have ih' := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      rcases hv with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have := par steps hs
  rw [hsum] at this
  omega
