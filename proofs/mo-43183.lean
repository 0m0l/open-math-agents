import OMAStatements.S_mo_43183

theorem OMA.solution : type_of% @OMA.S_mo_43183.main := by
  intro K _ _ _ n
  rw [Fintype.card_congr (β := (Fin n → Option K) → Option K)
    { toFun := fun s x => (s.1 x).2
      invFun := fun f => ⟨fun x => (x, f x), fun _ => rfl⟩
      left_inv := by
        rintro ⟨s, hs⟩
        apply Subtype.ext
        funext x
        exact Prod.ext (hs x).symm rfl
      right_inv := fun f => rfl }]
  simp [Fintype.card_option]
