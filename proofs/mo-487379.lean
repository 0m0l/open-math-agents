import OMAStatements.S_mo_487379

theorem OMA.solution : type_of% @OMA.S_mo_487379.main := by
  refine ⟨fun _ _ _ _ _ => by omega, ?_,
    fun K V L1 L2 _ _ _ _ _ _ _ i p _ hp _ hn => (hn (Module.projective_lifting_property p .id hp)).elim,
    fun g hg => by dsimp only; omega⟩
  intro K _ D
  have e : D ≃ₗ[K] K × K :=
    { toFun := fun M => (M.1 0 0, M.1 1 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨!![x.1, 0; 0, x.2], by constructor <;> simp⟩
      left_inv := by
        rintro ⟨M, h01, h10⟩
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10]
      right_inv := fun x => by simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
