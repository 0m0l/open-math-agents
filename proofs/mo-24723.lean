import OMAStatements.S_mo_24723

open OMA.S_mo_24723

theorem OMA.solution : type_of% @OMA.S_mo_24723.main := by
  intro N M _ _ act h_assoc h_one h_hom
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r
    simp only [smul', h_hom, h_assoc, mul_assoc]
  · intro p
    simp [smul', h_one]
  · constructor
    · intro h m
      have := congrArg Prod.snd (h (m, 1))
      simpa [smul'] using this
    · intro h p
      simp [smul', h]
  · constructor
    · intro h
      refine ⟨{ toFun := fun m => { toFun := act m, map_one' := h m, map_mul' := h_hom m },
                map_one' := ?_, map_mul' := ?_ }, fun m n => rfl⟩
      · ext n
        exact h_one n
      · intro a b
        ext n
        exact h_assoc a b n
    · rintro ⟨φ, hφ⟩ m
      rw [← hφ]
      exact map_one (φ m)
