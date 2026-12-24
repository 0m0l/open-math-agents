import OMAStatements.S_mo_88844

open unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_88844.main := by
  intro S _ f₀ f₁
  constructor
  · rintro ⟨h, hcont, hinv, h0, h1⟩
    refine ⟨{
      toFun := fun p => (h p.2 p.1, p.2)
      invFun := fun p => ((h p.2).symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := hcont.prodMk continuous_snd
      continuous_invFun := hinv.prodMk continuous_snd
    }, ?_, ?_⟩
    · intro x
      simp [h0]
    · intro x
      simp [h1]
  · rintro ⟨F, hF0, hF1⟩
    refine ⟨{
      toFun := fun p => (F (p.2, p.1)).1
      continuous_toFun := continuous_fst.comp (F.continuous.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun x => by
        change (F (x, 0)).1 = f₀ x
        rw [hF0]
      map_one_left := fun x => by
        change (F (x, 1)).1 = f₁ x
        rw [hF1]
    }⟩
