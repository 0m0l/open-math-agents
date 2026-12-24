import OMAStatements.S_mo_369827

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_369827.main := by
  intro C _ _ _ N z s
  constructor
  · intro hW S A a f
    let a' : S ⟶ S ⨯ A := prod.lift (𝟙 S) a
    let f' : S ⨯ A ⟶ S ⨯ A := prod.lift prod.fst f
    obtain ⟨g', ⟨hg'0, hg's⟩, hg'u⟩ := hW S (S ⨯ A) a' f'
    obtain ⟨_, _, hSu⟩ := hW S S (𝟙 S) (𝟙 S)
    have hg'_fst : g' ≫ prod.fst = prod.fst := by
      have h1 : prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ (g' ≫ prod.fst) = 𝟙 S ∧
          prod.map (𝟙 S) s ≫ (g' ≫ prod.fst) = (g' ≫ prod.fst) ≫ 𝟙 S := by
        constructor
        · rw [← Category.assoc, hg'0]
          exact prod.lift_fst (𝟙 S) a
        · rw [← Category.assoc, hg's, Category.assoc]
          change g' ≫ (prod.lift prod.fst f ≫ prod.fst) = (g' ≫ prod.fst) ≫ 𝟙 S
          rw [prod.lift_fst, Category.comp_id]
      have h2 : prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ prod.fst = 𝟙 S ∧
          prod.map (𝟙 S) s ≫ prod.fst = prod.fst ≫ 𝟙 S := by
        constructor
        · exact prod.lift_fst _ _
        · simp [prod.map_fst]
      exact (hSu (g' ≫ prod.fst) h1).trans (hSu prod.fst h2).symm
    let g : S ⨯ N ⟶ A := g' ≫ prod.snd
    have hg'_eq : g' = prod.lift prod.fst g := by
      apply prod.hom_ext
      · rw [hg'_fst, prod.lift_fst]
      · rw [prod.lift_snd]
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, hg'0]
      exact prod.lift_snd (𝟙 S) a
    · rw [← Category.assoc, hg's, Category.assoc]
      change g' ≫ (prod.lift prod.fst f ≫ prod.snd) = prod.lift prod.fst g ≫ f
      rw [prod.lift_snd, hg'_eq]
    · intro h ⟨hh0, hhs⟩
      let h' : S ⨯ N ⟶ S ⨯ A := prod.lift prod.fst h
      have hh' : prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ h' = a' ∧
          prod.map (𝟙 S) s ≫ h' = h' ≫ f' := by
        constructor
        · apply prod.hom_ext
          · change (prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ prod.lift prod.fst h) ≫ prod.fst =
              prod.lift (𝟙 S) a ≫ prod.fst
            rw [Category.assoc, prod.lift_fst, prod.lift_fst, prod.lift_fst]
          · change (prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ prod.lift prod.fst h) ≫ prod.snd =
              prod.lift (𝟙 S) a ≫ prod.snd
            rw [Category.assoc, prod.lift_snd, prod.lift_snd, hh0]
        · apply prod.hom_ext
          · change (prod.map (𝟙 S) s ≫ prod.lift prod.fst h) ≫ prod.fst =
              (prod.lift prod.fst h ≫ prod.lift prod.fst f) ≫ prod.fst
            rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, prod.lift_fst]
            simp [prod.map_fst]
          · change (prod.map (𝟙 S) s ≫ prod.lift prod.fst h) ≫ prod.snd =
              (prod.lift prod.fst h ≫ prod.lift prod.fst f) ≫ prod.snd
            rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, hhs]
      have heq : h' = g' := hg'u h' hh'
      have := congrArg (fun k : S ⨯ N ⟶ S ⨯ A => k ≫ prod.snd) heq
      dsimp only [h', g] at this
      rwa [prod.lift_snd] at this
  · intro hS S A a f
    obtain ⟨g, ⟨hg0, hgs⟩, hgu⟩ := hS S A a (prod.snd ≫ f)
    refine ⟨g, ⟨hg0, ?_⟩, ?_⟩
    · rw [hgs, ← Category.assoc, prod.lift_snd]
    · intro h ⟨hh0, hhs⟩
      apply hgu
      refine ⟨hh0, ?_⟩
      rw [hhs, ← Category.assoc, prod.lift_snd]
