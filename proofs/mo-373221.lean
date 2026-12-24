import OMAStatements.S_mo_373221

open OMA.S_mo_373221

theorem OMA.solution : type_of% @OMA.S_mo_373221.main := by
  classical
  intro Γ G F I _ _ _ _ _ _ T _ _ x comm trans indep
  have dich (f : ∀ i, T i → F) (hf : ∀ i, Descends Γ G F (T i) (f i)) :
      ConstantSection Γ G F ∨
      ((∀ i, Small Γ G F (f i (x i))) ∧
        ∀ i j, i ≠ j → ∀ g : G, f i (x i) ≠ g • f j (x j)) := by
    have small (i : I) : Small Γ G F (f i (x i)) := by
      intro σ
      obtain ⟨g,e⟩ := trans i (σ • x i)
      exact ⟨g,by rw [← (hf i).2,e,(hf i).1]⟩
    by_cases h : ConstantSection Γ G F
    · exact Or.inl h
    refine Or.inr ⟨small,?_⟩
    intro i j ne a e
    apply h
    have fixed (g : G) : g • f i (x i) = f i (x i) := by
      obtain ⟨σ,hi,hj⟩ := indep i j ne g
      calc
        _ = σ • f i (x i) := by rw [← (hf i).1,← hi,(hf i).2]
        _ = f i (x i) := by rw [e,comm,← (hf j).2,hj]
    refine ⟨_,fixed,?_⟩
    intro σ
    obtain ⟨g,hg⟩ := small i σ
    exact hg.trans (fixed g)
  refine ⟨dich,?_⟩
  intro fin
  constructor
  · intro h
    choose f hf using h
    rcases dich f hf with sec | ⟨hs,disj⟩
    · exact sec
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i => (⟨f i (x i),hs i⟩ : {z : F // Small Γ G F z}))
    refine (disj i j ne 1 ?_).elim
    rw [one_smul]
    exact congrArg Subtype.val e
  · rintro ⟨z,hg,hσ⟩ i
    exact ⟨fun _ => z,fun g _ => (hg g).symm,fun σ _ => (hσ σ).symm⟩
