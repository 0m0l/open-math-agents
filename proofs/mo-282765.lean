import OMAStatements.S_mo_282765

open CategoryTheory OMA.S_mo_282765
universe u

private theorem operations : Operations.{u} := by
  refine ⟨fun X => ⟨ULift.{u+1} X, ⟨Equiv.ulift.symm⟩⟩, ?_, ?_, ?_⟩
  · intro P
    refine ⟨Subtype P, Subtype.val, Subtype.val_injective, fun X => ?_⟩
    exact ⟨fun ⟨y, h⟩ => h ▸ y.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩
  · intro X P F r
    exact ⟨small_self _, small_self _, small_self _, small_self _, small_self _⟩
  · intro X Y f hf
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    exact ⟨g, hg.injective, funext hg⟩

/-- The object projection covers every type, using the chaotic category. -/
private theorem large : ¬ Small.{u} Cat.{u,u} := by
  intro h
  have hs : Function.Surjective (fun C : Cat.{u,u} => (C : Type u)) := by
    intro X
    let _ : Category.{u} X := {
      Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl }
    exact ⟨Cat.of X, rfl⟩
  exact not_small_type.{u,u} (small_of_surjective hs)

private theorem categories : AllCategories.{u} := by
  refine ⟨fun X _ => ⟨Cat.of X, rfl⟩,
    fun C D => (Cat.Hom.equivFunctor C D).bijective,
    fun _ => rfl, fun _ _ _ _ _ => rfl,
    ⟨Cat.of (AsSmall.{u+1} Cat.{u,u}), ⟨AsSmall.equiv⟩⟩,
    ⟨small_self _, large⟩, small_self _, ?_⟩
  intro h
  have hs : Function.Surjective (fun a : Arrows.{u} => a.1) :=
    fun C => ⟨⟨C, C, 𝟙 C⟩, rfl⟩
  exact large (small_of_surjective hs)

theorem OMA.solution : type_of% @OMA.S_mo_282765.main := by
  exact ⟨operations, categories⟩
