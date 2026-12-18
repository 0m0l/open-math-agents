import OMAStatements.S_mo_289038

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_289038.main := by
  intro R _ C _ _ _ _ _ ħ hħ t ht
  refine ⟨?_, ?_, ?_⟩
  · intro t' ht' X Y
    apply hħ
    rw [ht' X Y, ht X Y]
  · intro X X' Y Y' f g
    apply hħ
    rw [← CategoryTheory.Linear.comp_smul, ← CategoryTheory.Linear.smul_comp, ht X' Y', ht X Y]
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp]
    congr 1
    rw [← Category.assoc, braiding_naturality, Category.assoc, braiding_naturality, Category.assoc]
  · intro X Y
    apply hħ
    rw [← CategoryTheory.Linear.smul_comp, ← CategoryTheory.Linear.comp_smul, ht X Y, ht Y X]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, Category.assoc]
