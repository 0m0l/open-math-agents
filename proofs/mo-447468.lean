import OMAStatements.S_mo_447468

-- Problem: mo-447468
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits

section

variable {C D : Type} [Category.{0} C] [Category.{0} D] [HasColimitsOfSize.{0, 0} C]

-- Mathlib.CategoryTheory.Limits.SmallComplete applies Freyd’s argument to the opposite:
-- C has coproducts indexed by the type of all its arrows, so Cᵒᵖ has the needed products.
private theorem thinOfSmallColimits : Quiver.IsThin C := by
  intro X Y
  constructor
  intro f g
  have h : f.op = g.op := Subsingleton.elim _ _
  exact congrArg Quiver.Hom.unop h

private theorem preservesIntoSmall [Preadditive C] (R : D ⥤ C) :
    PreservesColimitsOfSize.{0, 0} R := by
  letI : Quiver.IsThin C := thinOfSmallColimits
  constructor
  intro J instJ
  constructor
  intro F
  constructor
  intro c hc
  -- Every cocone in C is colimiting: zero gives existence and thinness gives uniqueness.
  exact ⟨{ desc := fun _ => 0
           fac := fun _ _ => Subsingleton.elim _ _
           uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_447468.main := by
  intro C D _ _ _ _ _ _ L R _ _ adj ι G
  have h := preservesIntoSmall R
  exact ⟨fun _ _ _ J => h.preservesColimitsOfShape (J := Discrete J),
    fun _ _ => h, fun _ _ _ _ => h⟩
