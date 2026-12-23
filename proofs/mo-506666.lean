import OMAStatements.S_mo_506666
import Mathlib

namespace OMA.W3015

open CategoryTheory MonoidalCategory

universe v u

/-- Objects: booleans, lifted to universe `u`. -/
def Ob : Type u := ULift.{u} Bool

/-- The discrete category on `Ob`, with hom types in universe `v`. -/
instance obCat : Category.{v} Ob.{u} where
  Hom X Y := ULift.{v} (PLift (X.down = Y.down))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The tensor product is boolean disjunction, a commutative monoid that is not cancellative. -/
instance obMon : MonoidalCategory Ob.{u} where
  tensorObj X Y := ULift.up (X.down || Y.down)
  whiskerLeft X _ _ f := ⟨⟨congrArg (fun b => X.down || b) f.down.down⟩⟩
  whiskerRight f Y := ⟨⟨congrArg (fun b => b || Y.down) f.down.down⟩⟩
  tensorHom f g := ⟨⟨congrArg₂ (fun a b => a || b) f.down.down g.down.down⟩⟩
  tensorUnit := ULift.up false
  associator X Y Z :=
    { hom := ⟨⟨Bool.or_assoc X.down Y.down Z.down⟩⟩
      inv := ⟨⟨(Bool.or_assoc X.down Y.down Z.down).symm⟩⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  leftUnitor X :=
    { hom := ⟨⟨Bool.false_or X.down⟩⟩
      inv := ⟨⟨(Bool.false_or X.down).symm⟩⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rightUnitor X :=
    { hom := ⟨⟨Bool.or_false X.down⟩⟩
      inv := ⟨⟨(Bool.or_false X.down).symm⟩⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance obSym : SymmetricCategory Ob.{u} where
  braiding X Y :=
    { hom := ⟨⟨Bool.or_comm X.down Y.down⟩⟩
      inv := ⟨⟨(Bool.or_comm X.down Y.down).symm⟩⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  braiding_naturality_right _ _ _ _ := rfl
  braiding_naturality_left _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- No trace exists: the trace of the identity of `false ⊗ true = true ⊗ true` would be a
morphism from `false` to `true` in a discrete category. -/
theorem aux : ¬ (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    Nonempty (OMA.S_mo_506666.TraceStructure C)) := by
  intro h
  obtain ⟨T⟩ := h Ob.{u}
  have k := T.tr (A := (ULift.up false : Ob.{u})) (B := (ULift.up true : Ob.{u}))
    (ULift.up true : Ob.{u}) ⟨⟨rfl⟩⟩
  exact Bool.false_ne_true k.down.down

end OMA.W3015

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506666.main) := OMA.W3015.aux
