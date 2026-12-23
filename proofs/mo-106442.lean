-- Credit: @zhibuzhibu
import OMAStatements.S_mo_106442

namespace OMA.Work

open CategoryTheory MonoidalCategory OMA.S_mo_106442

def constantBraid : Bool ⊗ Bool ⟶ Bool ⊗ Bool :=
  TypeCat.ofHom (fun _ => (false, false))

def negateIso : Bool ≅ Bool where
  hom := TypeCat.ofHom Bool.not
  inv := TypeCat.ofHom Bool.not
  hom_inv_id := by
    ext b
    cases b <;> rfl
  inv_hom_id := by
    ext b
    cases b <;> rfl

lemma constant_braid_relation : BraidRelation constantBraid := by
  rfl

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106442.main) := by
  intro h
  have he := h (Type) Bool OMA.Work.constantBraid
    OMA.Work.constant_braid_relation Bool (CategoryTheory.Iso.refl Bool)
    OMA.Work.negateIso
  have hf := congrArg (fun f => (f (false, false)).1) he
  change false = true at hf
  cases hf
