import OMAStatements.S_mo_415363
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  refine ⟨?_, ?_⟩
  · intro C _ X h
    obtain ⟨Y, f, i, -, -⟩ := h X (Set (Σ Y : C, (Y ⟶ X))) (fun _ => 𝟙 X)
    apply Function.cantor_injective (fun t => (⟨Y, i.symm t⟩ : Σ Y : C, (Y ⟶ X)))
    intro s t hst
    exact i.symm.injective (eq_of_heq (Sigma.mk.inj hst).2)
  · intro A Y' f'
    refine ⟨Opposite.op Y', (TypeCat.ofHom (fun y => (f' y).unop PUnit.unit : Y' → A.unop)).op,
      { toFun := fun a => a.unop PUnit.unit
        invFun := fun y => (TypeCat.ofHom (fun _ => y : PUnit → Y')).op
        left_inv := fun a => by
          apply Quiver.Hom.unop_inj
          ext p
          rfl
        right_inv := fun y => rfl }, ?_, ?_⟩
    · intro a
      apply Quiver.Hom.unop_inj
      ext p
      rfl
    · intro Z g v' hv
      refine ⟨(TypeCat.ofHom (fun z => (v' (TypeCat.ofHom (fun _ => z : PUnit → Z.unop)).op).unop PUnit.unit : Z.unop → Y')).op, ⟨?_, ?_⟩, ?_⟩
      · apply Quiver.Hom.unop_inj
        ext z
        have := congrArg (fun k => k.unop PUnit.unit) (hv (TypeCat.ofHom (fun _ => z : PUnit → Z.unop)).op)
        exact this
      · intro a
        apply Quiver.Hom.unop_inj
        ext p
        rfl
      · rintro w ⟨-, hw⟩
        apply Quiver.Hom.unop_inj
        ext z
        have := congrArg (fun k => k.unop PUnit.unit) (hw (TypeCat.ofHom (fun _ => z : PUnit → Z.unop)).op)
        exact this.symm
