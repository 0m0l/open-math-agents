import Mathlib

namespace OMA.S_mo_211517

open CategoryTheory

universe u

abbrev ModFP (R : Type u) [Ring R] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{u} R => Module.FinitePresentation R M)

def extendFP
    {R S : Type u} [Ring R] [Ring S]
    (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
    (hFP : ∀ M : ModuleCat.{u} R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M)) :
    ModFP R ⥤ ModFP S :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ φ_!)
    (fun M => hFP M.obj M.property)

instance extendFP_additive
    {R S : Type u} [Ring R] [Ring S]
    (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
    (hFP : ∀ M : ModuleCat.{u} R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M))
    [φ_!.Additive] :
    (extendFP φ_! hFP).Additive where
  map_add {X Y} f g := by
    apply InducedCategory.hom_ext
    exact φ_!.map_add (f := f.hom) (g := g.hom)

def restrictPresheaf
    {R S : Type u} [Ring R] [Ring S]
    (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
    (hFP : ∀ M : ModuleCat.{u} R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M))
    [φ_!.Additive] :
    ((ModFP S)ᵒᵖ ⥤+ AddCommGrpCat.{u}) ⥤ ((ModFP R)ᵒᵖ ⥤+ AddCommGrpCat.{u}) :=
  ObjectProperty.lift (additiveFunctor (ModFP R)ᵒᵖ AddCommGrpCat.{u})
    (AdditiveFunctor.forget (ModFP S)ᵒᵖ AddCommGrpCat.{u} ⋙
      (Functor.whiskeringLeft (ModFP R)ᵒᵖ (ModFP S)ᵒᵖ AddCommGrpCat.{u}).obj
        (extendFP φ_! hFP).op)
    (fun F => by
      show ((extendFP φ_! hFP).op ⋙ F.obj).Additive
      infer_instance)

theorem main :
    ∀ {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
      (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
      (adj : φ_! ⊣ ModuleCat.restrictScalars.{u} φ),
      ∃ (hFP : ∀ M : ModuleCat.{u} R,
          Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M))
        (_ : φ_!.Additive),
        ((restrictPresheaf φ_! hFP).Full ∧
          (restrictPresheaf φ_! hFP).Faithful ↔ IsIso adj.counit) ∧
        (∀ (Φ_! : ((ModFP R)ᵒᵖ ⥤+ AddCommGrpCat.{u}) ⥤ ((ModFP S)ᵒᵖ ⥤+ AddCommGrpCat.{u}))
          (adjΦ : Φ_! ⊣ restrictPresheaf φ_! hFP),
          IsIso adjΦ.counit ↔ IsIso adj.counit) := by
  sorry

end OMA.S_mo_211517
