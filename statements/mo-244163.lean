import Mathlib

/-!
# Canonical transformation R(G o F) -> (RG) o (RF) and composition isomorphism

Source: https://mathoverflow.net/q/244163 (question body, background citing
Hartshorne, Residues and Duality, Proposition I.5.4).

Formalization notes:
- `A`, `B`, `C` are abelian categories with `EnoughInjectives A`,
  `EnoughInjectives B`, and `HasDerivedCategory` instances.
- `F : A ⥤ B` and `G : B ⥤ C` are additive functors.
- `Functor.rightDerivedFunctorPlus` is the total right derived functor on the
  bounded-below derived category `DerivedCategory.Plus`, with universal natural
  transformation `Functor.rightDerivedFunctorPlusUnit`.
- We state: (1) there exists a unique natural transformation
  `θ : (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus`
  compatible with `rightDerivedFunctorPlusUnit` and the composition isomorphism
  `Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))`; and
  (2) `θ` is a natural isomorphism whenever `F` maps every bounded-below complex
  of injective objects in `A` to a `G`-adapted complex in `HomotopyCategory.Plus B`
  (i.e. `G.rightDerivedFunctorPlusUnit` is an isomorphism on it).
- What is not stated: the Grothendieck spectral sequence obtained by taking
  cohomology, and the general unbounded case asked about in the question.

Credit: @yhay81
-/

open CategoryTheory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace OMA.S_mo_244163

theorem main : ∀ (A : Type u₁) (B : Type u₂) (C : Type u₃) [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C] (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive], ∃! θ : (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus, (F ⋙ G).rightDerivedFunctorPlusUnit ≫ Functor.whiskerLeft DerivedCategory.Plus.Qh θ = Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv DerivedCategory.Plus.Qh ≫ Functor.whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫ (Functor.associator _ _ _).hom ∧ ((∀ K : HomotopyCategory.Plus (InjectiveObject A), IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj K)))) → IsIso θ) := by sorry

end OMA.S_mo_244163
