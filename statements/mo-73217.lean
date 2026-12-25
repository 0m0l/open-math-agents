import Mathlib

/-!
# Universal Property of Composed Right Derived Functors on $D^+(\mathcal{A})$ (MO 73217)

Source: https://mathoverflow.net/q/73217
Claim location: Question body (asking when the composition
$D^+(\mathcal{A}) \to D^+(\mathcal{B}) \to D^+(\mathcal{C})$ satisfies the universal property
of the right derived functor of $\Gamma|_{\mathcal{A}} : \mathcal{A} \to \mathcal{C}$, motivated
by $\mathrm{Coh}(X) \hookrightarrow \mathrm{Qcoh}(X) \xrightarrow{\Gamma} \mathrm{Vec}(k)$).

Let $i : \mathcal{A} \⥤ \mathcal{B}$ be an additive exact functor between abelian categories
with enough injectives, let $\Gamma : \mathcal{B} \⥤ \mathcal{C}$ be an additive functor, and
let $R i : D^+(\mathcal{A}) \⥤ D^+(\mathcal{B})$ be a functor induced by $i$ on bounded-below
derived categories (via a natural isomorphism `e : Qh ⋙ Ri ≅ i.mapHomotopyCategoryPlus ⋙ Qh`).
Form the composite `RF := Ri ⋙ Γ.rightDerivedFunctorPlus : D^+(𝒜) ⥤ D^+(𝒞)` equipped with the
canonical unit `α : (i ⋙ Γ).mapHomotopyCategoryPlus ⋙ Qh ⟶ Qh ⋙ RF`.

Using `LocalizerMorphism.Derives.isRightDerivedFunctor_iff_isIso` applied to
`HomotopyCategory.Plus.localizerMorphism 𝒜`, this formalizes:
1. **Exact universal-property criterion (iff):** `RF` is a right derived functor of
   `(i ⋙ Γ).mapHomotopyCategoryPlus ⋙ Qh` along `α` with respect to
   `HomotopyCategory.Plus.quasiIso 𝒜` **if and only if** for every bounded-below complex
   `I : HomotopyCategory.Plus (InjectiveObject 𝒜)` of `𝒜`-injectives, the component
   `Γ.rightDerivedFunctorPlusUnit.app (i.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι 𝒜).mapHomotopyCategoryPlus.obj I))`
   is an isomorphism (i.e. `i(I)` is `Γ`-acyclic in `D^+(ℬ)`).
2. **Sufficient condition:** Whenever `i` preserves injective objects (`[i.PreservesInjectiveObjects]`),
   the composite `RF` automatically satisfies the universal property of `R(i ⋙ Γ)`.
3. **Counterexample showing the universal property does not hold unconditionally:**
   For `𝒜 = ModuleCat.{0} (ZMod 2)`, `ℬ = ModuleCat.{0} ℤ`, `𝒞 = AddCommGrpCat.{0}`,
   `i = ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))` (fully faithful and exact), and
   `Γ = preadditiveCoyoneda.obj (Opposite.op (ModuleCat.of ℤ (ZMod 2)))` (left exact, with
   `i ⋙ Γ` exact): for every injective resolution `I` of `i(ZMod 2)` in `ModuleCat.{0} ℤ`,
   `H¹(Γ(I))` is nontrivial (proved via the non-split short exact sequence
   `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`), whereas `H¹(Γ(i(ZMod 2))[0]) = 0`. Hence the
   composite `D^+(𝒜) → D^+(ℬ) → D^+(𝒞)` does **not** satisfy `IsRightDerivedFunctor`.

Note: This formalizes the exact categorical universal-property criterion on `DerivedCategory.Plus`
together with an explicit abelian counterexample; it does not construct `Coh(X)` or prove Serre
finiteness for proper schemes over a field.

Credit: @yhay81
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace OMA.S_mo_73217

open CategoryTheory CategoryTheory.Limits Opposite

theorem main : (∀ (A : Type u₁) [Category.{v₁} A] [Abelian A] [EnoughInjectives A] [HasDerivedCategory A] (B : Type u₂) [Category.{v₂} B] [Abelian B] [EnoughInjectives B] [HasDerivedCategory B] (C : Type u₃) [Category.{v₃} C] [Abelian C] [HasDerivedCategory C] (i : A ⥤ B) [i.Additive] [PreservesFiniteLimits i] [PreservesFiniteColimits i] (Γ : B ⥤ C) [Γ.Additive] (Ri : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B) (e : DerivedCategory.Plus.Qh ⋙ Ri ≅ i.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh), let RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C := Ri ⋙ Γ.rightDerivedFunctorPlus; let α : (i ⋙ Γ).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF := (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (i ⋙ Γ))).symm DerivedCategory.Plus.Qh).hom ≫ Functor.whiskerLeft i.mapHomotopyCategoryPlus Γ.rightDerivedFunctorPlusUnit ≫ (Functor.isoWhiskerRight e.symm Γ.rightDerivedFunctorPlus).hom; (RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso A) ↔ ∀ (I : HomotopyCategory.Plus (InjectiveObject A)), IsIso (Γ.rightDerivedFunctorPlusUnit.app (i.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)))) ∧ (i.PreservesInjectiveObjects → RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso A))) ∧ (let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2); let Γ : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (op M); ∀ (I : InjectiveResolution M), ¬ IsZero (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 1)) := by sorry

end OMA.S_mo_73217
