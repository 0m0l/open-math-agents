import Mathlib

/-!
# representation dimension between algebras

Source: https://mathoverflow.net/questions/317644
Credit: @qadmium
Conventions: Hu and Xi, arXiv:0810.4761v2, pp. 4 and 23. Use the bounded derived categories of finitely generated left modules and triangle equivalences. A generator-cogenerator gives every finite module as both a quotient and a submodule of finite sums of copies of it.
-/

namespace OMA.S_mo_317644

open CategoryTheory

def FiniteRepresentationType (A : Type) [Ring A] [IsNoetherianRing A] : Prop :=
  ∃ (n : ℕ) (V : Fin n → FGModuleCat.{0} A),
    (∀ i, Indecomposable (V i)) ∧
    ∀ X : FGModuleCat.{0} A, Indecomposable X → ∃ i, Nonempty (X ≅ V i)

def DerivedEquivalent (A B : Type) [Ring A] [Ring B]
    [IsNoetherianRing A] [IsNoetherianRing B] : Prop :=
  letI := HasDerivedCategory.standard (FGModuleCat.{0} A)
  letI := HasDerivedCategory.standard (FGModuleCat.{0} B)
  ∃ (e : DerivedCategory.Bounded (FGModuleCat.{0} A) ≌
         DerivedCategory.Bounded (FGModuleCat.{0} B))
    (_ : e.functor.CommShift ℤ), e.functor.Additive ∧ e.functor.IsTriangulated

def GeneratorCogenerator {B : Type} [Ring B] (M : FGModuleCat.{0} B) : Prop :=
  ∀ X : FGModuleCat.{0} B,
    (∃ (m : ℕ) (p : (Fin m → M) →ₗ[B] X), Function.Surjective p) ∧
    (∃ (n : ℕ) (i : X →ₗ[B] (Fin n → M)), Function.Injective i)

def RepresentationDimensionLEThree (B : Type) [Ring B] : Prop :=
  ∃ M : FGModuleCat.{0} B, GeneratorCogenerator M ∧
    ∀ Y : ModuleCat.{0} (Module.End B M), HasProjectiveDimensionLE Y 3

theorem main :
    ∀ (k : Type) [Field k] (A B : Type) [Ring A] [Ring B]
      [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B],
      letI := IsNoetherianRing.of_finite k A
      letI := IsNoetherianRing.of_finite k B
      FiniteRepresentationType A → DerivedEquivalent A B → RepresentationDimensionLEThree B := by
  sorry

end OMA.S_mo_317644
