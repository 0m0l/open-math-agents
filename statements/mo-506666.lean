import Mathlib

/-!
# Are there some obstructions for equipping a symmetric monoidal category with a trace structure?

Source: https://mathoverflow.net/questions/506666
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

The question: can a trace structure always be added to a symmetric monoidal category (with no
further structure assumed)? A trace structure (Joyal–Street–Verity, Traced monoidal categories,
in the symmetric formulation, e.g. Hasegawa) is a family
`Tr^X_{A,B} : Hom(A ⊗ X, B ⊗ X) → Hom(A, B)` satisfying
* tightening (naturality in `A` and in `B`),
* sliding (dinaturality in `X`),
* vanishing (`Tr^I` is trivial up to unitors, `Tr^{X ⊗ Y} = Tr^X ∘ Tr^Y` up to associators),
* superposing (`Tr^X (id_W ⊗ f) = id_W ⊗ Tr^X f` up to associators),
* yanking (`Tr^X_{X,X}(σ_{X,X}) = id_X`).

`main` is the asker's claim: every symmetric monoidal category (in arbitrary universes, Mathlib's
`SymmetricCategory`) admits such a trace structure.
(The side remark how many traces there are in general has no precise content and is not stated.)
-/

namespace OMA.S_mo_506666

open CategoryTheory MonoidalCategory

universe v u

/-- A trace on a symmetric monoidal category `C` (Joyal–Street–Verity axioms, symmetric case). -/
structure TraceStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- `tr X f = Tr^X_{A,B}(f)` for `f : A ⊗ X ⟶ B ⊗ X`. -/
  tr : ∀ {A B : C} (X : C), (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)
  /-- Left tightening: naturality in `A`. -/
  tightening_left : ∀ {A A' B X : C} (g : A ⟶ A') (f : A' ⊗ X ⟶ B ⊗ X),
    tr X (g ▷ X ≫ f) = g ≫ tr X f
  /-- Right tightening: naturality in `B`. -/
  tightening_right : ∀ {A B B' X : C} (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B'),
    tr X (f ≫ h ▷ X) = tr X f ≫ h
  /-- Sliding: dinaturality in `X`. -/
  sliding : ∀ {A B X Y : C} (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X),
    tr X (f ≫ B ◁ g) = tr Y (A ◁ g ≫ f)
  /-- Vanishing for the unit object. -/
  vanishing_unit : ∀ {A B : C} (f : A ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C),
    tr (𝟙_ C) f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom
  /-- Vanishing for a tensor product. -/
  vanishing_tensor : ∀ {A B X Y : C} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)),
    tr (X ⊗ Y) f = tr X (tr Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  /-- Superposing. -/
  superposing : ∀ {A B X : C} (W : C) (f : A ⊗ X ⟶ B ⊗ X),
    tr X ((α_ W A X).hom ≫ W ◁ f ≫ (α_ W B X).inv) = W ◁ tr X f
  /-- Yanking. -/
  yanking : ∀ X : C, tr X (β_ X X).hom = 𝟙 X

/-- Every symmetric monoidal category admits a trace structure. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    Nonempty (TraceStructure C) := by
  sorry

end OMA.S_mo_506666
