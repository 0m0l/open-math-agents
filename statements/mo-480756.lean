import Mathlib

/-!
# Joyal's Cartesian squares and equivalences on fibers

Source: https://mathoverflow.net/questions/480756
Credit: @marcusbuffett

For each generalized point of the lower left object, compare the fibers
of the two vertical arrows on maps from its test object. The square is
Cartesian in Joyal's sense exactly when every such comparison is
bijective. Tests on ordinary points alone do not suffice in general.
The identity from the discrete two-point space to the indiscrete
two-point space gives a counterexample with singleton fibers.
-/

namespace OMA.S_mo_480756

open CategoryTheory Limits

universe u v

def fiberMap {C : Type u} [Category.{v} C] {A B D E T : C}
    {p : A ⟶ B} {q : A ⟶ D} {f : B ⟶ E} {g : D ⟶ E}
    (w : CommSq p q f g) (b : T ⟶ D) :
    {a : T ⟶ A // a ≫ q = b} → {a : T ⟶ B // a ≫ f = b ≫ g} :=
  fun a => ⟨a.1 ≫ p, by rw [Category.assoc, w.w, ← Category.assoc, a.property]⟩

def discreteBool : TopCat := @TopCat.of Bool ⊥
def indiscreteBool : TopCat := @TopCat.of Bool ⊤

def refineTopology : discreteBool ⟶ indiscreteBool :=
  @TopCat.ofHom Bool Bool ⊥ ⊤ <| @ContinuousMap.mk Bool Bool ⊥ ⊤ id continuous_bot

theorem main :
    (∀ (C : Type u) [Category.{v} C] (A B D E : C)
      (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (w : CommSq p q f g),
      IsPullback p q f g ↔ ∀ (T : C) (b : T ⟶ D), Function.Bijective (fiberMap w b)) ∧
    ∃ w : CommSq refineTopology refineTopology (𝟙 indiscreteBool) (𝟙 indiscreteBool),
      (∀ (b : TopCat.of PUnit ⟶ indiscreteBool), Function.Bijective (fiberMap w b)) ∧
      ¬ IsPullback refineTopology refineTopology (𝟙 indiscreteBool) (𝟙 indiscreteBool) := by
  sorry

end OMA.S_mo_480756
