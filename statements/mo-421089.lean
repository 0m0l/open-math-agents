import Mathlib
/-! # Is there something similar to Lawvere-Tierney topologies for Abelian categories?
https://mathoverflow.net/questions/421089

Use a left exact reflective localization (in particular, sheafification in the site example).
Its local equivalences are stable under base change, and unique extension across them characterizes the local objects. -/
namespace OMA.S_mo_421089
open CategoryTheory CategoryTheory.Limits
universe u v w z
theorem main : ∀ {C : Type u} {D : Type w} [Category.{v} C] [Category.{z} D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [R.Full] [R.Faithful] [PreservesFiniteLimits L],
    (∀ {P X Y Z : C} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      IsPullback p q f g → IsIso (L.map g) → IsIso (L.map p)) ∧
    (∀ T : C, R.essImage T ↔ ∀ {X Y : C} (f : X ⟶ Y), IsIso (L.map f) →
      Function.Bijective (fun h : Y ⟶ T => f ≫ h)) := by sorry
end OMA.S_mo_421089
