import Mathlib

/-!
# Conservativity and faithfulness of left Kan extensions along fully faithful functors
Source: https://mathoverflow.net/questions/285967

The asker takes a fully faithful `g : A ⥤ B`, a cocomplete target `C` and the pointwise left Kan
extension `Lan_g f`, and asks under which assumptions on `f` the extension `Lan_g f` is faithful or
conservative ("`f` conservative implies `Lan_g f` conservative? what about faithfulness?").

Claim proved here (answering the hoped-for implications in the negative, already for `C = Type`):
there are small categories `A`, `B`, a fully faithful `g : A ⥤ B` and a fully faithful
`f : A ⥤ Type` (so `f` is faithful and conservative) such that the left Kan extension of `f` along `g`
exists but is not faithful; and (second example) a fully faithful `g`, a fully faithful `f`, such that
the left Kan extension exists but does not reflect isomorphisms.  Here "left Kan extension" is the
universal property `Functor.IsLeftKanExtension`; in `Type` it is automatically the pointwise one.
-/

open CategoryTheory

namespace OMA.S_mo_285967

theorem main :
    (∃ (A B : Type) (_ : SmallCategory A) (_ : SmallCategory B) (g : A ⥤ B) (f : A ⥤ Type),
      g.Full ∧ g.Faithful ∧ f.Full ∧ f.Faithful ∧
      (∃ (L : B ⥤ Type) (α : f ⟶ g ⋙ L), L.IsLeftKanExtension α) ∧
      ∀ (L : B ⥤ Type) (α : f ⟶ g ⋙ L), L.IsLeftKanExtension α → ¬ L.Faithful) ∧
    (∃ (A B : Type) (_ : SmallCategory A) (_ : SmallCategory B) (g : A ⥤ B) (f : A ⥤ Type),
      g.Full ∧ g.Faithful ∧ f.Full ∧ f.Faithful ∧
      (∃ (L : B ⥤ Type) (α : f ⟶ g ⋙ L), L.IsLeftKanExtension α) ∧
      ∀ (L : B ⥤ Type) (α : f ⟶ g ⋙ L), L.IsLeftKanExtension α → ¬ L.ReflectsIsomorphisms) := by
  sorry

end OMA.S_mo_285967
