import Mathlib

/-!
# A directed colimit of cocomplete categories need not be cocomplete
Source: https://mathoverflow.net/questions/260168

The asker takes a directed system of categories `C_i`, forms its colimit `C` in the category of
categories, and asks: if every `C_i` is cocomplete, is `C` cocomplete?  He expects the answer to be
no, with `C_i = C_0 × ... × C_0` and the obvious inclusions as the model.

The claim below answers the question in the negative with an explicit sequence indexed by `ℕ`:
`C_n` is the lattice of subsets of `{0, ..., n-1}` (a product of `n` copies of the two-element
lattice, a complete lattice and hence a cocomplete category), the transition functors are the
inclusions (fully faithful and injective on objects), the colimit in `Cat` is the poset of finite
subsets of `ℕ`, and this colimit does not have countable coproducts (the coproduct of the
singletons would be the infinite set `ℕ`).
-/

namespace OMA.S_mo_260168

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (F : ℕ ⥤ Cat.{0, 0}) (c : Cocone F),
      Nonempty (IsColimit c) ∧
      (∀ n, HasColimits (F.obj n)) ∧
      (∀ (n m : ℕ) (h : n ⟶ m), (F.map h).toFunctor.Full ∧ (F.map h).toFunctor.Faithful ∧
          Function.Injective (F.map h).toFunctor.obj) ∧
      ¬ HasColimitsOfShape (Discrete ℕ) c.pt := by
  sorry

end OMA.S_mo_260168
