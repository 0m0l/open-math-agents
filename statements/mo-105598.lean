import Mathlib

/-!
# Faithful flatness does not imply freeness of a compact group action

Source: https://mathoverflow.net/questions/105598

This answers the explicitly numbered question about the converse from faithful
flatness to freeness. The order-two action is reflection on the connected
compact interval [-1,1]. It fixes 0, acts nontrivially, and its orbit space
is [0,1], via absolute value. The induced ring map is pullback along
absolute value, and the statement identifies its image with all invariant
complex-valued continuous functions.
-/

namespace OMA.S_mo_105598

abbrev X := Set.Icc (-1 : ℝ) 1
abbrev Y := unitInterval

def reflect (x : X) : X :=
  ⟨-x.val, by constructor <;> linarith [x.property.1, x.property.2]⟩

def orbit (x : X) : Y :=
  ⟨|x.val|, abs_nonneg _, abs_le.mpr x.property⟩

noncomputable def pullback : C(Y, ℂ) →+* C(X, ℂ) where
  toFun f := f.comp ⟨orbit, continuous_subtype_val.abs.subtype_mk _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem main :
    (∀ x, reflect (reflect x) = x) ∧
    (∃ x, reflect x = x) ∧ (∃ x, reflect x ≠ x) ∧
    (∀ f : C(X, ℂ), (∀ x, f (reflect x) = f x) ↔ f ∈ Set.range pullback) ∧
    pullback.FaithfullyFlat := by
  sorry

end OMA.S_mo_105598
