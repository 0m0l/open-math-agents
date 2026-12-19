import Mathlib

/-! An attained row minimax value r equals the column minimax value exactly
when some column lies entirely below r and every column contains a value at
least r. A bijection that exchanges the variables while preserving the
payoff guarantees equality. Smoothness alone does not.

Source: https://mathoverflow.net/questions/355607
-/

namespace OMA.S_mo_355607

/-- The minimum over x of the attained row maxima is r. -/
def RowValue {X Y : Type} (f : X → Y → ℝ) (r : ℝ) : Prop :=
  (∃ x, ∀ y, f x y ≤ r) ∧ (∀ x, ∃ y, r ≤ f x y)

theorem main :
    (∀ (X Y : Type) (f : X → Y → ℝ) (r s : ℝ),
      RowValue f r → RowValue (Function.swap f) s →
        (r = s ↔ (∃ y, ∀ x, f x y ≤ r) ∧ (∀ y, ∃ x, r ≤ f x y))) ∧
    (∀ (X Y : Type) (f : X → Y → ℝ) (e : X ≃ Y) (r : ℝ),
      (∀ x y, f x y = f (e.symm y) (e x)) →
        RowValue f r → RowValue (Function.swap f) r) ∧
    (∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f ∧
      RowValue (fun x y => f (x, y)) (-1) ∧
      RowValue (fun y x => f (x, y)) 1) := by sorry

end OMA.S_mo_355607
