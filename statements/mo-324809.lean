import Mathlib

/-! The coordinate change underlying Shepp's proof of the XYZ theorem
turns the order into the product order. The transformed box is a sublattice
defined by lower and upper bounds on the differences, so distributivity and
the coordinate formulas for meet and join follow from the product lattice.
The reversed first coordinate uses a weak inequality in the reflexive order.

Source: https://mathoverflow.net/questions/324809
-/

namespace OMA.S_mo_324809

def box (m : ℤ) (n : ℕ) : Set (ℤ × (Fin n → ℤ)) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ m ∧ ∀ i, 1 ≤ x.2 i ∧ x.2 i ≤ m}

def centers {n : ℕ} (x : ℤ × (Fin n → ℤ)) : ℤ × (Fin n → ℤ) :=
  (-x.1, fun i => x.2 i - x.1)

theorem main :
    ∀ (m : ℤ) (n : ℕ), ∃ S : Sublattice (ℤ × (Fin n → ℤ)),
      (S : Set (ℤ × (Fin n → ℤ))) =
        {x | -m ≤ x.1 ∧ x.1 ≤ -1 ∧ ∀ i, 1 + x.1 ≤ x.2 i ∧ x.2 i ≤ m + x.1} ∧
      ∃ e : box m n ≃ S,
        (∀ x, (e x : ℤ × (Fin n → ℤ)) = centers x) ∧
        (∀ x y, e x ≤ e y ↔ y.1.1 ≤ x.1.1 ∧
          ∀ i, x.1.2 i - x.1.1 ≤ y.1.2 i - y.1.1) ∧
        ∀ x y,
          (e.symm (e x ⊓ e y) : ℤ × (Fin n → ℤ)) =
            (max x.1.1 y.1.1, fun i =>
              min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + max x.1.1 y.1.1) ∧
          (e.symm (e x ⊔ e y) : ℤ × (Fin n → ℤ)) =
            (min x.1.1 y.1.1, fun i =>
              max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + min x.1.1 y.1.1) := by sorry

end OMA.S_mo_324809
