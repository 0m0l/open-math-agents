import Mathlib

/-!
# Left Bousfield localisation of trivial model structures
Source: https://mathoverflow.net/questions/446319

Counterexample for a general category, already among posets. A subset gives a full
subcategory; `L x` is its least element above `x`. An arrow is inverted exactly
when its endpoints have equal reflections. In a poset a square commutes automatically,
and the diagonal for a square from `u ≤ v` to `z ≤ y` exists exactly if `v ≤ z`.
-/
namespace OMA.S_mo_446319

theorem main : ∃ (P : Type) (_ : PartialOrder P) (D : Set P) (L : P → P),
    (∀ x, L x ∈ D ∧ x ≤ L x ∧ ∀ d ∈ D, x ≤ d → L x ≤ d) ∧
    ∃ x y : P, x ≤ y ∧ ¬ ∃ z : P, x ≤ z ∧ z ≤ y ∧ L x = L z ∧
      ∀ u v : P, u ≤ v → L u = L v → u ≤ z → v ≤ y → v ≤ z := by
  sorry

end OMA.S_mo_446319
