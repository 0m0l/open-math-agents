import Mathlib

/-!
# Brualdi's support criterion for countably many rows

Source: https://mathoverflow.net/questions/283744
Credit: @Laren-Hagen

The question extends Theorem 8.1.7 of Brualdi's *Combinatorial Matrix Classes*.
The pattern specifies exactly which entries are positive. The equality clause
of the support condition is also stated in Theorem 1 of G. Dahl,
*Transportation matrices with staircase patterns and majorization*,
https://doi.org/10.1016/j.laa.2008.05.019.
-/

namespace OMA.S_mo_283744

/-- An arbitrary set of rows may be infinite. Its mass is the sum of their margins. -/
noncomputable def rowMass (r : ℕ → ℝ) (K : Set ℕ) : ℝ := ∑' i : K, r i

/-- If rows in `K` can send mass only to columns in `L`, those columns must have
enough capacity. Equality means that no row outside `K` can send mass into `L`.
Including the boundary cuts accounts for a row or column with empty support. -/
def supportCondition {n : ℕ} (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop) : Prop :=
  ∀ (K : Set ℕ) (L : Finset (Fin n)),
    (∀ i ∈ K, ∀ j ∉ L, ¬ W i j) →
      rowMass r K ≤ ∑ j ∈ L, s j ∧
        (rowMass r K = ∑ j ∈ L, s j ↔ ∀ i ∉ K, ∀ j ∈ L, ¬ W i j)

/-- Does the finite support criterion extend to countably many rows, finitely
many columns, and positive real margins of total mass one? -/
theorem main : ∀ (n : ℕ) (r : ℕ → ℝ) (s : Fin n → ℝ) (W : ℕ → Fin n → Prop),
    (∀ i, 0 < r i) → (∀ j, 0 < s j) → HasSum r 1 → (∑ j, s j) = 1 →
    ((∃ A : Matrix ℕ (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 < A i j ↔ W i j) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, HasSum (fun i => A i j) (s j))) ↔
      supportCondition r s W) := by
  sorry

end OMA.S_mo_283744

