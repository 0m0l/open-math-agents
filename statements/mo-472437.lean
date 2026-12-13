import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive uniform lower bound for sigmoid approximation of a poset

https://mathoverflow.net/questions/472437

The preference matrix encodes a finite partial order. The question asserts that
for each such matrix the sum of absolute fitting errors is bounded below by
a strictly positive constant over all score vectors.
-/

namespace OMA.S_mo_472437

def IsPreference {n : ℕ} (order : PartialOrder (Fin n)) (p : Fin n → Fin n → ℝ) :
    Prop :=
  (∀ i j, p i j ∈ Set.Icc 0 1) ∧
  (∀ i j, p i j = 1 - p j i) ∧
  (∀ i, p i i = 1 / 2) ∧
  (∀ i j, i ≠ j → (order.le i j ↔ p i j < 1 / 2)) ∧
  (∀ i j, i ≠ j → ((¬ order.le i j ∧ ¬ order.le j i) ↔ p i j = 1 / 2))

noncomputable def loss {n : ℕ} (p : Fin n → Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, |Real.sigmoid (a i - a j) - p i j|

theorem main : ∀ (n : ℕ) (order : PartialOrder (Fin n)) (p : Fin n → Fin n → ℝ),
    IsPreference order p → ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ loss p a := by
  sorry

end OMA.S_mo_472437
