import Mathlib
/-! # Techniques for finding the stationary state of a continuous-state, discrete-time Markov process
https://mathoverflow.net/questions/198314

A solvable family on the real line: transitions mix two component densities, with switching probabilities depending on which half-line contains the old state.
-/
namespace OMA.S_mo_198314
open MeasureTheory
noncomputable def g (u v : ℝ → ℝ) (p q x y : ℝ) : ℝ :=
  if x < 0 then (1-p)*u y + p*v y else q*u y + (1-q)*v y
noncomputable def f (u v : ℝ → ℝ) (p q y : ℝ) : ℝ := (q/(p+q))*u y + (p/(p+q))*v y
theorem main : ∀ (u v : ℝ → ℝ) (p q : ℝ), Integrable u → Integrable v →
  (∀ x, 0 ≤ u x ∧ 0 ≤ v x) → (∫ x, u x) = 1 → (∫ x, v x) = 1 →
  (∀ x, 0 ≤ x → u x = 0) → (∀ x, x < 0 → v x = 0) →
  0 < p → p ≤ 1 → 0 < q → q ≤ 1 →
  (∀ x y, 0 ≤ g u v p q x y) ∧ (∀ x, (∫ y, g u v p q x y) = 1) ∧
  (∀ x, 0 ≤ f u v p q x) ∧ (∫ x, f u v p q x) = 1 ∧
  ∀ y, f u v p q y = ∫ x, f u v p q x * g u v p q x y := by sorry
end OMA.S_mo_198314
