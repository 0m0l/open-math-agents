import Mathlib

/-!
# Splitting of a random variable
Source: https://mathoverflow.net/questions/277478

The asker wants the laws of n-tuples (X_1,...,X_n) such that every random variable Y with the law of the sum
X_1+...+X_n can be split as Y = f_1(Y,W)+...+f_n(Y,W), where W is an auxiliary independent randomness and
(f_i(Y,W))_i has the law of (X_i)_i.  He knows the independent Gaussian case.

Claim: this holds for EVERY law, so the characterization is "all laws".  Formally, for every probability
measure mu on R^n (n >= 1) there is a jointly measurable f : R -> R -> R^n with f(y,w) summing to y for all
(y,w), such that, if Y has the law of the sum (the image of mu under the sum) and W is uniform on [0,1]
independent of Y (product measure), then f(Y,W) has law mu.
-/

namespace OMA.S_mo_277478

open MeasureTheory

theorem main : ∀ n : ℕ, 0 < n → ∀ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ →
    ∃ f : ℝ → ℝ → (Fin n → ℝ), Measurable (Function.uncurry f) ∧ (∀ y w, ∑ i, f y w i = y) ∧
      ((μ.map (fun x : Fin n → ℝ => ∑ i, x i)).prod (volume.restrict (Set.Icc (0:ℝ) 1))).map
        (Function.uncurry f) = μ := by
  sorry

end OMA.S_mo_277478
