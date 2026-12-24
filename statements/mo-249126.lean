import Mathlib

/-!
# Global Lipschitz regularity of multiplicative SDE coefficients

https://mathoverflow.net/questions/249126

Globally Lipschitz drift and volatility factors can give effective
coefficients that fail to be globally Lipschitz, both on the positive
state space and in the logarithmic coordinates of the answer.
-/

namespace OMA.S_mo_249126

theorem main : ∃ μ σ : ℝ → ℝ,
    LipschitzWith 1 μ ∧ LipschitzWith 1 σ ∧
    (∀ x > 0, 0 < σ x) ∧
    (¬ ∃ K, LipschitzOnWith K (fun x => μ x * x) (Set.Ioi 0)) ∧
    (¬ ∃ K, LipschitzOnWith K (fun x => σ x * x) (Set.Ioi 0)) ∧
    (¬ ∃ K, LipschitzWith K (fun y => μ (Real.exp y) - σ (Real.exp y) ^ 2 / 2)) ∧
    (¬ ∃ K, LipschitzWith K (fun y => σ (Real.exp y))) := by
  sorry

end OMA.S_mo_249126
