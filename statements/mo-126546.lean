import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact odd/even identities for the zero-rate at-the-money binomial put

Source: https://mathoverflow.net/questions/126546

The Cox–Ross–Rubinstein tree is normalized to strike and initial price
one, with zero interest and up multiplier u > 1. The down multiplier is
1/u and the risk-neutral probabilities are 1/(1+u) and u/(1+u).

At zero interest the American and European values coincide. At a fixed
multiplier, going from an odd horizon to the next even horizon changes
the price by zero. Going from an even horizon to the next odd horizon
adds the positive central-node probability times (u−1)/(u+1), the
one-step continuation gain at the strike. For the usual fixed-maturity
volatility scaling u(n) = exp(a / sqrt(n)), each positive even-horizon
price is strictly below the preceding odd-horizon price.
-/

namespace OMA.S_mo_126546

noncomputable def upProb (u : ℝ) : ℝ := 1/(1+u)

noncomputable def downProb (u : ℝ) : ℝ := u/(1+u)

noncomputable def payoff (s : ℝ) : ℝ := max (1-s) 0

noncomputable def step (u : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  upProb u * f (s*u) + downProb u * f (s/u)

noncomputable def european (u : ℝ) : ℕ → ℝ → ℝ
  | 0 => payoff
  | n+1 => step u (european u n)

noncomputable def american (u : ℝ) : ℕ → ℝ → ℝ
  | 0 => payoff
  | n+1 => fun s => max (payoff s) (step u (american u n) s)

noncomputable def lattice (u : ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, g, z => g z
  | n+1, g, z => upProb u * lattice u n g (z+1) + downProb u * lattice u n g (z-1)

noncomputable def atStrike (z : ℤ) : ℝ := if z = 0 then 1 else 0

noncomputable def centralMass (u : ℝ) (k : ℕ) : ℝ :=
  lattice u (2*k) atStrike 0

noncomputable def scaledUp (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (a / Real.sqrt (n : ℝ))

theorem main :
    (∀ (u : ℝ), 1 < u → ∀ (n : ℕ) (s : ℝ), american u n s = european u n s) ∧
    (∀ (u : ℝ), 1 < u → ∀ k : ℕ,
      0 < centralMass u k ∧
      american u (2*k+2) 1 = american u (2*k+1) 1 ∧
      american u (2*k+1) 1 - american u (2*k) 1 = centralMass u k * ((u-1)/(u+1))) ∧
    (∀ (a : ℝ), 0 < a → ∀ k : ℕ,
      american (scaledUp a (2*k+2)) (2*k+2) 1 <
        american (scaledUp a (2*k+1)) (2*k+1) 1) := by
  sorry

end OMA.S_mo_126546
