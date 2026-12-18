import Mathlib

/-!
# Stochastic subgradient descent almost sure convergence

Source: https://mathoverflow.net/questions/253468
Credit: @jaredwilder

READING CHOICES:
- The question asks whether convexity and diminishing positive square-summable
  but nonsummable step sizes alone force convergence to a minimizer.
- Deterministic subgradient descent is a special case of stochastic
  subgradient descent on a singleton probability space, so a deterministic
  counterexample disproves the almost-sure assertion without stochastic noise.
- We use real one-dimensional convex functions, enough to disprove the proposed
  universal convergence statement.
- To avoid exploiting non-uniqueness of the optimizer, we require that the
  minimizer be unique.
- A subgradient g at a point a is defined by the actual supporting-line
  inequality f(a) + g*(y-a) ≤ f(y) for every y.
- The step-size series diverges to positive infinity via its partial sums;
  its squared series is summable in the usual real sense.
- The conclusion means convergence of all iterates to the unique minimizer.
-/

namespace OMA.S_mo_253468

def SubgradientAt (f : ℝ → ℝ) (a g : ℝ) : Prop :=
  ∀ y : ℝ, f a + g * (y - a) ≤ f y

def IsSubgradientDescent (f : ℝ → ℝ) (γ : ℕ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ g : ℝ, SubgradientAt f (x n) g ∧
    x (n + 1) = x n - γ n * g

/-- The proposed convergence claim for diminishing steps, with no
uniform bound on the sizes of the subgradients. -/
theorem main :
    ∀ (f : ℝ → ℝ) (γ : ℕ → ℝ) (x : ℕ → ℝ) (xstar : ℝ),
      ConvexOn ℝ Set.univ f →
      (∀ y, f xstar ≤ f y) →
      (∀ y, f y = f xstar → y = xstar) →
      (∀ n, 0 < γ n) →
      Antitone γ →
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, γ n) Filter.atTop Filter.atTop →
      Summable (fun n => (γ n) ^ 2) →
      IsSubgradientDescent f γ x →
      Filter.Tendsto x Filter.atTop (nhds xstar) := by
  sorry

end OMA.S_mo_253468
