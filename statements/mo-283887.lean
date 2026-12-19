import Mathlib

/-!
Source: https://mathoverflow.net/questions/283887
Credit: @kent234535

Scope: the universal input-derivative constraint, which the post identifies
as the difficult part of the optimization. Arbitrary finite sets of exact
value and derivative queries cannot certify it without extra assumptions,
even for strictly positive two-outcome analytic probability models with
uniformly close probabilities. The example uses the actual interval of
inputs, and permits a violation of any requested size beyond the bound.
The second assertion gives a positive certificate for each derivative
component if a Lipschitz bound and a covering radius are available.
-/

open Set

namespace OMA.S_mo_283887

def interval : Set ℝ := Icc 0 1

def isProbabilityComponent (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ interval, 0 < f x ∧ f x < 1

/-- A bound on both derivatives of the distribution with components
    f and 1-f is exactly an absolute bound on the first derivative. -/
def isDerivativeFeasible (f : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ interval, |deriv f x| ≤ C

theorem main :
    (∀ (samples : Finset ℝ), (↑samples : Set ℝ) ⊆ interval →
      ∀ C height radius : ℝ, 0 < C → C ≤ height → 0 < radius →
        ∃ f g : ℝ → ℝ,
          (∀ x, AnalyticAt ℝ f x ∧ AnalyticAt ℝ g x) ∧
          isProbabilityComponent f ∧ isProbabilityComponent g ∧
          (∀ x ∈ interval, |f x - g x| ≤ radius) ∧
          (∀ x ∈ samples, f x = g x ∧ deriv f x = deriv g x) ∧
          isDerivativeFeasible f C ∧
          ∃ x ∈ Ioo (0 : ℝ) 1, x ∉ samples ∧ height < deriv g x) ∧
    (∀ (X : Type) [PseudoMetricSpace X] (domain : Set X) (samples : Finset X),
      (↑samples : Set X) ⊆ domain →
      ∀ (componentDerivative : X → ℝ) (L radius C : ℝ), 0 ≤ L →
      (∀ x ∈ domain, ∀ y ∈ domain,
        |componentDerivative x - componentDerivative y| ≤ L * dist x y) →
      (∀ x ∈ domain, ∃ s ∈ samples, dist x s ≤ radius) →
      (∀ s ∈ samples, componentDerivative s ≤ C - L * radius) →
      ∀ x ∈ domain, componentDerivative x ≤ C) := by
  sorry

end OMA.S_mo_283887
