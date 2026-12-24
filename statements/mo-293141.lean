import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/293141
Credit: @Kay0k1

Sharp conditional exponent test for SL_n. For each positive q,
take M(q,k) to be the q-mass of a matrix coefficient on shell k.
Assume exponential upper and lower estimates with arbitrarily small
exponential losses at the model rate n-1-q/2 (Haar growth n-1,
decay 1/2). Then the threshold for summability at every p+epsilon
is exactly 2(n-1), and p=2 works precisely at n=2. This does not
establish the estimates for the arithmetic quotient or identify its
spectrum. No convergence assumption at the critical exponent is used.
-/

namespace OMA.S_mo_293141

def Above (M : ℝ → ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ q : ℝ, p < q → Summable (M q)

theorem main :
    ∀ (n : ℕ) (M : ℝ → ℕ → ℝ), 2 ≤ n →
      (∀ q : ℝ, 0 < q → ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧
        ∀ k : ℕ, c * Real.exp (k * ((n : ℝ)-1-q/2-δ)) ≤ M q k ∧
          M q k ≤ C * Real.exp (k * ((n : ℝ)-1-q/2+δ))) →
      (∀ p : ℝ, 0 ≤ p → (Above M p ↔ 2 * ((n : ℝ)-1) ≤ p)) ∧
      (Above M 2 ↔ n = 2) := by
  sorry

end OMA.S_mo_293141
