import Mathlib

/- Source: https://mathoverflow.net/questions/358006
   For every real k, use the threshold of x + x^k on x > 1.
   When k < -1 the threshold for n = 2 is the larger root.
   This gives an absolutely convergent Dirichlet series on the indicated
   half-plane. There is also a reciprocal-parameter identity for k > 0
   and explicit zeta logarithmic derivative formulas for k = 0 and 1. -/

namespace OMA.S_mo_358006

open MeasureTheory

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1), ArithmeticFunction.vonMangoldt n

noncomputable def F (s : ℂ) (k : ℝ) : ℂ :=
  s * (∫ x in Set.Ioi (1 : ℝ), (psi (x + x^k) : ℂ) * (x : ℂ)^(-s-1))

noncomputable def zetaLogDeriv (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s

noncomputable def binomialWeight (s : ℂ) (m : ℕ) : ℂ :=
  (∏ j ∈ Finset.range m, (s + j)) / (Nat.factorial m : ℂ)

theorem main :
    (∀ (k : ℝ) (s : ℂ), max 1 k < s.re →
      ∃ a : ℕ → ℝ,
        (∀ n, 1 ≤ a n) ∧
        (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
          ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) ∧
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
        F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
    (∀ (k : ℝ) (s : ℂ), 0 < k → max 1 k < s.re →
      F s k = F (s / k) k⁻¹) ∧
    (∀ s : ℂ, 1 < s.re →
      F s 1 = -(2 : ℂ)^s * zetaLogDeriv s ∧
      Summable (fun m : ℕ => binomialWeight s m * zetaLogDeriv (s + m)) ∧
      F s 0 = -(∑' m : ℕ, binomialWeight s m * zetaLogDeriv (s + m))) := by
  sorry

end OMA.S_mo_358006
