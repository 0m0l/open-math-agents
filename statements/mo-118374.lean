import Mathlib

/-!
# Quantitative Weierstrass Approximation and Paley-Wiener for the Laplace Transform II

Source: https://mathoverflow.net/questions/118374
Credit: @bufoproover

Let `a` be real-valued and smooth on the closed interval `[0,1]`, and let
`H` be real-valued, smooth, and strictly positive on the entire closed
square `[0,1] × [0,1]`. Suppose that
`|λ ∫₀¹ exp(λ ∫ₛ¹ H(r, 1/λ) dr) a(s) ds|` is bounded above by a single
finite real constant for all real `λ > 1`.

Must `a(1) = 0`? Must `a` vanish identically on `[0,1]`?
The two negative answers are stated separately: each proposed implication
admits a counterexample satisfying all the hypotheses.

Smoothness is interpreted using `ContDiffOn` on the indicated closed sets.
The functions are represented on ambient real spaces, but their values
outside those sets are irrelevant. Both integrals use Lebesgue measure
with the indicated limits.
-/

namespace OMA.S_mo_118374

open MeasureTheory
open scoped ContDiff

def Admissible (a : ℝ → ℝ) (H : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ a (Set.Icc 0 1) ∧
  ContDiffOn ℝ ∞ H (Set.prod (Set.Icc 0 1) (Set.Icc 0 1)) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < H (s, x)) ∧
  (∃ C : ℝ, ∀ lam : ℝ, 1 < lam →
    |lam * (∫ s in (0 : ℝ)..1,
      Real.exp (lam * (∫ r in s..1, H (r, 1 / lam))) * a s)| ≤ C)

theorem main :
    (¬ (∀ (a : ℝ → ℝ) (H : ℝ × ℝ → ℝ), Admissible a H → a 1 = 0)) ∧
    (¬ (∀ (a : ℝ → ℝ) (H : ℝ × ℝ → ℝ), Admissible a H →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, a s = 0)) := by
  sorry

end OMA.S_mo_118374
