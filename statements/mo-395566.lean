import Mathlib

/-!
# Approximating a subclass of $L^2(\mathbb{R})$ by Schwartz functions within similar subclass

Source: https://mathoverflow.net/questions/395566
Credit: @bufoproover

Can every real-valued nonnegative $L^2$ function on the half-line whose Laguerre
coefficients are all nonnegative be approximated in $L^2$ by real-valued
nonnegative Schwartz functions on the half-line whose Laguerre coefficients are
also all nonnegative?

The half-line is $[0,\infty)$ with restricted Lebesgue measure. Nonnegativity
for an $L^2$ class means almost-everywhere nonnegativity. The Laguerre basis
is indexed by $n=0,1,2,\ldots$. Its $n$th function is $e^{-x/2}L_n(x)$, where
$L_n(x)=\sum_{k=0}^n \binom{n}{k}(-x)^k/k!$. The $n$th coefficient is the
real $L^2$ inner product with this basis function, written as the integral
of the product. Nonnegative coefficients may be zero; the approximant is
not required to preserve zero coefficients exactly.

A Schwartz function on the half-line is the restriction of a Schwartz
function on $\mathbb{R}$. It must be nonnegative at every point of the
half-line, including zero, with no sign requirement outside the half-line.
For every real $\varepsilon>0$, a solution is such a function whose $L^2$
class has all Laguerre coefficients nonnegative and is at $L^2$ distance
strictly less than $\varepsilon$ from the given class.
-/

namespace OMA.S_mo_395566

open MeasureTheory
open scoped BigOperators

noncomputable def halfLineMeasure : Measure ℝ :=
  volume.restrict (Set.Ici (0 : ℝ))

noncomputable def laguerreFunction (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x / 2) *
    (∑ k ∈ Finset.range (n + 1),
      ((Nat.choose n k : ℝ) / (Nat.factorial k : ℝ)) * (-x) ^ k)

noncomputable def laguerreCoeff (f : Lp ℝ 2 halfLineMeasure) (n : ℕ) : ℝ :=
  ∫ x, f x * laguerreFunction n x ∂halfLineMeasure

theorem main :
    ∀ f : Lp ℝ 2 halfLineMeasure,
      (∀ᵐ x ∂halfLineMeasure, 0 ≤ f x) →
      (∀ n : ℕ, 0 ≤ laguerreCoeff f n) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (φ : SchwartzMap ℝ ℝ) (g : Lp ℝ 2 halfLineMeasure),
          (∀ x : ℝ, 0 ≤ x → 0 ≤ φ x) ∧
          ((g : ℝ → ℝ) =ᵐ[halfLineMeasure] (φ : ℝ → ℝ)) ∧
          (∀ n : ℕ, 0 ≤ laguerreCoeff g n) ∧
          ‖f - g‖ < ε := by
  sorry

end OMA.S_mo_395566
