import Mathlib

/-!
# A cyclic system of four equations with the unique positive solution x₁ = x₂ = x₃ = x₄ = 1

Source: https://mathoverflow.net/questions/463096

Let $x_1,x_2,x_3,x_4>0$. Consider the cyclic system of equations
$$2 + x_2 + x_3 + x_4 + x_2 x_3 x_4 - 2\left(\frac{x_2}{\sqrt{x_1x_2}} + \frac{x_3}{\sqrt{x_1x_3}}
  + \frac{x_4}{\sqrt{x_1x_4}}\right) = 0,$$
$$2 + x_1 + x_3 + x_4 + x_1 x_3 x_4 - 2\left(\frac{x_1}{\sqrt{x_1x_2}} + \frac{x_3}{\sqrt{x_2x_3}}
  + \frac{x_4}{\sqrt{x_2x_4}}\right) = 0,$$
$$2 + x_1 + x_2 + x_4 + x_1 x_2 x_4 - 2\left(\frac{x_1}{\sqrt{x_1x_3}} + \frac{x_2}{\sqrt{x_2x_3}}
  + \frac{x_4}{\sqrt{x_3x_4}}\right) = 0,$$
$$2 + x_1 + x_2 + x_3 + x_1 x_2 x_3 - 2\left(\frac{x_1}{\sqrt{x_1x_4}} + \frac{x_2}{\sqrt{x_2x_4}}
  + \frac{x_3}{\sqrt{x_3x_4}}\right) = 0.$$
The question asserts that this system has only one solution, namely $x_1=\dots=x_4=1$, and asks
for a conceptual reason why.

`main` states the asserted fact: for positive reals $x_1,\dots,x_4$, the four equations hold if
and only if $x_1=x_2=x_3=x_4=1$. A disproof would exhibit a second positive solution, or show
that $(1,1,1,1)$ is not a solution.

Formalization notes:
* The variables range over positive reals, as in the question (`0 < xᵢ` hypotheses), so all the
  square roots are of positive numbers and all the denominators are nonzero; `Real.sqrt` and
  real division therefore agree with their usual meaning here.
* The four equations are transcribed literally, term by term, in the order of the question.
* Only one solution, namely all equal to 1, is stated as an equivalence: the system holds iff
  every `xᵢ = 1`. This covers both that `(1,1,1,1)` is a solution and that it is the only one.
-/

namespace OMA.S_mo_463096

theorem main : ∀ x₁ x₂ x₃ x₄ : ℝ, 0 < x₁ → 0 < x₂ → 0 < x₃ → 0 < x₄ →
    ((2 + x₂ + x₃ + x₄ + x₂ * x₃ * x₄ - 2 * (x₂ / Real.sqrt (x₁ * x₂) +
        x₃ / Real.sqrt (x₁ * x₃) + x₄ / Real.sqrt (x₁ * x₄)) = 0 ∧
      2 + x₁ + x₃ + x₄ + x₁ * x₃ * x₄ - 2 * (x₁ / Real.sqrt (x₁ * x₂) +
        x₃ / Real.sqrt (x₂ * x₃) + x₄ / Real.sqrt (x₂ * x₄)) = 0 ∧
      2 + x₁ + x₂ + x₄ + x₁ * x₂ * x₄ - 2 * (x₁ / Real.sqrt (x₁ * x₃) +
        x₂ / Real.sqrt (x₂ * x₃) + x₄ / Real.sqrt (x₃ * x₄)) = 0 ∧
      2 + x₁ + x₂ + x₃ + x₁ * x₂ * x₃ - 2 * (x₁ / Real.sqrt (x₁ * x₄) +
        x₂ / Real.sqrt (x₂ * x₄) + x₃ / Real.sqrt (x₃ * x₄)) = 0) ↔
      (x₁ = 1 ∧ x₂ = 1 ∧ x₃ = 1 ∧ x₄ = 1)) := by
  sorry

end OMA.S_mo_463096
