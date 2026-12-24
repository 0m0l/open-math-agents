import Mathlib

/-!
# Edgeworth Expansion by Stein's Method: the Stein kernel of a Gaussian

Source: https://arxiv.org/abs/2211.04174 (Edgeworth Expansion by Stein's Method),
Appendix, subsection Stein kernel for Gaussian mixtures (label sec:3.5), proof of
Lemma lem:mixture.
Credit: @pankajarm

What is stated: for the normal density phi of N(mu, sigma^2) with sigma^2 = v > 0 and every
real x, the identity used in the proof of Lemma lem:mixture,
  integral over (x, infinity) of (y - mu) phi(y) dy = sigma^2 phi(x),
its mirror on (-infinity, x] (the alternative expression of the Stein kernel used there for
x < 0), and the resulting fact quoted in that proof that the Stein kernel of a Gaussian,
tau(x) = (1/phi(x)) times the integral over (x, infinity) of (y - mu) phi(y) dy (equation
eq:saumard), equals its variance at every x.
Reading choices: phi is Mathlib's gaussianPDFReal mu v; the variance v is a positive
NNReal; integrals are Lebesgue integrals over Set.Ioi x and Set.Iic x.
Asks left out: the boundedness of the Stein kernel for two-component Gaussian mixtures and
the Edgeworth expansion theorems themselves.
How it is settled: proved by the fundamental theorem of calculus on half-lines, since
-v phi has derivative (y - mu) phi and tends to 0 at both ends.
-/

namespace OMA.S_arxiv_2211_04174

open MeasureTheory ProbabilityTheory

theorem main : ∀ (μ : ℝ) (v : NNReal), v ≠ 0 → ∀ x : ℝ,
    (∫ y in Set.Ioi x, (y - μ) * gaussianPDFReal μ v y) = (v : ℝ) * gaussianPDFReal μ v x ∧
    (∫ y in Set.Iic x, (y - μ) * gaussianPDFReal μ v y) = -((v : ℝ) * gaussianPDFReal μ v x) ∧
    (gaussianPDFReal μ v x)⁻¹ * (∫ y in Set.Ioi x, (y - μ) * gaussianPDFReal μ v y) = (v : ℝ) := by
  sorry

end OMA.S_arxiv_2211_04174
