import Mathlib

/-!
# Sampling an additive convolution root of a lognormal law

Source: https://mathoverflow.net/questions/339271

The input is the mean and variance of the Gaussian before exponentiation, the
integer root order, and a uniform draw. Evaluate the lognormal Laplace
transform at the nonnegative integers and take its nonnegative roots. These
are the moments after sending a summand `x` to `exp (-x)`. Bernstein
polynomials evaluated against those moments reconstruct the distribution
function, which is inverted to produce the draw. The existence of the i.i.d.
decomposition is the premise in the question.
-/

namespace OMA.S_mo_339271

open MeasureTheory ProbabilityTheory Filter Set Polynomial
open scoped unitInterval Topology BigOperators NNReal

noncomputable section

universe u

/-- Laplace samples of the given lognormal law, raised to the root order. -/
def rootMoment (m : ℝ) (v : ℝ≥0) (k n : ℕ) : ℝ :=
  (∫ z, Real.exp (-(n : ℝ) * Real.exp z) ∂gaussianReal m v) ^ (1 / (k : ℝ))

/-- Integrate a polynomial by applying the moment sequence to its coefficients. -/
def momentSum (M : ℕ → ℝ) (p : ℝ[X]) : ℝ :=
  p.sum fun j a => a * M j

/-- Continuous upper approximations to the indicator of `y ≥ exp (-x)`. -/
def cutoff (x : ℝ) (j : ℕ) : C(I, ℝ) :=
  ⟨fun y => max 0 (1 - (j : ℝ) * max 0 (Real.exp (-x) - (y : ℝ))), by fun_prop⟩

/-- The distribution function expressed entirely in terms of the given lognormal law. -/
def recoveredCDF (m : ℝ) (v : ℝ≥0) (k : ℕ) (x : ℝ) : ℝ :=
  limUnder atTop fun j : ℕ => limUnder atTop fun n : ℕ =>
    ∑ i : Fin (n + 1), cutoff x j (bernstein.z i) *
      momentSum (rootMoment m v k) (bernsteinPolynomial ℝ n (i : ℕ))

/-- Return the lower generalized inverse at a uniform input. -/
def sample (m : ℝ) (v : ℝ≥0) (k : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ recoveredCDF m v k x} else 0

theorem main :
    ∀ (m : ℝ) (v : ℝ≥0) (k : ℕ), 2 ≤ k →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin k → Ω → ℝ) (i : Fin k),
      (∀ j, Measurable (X j)) → iIndepFun X P →
      (∀ j, IdentDistrib (X j) (X i) P P) →
      IdentDistrib (fun ω => ∑ j, X j ω) Real.exp P (gaussianReal m v) →
      (∀ x, recoveredCDF m v k x = cdf (P.map (X i)) x) ∧
        Measurable (sample m v k) ∧
        (volume.restrict (Ioo (0 : ℝ) 1)).map (sample m v k) = P.map (X i) := by
  sorry

end

end OMA.S_mo_339271
