import Mathlib

/-!
# Pointwise adjoint evaluation for a Langevin Euler step

Source: https://mathoverflow.net/questions/481600
Credit: thomasharvey94 (formalization)

Consider the normalized, centered Gaussian targets on two coordinates whose
precision matrices are diagonal with entries a and 1/a. For each positive
step h the Euler proposal with identity diffusion has independent Gaussian
increments of variance h and mean displacement h times half the score.
Use independent exponential holding times of mean one. At the origin the
adjoint generator applied to the target density is its incoming density minus
its current density. An estimate using only the local density and score must
give the same value for every member of this family.

The exact integral formula and strict discrepancy below show that this local
information does not determine the answer, even for smooth normalized targets.
The last clause lower-bounds the worst error on two explicit targets.
-/
namespace OMA.S_mo_481600
open MeasureTheory Real
noncomputable section

def density (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / (2 * π)) * exp (-(a * x.1^2 + a⁻¹ * x.2^2)/2)

def score (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (-a*x.1, -a⁻¹*x.2)

/-- A single coordinate's conditional transition density at zero. -/
def kernel0 (h a x : ℝ) : ℝ :=
  (√(2*π*h))⁻¹ * exp (-((1-h*a/2)*x)^2/(2*h))

def adjoint0 (h a : ℝ) : ℝ :=
  (∫ x : ℝ, ∫ y : ℝ, density a (x,y) * kernel0 h a x * kernel0 h a⁻¹ y) -
    density a (0,0)

def inflation (h a : ℝ) : ℝ :=
  (1 + (h*a/2)^2) * (1 + (h*a⁻¹/2)^2)

theorem main : ∀ h : ℝ, 0 < h →
    (∀ a : ℝ, 0 < a →
      (∫ x : ℝ, ∫ y : ℝ, density a (x,y)) = 1 ∧
      adjoint0 h a = (1/(2*π)) * ((√(inflation h a))⁻¹ - 1)) ∧
    density 1 (0,0) = density 2 (0,0) ∧ score 1 (0,0) = score 2 (0,0) ∧
    adjoint0 h 2 < adjoint0 h 1 ∧
    (∀ E : ℝ → ℝ × ℝ → ℝ,
      (adjoint0 h 1 - adjoint0 h 2) / 2 ≤
        max |E (density 1 (0,0)) (score 1 (0,0)) - adjoint0 h 1|
            |E (density 2 (0,0)) (score 2 (0,0)) - adjoint0 h 2|) := by
  sorry

end
end OMA.S_mo_481600
