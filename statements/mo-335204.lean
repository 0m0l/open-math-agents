import Mathlib

/-!
# Gaussian threshold spacing and the double sum in MathOverflow 335204

Source: https://mathoverflow.net/questions/335204
Formalization: thomasharvey94

There are m=N-1 thresholds for N reconstruction levels. This is the symmetric
interpretation explicitly used in the source's even-N derivative formula.
The result gives an exact single-sum calculation and stationary-point equation
for every N≥3, and identifies optimization of the ratio with optimization of
the diagonal uniform-quantizer distortion. Published high-rate consequences
are discussed separately in the companion; the empirical exponents in the
question are approximations over finite sample sizes.
-/

namespace OMA.S_mo_335204
open Finset MeasureTheory Set
noncomputable section

def density := ProbabilityTheory.gaussianPDFReal 0 1
def cdf (t : ℝ) := ∫ z in Iic t, density z
def offset (m j : ℕ) : ℝ := (j : ℝ) - ((m : ℝ)-1)/2
def densitySum (m : ℕ) (x : ℝ) := ∑ j ∈ range m, density (offset m j*x)
def pairSum (m : ℕ) (x : ℝ) :=
  ∑ i ∈ range m, ∑ j ∈ range m,
    cdf (-(offset m (max i j)*x)) * cdf (offset m (min i j)*x)
def ratio (m : ℕ) (x : ℝ) := (densitySum m x)^2 / pairSum m x
def distortion (m : ℕ) (g x : ℝ) := 1-2*g*densitySum m x + g^2*pairSum m x

theorem main : ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 0 < x →
    (pairSum m x = ((m : ℝ)/2)^2 +
      2*∑ j ∈ range m, offset m j * cdf (-(offset m j*x))) ∧
    (deriv (ratio m) x = 0 ↔ densitySum m x = x * pairSum m x) ∧
    (∀ g : ℝ, 0 < g → distortion m g g ≤ distortion m g x) ∧
    ((∀ y : ℝ, 0 < y → ratio m y ≤ ratio m x) ↔
      (∀ y : ℝ, 0 < y → distortion m x x ≤ distortion m y y)) ∧
    ((∀ y : ℝ, 0 < y → ratio m y ≤ ratio m x) →
      distortion m x x = 1 - ratio m x) := by
  sorry

end
end OMA.S_mo_335204
