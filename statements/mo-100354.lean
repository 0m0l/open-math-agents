import Mathlib

/-!
# Extreme eigenvalues of a Gaussian symmetrized matrix product

Source: https://mathoverflow.net/questions/100354 (aslan, CC BY-SA 3.0).
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The coordinates of the standard Gaussian in the Euclidean space of matrix
entries are independent standard normals. The last two events give unbounded
upper and lower spectral support via unit-vector Rayleigh quotients.
-/
namespace OMA.S_mo_100354
open Matrix MeasureTheory ProbabilityTheory
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def noise {n} (w : E n) : M n := fun i j => w (i,j)
def model {n} (X : M n) (w : E n) := Xᵀ * noise w + (noise w)ᵀ * X
def entry {n} (X : M n) (i j : Fin n) (w : E n) := model X w i j
def gram {n} (X : M n) := Xᵀ * X
def quad {n} (A : M n) (v : Fin n → ℝ) := v ⬝ᵥ (A *ᵥ v)

theorem main : ∀ (n : ℕ) (hn : 0 < n) (X : M n),
    (∀ i j, X i j = 1 ∨ X i j = -1) →
    (∀ i j k l, covariance (entry X i j) (entry X k l) (stdGaussian (E n)) =
      (if j=l then gram X i k else 0) + (if j=k then gram X i l else 0) +
      (if i=l then gram X j k else 0) + (if i=k then gram X j l else 0)) ∧
    (∀ i j, (stdGaussian (E n)).map (entry X i j) =
      gaussianReal 0 (if i=j then 4 * n else 2 * n)) ∧
    (∀ t : ℝ,
      0 < (stdGaussian (E n)) {w | ∃ v, v ⬝ᵥ v = 1 ∧ t < quad (model X w) v} ∧
      0 < (stdGaussian (E n)) {w | ∃ v, v ⬝ᵥ v = 1 ∧ quad (model X w) v < t}) := by
  sorry

end
end OMA.S_mo_100354
