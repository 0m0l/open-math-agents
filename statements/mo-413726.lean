import Mathlib

/-! # Sectional curvature and injectivity radius of the natural cotangent metric
https://mathoverflow.net/questions/413726

Counterexample on the round unit sphere. Identify covectors with vectors by the round metric.
Off the zero section write a vector as r e, where (x,e,x × e) is an oriented orthonormal
frame in R³. Thus the coordinates are SO(3) × (0,∞). Use the two horizontal lifts in
directions e and x × e, the unit-angle rotation of e, and ∂r, in that order.
The first three fields are the left invariant infinitesimal rotations with body axes
x × e, -e, x respectively, so their brackets are cyclic. The angular field has vertical speed r. Below are the Sasaki metric and its Koszul and curvature formulas in this frame (all coefficients depend only on r). -/
namespace OMA.S_mo_413726
noncomputable section
abbrev I := Fin 4
def weight (r : ℝ) (i : I) : ℝ := if i = 2 then r^2 else 1
def bracket (i j k : I) : ℝ := if (i,j,k) ∈ ([(0,1,2),(1,2,0),(2,0,1)] : List (I × I × I)) then 1 else if (j,i,k) ∈ ([(0,1,2),(1,2,0),(2,0,1)] : List (I × I × I)) then -1 else 0
def D (i : I) (f : ℝ → ℝ) (r : ℝ) : ℝ := if i = 3 then deriv f r else 0
def metric (r : ℝ) (i j : I) : ℝ := if i = j then weight r i else 0
def Gamma (r : ℝ) (i j k : I) : ℝ := (D i (fun t => metric t j k) r + D j (fun t => metric t i k) r - D k (fun t => metric t i j) r + bracket i j k * weight r k - bracket j k i * weight r i + bracket k i j * weight r j) / (2 * weight r k)
def sectional (r : ℝ) (i j : I) : ℝ := (D i (fun t => Gamma t j j i) r - D j (fun t => Gamma t i j i) r + ∑ a : I, (Gamma r j j a * Gamma r i a i - Gamma r i j a * Gamma r j a i - bracket i j a * Gamma r a j i)) / weight r j
/-- Failure of the curvature half of the asserted pair of bounds, for the Sasaki metric on the cotangent bundle of the round unit sphere in moving-frame components. -/
theorem main : ¬ ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ i j : I, i ≠ j → sectional r i j ≤ C := by sorry
end
end OMA.S_mo_413726
