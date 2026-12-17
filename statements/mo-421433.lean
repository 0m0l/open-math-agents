import Mathlib
/-! # Scalar curvature of homogeneous bounded domains
https://mathoverflow.net/questions/421433

Real Riemannian interpretation. Identify the complex plane with its two real
coordinates. We exhibit a bounded square with a global smooth coordinate
system, a metric in those coordinates, and transitive translation isometries.
Scalar curvature is computed by the coordinate Christoffel/Ricci formulas.
-/
namespace OMA.S_mo_421433
open scoped ContDiff
abbrev P := ℝ × ℝ
abbrev I := Fin 2
abbrev Tensor := I → I → P → ℝ
noncomputable def partialD (i : I) (f : P → ℝ) (p : P) := fderiv ℝ f p (if i = 0 then (1,0) else (0,1))
noncomputable def gamma (g h : Tensor) (k i j : I) (p : P) := (∑ l, h k l p * (partialD i (g j l) p + partialD j (g i l) p - partialD l (g i j) p)) / 2
noncomputable def scalar (g h : Tensor) (p : P) := ∑ i, ∑ j, h i j p * ∑ k, (partialD k (gamma g h k i j) p - partialD j (gamma g h k i k) p + ∑ l, (gamma g h k k l p * gamma g h l i j p - gamma g h k j l p * gamma g h l i k p))

def side := Set.Ioo (-(Real.pi/2)) (Real.pi/2)
def square := side ×ˢ side

theorem main : ∃ (F G : P → P) (g h : Tensor),
    (∀ p ∈ square, ContDiffAt ℝ ∞ F p ∧ G (F p) = p) ∧
    ContDiff ℝ ∞ G ∧ (∀ u, G u ∈ square ∧ F (G u) = u) ∧
    (∀ i j, ContDiff ℝ ∞ (g i j)) ∧ (∀ i j p, g i j p = g j i p) ∧
    (∀ p (v : I → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, v i * g i j p * v j) ∧
    (∀ i j p, ∑ k, g i k p * h k j p = if i = j then 1 else 0) ∧
    (∀ x ∈ square, ∀ y ∈ square, ∃ a : P, G (F x + a) = y ∧ ∀ i j u, g i j (u+a) = g i j u) ∧
    (∀ u, scalar g h u = 0) := by sorry
end OMA.S_mo_421433
