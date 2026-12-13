import Mathlib

/-!
# Local clustering of non-degenerate critical points of spherical harmonics

Source: https://mathoverflow.net/questions/306326
Credit: @agi2029

Answers MathOverflow 306326 in the negative (in the strong non-degenerate / Morse
sense, which excludes degenerate critical circles of rotated zonal harmonics):
for every M : Nat, there exist a degree d >= 1 and a nonzero degree-d spherical
harmonic p in R[x0, x1, x2] (homogeneous of degree d with Laplacian zero) that
admits at least M distinct strictly non-degenerate critical points on the unit
sphere S^2 lying strictly inside the spherical disk of geodesic radius 1/d^2
centered at the north pole (0, 0, 1).
-/

namespace OMA.S_mo_306326

open MvPolynomial

def IsSphericalHarmonic (d : ℕ) (p : MvPolynomial (Fin 3) ℝ) : Prop :=
  p ≠ 0 ∧ p.IsHomogeneous d ∧
    pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p) = 0

def OnUnitSphere (x : Fin 3 → ℝ) : Prop :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1

def InNorthPoleDisk (d : ℕ) (x : Fin 3 → ℝ) : Prop :=
  OnUnitSphere x ∧ Real.cos (1 / (d : ℝ) ^ 2) < x 2

def IsNonDegenerateSphereCriticalPoint
    (p : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) : Prop :=
  OnUnitSphere x ∧
    (∃ c : ℝ, ∀ i : Fin 3, eval x (pderiv i p) = c * x i) ∧
    (∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, v i * x i = 0) →
      (∀ w : Fin 3 → ℝ, (∑ i : Fin 3, w i * x i = 0) →
        (∑ i : Fin 3, ∑ j : Fin 3, eval x (pderiv i (pderiv j p)) * v i * w j) -
        (∑ k : Fin 3, x k * eval x (pderiv k p)) * (∑ i : Fin 3, v i * w i) = 0) →
      v = 0)

theorem main :
    ∀ M : ℕ, ∃ (d : ℕ) (p : MvPolynomial (Fin 3) ℝ) (S : Finset (Fin 3 → ℝ)),
      1 ≤ d ∧
      IsSphericalHarmonic d p ∧
      M ≤ S.card ∧
      ∀ x ∈ S, InNorthPoleDisk d x ∧ IsNonDegenerateSphereCriticalPoint p x := by
  sorry

end OMA.S_mo_306326
