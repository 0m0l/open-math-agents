import Mathlib

namespace OMA.S_mo_483137

open scoped ContDiff
open Metric

variable {n r : ℕ}

abbrev Coord (m r : ℕ) := (Fin m → ℂ) × (Fin r → ℂ)
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

-- The quotient of x ≠ 0 by these nonzero complex scalings is Tot(⊕ O(-dⱼ)).
noncomputable def scale (d : Fin r → ℤ) (a : ℂ) (z : Coord n r) : Coord n r :=
  (a • z.1, fun j => a ^ (-d j) * z.2 j)

def Vertical (d : Fin r → ℤ) (z v : Coord n r) : Prop :=
  ∃ a : ℂ, v = (a • z.1, fun j => -(d j : ℂ) * a * z.2 j)

-- The pullback metric is invariant, has precisely the orbit directions as kernel,
-- is Hermitian, and its fundamental two-form is closed.
def Kahler (d : Fin r → ℤ) (g : Coord n r → Form (Coord n r)) : Prop :=
  ContDiffOn ℝ ∞ g {z | z.1 ≠ 0} ∧
  ∀ z, z.1 ≠ 0 →
    (∀ a : ℂ, a ≠ 0 → ∀ u v,
      g (scale d a z) (scale d a u) (scale d a v) = g z u v) ∧
    (∀ u v, g z u v = g z v u) ∧
    (∀ u, Vertical d z u → ∀ v, g z u v = 0) ∧
    (∀ u, ¬ Vertical d z u → 0 < g z u u) ∧
    (∀ u v, g z (Complex.I • u) (Complex.I • v) = g z u v) ∧
    ∀ u v w, fderiv ℝ g z u (Complex.I • v) w +
      fderiv ℝ g z v (Complex.I • w) u + fderiv ℝ g z w (Complex.I • u) v = 0

-- Uniform coordinate characterization of bounded geometry. Charts centered at
-- each point lift over the contractible unit ball to homogeneous coordinates.
def BoundedGeometry (d : Fin r → ℤ) (g : Coord (n+1) r → Form (Coord (n+1) r)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ → ℝ, ∀ z, z.1 ≠ 0 →
    ∃ F : Coord n r → Coord (n+1) r, F 0 = z ∧
      ContDiffOn ℝ ∞ F (ball 0 1) ∧
      (∀ x ∈ ball 0 1, (F x).1 ≠ 0) ∧
      (∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ∀ a : ℂ, a ≠ 0 →
        F x = scale d a (F y) → x = y) ∧
      ∀ v : Coord n r,
        let q := fun x => g (F x) (fderiv ℝ F x v) (fderiv ℝ F x v)
        ∀ x ∈ ball 0 1, c * ‖v‖ ^ 2 ≤ q x ∧
          ∀ k : ℕ, ‖iteratedFDeriv ℝ k q x‖ ≤ C k * ‖v‖ ^ 2

-- The original existence question, with n+1 homogeneous coordinates on ℙⁿ.
theorem main : ∀ (n r : ℕ) (d : Fin r → ℤ),
    (∀ j, 0 < d j) → (∑ j, d j) = (n : ℤ) + 1 →
    ∃ g : Coord (n+1) r → Form (Coord (n+1) r), Kahler d g ∧ BoundedGeometry d g := by sorry

end OMA.S_mo_483137
