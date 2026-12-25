import Mathlib

/-!
Source: https://mathoverflow.net/questions/235311
Credit: @Kay0k1

CR / Levi-form invariants and obstructions for strictly pseudoconvex boundaries of
complex dimension 2 Stein domains (where the contact plane xi has real dimension 2):
Let V be a 2-dimensional real vector space with a complex structure J (J^2 = -I)
and a non-degenerate alternating form omega (modeling d alpha|_xi).
The Levi form is L(v, w) = omega(v, J w).
We prove:
1. If L is symmetric and strictly positive definite (strict pseudoconvexity), then
   omega(v, w) = L(J v, w) and for any linear isomorphism phi : V ->ₗ[R] V that
   is J-linear (CR: phi ∘ J = J ∘ phi) and scales omega by a nonzero scalar c
   (phi* omega = c * omega), the scalar c must be STRICTLY POSITIVE (c > 0) and
   phi scales the Levi metric L by the exact same factor c > 0.
2. Consequently, there is a sharp CR/contact obstruction: no CR automorphism of a
   strictly pseudoconvex 2-plane (xi, J) can reverse the sign of d alpha|_xi (c < 0),
   and in the explicit canonical model C^2 (where xi = R^2 with J(x, y) = (-y, x) and
   omega((x1, y1), (x2, y2)) = x1*y2 - y1*x2), the orientation-reversing reflection
   R(x, y) = (x, -y) satisfies R* omega = -omega and strictly flips the sign of the
   Levi form (hence cannot be a CR diffeomorphism).
-/

namespace OMA.S_mo_235311

/-- Standard complex structure J(x, y) = (-y, x) on the 2D contact plane R^2. -/
def stdJ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.2, p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

/-- Standard symplectic/contact curvature 2-form d alpha(v, w) = v.1 * w.2 - v.2 * w.1. -/
def stdOmega (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-- Standard Levi form L(v, w) = omega(v, J w) = v.1 * w.1 + v.2 * w.2. -/
def stdLevi (v w : ℝ × ℝ) : ℝ := stdOmega v (stdJ w)

/-- Orientation-reversing reflection R(x, y) = (x, -y). -/
def refl : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

theorem main :
    (∀ v : ℝ × ℝ, stdJ (stdJ v) = -v) ∧
    (∀ v w : ℝ × ℝ, stdLevi v w = v.1 * w.1 + v.2 * w.2) ∧
    (∀ v : ℝ × ℝ, v ≠ 0 → 0 < stdLevi v v) ∧
    (∀ (φ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (c : ℝ),
      (∀ v, φ (stdJ v) = stdJ (φ v)) →
      (∀ v w, stdOmega (φ v) (φ w) = c * stdOmega v w) →
      (∀ v w, stdLevi (φ v) (φ w) = c * stdLevi v w) ∧
      (φ ≠ 0 → 0 < c)) ∧
    (∀ v w : ℝ × ℝ, stdOmega (refl v) (refl w) = -stdOmega v w) ∧
    (¬ ∃ (φ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      (∀ v, φ (stdJ v) = stdJ (φ v)) ∧
      (∀ v w, stdOmega (φ v) (φ w) = -stdOmega v w)) := by
  sorry

end OMA.S_mo_235311
