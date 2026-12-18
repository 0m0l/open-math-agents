import Mathlib

/-!
# Topological degree mod 2 and polynomial degree
Source: https://mathoverflow.net/questions/258767

The asker asks whether the order of a polynomial at the origin agrees
modulo two with the degree of its normalized composition with a
norm-preserving homeomorphism on the circle in a complex line.

The answer is negative. This statement exhibits all the required data
in dimension two, with radius one and the second coordinate line. A
global norm-preserving homeomorphism fixing the origin supplies the
required germ. The zero condition is imposed on the line and its image
in the closed unit ball. A uniform lower bound of order k on both lines
keeps the example away from a vanishing leading term in any direction.
The degree of the normalized circle map is
given by the increment of a continuous lift to real angles in one
positive turn, divided by the period. The order of the polynomial is
the minimum total degree of a nonzero monomial. The page has no answer.
-/

namespace OMA.S_mo_258767

open scoped unitInterval

noncomputable def planeNorm (z : ℂ × ℂ) : ℝ := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

def line : Set (ℂ × ℂ) := {z | z.1 = 0}

noncomputable def value (g : MvPolynomial (Fin 2) ℂ) (z : ℂ × ℂ) : ℂ :=
  MvPolynomial.eval ![z.1, z.2] g

def orderAtOrigin (g : MvPolynomial (Fin 2) ℂ) (k : ℕ) : Prop :=
  (∃ e ∈ g.support, e.sum (fun _ a => a) = k) ∧
  ∀ e ∈ g.support, k ≤ e.sum (fun _ a => a)

def circleDegree (h : C(Circle, Circle)) (d : ℤ) : Prop :=
  ∃ a : C(I, ℝ),
    (∀ t : I, Circle.exp (a t) = h (Circle.exp (2 * Real.pi * t.val))) ∧
    a 1 - a 0 = (d : ℝ) * (2 * Real.pi)

theorem main :
    ∃ (g : MvPolynomial (Fin 2) ℂ) (F : (ℂ × ℂ) ≃ₜ (ℂ × ℂ))
      (k : ℕ) (d : ℤ) (h : C(Circle, Circle)),
      F 0 = 0 ∧ (∀ z, planeNorm (F z) = planeNorm z) ∧
      (∀ z ∈ F '' line ∪ line, planeNorm z ≤ 1 → (value g z = 0 ↔ z = 0)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ z ∈ F '' line ∪ line,
        c * planeNorm z ^ k ≤ ‖value g z‖) ∧
      (∀ z : Circle, (h z : ℂ) = value g (F (0, (z : ℂ))) /
        (‖value g (F (0, (z : ℂ)))‖ : ℂ)) ∧
      orderAtOrigin g k ∧ circleDegree h d ∧ d % 2 ≠ (k : ℤ) % 2 := by
  sorry

end OMA.S_mo_258767
