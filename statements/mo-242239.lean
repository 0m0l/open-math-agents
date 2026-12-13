import Mathlib
/-! # Holonomy group of a dense, open submanifold
https://mathoverflow.net/questions/242239

Test the proposed equality on warped planes with metric dx² + f(x)²dy².
In the orthonormal frame ∂x, f⁻¹∂y the Levi-Civita rotation form is f'(x)dy
(the sign of the transport angle is immaterial; we record inverse rotations).
Both the plane and each component of the complement of a vertical line are
convex, so every based loop used below is nullhomotopic in its domain.
-/
namespace OMA.S_mo_242239
abbrev Pt := ℝ × ℝ
/-- Piecewise C¹ parallel transport, represented by its accumulated frame angle. -/
inductive Travel (f : ℝ → ℝ) (U : Set Pt) (p : Pt) : Pt → Real.Angle → Prop
| start (hp : p ∈ U) : Travel f U p p 0
| step {q : Pt} {a : Real.Angle} (prev : Travel f U p q a)
    (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (beg : (x 0, y 0) = q) (inside : ∀ t ∈ Set.Icc (0:ℝ) 1, (x t,y t) ∈ U) :
    Travel f U p (x 1,y 1) (a + ((∫ t in (0:ℝ)..1, deriv f (x t) * deriv y t : ℝ) : Real.Angle))
def hol (f : ℝ → ℝ) (U : Set Pt) (p : Pt) : Set Real.Angle := {a | Travel f U p p a}
/-- Specialization of the proposed general equality to smooth warped metrics
and the dense open complement of any vertical line. -/
theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → (∀ x, 0 < f x) → ∀ (c : ℝ) (p : Pt), p.1 ≠ c → hol f {z | z.1 ≠ c} p = hol f Set.univ p := by sorry
end OMA.S_mo_242239
