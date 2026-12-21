import Mathlib

/-!
# A nonalgebraizable bundle, MO 359235

On the smooth noncompact quasiprojective base ℙ¹ × 𝔸¹, take the product
with 𝔸¹ of the Hopf fibration
  (ℂ² ∖ 0) / exp(ℤ) ⟶ ℙ¹.
The charts below use (x,y) and its swap. They conjugate the action to
scaling the second factor of ℂ × ℂ*, with holomorphic transition
(z,t) ↦ (1/z,z t). Thus they descend to a holomorphic fiber bundle.
The fiber ℂ*/exp(ℤ) is ℂ/(ℤ + 2πiℤ), a one-dimensional compact complex
torus and hence a smooth projective elliptic curve.

We calculate the total space of the compact slice as a topological
quotient, with an open quotient map onto S³ × (ℝ/ℤ). Here we use the
product norm on ℂ². Its unit sphere is homeomorphic to the Euclidean
3-sphere by radial projection. The fundamental group of the product is
ℤ, so by the degree-one Hurewicz and universal coefficient theorems
the first rational cohomology is Hom(ℤ,ℚ). We check its odd rank.

An algebraization of this bundle would restrict over ℙ¹ × {0} to a smooth
proper complex algebraic surface. Such a surface is projective and has
even first Betti number by Hodge symmetry. This contradicts the calculation.
The extra affine factor keeps the entire compact slice, important because
restricting the fibration to one affine chart would trivialize it.
-/

namespace OMA.S_mo_359235

abbrev Plane := ℂ × ℂ
abbrev Punctured := (({0}ᶜ : Set Plane) : Type)
abbrev Sphere3 := ↥(Metric.sphere (0 : Plane) 1)

noncomputable def chartX (p : Plane) : Plane := (p.2 / p.1, p.1)

noncomputable def undoX (p : Plane) : Plane := (p.2, p.1 * p.2)

noncomputable def switchChart (p : Plane) : Plane := (p.1⁻¹, p.1 * p.2)

theorem main :
    (∀ p : Punctured, p.val.1 ≠ 0 ∨ p.val.swap.1 ≠ 0) ∧
    (∀ p : Plane, p.1 ≠ 0 →
      DifferentiableAt ℂ chartX p ∧ undoX (chartX p) = p ∧
      (∀ a : ℝ, a ≠ 0 → chartX (a • p) = ((chartX p).1, a • (chartX p).2)) ∧
      (p.2 ≠ 0 → chartX p.swap = switchChart (chartX p) ∧
        DifferentiableAt ℂ switchChart (chartX p))) ∧
    (∀ p : Plane, p.2 ≠ 0 → DifferentiableAt ℂ undoX p ∧ chartX (undoX p) = p) ∧
    (∃ F : Punctured → Sphere3 × AddCircle (1 : ℝ), IsOpenQuotientMap F ∧
      ∀ p q, F p = F q ↔ ∃ n : ℤ, p.val = Real.exp (n : ℝ) • q.val) ∧
    (¬ ∃ k : ℕ, Module.finrank ℚ (ℤ →+ ℚ) = 2 * k) := by
  sorry

end OMA.S_mo_359235
