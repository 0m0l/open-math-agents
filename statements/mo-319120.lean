import Mathlib

/-!
Source: https://mathoverflow.net/questions/319120

Is the intermediate Jacobian of an abelian variety again an abelian variety?
The comments discuss the Griffiths intermediate Jacobian and include products of
curve Jacobians among the cases of interest.

We state the question over the complex numbers in lattice coordinates. An
integral basis identifies the degree-one cohomology lattice with `ℤ^(2n)`.
Its holomorphic subspace and its conjugate split the complexification. The
Riemann bilinear relations characterize when the resulting complex torus is
an abelian variety. For an abelian variety the integral cohomology is the
exterior algebra of degree-one cohomology. In degree `2p - 1`, the Hodge
filtration `F^p` is spanned by wedges with at least `p` holomorphic factors.
The Griffiths complex torus uses the quotient by this filtration and the
integral lattice. The same Riemann bilinear relations test that quotient.
-/

namespace OMA.S_mo_319120

/-- Coordinatewise complex conjugation in an integral lattice basis. -/
def conjugate {ι : Type} (x : ι → ℂ) : ι → ℂ := fun i => star (x i)

/-- The holomorphic space and its conjugate are complementary. -/
def WeightOne {ι : Type} (U : Submodule ℂ (ι → ℂ)) : Prop :=
  (∀ x : ι → ℂ, ∃ v ∈ U, ∃ w ∈ U, x = v + conjugate w) ∧
  (∀ v ∈ U, conjugate v ∈ U → v = 0)

/-- Riemann bilinear relations for the quotient by the given filtration.
The bilinear form is the complexification of an integral alternating form.
For `v` in the filtration, multiplication by `i` on the quotient acts on
`v + conjugate v` as `-i v + i conjugate v`. -/
def Polarizable {ι : Type} (F : Submodule ℂ (ι → ℂ)) : Prop :=
  ∃ E : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ,
    (∀ x, E x x = 0) ∧
    (∀ x y : ι → ℤ, ∃ m : ℤ, E (fun i => x i) (fun i => y i) = m) ∧
    (∀ x ∈ F, ∀ y ∈ F, E x y = 0) ∧
    (∀ x ∈ F, x ≠ 0 → 0 < (Complex.I * E x (conjugate x)).re)

/-- Indices for the exterior power basis of the coordinate lattice. -/
def WedgeIndex (n k : ℕ) := {s : Fin k → Fin (n + n) // StrictMono s}

/-- Coordinates of a wedge in the standard exterior power basis. -/
noncomputable def wedge {n k : ℕ} (v : Fin k → Fin (n + n) → ℂ) :
    WedgeIndex n k → ℂ :=
  fun s => (Matrix.of fun i j : Fin k => v i (s.val j)).det

/-- The filtration in odd cohomological degree. -/
noncomputable def filtration {n : ℕ} (p : ℕ)
    (U : Submodule ℂ (Fin (n + n) → ℂ)) :
    Submodule ℂ (WedgeIndex n (2 * p - 1) → ℂ) :=
  Submodule.span ℂ {w | ∃ v : Fin (2 * p - 1) → Fin (n + n) → ℂ,
    (∀ i, i.val < p → v i ∈ U) ∧ wedge v = w}

/-- Every Griffiths intermediate Jacobian of a complex abelian variety
is an abelian variety. Degrees outside the range give the zero torus. -/
theorem main :
    ∀ (n : ℕ) (U : Submodule ℂ (Fin (n + n) → ℂ)),
      WeightOne U → Polarizable U →
      ∀ p : ℕ, 1 ≤ p → p ≤ n → Polarizable (filtration p U) := by
  sorry

end OMA.S_mo_319120
