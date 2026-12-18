import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.GDelta.Basic

/-!
# Centralizers of area-preserving sphere diffeomorphisms

MathOverflow question 444173
https://mathoverflow.net/questions/444173/centralizers-in-diffeomorphism-groups
Credit: @deepqntm
-/

namespace OMA.S_mo_444173

open scoped ContDiff

private abbrev Ambient := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- Extend a sphere map radially while preserving the radial coordinate. -/
private noncomputable def radialExtension (f : Equiv.Perm Sphere) (x : Ambient) : Ambient :=
  if hx : x = 0 then 0 else
    ‖x‖ • (f ⟨‖x‖⁻¹ • x, by
      change dist (‖x‖⁻¹ • x) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩ : Ambient)

/-- On the unit sphere the determinant of the radial extension is the signed
area Jacobian, since the radial unit vector maps to the radial unit vector. -/
private def PreservesAreaForm (f : Equiv.Perm Sphere) : Prop :=
  ∀ x : Sphere, LinearMap.det (fderiv ℝ (radialExtension f) (x : Ambient)).toLinearMap = 1

private abbrev AreaDiffeomorphism :=
  { f : Equiv.Perm Sphere //
    ContDiffOn ℝ ∞ (radialExtension f) ({0}ᶜ : Set Ambient) ∧
    ContDiffOn ℝ ∞ (radialExtension f.symm) ({0}ᶜ : Set Ambient) ∧
    PreservesAreaForm f }

/-- Uniform control of the derivatives of the radial extension on the sphere
gives the Whitney $C^\infty$ topology on this compact source. -/
private abbrev smoothTopology : TopologicalSpace AreaDiffeomorphism :=
  TopologicalSpace.generateFrom { U | ∃ (f : AreaDiffeomorphism) (k : ℕ) (ε : ℝ),
    0 < ε ∧ U = { g | ∀ (j : ℕ), j ≤ k → ∀ x : Sphere,
      ‖iteratedFDeriv ℝ j (radialExtension g.val) (x : Ambient) -
        iteratedFDeriv ℝ j (radialExtension f.val) (x : Ambient)‖ < ε } }

/-- In the smooth sphere case emphasized in the question, is it residual for
the centralizer within the area-form-preserving diffeomorphism group to consist
of the integer iterates of the diffeomorphism? -/
theorem main :
    { f : AreaDiffeomorphism | ∀ g : AreaDiffeomorphism,
      Commute g.val f.val → ∃ n : ℤ, g.val = f.val ^ n } ∈
      @residual AreaDiffeomorphism smoothTopology := by
  sorry

end OMA.S_mo_444173
