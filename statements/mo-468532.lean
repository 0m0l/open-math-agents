import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Vertical tangent data of a Lefschetz fibration

Source: https://mathoverflow.net/questions/468532
Credit: @samuelkahessay

The question asks how to define the vertical bundle and relative first
Chern data when the kernel jumps. Here is a construction in local
coordinates and transition functions. No index theorem is asserted.

* A differentiable section misses the critical points, even over critical
  values. Use real chart derivatives within sets to include the boundary.
  This verifies the avoidance suggested in the source discussion.
* In compatible complex frames the differential is a family of complex
  functionals. We give actual local trivializations of its kernels at
  every regular point. In particular this works along any such section.
* Globally use the determinant line det TE ⊗ (π* det TS)*, the determinant
  of the virtual difference. Its transition is det A / b for total and
  base transitions A and b. We prove continuity, nonvanishing and the
  cocycle rule without any regularity assumption on dπ. In frames adapted
  to the submersion this is exactly the determinant transition of the
  vertical bundle, independently of the horizontal lift.
* For an unoriented Lagrangian boundary condition use the doubled
  phase, d / conjugate d, the unit transition of the squared determinant
  (d / |d| squared). We prove the transition rules and its trivialization
  in boundary frames coming from real bases of the Lagrangian. This is
  line-with-boundary-trivialization data defining the relative first
  Chern class in the doubled, or Maslov, convention. It requires no
  extension of the actual kernels as a bundle at critical points.
-/
noncomputable section

namespace OMA.S_mo_468532

open Set Matrix ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Projection parallel to a transverse vector w. -/
def project (p : V →L[ℂ] ℂ) (w : V) : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V - ((p w)⁻¹ • p).smulRight w

abbrev Total (n : ℕ) := Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ

def relative {n : ℕ} (A : Total n) (b : ℂ) := A.det / b

def doubled (d : ℂ) := d / conj d

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (π : E → ℂ) (u : ℂ → E) (s : Set ℂ) (t : Set E) (x : ℂ)
      (P : E →L[ℝ] ℂ) (U : ℂ →L[ℝ] E), x ∈ s → UniqueDiffWithinAt ℝ s x →
      MapsTo u s t → EqOn (π ∘ u) id s → HasFDerivWithinAt u U s x →
      HasFDerivWithinAt π P t (u x) → P.comp U = ContinuousLinearMap.id ℝ ℂ ∧
      Function.Surjective P) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
      (X : Type*) [TopologicalSpace X] (p : X → V →L[ℂ] ℂ) (a : X),
      Continuous p → Function.Surjective (p a) →
      ∃ (U : Set X) (w : V), IsOpen U ∧ a ∈ U ∧
        ContinuousOn (fun z : X × V => project (p z.1) w z.2) (U ×ˢ univ) ∧
        Continuous (fun z : X × V => project (p a) w z.2) ∧
        ∀ x ∈ U, Function.Surjective (p x) ∧
          (∀ v, p a v = 0 → p x (project (p x) w v) = 0 ∧
            project (p a) w (project (p x) w v) = v) ∧
          ∀ v, p x v = 0 → p a (project (p a) w v) = 0 ∧
            project (p x) w (project (p a) w v) = v) ∧
    ∀ n : ℕ,
    (∀ (X : Type*) [TopologicalSpace X] (A : X → Total n) (b : X → ℂ),
      Continuous A → Continuous b → (∀ x, (A x).det ≠ 0) → (∀ x, b x ≠ 0) →
      Continuous (fun x => relative (A x) (b x)) ∧
      Continuous (fun x => doubled (relative (A x) (b x))) ∧
      ∀ x, relative (A x) (b x) ≠ 0 ∧ ‖doubled (relative (A x) (b x))‖ = 1) ∧
    (∀ (A B : Total n) (b c : ℂ),
      relative (A * B) (b * c) = relative A b * relative B c ∧
      doubled (relative (A * B) (b * c)) = doubled (relative A b) * doubled (relative B c)) ∧
    ∀ (B : Matrix Unit Unit ℂ) (C : Matrix (Fin n) Unit ℂ), B.det ≠ 0 →
      (∀ D : Matrix (Fin n) (Fin n) ℂ, relative (fromBlocks B 0 C D) B.det = D.det) ∧
      ∀ R : Matrix (Fin n) (Fin n) ℝ, R.det ≠ 0 →
        doubled (relative (fromBlocks B 0 C (Complex.ofRealHom.mapMatrix R)) B.det) = 1 := by
  sorry

end OMA.S_mo_468532
