import OMAStatements.S_mo_326694

/-!
# Proof of Energy-Space Hessian Operator Representation (`mo-326694`)

We prove all four parts of `OMA.S_mo_326694.main`:
1. `HasFDerivAt (energyGradient f) A u` by the chain rule (`ContinuousLinearMap.hasFDerivAt.comp`)
   and `ContinuousLinearEquiv.symm_apply_apply`.
2. `∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y` via `InnerProductSpace.toDual_apply`.
3. `IsSelfAdjoint A` (`A.adjoint = A`) via `ext_inner_right ℝ`,
   `ContinuousLinearMap.adjoint_inner_left`, and the symmetry of `B`.
4. `A = ContinuousLinearMap.id ℝ E + J.adjoint.comp (M.comp J)` via `ext_inner_right ℝ`
   and `ContinuousLinearMap.adjoint_inner_left`.
-/

namespace OMA.Proof_mo_326694

end OMA.Proof_mo_326694

open InnerProductSpace OMA.S_mo_326694 in
/-- Identifies the derivative, energy-space symmetry, and adjoint factorization of the
Hessian operator associated to `energyGradient f`. -/
theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf A
  have hinner : ∀ x y : E, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    change inner ℝ (x + (energyRiesz E).symm (B x)) y = inner ℝ x y + B x y
    rw [inner_add_left]
    have hriesz : inner ℝ ((energyRiesz E).symm (B x)) y = B x y := by
      change (toDual ℝ E ((toDual ℝ E).symm (B x))) y = B x y
      exact congr_arg (fun φ : StrongDual ℝ E => φ y) ((toDual ℝ E).apply_symm_apply (B x))
    rw [hriesz]
  refine ⟨?_, ?_, hinner, ?_⟩
  · have hcomp := ((energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt).comp u hf
    have hA : (energyRiesz E).symm.toContinuousLinearMap.comp
        ((energyRiesz E).toContinuousLinearMap + B) = A := by
      ext x
      change (energyRiesz E).symm ((energyRiesz E) x + B x) =
        x + (energyRiesz E).symm (B x)
      rw [map_add, (energyRiesz E).symm_apply_apply]
    rwa [hA] at hcomp
  · change star A = A
    ext x
    refine ext_inner_right ℝ fun y => ?_
    change inner ℝ (A.adjoint x) y = inner ℝ (A x) y
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hinner y x,
      hinner x y, real_inner_comm y x, hB y x]
  · intro F _ _ _ J M hBM
    ext x
    refine ext_inner_right ℝ fun y => ?_
    change inner ℝ (A x) y = inner ℝ (x + J.adjoint (M (J x))) y
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, hinner x y, hBM x y]
