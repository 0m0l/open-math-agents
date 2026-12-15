-- Upstream: statements/mo-497047.lean (declaration OMA.S_mo_497047.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_497047
import Mathlib

open OMA.S_mo_497047

theorem OMA.solution : type_of% @OMA.S_mo_497047.main := by
  intro R _
  have key : ∀ (φ : R ≃ₗ[R] R) (r : R), φ r = r * φ 1 := fun φ r => by
    simpa using φ.map_smul r 1
  refine ⟨
    { toFun := fun φ => ⟨φ 1, φ.symm 1, ?_, ?_⟩
      invFun := fun u => LinearEquiv.smulOfUnit u
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }, fun φ => rfl⟩
  · have h := key φ (φ.symm 1)
    simp at h
    rw [mul_comm]; exact h.symm
  · have h := key φ.symm (φ 1)
    simp at h
    rw [mul_comm]; exact h.symm
  · intro φ
    ext x
    show φ 1 • x = φ x
    rw [key φ x, smul_eq_mul, mul_comm]
  · intro u
    ext
    show ((u : R) • (1:R)) = u
    simp
  · intro φ ψ
    apply Units.ext
    show φ (ψ 1) = φ 1 * ψ 1
    rw [key φ (ψ 1), mul_comm]
