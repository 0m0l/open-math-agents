import OMAStatements.S_mo_243087
import Mathlib

-- Problem: mo-243087
-- Upstream: https://mathoverflow.net/questions/243087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_243087
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_243087.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A A' C r
    simp [B, add_mul, Complex.mul_re, add_comm]
  · intro A C
    unfold B
    rw [Matrix.trace_mul_comm]
  · intro A hA
    have hs : A.conjTranspose = -A := hA.1
    have hp := Complex.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    have he : B A A = (A.conjTranspose * A).trace.re := by
      simp [B, hs]
    rw [he]
    refine ⟨hp.1, ?_⟩
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)]
    exact ⟨fun h => Complex.ext h hp.2.symm, fun h => by rw [h, Complex.zero_re]⟩
  · intro U hU A C
    have hu : U.conjTranspose * U = 1 := hU.1
    unfold B
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U * A), hu, mul_one,
      Matrix.trace_mul_cycle, ← mul_assoc, hu, one_mul]
