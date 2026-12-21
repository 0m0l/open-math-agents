import OMAStatements.S_mo_287595
import Mathlib

-- Problem: mo-287595
-- Upstream: https://mathoverflow.net/questions/287595
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E h0 hnat A _ _ a
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (E (Polynomial K) Polynomial.X).isUnit
  have h1 := hnat (Polynomial K) K (Polynomial.aeval (0 : K)) Polynomial.X
  rw [← hr] at h1
  simp only [Polynomial.aeval_X, Polynomial.aeval_C, h0, Units.val_one] at h1
  have h2 := hnat (Polynomial K) A (Polynomial.aeval a) Polynomial.X
  rw [← hr] at h2
  simp only [Polynomial.aeval_X, Polynomial.aeval_C] at h2
  ext
  rw [← h2]
  simp at h1
  simp [h1]
