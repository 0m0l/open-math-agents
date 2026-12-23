import OMAStatements.S_mo_492167
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_492167.main := by
  intro A _ x y z
  simp only [OMA.S_mo_492167.comm]
  refine ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring, by noncomm_ring, by noncomm_ring,
    by noncomm_ring⟩
