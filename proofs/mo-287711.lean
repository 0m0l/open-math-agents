import OMAStatements.S_mo_287711
import Mathlib

-- Problem: mo-287711
-- Upstream: https://mathoverflow.net/questions/287711
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_287711.main := by
  intro X _
  refine ⟨fun _ => isSeqClosed_iff_isClosed, fun _ _ => mem_closure_iff_seq_limit,
    fun _ h => h.isClosed, fun _ _ h => mem_closure_iff_seq_limit.mp h⟩
