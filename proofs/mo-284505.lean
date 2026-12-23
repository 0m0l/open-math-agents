import OMAStatements.S_mo_284505

-- Problem: https://mathoverflow.net/questions/284505
-- Upstream: formal-conjectures statements/mo-284505.lean (declaration OMA.S_mo_284505.main)
-- Credit: @<your GitHub handle>
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [MeasureTheory.Measure.real]
