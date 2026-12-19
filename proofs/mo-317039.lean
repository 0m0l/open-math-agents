import OMAStatements.S_mo_317039
import Mathlib
-- Credit: @pankajarm
-- Uses Mathlib's Metric.PiNatEmbed.exists_embedding_to_hilbert_cube.

theorem OMA.solution : type_of% @OMA.S_mo_317039.main := by
  intro X _ _
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨F, hF, isClosed_closure.isCompact⟩
