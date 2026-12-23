import OMAReductions.R_Erdos28_erdos_28_R5
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R5.H2 := by
  intro f hf
  apply top_unique
  rw [← ENat.iSup_natCast]
  refine iSup_le fun n => ?_
  apply le_limsup_of_frequently_le'
  exact (hf n).mono fun i hi => by exact_mod_cast hi
