import OMAReductions.R_Erdos41_erdos_41_R4
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R4.H2 := by
  intro f h0 hf
  have hc : atTop.IsCoboundedUnder (· ≥ ·) f := by
    refine ⟨1, ?_⟩
    intro a ha
    obtain ⟨n, hn, hn'⟩ := ((hf 1 (by norm_num)).and_eventually ha).exists
    exact hn'.trans hn
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    simpa using (liminf_le_of_frequently_le (hf δ hδ)
      (isBoundedUnder_of (r := fun x y : ℝ => y ≤ x) ⟨0, h0⟩))
  · exact le_liminf_of_le hc (Eventually.of_forall h0)
