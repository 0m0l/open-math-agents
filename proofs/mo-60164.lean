import OMAStatements.S_mo_60164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmaps
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 := hmaps (Set.left_mem_Icc.2 zero_le_one)
  have h1 := hmaps (Set.right_mem_Icc.2 zero_le_one)
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' zero_le_one hg
    (show (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) from ⟨by linarith [h1.2], by linarith [h0.1]⟩)
  exact ⟨c, hc, by linarith [hfc]⟩
