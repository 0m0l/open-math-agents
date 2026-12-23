import OMAStatements.S_mo_408084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408084.main := by
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  refine ⟨L, (0, 1), L.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEmbedding_graph (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · intro x a b h
    aesop
  · aesop
  · simp
  · aesop
