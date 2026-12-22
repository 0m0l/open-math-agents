import OMAStatements.S_mo_415194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415194.main := by
  rintro x ⟨C, hC⟩
  obtain ⟨a, -, φ, hφ, h⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-C) C) (fun n => abs_le.mp (hC n))
  exact ⟨a, φ, hφ, h⟩
