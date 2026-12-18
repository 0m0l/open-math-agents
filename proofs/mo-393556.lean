import OMAStatements.S_mo_393556
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  refine ⟨fun w => ⟨?_, ?_⟩, fun z n => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Complex.exp_ne_zero z, by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Complex.log w, ?_, Complex.exp_log h0⟩
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg _) h1
  · exact Complex.exp_periodic.int_mul n z
