import OMAStatements.S_mo_111229
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_111229.main := by
  intro Ω _ μ f g h
  filter_upwards [h] with x hx
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hx).exists_norm_le
  exact ⟨C, fun n => by simpa [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩⟩
