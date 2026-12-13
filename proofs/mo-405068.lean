import OMAStatements.S_mo_405068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405068.main := by
  intro p m _ f g h
  obtain ⟨u, rfl⟩ := (MvPowerSeries.isUnit_iff_constantCoeff).2 h
  refine ⟨g * ↑u⁻¹, by simp, ?_⟩
  intro y hy
  rw [← hy]
  simp
