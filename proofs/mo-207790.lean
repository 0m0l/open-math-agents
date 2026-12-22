import OMAStatements.S_mo_207790
import Mathlib
open OMA.S_mo_207790
theorem OMA.solution : type_of% @OMA.S_mo_207790.main := by
  refine ⟨fun x h => ?_, .proj 0 + .proj 5, fun h => by simpa using LinearMap.congr_fun h ![1, 0, 0, 0, 0, 0], Set.ext fun p => ⟨?_, ?_⟩⟩
  · have := h ![0, 1, 0, 0]; have := h ![1, 0, 0, 0]; have := h ![0, 0, 0, 1]; have := h ![0, 0, 1, 0]
    simp [form] at *
    ext i; fin_cases i <;> simp_all
  · rintro ⟨hn, x, y, rfl, h⟩
    refine ⟨⟨hn, x, y, rfl⟩, ?_⟩
    have := h 1 0 0 1
    simp [form, pl, minor] at this ⊢
    linear_combination this
  rintro ⟨⟨hn, x, y, rfl⟩, h⟩
  refine ⟨hn, x, y, rfl, fun a b c d => ?_⟩
  simp [form, pl, minor] at h ⊢
  linear_combination (a * d - b * c) * h
