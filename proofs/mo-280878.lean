import OMAStatements.S_mo_280878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  intro G _ _ i hi h hh
  refine ⟨i.trans (MulAut.conj h⁻¹), fun g => by simp, fun g => ?_⟩
  have : i h = h⁻¹ := by rw [hh, inv_inv]; nth_rw 1 [hh]; simp [hi]
  simp [hi, this, mul_assoc]
