import OMAStatements.S_mo_502016

theorem OMA.solution : type_of% @OMA.S_mo_502016.main := by
  intro n i b hi hn hb a
  have hpos : 0 < i * ((n : ℤ) + 1 - i) := mul_pos (by omega) (by omega)
  refine ⟨by simp [a], by simp [a], hpos, ?_⟩
  simp only [a]
  nlinarith [mul_le_mul_of_nonneg_right hb hpos.le]
