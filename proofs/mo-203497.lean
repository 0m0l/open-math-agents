import OMAStatements.S_mo_203497

open OMA.S_mo_203497 Real

-- Antipode u of w = W x y (1/2) with x, y antipodal: arcDist u w = pi, but the bound gives pi/2.
theorem OMA.solution : type_of% @OMA.S_mo_203497.main := fun ⟨W, h⟩ => by
  have k x y t := And.intro (W x y t).2 (h x y t ⟨-(W x y t).1, by simpa using (W x y t).2⟩)
  obtain ⟨e, k⟩ := k ⟨(1, 0), by simp⟩ ⟨(-1, 0), by simp⟩ ⟨2⁻¹, by norm_num⟩
  simp [arcDist, arccos_neg] at k
  rw [arccos_eq_pi.2] at k <;> nlinarith [pi_pos]
