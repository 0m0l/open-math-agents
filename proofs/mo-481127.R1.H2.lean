import OMAReductions.R_mo_481127_R1

theorem OMA.solution : OMA.R_mo_481127_R1.H2 := by
  intro x y z hx hy hz hnz heq
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  obtain ⟨hzl, hzu⟩ := abs_le.mp hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *
