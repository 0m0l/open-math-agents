import OMAReductions.R_mo_481127_R1

/-- The nonzero points of the integer unit cube have coordinates in `{−1, 1}`. -/
theorem OMA.solution : OMA.R_mo_481127_R1.H2 := by
  intro x y z hx hy hz hn h
  have unitSign (a : ℤ) (ha : |a| ≤ 1) (hne : a ≠ 0) : a = -1 ∨ a = 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    omega
  obtain ⟨hxy, hzne⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hxne, hyne⟩ := mul_ne_zero_iff.mp hxy
  rcases unitSign x hx hxne with rfl | rfl <;>
    rcases unitSign y hy hyne with rfl | rfl <;>
    rcases unitSign z hz hzne with rfl | rfl <;> norm_num at h <;> norm_num
