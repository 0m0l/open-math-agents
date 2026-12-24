import OMAStatements.S_mo_142570

theorem OMA.solution : type_of% @OMA.S_mo_142570.main := by
  rintro ⟨D, m, hm, hD, hc⟩
  have e2 : (fun t : ℝ => (Complex.exp (Complex.I * (t : ℂ))) ^ 2) =
      (fun t : ℝ => Complex.exp (Complex.I * ((2:ℝ) : ℂ) * (t : ℂ))) := by
    funext t
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have e1 : (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) =
      (fun t : ℝ => Complex.exp (Complex.I * ((1:ℝ) : ℂ) * (t : ℂ))) := by
    funext t
    simp
  rw [e2, e1, hD, hD] at hc
  simp at hc
  have h2 := hm 2
  have h1 := hm 1
  rw [hc] at h2
  push_cast at h1 h2
  have : Complex.I = 0 := by linear_combination (1/2 : ℂ) * h2 - 2 * h1
  exact Complex.I_ne_zero this
