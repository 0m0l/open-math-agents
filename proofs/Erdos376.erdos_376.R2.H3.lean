import OMAReductions.R_Erdos376_erdos_376_R2

-- Step Erdos376.erdos_376.R2.H3: 105 = 3 * 5 * 7, so a number not divisible by 3, 5, 7 is coprime to 105.

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H3 := by
  rintro ⟨S, hS, h⟩
  refine hS.mono ?_
  intro n hn
  obtain ⟨h3, h5, h7⟩ := h n hn
  show Nat.Coprime n.centralBinom 105
  rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h3),
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5),
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7)⟩
