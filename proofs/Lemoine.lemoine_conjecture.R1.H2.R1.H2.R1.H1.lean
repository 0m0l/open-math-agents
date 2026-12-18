import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1

-- Step Lemoine.lemoine_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Lemoine.lemoine_conjecture.R1.H2.R1.H2.R1
-- Credit: @yidakra

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun n hn h6 hw => ?_, fun p q n hp hq _ _ _ _ _ => ?_⟩
  · have o : ∀ m, m.Prime → 3 ≤ m → m % 2 = 1 := fun m h _ => Nat.odd_iff.1 (h.odd_of_ne_two (by omega))
    rcases hw with h | h | h | h | h | h | h | h
    · exact ⟨_, 11, h, by norm_num, by omega, le_rfl, by omega, rfl, by omega⟩
    · exact ⟨_, 17, h, by norm_num, by omega, by norm_num, by omega, rfl, by omega⟩
    · exact ⟨_, 23, h, by norm_num, by omega, by norm_num, by omega, rfl, by omega⟩
    · exact ⟨_, 29, h, by norm_num, by omega, by norm_num, by omega, rfl, by omega⟩
    · have := o _ h (by omega); exact ⟨13, _, by norm_num, h, le_rfl, by omega, rfl, by omega, by omega⟩
    · have := o _ h (by omega); exact ⟨19, _, by norm_num, h, by norm_num, by omega, rfl, by omega, by omega⟩
    · have := o _ h (by omega); exact ⟨31, _, by norm_num, h, by norm_num, by omega, rfl, by omega, by omega⟩
    · have := o _ h (by omega); exact ⟨37, _, by norm_num, h, by norm_num, by omega, rfl, by omega, by omega⟩
  · have := hp.eq_one_or_self_of_dvd 5
    have := hq.eq_one_or_self_of_dvd 5
    omega
