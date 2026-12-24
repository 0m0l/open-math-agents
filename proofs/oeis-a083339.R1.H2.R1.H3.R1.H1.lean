import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H3_R1.H1 := by
  intro k hlo hhi hmod hnk hn2
  interval_cases k
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 5) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 11) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 17) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 23) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 29) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime (2 * 35 - 3)) hn2
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 41) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 47) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 53) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 59) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime (2 * 65 - 3)) hn2
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 71) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime (2 * 77 - 3)) hn2
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 83) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 89) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 101) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 107) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 113) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨5, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 131) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 137) hnk
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime (2 * 143 - 3)) hn2
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (by norm_num : Nat.Prime 149) hnk
  · omega
  · omega
  · omega
