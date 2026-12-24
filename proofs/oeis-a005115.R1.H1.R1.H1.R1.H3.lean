import OMAReductions.R_oeis_a005115_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a005115_R1_H1_R1_H1_R1.H3 := by
  intro n hmod h28 _ hp
  have hdvd : 3 ∣ n + 1 := ⟨n / 3 + 1, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
