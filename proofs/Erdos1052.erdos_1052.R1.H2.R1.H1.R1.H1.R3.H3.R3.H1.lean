import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R3

-- Both conjuncts come from lemmas already proven in the imported reduction chain:
-- `two_dvd_of_isUnitaryPerfect` (n is even) and `card_primeFactors_le` (Subbarao-Warren card bound).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R3.H1 := by
  intro n hn
  simp [*, Nat.factorization_def, Nat.prime_two, hn.2.ne',
    R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect,
    R_Erdos1052_erdos_1052_R1.card_primeFactors_le]
