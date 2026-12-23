import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1_H1_R1.H1 := by
  intro S p u hp hS h
  obtain ⟨hpp, hp3, -⟩ := hS p hp
  rcases hpp.dvd_mul.mp h with h | h
  · exact h
  · exfalso
    obtain ⟨q, hq, k, hk⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    have hk' : 1 + q = p * k := hk
    obtain ⟨hqp, hq3, hqle⟩ := hS q hq
    obtain ⟨a, ha⟩ := hpp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hqp.odd_of_ne_two (by omega)
    have hk2 : k = 1 ∨ k = 0 ∨ 2 ≤ k := by omega
    rcases hk2 with rfl | rfl | hk2
    · omega
    · omega
    · have h2 : p * 2 ≤ p * k := mul_le_mul_of_nonneg_left hk2 (Nat.zero_le p)
      omega
