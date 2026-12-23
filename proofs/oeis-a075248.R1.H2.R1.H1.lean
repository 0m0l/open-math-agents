import OMAReductions.R_oeis_a075248_R1_H2_R1

namespace OMA.F1A075248

theorem H1_holds : OMA.R_oeis_a075248_R1_H2_R1.H1 := by
  intro n d u v hn hd h5 hu hv hdk
  obtain ⟨m, hm⟩ := h5
  have hm5 : (n + d) / 5 = m := by omega
  rw [hm5] at hu hv
  have hmpos : 0 < m := by omega
  have hN : 0 < n * m := Nat.mul_pos hn hmpos
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨k, hk⟩ := hdk
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, zero_mul] at ha; omega
    · exact h
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  refine ⟨m, a * k, b * k, hmpos, Nat.mul_pos hapos hkpos, Nat.mul_pos hbpos hkpos, ?_⟩
  zify at hm ha hb hk ⊢
  linear_combination (-(↑a * ↑b * ↑k ^ 2 : ℤ)) * hm + (-(↑a * ↑b * ↑k : ℤ)) * hk +
    (-(↑k * ↑a : ℤ)) * hb + (-(↑k * ↑b : ℤ)) * ha

end OMA.F1A075248

theorem OMA.solution : OMA.R_oeis_a075248_R1_H2_R1.H1 := OMA.F1A075248.H1_holds
