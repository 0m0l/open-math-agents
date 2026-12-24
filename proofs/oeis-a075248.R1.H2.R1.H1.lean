import OMAReductions.R_oeis_a075248_R1_H2_R1

-- Step oeis-a075248.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a075248.R1.H2.R1
-- Credit: @markgoho
-- H1 := ∀ n d u v : ℕ, 0 < n → 0 < d → 5 ∣ n + d → u ∣ n * ((n + d) / 5) → v ∣ n * ((n + d) / 5) →     d ∣ u + v → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x)

theorem OMA.solution : OMA.R_oeis_a075248_R1_H2_R1.H1 := by
  intro n d u v hn hd h5 hu hv hduv
  obtain ⟨m, hm⟩ := h5
  have hdiv : (n + d) / 5 = m := by omega
  rw [hdiv] at hu hv
  obtain ⟨U, hU⟩ := hu
  obtain ⟨V, hV⟩ := hv
  obtain ⟨k, hk⟩ := hduv
  have hm0 : 0 < m := by omega
  have hnm : 0 < n * m := Nat.mul_pos hn hm0
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.zero_mul] at hU
      omega
    · exact h
  have hU0 : 0 < U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · rw [h, Nat.mul_zero] at hU
      omega
    · exact h
  have hV0 : 0 < V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · rw [h, Nat.mul_zero] at hV
      omega
    · exact h
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk
      omega
    · exact h
  refine ⟨m, U * k, V * k, hm0, Nat.mul_pos hU0 hk0, Nat.mul_pos hV0 hk0, ?_⟩
  zify at hm hU hV hk ⊢
  linear_combination (-(U * V * k ^ 2 : ℤ)) * hm - (V * k : ℤ) * hU - (U * k : ℤ) * hV - (U * V * k : ℤ) * hk
