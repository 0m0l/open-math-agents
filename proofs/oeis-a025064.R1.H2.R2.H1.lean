import OMAReductions.R_oeis_a025064_R1_H2_R2

-- Step oeis-a025064.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a025064.R1.H2.R2
-- Credit: @shtorin
-- H1 := ∀ m : ℕ, 1848 < m → m % 2 = 0 →   (∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1) → Representable m

theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R2.H1 := by
  rintro m - hev ⟨d, hd1, hdd, e, he⟩
  have hodd : Odd (d * e) := by
    rw [← he]; exact Nat.odd_iff.mpr (by omega)
  have hd3 : 3 ≤ d := by
    have := (Nat.odd_mul.mp hodd).1
    obtain ⟨t, ht⟩ := this
    omega
  have hde : d < e := by
    rw [he] at hdd
    exact Nat.lt_of_mul_lt_mul_left hdd
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine ⟨1, d', e', by omega, by omega, by omega, ?_⟩
  have : m + 1 = d' * e' + d' + e' + 1 := by rw [he]; ring
  linarith
