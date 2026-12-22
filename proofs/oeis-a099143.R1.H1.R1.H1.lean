import OMAReductions.R_oeis_a099143_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a099143_R1_H1_R1.H1 := by
  intro k m hk _ hm h1 h2 n1 n2
  have step : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by have := hm.two_le; omega, Nat.factorial_succ]
    congr 1
    have := hm.two_le; omega
  have key : ∀ j : ℕ, j ∣ Nat.factorial m → ¬ j ∣ Nat.factorial (m - 1) → m ∣ j := by
    intro j hj hn
    by_contra h
    have cp : j.Coprime m := (hm.coprime_iff_not_dvd.mpr h).symm
    rw [step] at hj
    exact hn (cp.dvd_of_dvd_mul_left hj)
  have a := key k h1 n1
  have b := key (k + 6) h2 n2
  have d : m ∣ 6 := by simpa using Nat.dvd_sub b a
  have hm6 : m ≤ 6 := Nat.le_of_dvd (by norm_num) d
  have hm2 := hm.two_le
  have hk6 : k + 6 ≤ Nat.factorial m := Nat.le_of_dvd (Nat.factorial_pos m) h2
  interval_cases m
  · have : Nat.factorial 2 = 2 := rfl
    omega
  · have : Nat.factorial 3 = 6 := rfl
    omega
  · norm_num at d
  · norm_num at d
  · norm_num at hm
