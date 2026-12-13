import OMAReductions.R_ClassNumberProblem_class_number_problem_R1_H2_R1

theorem OMA.solution : OMA.R_ClassNumberProblem_class_number_problem_R1_H2_R1.H1 := by
  intro p hp hp8 hred q hq hq3 hqp hr
  obtain ⟨r, hr⟩ := hr
  -- integer square root of p
  have hsn1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsn2 : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have hsne : Nat.sqrt p * Nat.sqrt p ≠ p := by
    intro h
    have hd : Nat.sqrt p ∣ p := ⟨Nat.sqrt p, h.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
    · rw [h1] at h
      exact hp.one_lt.ne (by omega)
    · rw [h1] at h
      have : p * p = p * 1 := by omega
      have := Nat.eq_of_mul_eq_mul_left hp.pos this
      exact hp.one_lt.ne this.symm
  set s : ℤ := (Nat.sqrt p : ℤ) with hsdef
  have hs1 : s * s < (p : ℤ) := by
    have : Nat.sqrt p * Nat.sqrt p < p := lt_of_le_of_ne hsn1 hsne
    rw [hsdef]; exact_mod_cast this
  have hs2 : (p : ℤ) < (s + 1) * (s + 1) := by
    rw [hsdef]; exact_mod_cast hsn2
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hq0 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have h2qs : 2 * (q : ℤ) ≤ s := by
    by_contra hcon
    push Not at hcon
    have h1 : s + 1 ≤ 2 * (q : ℤ) := by omega
    have h3 := mul_le_mul h1 h1 (by omega) (by omega)
    nlinarith [h3]
  -- q is odd
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  have htz : (q : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hcop : IsCoprime (4 : ℤ) (q : ℤ) := by
    refine ⟨-((t : ℤ) ^ 2 + t), (q : ℤ), ?_⟩
    rw [htz]; ring
  -- an odd b0 with b0 ≡ r mod q
  obtain ⟨b0, hb0q, j, hj⟩ : ∃ b0 : ℤ, (q : ℤ) ∣ b0 - r ∧ ∃ j : ℤ, b0 = 2 * j + 1 := by
    rcases Int.emod_two_eq_zero_or_one r with h0 | h1
    · refine ⟨r + q, ⟨1, by ring⟩, r / 2 + t, ?_⟩
      omega
    · exact ⟨r, ⟨0, by ring⟩, r / 2, by omega⟩
  have hdq : (q : ℤ) ∣ b0 ^ 2 - p := by
    have : b0 ^ 2 - p = (r ^ 2 - p) + (b0 - r) * (b0 + r) := by ring
    rw [this]
    exact dvd_add hr (dvd_mul_of_dvd_left hb0q _)
  have hd4 : (4 : ℤ) ∣ b0 ^ 2 - p := by
    have : b0 ^ 2 - p = 4 * (j ^ 2 + j) + (1 - p) := by rw [hj]; ring
    rw [this]
    have hp8z : (p : ℤ) % 8 = 5 := by exact_mod_cast hp8
    exact dvd_add (dvd_mul_right _ _) (by omega)
  obtain ⟨w, hw⟩ := hcop.mul_dvd hd4 hdq
  -- choose b in the right window
  have hq2pos : (0 : ℤ) < 2 * q := by omega
  set m := (s - b0) % (2 * (q : ℤ)) with hm
  set k := (s - b0) / (2 * (q : ℤ)) with hk
  have hmk : m + 2 * q * k = s - b0 := by rw [hm, hk, Int.emod_def]; ring
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have hm1 : m < 2 * q := Int.emod_lt_of_pos _ hq2pos
  set b := s - m with hb
  have hbk : b = b0 + 2 * q * k := by omega
  have hbpos : 0 < b := by omega
  have hbs : b ≤ s := by omega
  have hbs2 : s + 1 ≤ b + 2 * q := by omega
  set c := w + b0 * k + q * k ^ 2 with hc
  have hdisc : b ^ 2 - 4 * q * c = (p : ℤ) := by
    rw [hbk, hc]
    linear_combination hw
  have hb2 : b ^ 2 < (p : ℤ) := by
    have h3 := mul_le_mul hbs hbs hbpos.le hs0
    nlinarith [h3]
  have hbp : (p : ℤ) < (b + 2 * q) ^ 2 := by
    have h3 := mul_le_mul hbs2 hbs2 (by omega) (by omega)
    nlinarith [h3]
  have hab : (2 * q - b) ^ 2 < (p : ℤ) := by
    have h1 : 0 < s - (2 * q - b) := by omega
    have h2 : 0 < s + (2 * q - b) := by omega
    nlinarith [mul_pos h1 h2]
  have hcneg : c < 0 := by
    have hqpos : (0 : ℤ) < q := by omega
    by_contra hcon
    push Not at hcon
    have h4 : 0 ≤ 4 * (q : ℤ) * c := mul_nonneg (by omega) hcon
    linarith
  obtain ⟨u, v, huv⟩ := hred q b c (by omega) hbpos hcneg hdisc hb2 hbp hab
  refine ⟨2 * q * u + b * v, v, ?_⟩
  rcases huv with h | h
  · left
    linear_combination (4 * (q : ℤ)) * h + v ^ 2 * hdisc
  · right
    linear_combination (4 * (q : ℤ)) * h + v ^ 2 * hdisc
