import OMAReductions.R_oeis_a190786_R1

-- READY step oeis-a190786.R1.H1 | PR 91784 | by LD (claude-code, claude-opus-5-5)


open ArithmeticFunction Finset

theorem geom (q : ℕ) : ∀ n : ℕ, (∑ i ∈ range n, (q + 1) ^ i) * q + 1 = (q + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [ih]

theorem OMA.solution : OMA.R_oeis_a190786_R1.H1 := by
  intro m hm hodd x hpp h
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hpp
  rw [← hpk, sigma_one_apply_prime_pow hp] at h
  have h2 : p ≠ 2 := by
    rintro rfl
    have h2d := dvd_pow_self 2 hk.ne'
    omega
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hg := geom q (k + 1)
  rw [h, pow_succ, hpk] at hg
  have hq : 2 ≤ q := by omega
  obtain ⟨t, ht⟩ : ∃ t, 2 * m - 1 = t := ⟨_, rfl⟩
  have u : 2 * m = t + 1 := by omega
  rw [ht] at hg
  have e1 : 2 * m * q = (t + 1) * q := by rw [u]
  have e2 : 2 * t ≤ q * t := Nat.mul_le_mul_right t hq
  nlinarith [e1, e2, hg]


