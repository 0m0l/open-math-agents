import OMAReductions.R_oeis_a300869_R1

theorem L1 : ∀ (s n : ℕ), (∑ i ∈ Finset.range (n + 1), s ^ i) = 1 + s * (∑ i ∈ Finset.range n, s ^ i) := by
  intro s n
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero] <;> simp only [add_comm, mul_comm]

theorem L2 : ∀ (s k : ℕ), (∑ i ∈ Finset.range (k + k), s ^ i) = (∑ i ∈ Finset.range k, s ^ i) * (1 + s ^ k) := by
  intro s k
  rw [Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem L3 : ∀ (s b : ℕ), 2 ≤ s → 3 ≤ b → (∑ i ∈ Finset.range (b + 1), s ^ i).Prime → ∃ k : ℕ, 2 ≤ k ∧ b = k + k := by
  intro s b hs hb hp
  by_cases heven : b % 2 = 0
  · refine ⟨b / 2, ?_, ?_⟩ <;> omega
  · let k : ℕ := (b + 1) / 2
    have hk : 2 ≤ k := by
      dsimp [k]
      omega
    have hbk : b + 1 = k + k := by
      dsimp [k]
      omega
    have hle : 1 ≤ k - 1 := by omega
    have hlen : k - 1 + 1 = k := by omega
    have hfirst :=
      (OMA.R_oeis_a300869_R1.S_strictMono s (by omega)).monotone hle
    change
      (∑ i ∈ Finset.range (1 + 1), s ^ i) ≤
        ∑ i ∈ Finset.range (k - 1 + 1), s ^ i at hfirst
    rw [OMA.R_oeis_a300869_R1.S_one, hlen] at hfirst
    have hpow : 0 < s ^ k := pow_pos (by omega) _
    rw [hbk, L2, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, hone⟩ | ⟨-, hone⟩ <;> omega

theorem L4 : ∀ (s n : ℕ), 2 ≤ s → (∑ i ∈ Finset.range n, s ^ i) < s ^ n := by
  intro s n hs
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : s ^ n * 2 ≤ s ^ n * s := Nat.mul_le_mul_left (s ^ n) hs
      rw [Nat.mul_comm (s ^ n) 2, two_mul] at hmul
      omega

theorem L5 : ∀ (q s k : ℕ), 2 ≤ s → 2 ≤ k → (∑ i ∈ Finset.range 3, q ^ i) = (∑ i ∈ Finset.range (k + k + 1), s ^ i) → s ^ k < q := by
  intro q s k hs hk h
  let j := k + k - 2
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hjk : k ≤ j + 1 := by dsimp [j]; omega
  have hjend : j + 1 + 1 = k + k := by dsimp [j]; omega
  have hsize : k + k + 1 = j + 1 + 1 + 1 :=
    congrArg (fun n : ℕ => n + 1) hjend.symm
  have hprefix := OMA.R_oeis_a300869_R1.S_ge_seven s j hs hj
  have hexp : k + (j + 1 - k) = j + 1 := by omega
  have hpos : 0 < s ^ (j + 1 - k) := pow_pos (by omega) _
  have hpen : s ^ k ≤ s ^ (j + 1) := by
    calc
      s ^ k = s ^ k * 1 := (mul_one _).symm
      _ ≤ s ^ k * s ^ (j + 1 - k) :=
        Nat.mul_le_mul_left (s ^ k) (by omega)
      _ = s ^ (j + 1) := by rw [← pow_add, hexp]
  have hlast : s ^ (j + 1 + 1) = (s ^ k) ^ 2 := by
    rw [hjend, pow_add, pow_two]
  change (∑ i ∈ Finset.range (2 + 1), q ^ i) = _ at h
  rw [OMA.R_oeis_a300869_R1.S_two, hsize,
    Finset.sum_range_succ, Finset.sum_range_succ, hlast] at h
  by_cases hle : q ≤ s ^ k
  · have hsq : q ^ 2 ≤ (s ^ k) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · omega

theorem L6 : ∀ (q s k : ℕ), q.Prime → s.Prime → q ≠ s → 2 ≤ k → (∑ i ∈ Finset.range 3, q ^ i) = (∑ i ∈ Finset.range (k + k + 1), s ^ i) → q = s ^ k + 1 := by
  intro q s k hq hs hqs hk he
  have hlt := L5 q s k hs.two_le hk he
  have he' : 1 + q + q ^ 2 = 1 + s * (∑ i ∈ Finset.range (k + k), s ^ i) :=
    (OMA.R_oeis_a300869_R1.S_two q).symm.trans (he.trans (L1 s (k + k)))
  have hd : q ∣ s * (∑ i ∈ Finset.range (k + k), s ^ i) := by
    refine ⟨1 + q, ?_⟩
    nlinarith only [he']
  have hsum : q ∣ (∑ i ∈ Finset.range (k + k), s ^ i) := by
    rw [hq.dvd_mul] at hd
    rcases hd with h | h
    · rw [Nat.dvd_prime hs] at h
      rcases h with h | h
      · have hq2 := hq.two_le
        omega
      · exact (hqs h).elim
    · exact h
  have hpos : 0 < (∑ i ∈ Finset.range k, s ^ i) := by
    cases k with
    | zero => omega
    | succ j =>
      rw [Finset.sum_range_succ]
      have hj : 0 < s ^ j := pow_pos hs.pos _
      omega
  rw [L2 s k, hq.dvd_mul] at hsum
  rcases hsum with h | h
  · have hle := Nat.le_of_dvd hpos h
    have hsmall := L4 s k hs.two_le
    omega
  · have hle := Nat.le_of_dvd (by omega : 0 < 1 + s ^ k) h
    omega

theorem L7 : ∀ (n : ℕ), (∑ i ∈ Finset.range n, (2 : ℕ) ^ i) + 1 = 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem L8 : ∀ (q s k : ℕ), q.Prime → s.Prime → 2 ≤ k → q = s ^ k + 1 → (∑ i ∈ Finset.range 3, q ^ i) = (∑ i ∈ Finset.range (k + k + 1), s ^ i) → (∑ i ∈ Finset.range 3, q ^ i) = 31 := by
  intro q s k hq hs hk hqk he
  have hsk : 4 ≤ s ^ k := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 2 + j := ⟨k - 2, by omega⟩
    have hspos : 0 < s := hs.one_lt.le
    have hj1 : 1 ≤ s ^ j := pow_pos hspos j
    have hs4 : 4 ≤ s ^ 2 := Nat.pow_le_pow_left hs.two_le 2
    rw [hj, pow_add]
    calc
      4 = 4 * 1 := by rfl
      _ ≤ s ^ 2 * s ^ j := Nat.mul_le_mul hs4 hj1
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · omega
    · exact h
  have hs2 : s = 2 := by
    rcases hs.eq_two_or_odd' with h | h
    · exact h
    · have hp : ∀ n : ℕ, Odd (s ^ n) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]
          exact ⟨0, by decide⟩
        | succ n ih =>
          rw [pow_succ]
          exact ih.mul h
      obtain ⟨u, hu⟩ := hqodd
      obtain ⟨v, hv⟩ := hp k
      omega
  subst s
  have hsum := L7 (k + k + 1)
  rw [← he, OMA.R_oeis_a300869_R1.S_two q] at hsum
  let t : ℕ := 2 ^ k
  have ht4 : 4 ≤ t := hsk
  have hqt : q = t + 1 := hqk
  have hpow : (2 : ℕ) ^ (k + k + 1) = 2 * t ^ 2 := by
    change (2 : ℕ) ^ (k + k + 1) = 2 * ((2 : ℕ) ^ k) ^ 2
    rw [pow_succ, pow_add, pow_two] <;> ac_rfl
  rw [hpow, hqt] at hsum
  have hpoly : t ^ 2 = 3 * t + 4 := by
    nlinarith only [hsum]
  have ht : t = 4 := by
    by_contra hne
    have ht5 : 5 ≤ t := by omega
    have hmul : 5 * t ≤ t ^ 2 := by
      simpa only [pow_two] using (Nat.mul_le_mul_right t ht5)
    rw [hpoly] at hmul
    omega
  have hq5 : q = 5 := by omega
  rw [OMA.R_oeis_a300869_R1.S_two q, hq5] <;> norm_num

theorem L9 : ∀ (q s b : ℕ), q.Prime → s.Prime → q ≠ s → 3 ≤ b → (∑ i ∈ Finset.range 3, q ^ i) = (∑ i ∈ Finset.range (b + 1), s ^ i) → (∑ i ∈ Finset.range 3, q ^ i).Prime → (∑ i ∈ Finset.range 3, q ^ i) = 31 := by
  intro q s b hq hs hqs hb he hp
  have hp' : (∑ i ∈ Finset.range (b + 1), s ^ i).Prime := by
    rw [← he]
    exact hp
  obtain ⟨k, hk, hbk⟩ := L3 s b hs.two_le hb hp'
  subst b
  have hqk : q = s ^ k + 1 := L6 q s k hq hs hqs hk he
  exact L8 q s k hq hs hk hqk he

theorem OMA.solution : OMA.R_oeis_a300869_R1.H1 := by
  intro q s b hq hs hne hb he hp
  exact L9 q s b hq hs hne hb he hp
