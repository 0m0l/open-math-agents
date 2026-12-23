import OMAReductions.R_oeis_a300869_R1_H1_R1

-- Credit: @longvvy
-- The geometric-sum lemmas are adapted from proofs/oeis-a300869.R1.H1.lean.

namespace OddGeometricSum

private theorem sum_factor_base : ∀ (s n : ℕ), (∑ i ∈ Finset.range (n + 1), s ^ i) = 1 + s * (∑ i ∈ Finset.range n, s ^ i) := by
  intro s n
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero, add_comm, mul_comm]

private theorem sum_split_even : ∀ (s k : ℕ), (∑ i ∈ Finset.range (k + k), s ^ i) = (∑ i ∈ Finset.range k, s ^ i) * (1 + s ^ k) := by
  intro s k
  rw [Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum]
  ring

private theorem sum_lt_power : ∀ (s n : ℕ), 2 ≤ s → (∑ i ∈ Finset.range n, s ^ i) < s ^ n := by
  intro s n hs
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : s ^ n * 2 ≤ s ^ n * s := Nat.mul_le_mul_left (s ^ n) hs
      rw [Nat.mul_comm (s ^ n) 2, two_mul] at hmul
      omega

private theorem base_gt_half_power : ∀ (q s k : ℕ), 2 ≤ s → 2 ≤ k → (∑ i ∈ Finset.range 3, q ^ i) = (∑ i ∈ Finset.range (k + k + 1), s ^ i) → s ^ k < q := by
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

private theorem base_eq_half_power_add_one : ∀ (q s k : ℕ), q.Prime → s.Prime → q ≠ s → 2 ≤ k → (∑ i ∈ Finset.range 3, q ^ i) = (∑ i ∈ Finset.range (k + k + 1), s ^ i) → q = s ^ k + 1 := by
  intro q s k hq hs hqs hk he
  have hlt := base_gt_half_power q s k hs.two_le hk he
  have he' : 1 + q + q ^ 2 = 1 + s * (∑ i ∈ Finset.range (k + k), s ^ i) :=
    (OMA.R_oeis_a300869_R1.S_two q).symm.trans (he.trans (sum_factor_base s (k + k)))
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
  rw [sum_split_even s k, hq.dvd_mul] at hsum
  rcases hsum with h | h
  · have hle := Nat.le_of_dvd hpos h
    have hsmall := sum_lt_power s k hs.two_le
    omega
  · have hle := Nat.le_of_dvd (by omega : 0 < 1 + s ^ k) h
    omega

end OddGeometricSum

theorem OMA.solution : OMA.R_oeis_a300869_R1_H1_R1.H2 := by
  intro q s b hq hs hOdd hDistinct hb hbEven hEq _
  obtain ⟨k, rfl⟩ := hbEven
  have hk : 2 ≤ k := by omega
  have hbase := OddGeometricSum.base_eq_half_power_add_one q s k hq hs hDistinct hk hEq
  have hlarge := OddGeometricSum.base_gt_half_power q s k hs.two_le hk hEq
  have hpow : 4 ≤ s ^ k := calc
    4 ≤ s ^ 2 := Nat.pow_le_pow_left hs.two_le 2
    _ ≤ s ^ k := Nat.pow_le_pow_right hs.pos hk
  have hEven : Even q := by
    rw [hbase]
    exact (hOdd.pow (n := k)).add_odd odd_one
  exact ((hq.eq_two_or_odd').resolve_left (by omega)).not_two_dvd_nat
    (even_iff_two_dvd.mp hEven)
