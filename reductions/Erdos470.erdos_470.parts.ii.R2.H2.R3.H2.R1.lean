import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R3

/-!
Split the two prime tests by counting exceptional denominators. The square
root threshold is smaller than the expected prime count in an interval of
length M^(2/3). The exceptional set estimate concerns all denominators,
without conditioning on primality of M+d.

Writing j = M-i, we retain the indices d*(i+3) ≤ j. This guarantees
q ≥ (i+3)*p, enough to absorb both the loss i*p and the rounding error.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3_H2_R1


/-- A weak lower bound for primes in short intervals. -/
def H1 : Prop :=
  ∀ᶠ (M : ℕ) in Filter.atTop,
    M.sqrt < (((Finset.Icc 2 M).filter fun d => M ^ 2 ≤ d ^ 3 ∧ d ^ 3 ≤ 8 * M ^ 2).filter fun d => (M + d).Prime).card

/-- At unbounded dyadic scales, few denominators miss primes throughout
the terminal segment of the floor sequence. -/
def H2 : Prop := by
  classical
  exact ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let M := 2 ^ (k + 1) - 1
    (((Finset.Icc 2 M).filter fun d => M ^ 2 ≤ d ^ 3 ∧ d ^ 3 ≤ 8 * M ^ 2).filter fun d =>
      ¬ ∃ j : ℕ, j ≤ M ∧ d * (M - j + 3) ≤ j ∧ ¬ d ∣ j ∧
        (j * (M + d) / d).Prime).card ≤ M.sqrt

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3.H2 := by
  classical
  intro hcount hmiss K
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hcount
  obtain ⟨k, hk, hbad⟩ := hmiss (K + N + 4)
  let M : ℕ := 2 ^ (k + 1) - 1
  have hM : N ≤ M := by
    have := Nat.lt_two_pow_self (n := k + 1)
    unfold M
    omega
  have hlt := lt_of_le_of_lt hbad (hN M hM)
  obtain ⟨d, hd, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hdmem, hp⟩ := Finset.mem_filter.mp hd
  rw [Finset.mem_filter, not_and] at hout
  obtain ⟨j, hj, hseg, hnd, hq⟩ := not_not.mp (hout hdmem)
  obtain ⟨hI, hscale⟩ := Finset.mem_filter.mp hdmem
  have hd2 := (Finset.mem_Icc.mp hI).1
  have hdM : d ≤ M := (Finset.mem_Icc.mp hI).2
  let p := M + d
  let q := j * p / d
  change p.Prime at hp
  change j ≤ M at hj
  change d * (M - j + 3) ≤ j at hseg
  have hdp : d < p := by unfold p; omega
  have hmp : M < p := by unfold p; omega
  have hlarge : (M - j + 3) * p ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
    rw [mul_comm _ d, ← mul_assoc]
    exact Nat.mul_le_mul_right p hseg
  have hbound : (M - j) * p + M + d < q := by
    rw [add_mul] at hlarge
    omega
  have hrem := Nat.mod_lt (j * p) (by omega : 0 < d)
  have heq : j * p % d + d * q = j * p := Nat.mod_add_div _ _
  have hid : (M - j) * p + j * p = M * p := by
    rw [← add_mul, Nat.sub_add_cancel hj]
  refine ⟨k, d, j, by omega, by omega, hd2, hscale.1, hscale.2, hp, hq, ?_, ?_, ?_, ?_⟩
  · change p < q
    omega
  · change 0 < j * p % d
    apply Nat.pos_of_ne_zero
    intro hz
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hdp)
    exact hnd (hc.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz))
  · change M * (p + 1) < (d + 1) * q
    rw [mul_add, mul_one, add_mul, one_mul]
    omega
  · change d * q < M * (p + 1)
    rw [mul_add, mul_one]
    omega

end OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3_H2_R1
