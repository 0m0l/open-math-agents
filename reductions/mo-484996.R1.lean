import OMAStatements.S_mo_484996

/-!
Credit: @bigdegenenergy

Use the ternary factorial series as a common witness. In base `3^k`, after
finitely many places, each factorial exponent is aligned with the end of a
block of `k` ternary digits. The scaled series tail cannot change the floor.
The independent-base question for this particular witness is left open.
-/

namespace OMA.R_mo_484996_R1

open OMA.S_mo_484996 (digit)
open LiouvilleNumber
open scoped BigOperators

/-- The ternary factorial series is irrational and has an eventual binary
alphabet in every positive power of base three. -/
def H1 : Prop :=
  Irrational (liouvilleNumber 3) ∧
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      digit (liouvilleNumber 3) (3 ^ k) n = 0 ∨
      digit (liouvilleNumber 3) (3 ^ k) n = 1

/-- The complementary requirement on the same witness, outside base two and
outside the positive powers of three. No alphabet is prescribed here. -/
def H2 : Prop :=
  ∀ b : ℕ, 3 ≤ b → (∀ k : ℕ, 0 < k → b ≠ 3 ^ k) →
    {d : ℤ | {n : ℕ | digit (liouvilleNumber 3) b n = d}.Infinite}.ncard ≤ 2

/-- After scaling by `3^t`, the terms with exponents at most `t` give the
integer part; the remaining terms contribute less than one. -/
theorem floor_factorial_series (t m : ℕ)
    (hm : m.factorial ≤ t) (ht : t < (m + 1).factorial) :
    ⌊liouvilleNumber 3 * (3 : ℝ) ^ t⌋ =
      ∑ j ∈ Finset.range (m + 1), (3 : ℤ) ^ (t - j.factorial) := by
  have hpow : (3 : ℝ) ^ t * 3 ≤ 3 ^ (m + 1).factorial := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos := remainder_pos (m := (3 : ℝ)) (by norm_num) m
  have htail : remainder 3 m * (3 : ℝ) ^ t < 1 := by
    have h := remainder_lt' m (m := (3 : ℝ)) (by norm_num)
    rw [show (1 - 1 / (3 : ℝ))⁻¹ = 3 / 2 by norm_num, mul_one_div] at h
    have hs := (lt_div_iff₀ (by positivity : 0 < (3 : ℝ) ^ (m + 1).factorial)).mp h
    have hle := mul_le_mul_of_nonneg_left hpow hpos.le
    rw [← mul_assoc] at hle
    linarith
  have hsum : partialSum 3 m * (3 : ℝ) ^ t =
      ((∑ j ∈ Finset.range (m + 1), (3 : ℤ) ^ (t - j.factorial) : ℤ) : ℝ) := by
    unfold partialSum
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hjt : j.factorial ≤ t := (Nat.factorial_le (by simpa using hj : j ≤ m)).trans hm
    calc
      1 / (3 : ℝ) ^ j.factorial * 3 ^ t = 3 ^ t / 3 ^ j.factorial := by ring
      _ = (3 : ℝ) ^ (t - j.factorial) := by
        apply (div_eq_iff (by positivity)).2
        rw [← pow_add, Nat.sub_add_cancel hjt]
  apply Int.floor_eq_iff.mpr
  rw [← hsum, ← partialSum_add_remainder (m := (3 : ℝ)) (by norm_num) m, add_mul]
  constructor
  · have : 0 ≤ remainder 3 m * (3 : ℝ) ^ t := by positivity
    linarith
  · linarith

/-- For a sufficiently late block, all included terms except possibly the
one with exponent exactly at the block end are multiples of `3^k`. -/
private theorem factorial_block (k n : ℕ) (hk : 0 < k) (hn : k.factorial + 2 ≤ n) :
    digit (liouvilleNumber 3) (3 ^ k) n = 0 ∨
    digit (liouvilleNumber 3) (3 ^ k) n = 1 := by
  let t := k * n
  have hbound : k.factorial + k ≤ t := by
    have hmul := Nat.mul_le_mul_right (n - 1) (show 1 ≤ k by omega)
    have heq : t = k * (n - 1) + k := by
      dsimp [t]
      rw [← Nat.mul_succ]
      change k * n = k * ((n - 1) + 1)
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    simp only [Nat.one_mul] at hmul
    omega
  have ht2 : 2 ≤ t := by
    have := Nat.factorial_pos k
    omega
  have hex : ∃ i : ℕ, t < i.factorial :=
    ⟨t + 1, (Nat.lt_succ_self t).trans_le (Nat.self_le_factorial _)⟩
  have hfind : t < (Nat.find hex).factorial := Nat.find_spec hex
  have hlarge : 2 < Nat.find hex := by
    by_contra! hle
    have hf := Nat.factorial_le hle
    norm_num at hf
    omega
  let m := Nat.find hex - 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hnext : m + 1 = Nat.find hex := by dsimp [m]; omega
  have hmt : m.factorial ≤ t := by
    exact Nat.le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex))
  have htm : t < (m + 1).factorial := by simpa only [hnext] using hfind
  have hdiv (j : ℕ) (hj : j.factorial < t) : (3 : ℤ) ^ k ∣ (3 : ℤ) ^ (t - j.factorial) := by
    apply pow_dvd_pow
    by_cases hjk : j ≤ k
    · have := Nat.factorial_le hjk
      omega
    · have htdiv : k ∣ t := ⟨n, rfl⟩
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt hj)
        (Nat.dvd_sub htdiv (Nat.dvd_factorial hk (by omega)))
  have hs : (3 : ℤ) ^ k ∣ ∑ j ∈ Finset.range m, (3 : ℤ) ^ (t - j.factorial) := by
    apply Finset.dvd_sum
    intro j hj
    have hjm := Finset.mem_range.mp hj
    apply hdiv
    apply lt_of_lt_of_le _ hmt
    by_cases hj0 : j = 0
    · simpa [hj0] using (Nat.one_lt_factorial.mpr (show 1 < m by omega))
    · exact Nat.factorial_lt_of_lt (Nat.pos_of_ne_zero hj0) hjm
  have hbase : (1 : ℤ) < (3 : ℤ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
  unfold digit
  push_cast
  rw [← pow_mul, floor_factorial_series t m hmt htm, Finset.sum_range_succ,
    Int.add_emod, Int.emod_eq_zero_of_dvd hs, zero_add, Int.emod_emod]
  by_cases he : m.factorial = t
  · right
    rw [he, Nat.sub_self, pow_zero, Int.emod_eq_of_lt (by norm_num) hbase]
  · left
    exact Int.emod_eq_zero_of_dvd (hdiv m (lt_of_le_of_ne hmt he))

private theorem ternary_power_case : H1 := by
  refine ⟨?_, fun k hk ↦ ⟨k.factorial + 2, fun n hn ↦ factorial_block k n hk hn⟩⟩
  exact (liouville_liouvilleNumber (m := 3) (by norm_num)).irrational

private theorem recurring_le_two (f : ℕ → ℤ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → f n = 0 ∨ f n = 1) :
    {d : ℤ | {n : ℕ | f n = d}.Infinite}.ncard ≤ 2 := by
  have hs : {d : ℤ | {n : ℕ | f n = d}.Infinite} ⊆ ({0, 1} : Set ℤ) := by
    intro d hd
    by_contra hnot
    apply hd
    apply (Set.finite_lt_nat N).subset
    intro n hn
    change f n = d at hn
    change n < N
    by_contra! hlarge
    have hd01 : d = 0 ∨ d = 1 := hn ▸ h n hlarge
    exact hnot (by simpa using hd01)
  exact (Set.ncard_le_ncard hs).trans (Set.ncard_pair (by norm_num : (0 : ℤ) ≠ 1)).le

/-- The two cases are combined without changing the real number. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_484996.main := by
  rintro ⟨hirr, hpowers⟩ hother
  refine ⟨liouvilleNumber 3, hirr, ?_⟩
  intro b hb
  by_cases htwo : b = 2
  · subst b
    refine recurring_le_two _ 0 (fun n _ ↦ ?_)
    exact Int.emod_two_eq_zero_or_one _
  · by_cases hpower : ∃ k : ℕ, 0 < k ∧ b = 3 ^ k
    · obtain ⟨k, hk, rfl⟩ := hpower
      obtain ⟨N, hN⟩ := hpowers k hk
      exact recurring_le_two _ N hN
    · exact hother b (by omega) (fun k hk he ↦ hpower ⟨k, hk, he⟩)

end OMA.R_mo_484996_R1
