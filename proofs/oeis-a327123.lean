import OMAStatements.S_oeis_a327123

-- Yanev and Kotesovec's identity. First proof in PR #17431, with a subsequent shortening in site receipt #10990.
open Finset Real OMA.S_oeis_a327123

private lemma sine_half_turn (m : ℕ) :
    sin ((m : ℝ) * π / 2) = if m % 2 = 1 then (-1 : ℝ) ^ ((m - 1) / 2) else 0 := by
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [if_neg (by omega)]
    convert sin_nat_mul_pi q using 2
    push_cast
    ring
  · rw [if_pos (by omega), show (2 * q + 1 - 1) / 2 = q by omega]
    rw [show ((2 * q + 1 : ℕ) : ℝ) * π / 2 = π / 2 + q * π by push_cast; ring,
      sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a327123.main := by
  intro n hn
  let f (d : ℕ) := sin ((d : ℝ) * π / 2)
  change (a n : ℝ) = ∑ k ∈ Icc 1 n, f (k.gcd n)
  simp_rw [Nat.gcd_comm _ n]
  -- Exchanging the endpoints preserves the sum because gcd(n,0) = gcd(n,n).
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega), sum_range_succ]
  simp only [sum_range_one, Nat.gcd_zero_right, Nat.gcd_self, add_sub_cancel_right]
  have hm (k : ℕ) (_ : k ∈ range n) : n.gcd k ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., by omega⟩
  rw [← sum_fiberwise_of_maps_to' hm f]
  simp only [sum_const, nsmul_eq_mul]
  unfold a
  push_cast
  conv_lhs => rw [← Nat.sum_div_divisors]
  apply sum_congr rfl
  intro d hd
  have h := Nat.dvd_of_mem_divisors hd
  simp only [Nat.div_div_self h (by omega), ← Nat.totient_div_of_dvd h, f, sine_half_turn]
  split_ifs <;> simp [mul_comm]
