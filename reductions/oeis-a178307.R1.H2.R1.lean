import OMAReductions.R_oeis_a178307_R1

-- Reduction oeis-a178307.R1.H2.R1 of oeis-a178307.R1.H2.
-- Unconditionally proves three infinite families of bases in `R1.H2` have an evil square (`m = 2`):
--   1. Dense complement bases `b = 2^k - c` (`3 ≤ k`, `Odd c`, `c < 2^(k-1)`, `c^2 < 2^(k+1)`)
--      with `Even (Nat.digits 2 (c^2)).sum`, via `s_2((2^k - c)^2) = s_2(2^k - c) - 1 + s_2(c^2)`.
--   2. High-gap bases `b = 2^L + r` (`4 ≤ L`, `r^2 < 2^L`) with `Odd (Nat.digits 2 (r^2)).sum`,
--      via `s_2((2^L + r)^2) = s_2(r^2) + s_2(2^L + r)`.
--   3. Super-lacunary bases `b = ∑ i ∈ I, 2^i` (`∀ i < j in I, 2*i + 1 < j`) with `s_2(b) ≡ 3 (mod 4)`,
--      via `InfFam.lacunary_three_mod_four_square_even`.
-- Reduces `R1.H2` to:
--   H1: odd-square dense-complement bases (`Odd (Nat.digits 2 (c^2)).sum`);
--   H2: remaining bases outside all three families and outside `H1`.

namespace OMA.R_oeis_a178307_R1_H2_R1

open OMA.S_oeis_a178307 OMA.R_oeis_a178307_R1

private theorem digits_sum_le_of_lt_two_pow (n x : ℕ) (hx : x < 2 ^ n) :
    (Nat.digits 2 x).sum ≤ n := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp
  | succ n ih =>
    have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    have hbit : x = x % 2 + 2 ^ 1 * (x / 2) := by
      have := Nat.mod_add_div x 2
      omega
    conv_lhs => rw [hbit]
    rw [InfFam.digits_sum_concat 1 (x % 2) (x / 2) hb]
    have h1 : (Nat.digits 2 (x % 2)).sum ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    have h2 := ih (x / 2) hq
    omega

private theorem digits_sum_bit_compl (n x : ℕ) (hx : x < 2 ^ n) :
    (Nat.digits 2 (2 ^ n - 1 - x)).sum = n - (Nat.digits 2 x).sum := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hbit_x : x = x % 2 + 2 ^ 1 * (x / 2) := by
      have := Nat.mod_add_div x 2
      omega
    have hq : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hcompl_eq : 2 ^ (n + 1) - 1 - x = (1 - x % 2) + 2 ^ 1 * (2 ^ n - 1 - x / 2) := by
      rw [pow_succ']
      omega
    have h1_lt : 1 - x % 2 < 2 := by omega
    rw [hcompl_eq, InfFam.digits_sum_concat 1 (1 - x % 2) (2 ^ n - 1 - x / 2) h1_lt,
      ih (x / 2) hq]
    conv_rhs => rw [hbit_x]
    rw [InfFam.digits_sum_concat 1 (x % 2) (x / 2) hb]
    have hle : (Nat.digits 2 (x / 2)).sum ≤ n := digits_sum_le_of_lt_two_pow n (x / 2) hq
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

private theorem digits_sum_pred_of_odd {c : ℕ} (hc : Odd c) :
    (Nat.digits 2 c).sum = (Nat.digits 2 (c - 1)).sum + 1 := by
  obtain ⟨q, rfl⟩ := hc
  have h1 : 2 * q + 1 - 1 = 0 + 2 ^ 1 * q := by omega
  have h2 : 2 * q + 1 = 1 + 2 ^ 1 * q := by omega
  rw [h1, h2, InfFam.digits_sum_concat 1 0 q (by norm_num),
    InfFam.digits_sum_concat 1 1 q (by norm_num)]
  simp only [show (Nat.digits 2 0).sum = 0 by simp, show (Nat.digits 2 1).sum = 1 by decide]
  omega

private theorem dense_complement_square_digits_sum {k c : ℕ} (hk : 3 ≤ k) (hc : Odd c)
    (hck : c < 2 ^ (k - 1)) (hc2 : c ^ 2 < 2 ^ (k + 1)) :
    (Nat.digits 2 ((2 ^ k - c) ^ 2)).sum =
      (Nat.digits 2 (2 ^ k - c)).sum - 1 + (Nat.digits 2 (c ^ 2)).sum := by
  have hc_pos : 1 ≤ c := by obtain ⟨q, rfl⟩ := hc; omega
  have h2k1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hc_le_k : c ≤ 2 ^ k := by omega
  have hc_le_km1 : c ≤ 2 ^ (k - 1) := by omega
  have hid : (2 ^ k - c) ^ 2 = c ^ 2 + 2 ^ (k + 1) * (2 ^ (k - 1) - c) := by
    have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    zify [hc_le_k, hc_le_km1]
    have h2kZ : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by exact_mod_cast h2k1
    have hk1Z : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by exact_mod_cast hk1
    rw [hk1Z, h2kZ]
    ring
  rw [hid, InfFam.digits_sum_concat (k + 1) (c ^ 2) (2 ^ (k - 1) - c) hc2]
  have hcm1_km1 : c - 1 < 2 ^ (k - 1) := by omega
  have hcm1_k : c - 1 < 2 ^ k := by omega
  have heq1 : 2 ^ (k - 1) - c = 2 ^ (k - 1) - 1 - (c - 1) := by omega
  have heq2 : 2 ^ k - c = 2 ^ k - 1 - (c - 1) := by omega
  rw [heq1, heq2, digits_sum_bit_compl (k - 1) (c - 1) hcm1_km1,
    digits_sum_bit_compl k (c - 1) hcm1_k]
  have hle : (Nat.digits 2 (c - 1)).sum ≤ k - 1 :=
    digits_sum_le_of_lt_two_pow (k - 1) (c - 1) hcm1_km1
  omega

private theorem dense_complement_even_sq {b k c : ℕ} (hk : 3 ≤ k) (hc : Odd c)
    (hck : c < 2 ^ (k - 1)) (hc2 : c ^ 2 < 2 ^ (k + 1)) (hb : b = 2 ^ k - c)
    (hodd_b : Odd (Nat.digits 2 b).sum) (heven_c2 : Even (Nat.digits 2 (c ^ 2)).sum) :
    Even (Nat.digits 2 (b ^ 2)).sum := by
  rw [hb] at hodd_b ⊢
  rw [dense_complement_square_digits_sum hk hc hck hc2]
  have hpos : 1 ≤ (Nat.digits 2 (2 ^ k - c)).sum := by
    obtain ⟨t, ht⟩ := hodd_b
    omega
  obtain ⟨t, ht⟩ := hodd_b
  obtain ⟨u, hu⟩ := heven_c2
  refine ⟨t + u, ?_⟩
  omega

private theorem high_gap_square_digits_sum {L r : ℕ} (hL : 4 ≤ L) (hr : r ^ 2 < 2 ^ L) :
    (Nat.digits 2 ((2 ^ L + r) ^ 2)).sum =
      (Nat.digits 2 (r ^ 2)).sum + (Nat.digits 2 (2 ^ L + r)).sum := by
  have hr_le_r2 : r ≤ r ^ 2 := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · calc r = r * 1 := (mul_one r).symm
        _ ≤ r * r := Nat.mul_le_mul_left r (Nat.pos_of_ne_zero hr0)
        _ = r ^ 2 := (sq r).symm
  have hr_lt : r < 2 ^ L := lt_of_le_of_lt hr_le_r2 hr
  have h2r_lt : 2 * r < 2 ^ L := by
    have h4 : 4 * r ^ 2 < 2 ^ (2 * L) := by
      have h16 : 4 ≤ 2 ^ L := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsq : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
      nlinarith
    have hpow : (2 * r) ^ 2 < (2 ^ L) ^ 2 := by
      have hsq : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm L 2]
      nlinarith
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hpow
  have hid : (2 ^ L + r) ^ 2 = r ^ 2 + 2 ^ L * (2 * r + 2 ^ L * 1) := by ring
  have h1 : 2 ^ L + r = r + 2 ^ L * 1 := by ring
  rw [hid, InfFam.digits_sum_concat L (r ^ 2) (2 * r + 2 ^ L * 1) hr,
    InfFam.digits_sum_concat L (2 * r) 1 h2r_lt,
    h1, InfFam.digits_sum_concat L r 1 hr_lt,
    show 2 * r = 2 ^ 1 * r by ring, InfFam.digits_sum_two_pow_mul 1 r]

private theorem high_gap_odd_sq {b L r : ℕ} (hL : 4 ≤ L) (hr : r ^ 2 < 2 ^ L)
    (hb : b = 2 ^ L + r) (hodd_b : Odd (Nat.digits 2 b).sum)
    (hodd_r2 : Odd (Nat.digits 2 (r ^ 2)).sum) :
    Even (Nat.digits 2 (b ^ 2)).sum := by
  rw [hb] at hodd_b ⊢
  rw [high_gap_square_digits_sum hL hr]
  exact hodd_r2.add_odd hodd_b

/-- Odd-square dense-complement bases: `b = 2^k - c` with `3 ≤ k`, `Odd c`, `c < 2^(k-1)`,
`c^2 < 2^(k+1)`, and `Odd (Nat.digits 2 (c^2)).sum`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    (∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧
      b = 2 ^ k - c ∧ Odd (Nat.digits 2 (c ^ 2)).sum) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

/-- Remaining bases in `R1.H2` outside the dense-complement, high-gap odd-square, and
super-lacunary infinite families. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    (¬ ∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧ b = 2 ^ k - c) →
    (¬ ∃ L r : ℕ, 4 ≤ L ∧ r ^ 2 < 2 ^ L ∧ b = 2 ^ L + r ∧ Odd (Nat.digits 2 (r ^ 2)).sum) →
    (¬ ∃ I : Finset ℕ, b = ∑ i ∈ I, 2 ^ i ∧ ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * i + 1 < j) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178307_R1.H2 := by
  intro h1 h2 b hodd hsum_odd hge5 hmod3 hm hms
  by_cases hdc : ∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧ b = 2 ^ k - c
  · obtain ⟨k, c, hk, hc, hck, hc2, hbc⟩ := hdc
    by_cases hpar : Even (Nat.digits 2 (c ^ 2)).sum
    · exact ⟨2, by norm_num, dense_complement_even_sq hk hc hck hc2 hbc hsum_odd hpar⟩
    · have hodd_c2 : Odd (Nat.digits 2 (c ^ 2)).sum := Nat.not_even_iff_odd.mp hpar
      exact h1 b hodd hsum_odd hge5 hmod3 hm hms ⟨k, c, hk, hc, hck, hc2, hbc, hodd_c2⟩
  · by_cases hhg : ∃ L r : ℕ, 4 ≤ L ∧ r ^ 2 < 2 ^ L ∧ b = 2 ^ L + r ∧ Odd (Nat.digits 2 (r ^ 2)).sum
    · obtain ⟨L, r, hL, hr, hbr, hodd_r2⟩ := hhg
      exact ⟨2, by norm_num, high_gap_odd_sq hL hr hbr hsum_odd hodd_r2⟩
    · by_cases hsl : ∃ I : Finset ℕ, b = ∑ i ∈ I, 2 ^ i ∧
          ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * i + 1 < j
      · obtain ⟨I, hbI, hsep⟩ := hsl
        have hcard : I.card = (Nat.digits 2 b).sum := by
          rw [hbI, InfFam.digits_sum_sum_two_pow]
        have hmodI : I.card % 4 = 3 := by rw [hcard]; exact hmod3
        refine ⟨2, by norm_num, ?_⟩
        simpa [hbI] using InfFam.lacunary_three_mod_four_square_even 0 I hmodI hsep
      · exact h2 b hodd hsum_odd hge5 hmod3 hm hms hdc hhg hsl

end OMA.R_oeis_a178307_R1_H2_R1
