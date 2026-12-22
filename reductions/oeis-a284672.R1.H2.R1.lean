import OMAReductions.R_oeis_a284672_R1

/-!
A congruence to one modulo a multiple of ten lifts one decimal place
by taking the tenth power. Starting with 7^500 modulo 10^5 gives a
period of 500000000000 for the last fourteen decimal digits of 7^k.
The checked representatives yield 201 infinite exponent classes.
-/

namespace OMA.R_oeis_a284672_R1_H2_R1

open OMA.S_oeis_a284672

private def rep (k : ℕ) : ℕ := k % (500 * 10 ^ 9)

private def rem14 (e : ℕ) : ℕ :=
  (((7 ^ (e / 32)) % 10 ^ 14) ^ 32 * 7 ^ (e % 32)) % 10 ^ 14

private theorem rem14_eq (e : ℕ) : rem14 e = 7 ^ e % 10 ^ 14 := by
  unfold rem14
  rw [← Nat.mod_mul_mod ((7 ^ (e / 32) % 10 ^ 14) ^ 32) (7 ^ (e % 32)) (10 ^ 14),
    ← Nat.pow_mod (7 ^ (e / 32)) 32 (10 ^ 14), Nat.mod_mul_mod,
    ← pow_mul, ← pow_add, Nat.div_add_mod']

private theorem digits_suffix (n k d : ℕ) (hd : d ∈ Nat.digits 10 (n % 10 ^ k)) :
    d ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one, Nat.digits_zero] at hd
  | succ k ih =>
    by_cases hz : n % 10 ^ (k + 1) = 0
    · simp [hz] at hd
    have hn : n ≠ 0 := by
      intro h
      exact hz (by simp [h])
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.mem_cons] at hd
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.mem_cons]
    rcases hd with hd | hd
    · left
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))] at hd
    · right
      have he : n % 10 ^ (k + 1) / 10 = (n / 10) % 10 ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [he] at hd
      exact ih _ hd

private theorem lift_decimal {a m : ℕ} (hm : 10 ∣ m) (ha : 1 ≤ a)
    (h : a ≡ 1 [MOD m]) : a ^ 10 ≡ 1 [MOD 10 * m] := by
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' ha).mp h.symm
  let x := m * b
  let q := 45 + 120*x + 210*x^2 + 252*x^3 + 210*x^4 + 120*x^5 + 45*x^6 + 10*x^7 + x^8
  have hax : a = x + 1 := by dsimp [x]; omega
  have hcalc : a ^ 10 = 1 + (10*x + x^2*q) := by
    rw [hax]
    dsimp [q]
    ring
  have hx : 10 * m ∣ 10 * x := ⟨b, by dsimp [x]; ring⟩
  have hx2 : 10 * m ∣ x ^ 2 := by
    apply dvd_trans (Nat.mul_dvd_mul hm (dvd_refl m))
    dsimp [x]
    rw [pow_two]
    exact Nat.mul_dvd_mul (dvd_mul_right m b) (dvd_mul_right m b)
  have ha10 : 1 ≤ a ^ 10 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' ha10).mpr
  rw [hcalc, Nat.add_sub_cancel_left]
  exact dvd_add hx (hx2.trans (dvd_mul_right _ q))

set_option maxRecDepth 8192 in
private theorem period_aux (s : ℕ) : 7 ^ (500 * 10 ^ s) ≡ 1 [MOD 10 ^ (s + 5)] := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [show 500 * 10 ^ (s + 1) = (500 * 10 ^ s) * 10 by rw [pow_succ]; ring,
      pow_mul, show 10 ^ (s + 1 + 5) = 10 * 10 ^ (s + 5) by
        rw [show s + 1 + 5 = s + 5 + 1 by omega, pow_succ']]
    exact lift_decimal (dvd_pow_self 10 (by omega))
      (Nat.succ_le_of_lt (pow_pos (by decide : 0 < 7) _)) ih

private theorem transport_suffix {k b t j m : ℕ} (hk : k = b + t * j)
    (h : (7 : ℕ) ^ t ≡ 1 [MOD m]) : (7 : ℕ) ^ k ≡ 7 ^ b [MOD m] := by
  have hp := (Nat.ModEq.refl ((7 : ℕ) ^ b)).mul (h.pow j)
  conv_lhs => rw [hk, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using hp

private theorem same_suffix (k : ℕ) : 7 ^ k % 10 ^ 14 = rem14 (rep k) := by
  rw [rem14_eq]
  have hk : k = rep k + (500 * 10 ^ 9) * (k / (500 * 10 ^ 9)) :=
    (Nat.mod_add_div k (500 * 10 ^ 9)).symm
  exact transport_suffix hk (period_aux 9)

private theorem read_suffix {k : ℕ}
    (h : ∀ d : Fin 10, d.val ∈ Nat.digits 10 (rem14 (rep k))) : Pan k := by
  intro d hd
  apply digits_suffix _ 14 d
  rw [same_suffix]
  exact h ⟨d, hd⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem even_checked : ∀ e ∈ ([
    132, 156, 230, 274, 462, 544, 564, 664, 682, 748, 824, 932, 954, 978,
    1026, 1072, 1178, 1188, 1276, 1306, 1322, 1356, 1420, 1764, 1796, 1882, 2044, 2082,
    2100, 2192, 2246, 2264, 2334, 2366, 2462, 2490, 2526, 2544, 2704, 2724, 2800, 2818,
    2858, 2874, 2932, 3022, 3120, 3190, 3226, 3526, 3532, 3564, 3632, 3636, 3694, 3722,
    3790, 3804, 3956, 3982, 4056, 4108, 4178, 4556, 4584, 4616, 4630, 4736, 4754, 4848,
    5042, 5132, 5266, 5450, 5464, 5534, 5664, 5710, 5790, 5808, 5906, 6092, 6148, 6206,
    6328, 6442, 6476, 6606, 6688, 6886, 6902, 7166, 7274, 7342, 7382, 7408, 7472, 7482,
    7490, 7550, 7592, 7674, 7782, 7890, 7974, 7988, 8092, 8106, 8190] : List ℕ),
    ∀ d : Fin 10, d.val ∈ Nat.digits 10 (rem14 e) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem odd_checked : ∀ e ∈ ([
    89, 257, 337, 439, 465, 469, 585, 715, 731, 935, 1111, 1233, 1281, 1353,
    1521, 1789, 1847, 2261, 2285, 2605, 2671, 2757, 2831, 3005, 3009, 3163, 3317, 3385,
    3485, 3535, 3605, 3639, 3643, 3889, 3893, 3959, 3971, 3985, 4051, 4111, 4131, 4207,
    4231, 4349, 4351, 4353, 4383, 4403, 4673, 4793, 4831, 4909, 4959, 4977, 5291, 5301,
    5513, 5619, 5671, 5721, 5881, 5907, 6089, 6187, 6189, 6541, 6637, 6857, 6915, 6935,
    7105, 7145, 7153, 7255, 7337, 7355, 7457, 7491, 7499, 7511, 7605, 7613, 7633, 7855,
    7859, 7889, 7951, 8039, 8059, 8129, 8135, 8139] : List ℕ),
    ∀ d : Fin 10, d.val ∈ Nat.digits 10 (rem14 e) := by decide +kernel

/-- Even exponents outside the certified progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 10000 < k → Even k →
    k % 500000000000 ∉ ([
    132, 156, 230, 274, 462, 544, 564, 664, 682, 748, 824, 932, 954, 978,
    1026, 1072, 1178, 1188, 1276, 1306, 1322, 1356, 1420, 1764, 1796, 1882, 2044, 2082,
    2100, 2192, 2246, 2264, 2334, 2366, 2462, 2490, 2526, 2544, 2704, 2724, 2800, 2818,
    2858, 2874, 2932, 3022, 3120, 3190, 3226, 3526, 3532, 3564, 3632, 3636, 3694, 3722,
    3790, 3804, 3956, 3982, 4056, 4108, 4178, 4556, 4584, 4616, 4630, 4736, 4754, 4848,
    5042, 5132, 5266, 5450, 5464, 5534, 5664, 5710, 5790, 5808, 5906, 6092, 6148, 6206,
    6328, 6442, 6476, 6606, 6688, 6886, 6902, 7166, 7274, 7342, 7382, 7408, 7472, 7482,
    7490, 7550, 7592, 7674, 7782, 7890, 7974, 7988, 8092, 8106, 8190] : List ℕ) → Pan k

/-- Odd exponents outside the certified progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → Odd k →
    k % 500000000000 ∉ ([
    89, 257, 337, 439, 465, 469, 585, 715, 731, 935, 1111, 1233, 1281, 1353,
    1521, 1789, 1847, 2261, 2285, 2605, 2671, 2757, 2831, 3005, 3009, 3163, 3317, 3385,
    3485, 3535, 3605, 3639, 3643, 3889, 3893, 3959, 3971, 3985, 4051, 4111, 4131, 4207,
    4231, 4349, 4351, 4353, 4383, 4403, 4673, 4793, 4831, 4909, 4959, 4977, 5291, 5301,
    5513, 5619, 5671, 5721, 5881, 5907, 6089, 6187, 6189, 6541, 6637, 6857, 6915, 6935,
    7105, 7145, 7153, 7255, 7337, 7355, 7457, 7491, 7499, 7511, 7605, 7613, 7633, 7855,
    7859, 7889, 7951, 8039, 8059, 8129, 8135, 8139] : List ℕ) → Pan k

theorem main : H1 → H2 → OMA.R_oeis_a284672_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.even_or_odd k with he | ho
  · by_cases hw : rep k ∈ ([
    132, 156, 230, 274, 462, 544, 564, 664, 682, 748, 824, 932, 954, 978,
    1026, 1072, 1178, 1188, 1276, 1306, 1322, 1356, 1420, 1764, 1796, 1882, 2044, 2082,
    2100, 2192, 2246, 2264, 2334, 2366, 2462, 2490, 2526, 2544, 2704, 2724, 2800, 2818,
    2858, 2874, 2932, 3022, 3120, 3190, 3226, 3526, 3532, 3564, 3632, 3636, 3694, 3722,
    3790, 3804, 3956, 3982, 4056, 4108, 4178, 4556, 4584, 4616, 4630, 4736, 4754, 4848,
    5042, 5132, 5266, 5450, 5464, 5534, 5664, 5710, 5790, 5808, 5906, 6092, 6148, 6206,
    6328, 6442, 6476, 6606, 6688, 6886, 6902, 7166, 7274, 7342, 7382, 7408, 7472, 7482,
    7490, 7550, 7592, 7674, 7782, 7890, 7974, 7988, 8092, 8106, 8190] : List ℕ)
    · exact read_suffix (even_checked _ hw)
    · exact h1 k hk he hw
  · by_cases hw : rep k ∈ ([
    89, 257, 337, 439, 465, 469, 585, 715, 731, 935, 1111, 1233, 1281, 1353,
    1521, 1789, 1847, 2261, 2285, 2605, 2671, 2757, 2831, 3005, 3009, 3163, 3317, 3385,
    3485, 3535, 3605, 3639, 3643, 3889, 3893, 3959, 3971, 3985, 4051, 4111, 4131, 4207,
    4231, 4349, 4351, 4353, 4383, 4403, 4673, 4793, 4831, 4909, 4959, 4977, 5291, 5301,
    5513, 5619, 5671, 5721, 5881, 5907, 6089, 6187, 6189, 6541, 6637, 6857, 6915, 6935,
    7105, 7145, 7153, 7255, 7337, 7355, 7457, 7491, 7499, 7511, 7605, 7613, 7633, 7855,
    7859, 7889, 7951, 8039, 8059, 8129, 8135, 8139] : List ℕ)
    · exact read_suffix (odd_checked _ hw)
    · exact h2 k hk ho hw

end OMA.R_oeis_a284672_R1_H2_R1
