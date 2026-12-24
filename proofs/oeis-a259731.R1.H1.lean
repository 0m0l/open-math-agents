import OMAReductions.R_oeis_a259731_R1

-- Step oeis-a259731.R1.H1
-- Credit: @pankajarm
-- Zhi-Wei Sun's conjecture, https://oeis.org/A259731, formalized by @divmxnd0x.
-- Finite range from the reduction by @goldjoshua81-dev in #188734.
--
-- For each witness x we certify that x² + 1 is a prime and count all primes
-- below it. One sieve suffices for all the witnesses. It is computed as a
-- natural number with bit i set for each nonprime i up to 820837. To count
-- primes we complement the relevant bits and add them in 16 residue classes.
-- The kernel checks the divisor list and all 45 pairs by reduction.

namespace SquareIndices

open Finset

/-- A single division builds the bit mask supported at 0, d, ..., (k-1)d. -/
private def stripe (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

private theorem stripe_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    stripe d (k + 1) = 2 ^ d * stripe d k + 1 := by
  have h : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hdiv : (2 ^ d - 1 : ℕ) ∣ 2 ^ (d * k) - 1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  unfold stripe
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [add_mul, mul_assoc, Nat.div_mul_cancel hdiv, one_mul, Nat.mul_sub, mul_one,
    Nat.mul_succ, pow_add, mul_comm (2 ^ (d * k))]
  have hle : (2 : ℕ) ^ d ≤ 2 ^ d * 2 ^ (d * k) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

private theorem stripe_bit {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (stripe d k).testBit i = true ↔ i < d * k ∧ d ∣ i := by
  induction k generalizing i with
  | zero => simp [stripe]
  | succ k ih =>
    rw [stripe_succ hd, Nat.testBit_two_pow_mul_add _ (one_lt_pow₀ (by decide) hd.ne'),
      Nat.mul_succ]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨by omega, dvd_zero _⟩
      · rintro ⟨_, hi⟩
        by_contra hi'
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi') hi
        omega
    · rw [ih, Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]
      omega

/-- In each residue class modulo 16, adding bits is reduction modulo 65535,
since 2^16 is 1 modulo 65535 and there are fewer than 65535 bits per class. -/
private theorem lane_step (b k : ℕ) :
    b &&& stripe 16 (k + 1) =
      2 ^ 16 * ((b >>> 16) &&& stripe 16 k) + (b.testBit 0).toNat := by
  have hb : (b.testBit 0).toNat < 2 ^ 16 := by
    cases b.testBit 0 <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [stripe_succ (by decide), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ (by decide : 1 < (2 : ℕ) ^ 16),
    Nat.testBit_two_pow_mul_add _ hb]
  by_cases hi : i < 16
  · rw [if_pos hi, if_pos hi]
    rw [Bool.eq_iff_iff, Nat.testBit_bool_toNat, Bool.and_eq_true,
      Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : i = 0 <;> simp [h]
  · rw [if_neg hi, if_neg hi, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.add_sub_of_le (by omega : 16 ≤ i)]

private theorem lane (b k : ℕ) (hk : k < 65535) :
    (b &&& stripe 16 k) % 65535 =
      ∑ j ∈ range k, (b.testBit (16 * j)).toNat := by
  have hle : ∑ j ∈ range k, (b.testBit (16 * j)).toNat ≤ k := by
    calc
      _ ≤ ∑ _j ∈ range k, (1 : ℕ) := by
        apply sum_le_sum
        intro i _
        cases b.testBit (16 * i) <;> decide
      _ = _ := by simp
  rw [← Nat.mod_eq_of_lt (hle.trans_lt hk)]
  clear hle
  induction k generalizing b with
  | zero => simp [stripe]
  | succ k ih =>
    rw [lane_step, sum_range_succ']
    have ih' : (b >>> 16) &&& stripe 16 k ≡
        ∑ j ∈ range k, (b.testBit (16 * (j + 1))).toNat [MOD 65535] := by
      simpa only [Nat.ModEq, Nat.testBit_shiftRight, Nat.mul_succ, add_comm 16] using
        ih (b >>> 16) (by omega)
    have h16 : 2 ^ 16 ≡ 1 [MOD 65535] := by decide
    simpa only [Nat.ModEq, one_mul, mul_zero] using
      ((h16.mul ih').add (Nat.ModEq.refl (b.testBit 0).toNat) :
        _ ≡ _ [MOD 65535])

private def pop (b k : ℕ) : ℕ :=
  ((List.range 16).map (fun i => ((b >>> i) &&& stripe 16 k) % 65535)).sum

private theorem pop_eq (b k : ℕ) (hk : k < 65535) :
    pop b k = ∑ i ∈ range (16 * k), (b.testBit i).toNat := by
  unfold pop
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp_rw [lane _ _ hk, Nat.testBit_shiftRight]
  rw [sum_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), Nat.mul_succ, sum_range_add]
    simp_rw [add_comm (16 * k)]

/-- Mark 0 and 1, and for each divisor d mark multiples beginning at d*t. -/
private def sieve (n t : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldr (fun d r => (stripe d (n / d + 1) <<< (d * t)) ||| r) (2 ^ 2 - 1)

private theorem sieve_bit {n t i : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, 2 ≤ d)
    (hi : i ≤ n) :
    (sieve n t ds).testBit i = true ↔ i < 2 ∨ ∃ d ∈ ds, d * t ≤ i ∧ d ∣ i := by
  induction ds with
  | nil =>
    change (2 ^ 2 - 1 : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_sub_one]
    simp
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hp : 0 < d := by omega
    have hsub : i - d * t < d * (n / d + 1) :=
      (Nat.sub_le _ _).trans_lt (hi.trans_lt (Nat.lt_mul_div_succ n hp))
    have hbit : (stripe d (n / d + 1) <<< (d * t)).testBit i = true ↔
        d * t ≤ i ∧ d ∣ i := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, stripe_bit hp,
        and_iff_right hsub]
      exact and_congr_right (fun h => Nat.dvd_sub_iff_left h (dvd_mul_right _ _))
    change ((stripe d (n / d + 1) <<< (d * t)) ||| sieve n t ds).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, hbit, ih (fun e he => hds e (by simp [he]))]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    tauto

private def small : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
   409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
   641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
   881, 883, 887]

private theorem small_ge : ∀ d ∈ small, 2 ≤ d := by
  have h : small.all (fun d => decide (2 ≤ d)) := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- Supply the short divisor list by checking that it covers every possible
least factor, using the same sieve with t = 1. -/
private theorem covered {m : ℕ} (hm : 2 ≤ m) (h : m ≤ 906) :
    ∃ d ∈ small, d ∣ m := by
  have hmask : sieve 906 1 small % 2 ^ 907 = 2 ^ 907 - 1 := by decide +kernel
  have hbit := congrArg (fun b : ℕ => b.testBit m) hmask
  have hlt : m < 907 := by omega
  have hm' : (sieve 906 1 small).testBit m = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
      decide_eq_true hlt, Bool.true_and] using hbit
  obtain hbad | ⟨d, hd, _, hdv⟩ := (sieve_bit small_ge h).mp hm'
  · omega
  exact ⟨d, hd, hdv⟩

private def marked := sieve 820837 2 small

private theorem unmarked_prime {i : ℕ} (hi : i ≤ 820837) :
    marked.testBit i = false ↔ i.Prime := by
  unfold marked
  rw [Bool.eq_false_iff, ne_eq, sieve_bit small_ge hi]
  constructor
  · intro h
    have hi2 : 2 ≤ i := le_of_not_gt (fun h' => h (.inl h'))
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < i) hnp
    have hm := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hle : i.minFac ≤ 906 := by nlinarith
    obtain ⟨d, hd, hdv⟩ := covered hm hle
    have hdm := Nat.le_of_dvd (by omega : 0 < i.minFac) hdv
    apply h
    right
    exact ⟨d, hd, by nlinarith, hdv.trans (Nat.minFac_dvd _)⟩
  · intro hp h
    have hi2 := hp.two_le
    obtain h' | ⟨d, hd, hle, hdv⟩ := h
    · omega
    have hd2 := small_ge d hd
    exact (Nat.not_prime_iff_exists_dvd_lt hi2).mpr ⟨d, hdv, hd2, by omega⟩ hp

private def below (n : ℕ) := (2 ^ n - 1) ^^^ (marked % 2 ^ n)

private theorem below_bit {n : ℕ} (hn : n ≤ 820837) (i : ℕ) :
    (below n).testBit i = true ↔ i < n ∧ i.Prime := by
  unfold below
  by_cases hi : i < n
  · simp [hi, unmarked_prime (hi.le.trans hn)]
  · simp [hi]

/-- 51303 blocks of 16 cover all 820838 bits, including bit zero. -/
private theorem count_eq {n : ℕ} (hn : n ≤ 820837) :
    pop (below n) 51303 = Nat.count Nat.Prime n := by
  have hb (i : ℕ) : ((below n).testBit i).toNat =
      if i < n ∧ i.Prime then 1 else 0 := by
    split
    · rename_i h
      rw [(below_bit hn i).mpr h]
      rfl
    · rename_i h
      rw [Bool.eq_false_iff.mpr (fun he => h ((below_bit hn i).mp he))]
      rfl
  rw [pop_eq _ _ (by decide)]
  simp_rw [hb]
  rw [sum_boole, Nat.cast_id, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private def checkRow (n k x : ℕ) : Bool :=
  let p := x * x + 1
  decide (1 ≤ k) && decide (p ≤ 820837) && !marked.testBit p &&
    (pop (below p) 51303 == k * n - 1)

private theorem checked {n k x : ℕ} (h : checkRow n k x) :
    1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1) := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq] at h
  obtain ⟨⟨⟨hk, hle⟩, hbit⟩, hcount⟩ := h
  have hp := (unmarked_prime hle).mp hbit
  rw [count_eq hle] at hcount
  rw [← hcount, Nat.nth_count hp]
  exact ⟨hk, x, rfl⟩

/-- In order of n = 1, ..., 45, each pair gives k and the square root. -/
private def rows : List (ℕ × ℕ) :=
  [(1, 1), (6, 6), (1, 2), (3, 6), (9, 14), (2, 6),
   (1, 4), (181, 110), (5, 14), (459, 210), (5, 16), (1, 6),
   (2, 10), (18, 40), (3, 14), (421, 260), (35, 66), (14, 40),
   (183, 180), (3274, 906), (12, 40), (143, 170), (501, 350), (422, 326),
   (1407, 646), (1, 10), (170, 210), (9, 40), (55, 116), (153, 210),
   (2044, 890), (426, 384), (274, 306), (74, 150), (17, 66), (7, 40),
   (68, 150), (452, 436), (1084, 714), (1637, 906), (3, 26), (6, 40),
   (43, 126), (1141, 784), (1, 14)]

private def verify (i : ℕ) : Bool :=
  let row := rows[i]?.getD (0, 0)
  checkRow (i + 1) row.1 row.2

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1000000 in
private theorem verified : (List.range 45).all verify := by decide +kernel

end SquareIndices

open SquareIndices

theorem OMA.solution : OMA.R_oeis_a259731_R1.H1 := by
  intro n hn h45
  obtain _ | n := n
  · omega
  exact ⟨_, checked (List.all_eq_true.mp verified n (List.mem_range.mpr (by omega)))⟩
