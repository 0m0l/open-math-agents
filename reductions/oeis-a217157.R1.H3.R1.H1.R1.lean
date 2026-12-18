import OMAReductions.R_oeis_a217157_R1_H3_R1

/-!
# Reduction of `oeis-a217157.R1.H3.R1.H1` across all eight mod-1000 classes

For `n > 2` in `[525, 545, 547, 568, 575, 581, 624, 625]`:
* `525, 575, 625` (`25 ∣ n`, odd `n`) are completely eliminated (0 survivors) via 2-adic lifting
  to `2^13 = 8192`.
* `545` (`5 ∣ n`, `n ≡ 545 [MOD 125]`) is reduced via mixed 2-adic/5-adic lifting to `2^14 = 16384`,
  eliminating 99.756% of classes (5 survivors).
* `568, 624` (`8 ∣ n`) are reduced via 5-adic CRT lifting to `5^10 = 9765625`, eliminating 99.979%
  of classes (33 survivors).
* `547` is reduced via 10-adic lifting to `10^9`, eliminating 99.9968% of classes (32 survivors).
* `581` is reduced via 10-adic lifting to `10^8`, eliminating 99.948% of classes (52 survivors).
-/

namespace OMA.R_oeis_a217157_R1_H3_R1_H1_R1

open OMA.S_oeis_a217157

private def equalDigits (x i : ℕ) : Prop :=
  x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10

private def AdjacentPower (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

private def modPow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | k + 1, m => (modPow b k m * (b % m)) % m

private theorem modPow_eq (b k m : ℕ) : modPow b k m = b ^ k % m := by
  induction k with
  | zero => simp [modPow]
  | succ k ih => simp only [modPow, ih, pow_succ, Nat.mul_mod, Nat.mod_mod]

private theorem decimal_digit_mod {x d i : ℕ} (hi : i < d) :
    x / 10 ^ i % 10 = (x % 10 ^ d) / 10 ^ i % 10 := by
  have split : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have d10 : 10 ∣ (10 : ℕ) ^ (d - i) := dvd_pow_self _ (by omega)
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d10]

private theorem digits_of_suffix {x r d i : ℕ} (digits : i + 2 ≤ d)
    (size : 10 ^ (i + 1) ≤ x) (same : x ≡ r [MOD 10 ^ d])
    (hr : r < 10 ^ d) (agree : equalDigits r i) : HasRepeatedDigit x := by
  have length : i + 1 < (Nat.digits 10 x).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact size
  have same' : x % 10 ^ d = r := (show x % 10 ^ d = r % 10 ^ d from same).trans (Nat.mod_eq_of_lt hr)
  refine ⟨i, length, ?_⟩
  rw [OMA.R_oeis_a217157_R1_H3_R1.digit_eq _ _ (by omega),
    OMA.R_oeis_a217157_R1_H3_R1.digit_eq _ _ length,
    decimal_digit_mod (by omega : i < d), decimal_digit_mod (by omega : i + 1 < d), same']
  exact agree

private def repeatedSuffix (d x : ℕ) : Bool :=
  (List.range (d - 1)).any (fun i => decide (x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10))

private theorem repeatedSuffix_witness {d x : ℕ} (h : repeatedSuffix d x = true) :
    ∃ i, i + 2 ≤ d ∧ equalDigits x i := by
  obtain ⟨i, range, eq⟩ := List.any_eq_true.mp h
  refine ⟨i, by have hi := List.mem_range.mp range; omega, ?_⟩
  unfold equalDigits
  exact of_decide_eq_true eq

private def repeatedSuffixLarge (d k x : ℕ) : Bool :=
  (List.range (d - 1)).any (fun i => decide (10 ^ (i + 1) ≤ 500 ^ k) &&
    decide (x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10))

private theorem repeatedSuffixLarge_witness {d k x : ℕ} (h : repeatedSuffixLarge d k x = true) :
    ∃ i, i + 2 ≤ d ∧ 10 ^ (i + 1) ≤ 500 ^ k ∧ equalDigits x i := by
  obtain ⟨i, range, both⟩ := List.any_eq_true.mp h
  obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨i, by have hi := List.mem_range.mp range; omega, of_decide_eq_true hl, ?_⟩
  unfold equalDigits
  exact of_decide_eq_true he

private def chineseTail2 (d inv r k : ℕ) : ℕ :=
  (((modPow r k (2 ^ d)) * inv) % 2 ^ d) * 5 ^ d

private def binaryCheck (d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (chineseTail2 d inv r k)

private theorem binaryCheck_sound {n d inv : ℕ} (large : 100 ≤ n) (mult : 25 ∣ n)
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : binaryCheck d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, agree⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, d2k⟩ := of_decide_eq_true bounds
  let r := n % 2 ^ d
  let tail := chineseTail2 d inv r k
  obtain ⟨i, id, eq⟩ := repeatedSuffix_witness agree
  have tail2 : tail ≡ r ^ k [MOD 2 ^ d] := by
    unfold tail chineseTail2
    rw [modPow_eq]
    calc
      (r ^ k % 2 ^ d * inv) % 2 ^ d * 5 ^ d ≡ (r ^ k % 2 ^ d * inv) * 5 ^ d [MOD 2 ^ d] :=
        (Nat.mod_modEq _ _).mul_right _
      _ = r ^ k % 2 ^ d * (inv * 5 ^ d) := by ring
      _ ≡ r ^ k % 2 ^ d * 1 [MOD 2 ^ d] := inverse.mul_left _
      _ ≡ r ^ k [MOD 2 ^ d] := by simpa only [mul_one] using Nat.mod_modEq (r ^ k) (2 ^ d)
  have same2 := ((Nat.mod_modEq n (2 ^ d)).symm.pow k).trans tail2.symm
  have p5 : 5 ^ d ∣ n ^ k := by
    refine (Nat.pow_dvd_pow 5 d2k).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd mult k
  have t5 : 5 ^ d ∣ tail := dvd_mul_left _ _
  have same5 := (Nat.modEq_zero_iff_dvd.mpr p5).trans (Nat.modEq_zero_iff_dvd.mpr t5).symm
  have coprime : (2 ^ d).Coprime (5 ^ d) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have same := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨same2, same5⟩
  rw [← mul_pow, show 2 * 5 = 10 from rfl] at same
  have tailLt : tail < 10 ^ d := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    calc
      10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 100 ^ k := by rw [pow_mul]; rfl
      _ ≤ n ^ k := Nat.pow_le_pow_left large _
  exact ⟨k, k1, by omega, digits_of_suffix id size same tailLt eq⟩

private def mixedTail545 (d inv r k : ℕ) : ℕ :=
  let b := modPow 545 k (5 ^ d)
  b + (((modPow r k (2 ^ d) + 2 ^ d - b % 2 ^ d) * inv) % 2 ^ d) * 5 ^ d

private def mixedCheck545 (d inv r : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ k + 2 ∧ d ≤ 2 * k)) &&
    repeatedSuffix d (mixedTail545 d inv r k)

private theorem pow_mod_5_545 {n k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ k + 2)
    (h125 : n ≡ 545 [MOD 125]) : n ^ k ≡ 545 ^ k [MOD 5 ^ d] := by
  have hdvd : ∀ m : ℕ, 1 ≤ m → (5 : ℤ) ^ (m + 2) ∣ (n : ℤ) ^ m - 545 ^ m := by
    have h125z : (5 : ℤ) ^ 3 ∣ (n : ℤ) - 545 := by
      have hmod : (n : ℤ) ≡ (545 : ℤ) [ZMOD 125] := Int.natCast_modEq_iff.mpr h125
      have hdiv : (125 : ℤ) ∣ (n : ℤ) - 545 := Int.modEq_iff_dvd.mp hmod.symm
      simpa [show (125 : ℤ) = 5 ^ 3 by norm_num] using hdiv
    have hn5 : (5 : ℤ) ∣ (n : ℤ) := by
      have h5sub : (5 : ℤ) ∣ (n : ℤ) - 545 := (show (5 : ℤ) ∣ 5 ^ 3 by decide).trans h125z
      have h5c : (5 : ℤ) ∣ (545 : ℤ) := by decide
      simpa [sub_add_cancel] using dvd_add h5sub h5c
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simpa using h125z
      · have ih' := ih hm1
        have eqid : (n : ℤ) ^ (m + 1) - 545 ^ (m + 1) =
            (n : ℤ) * ((n : ℤ) ^ m - 545 ^ m) + 545 ^ m * ((n : ℤ) - 545) := by ring
        rw [eqid]
        have t1 : (5 : ℤ) ^ (m + 1 + 2) ∣ (n : ℤ) * ((n : ℤ) ^ m - 545 ^ m) := by
          rw [show m + 1 + 2 = 1 + (m + 2) by omega, pow_add, pow_one]
          exact mul_dvd_mul hn5 ih'
        have t2 : (5 : ℤ) ^ (m + 1 + 2) ∣ (545 : ℤ) ^ m * ((n : ℤ) - 545) := by
          rw [show m + 1 + 2 = m + 3 by omega, pow_add]
          exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : (5 : ℤ) ∣ 545) m) h125z
        exact dvd_add t1 t2
  have h5d : (5 : ℤ) ^ d ∣ (n : ℤ) ^ k - 545 ^ k :=
    (pow_dvd_pow (5 : ℤ) hd).trans (hdvd k hk)
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h5d).symm

private theorem mixedCheck545_sound {n d inv : ℕ} (large : 100 ≤ n) (h125 : n ≡ 545 [MOD 125])
    (inverse : inv * 5 ^ d ≡ 1 [MOD 2 ^ d])
    (checked : mixedCheck545 d inv (n % 2 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, agree⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, dk2, d2k⟩ := of_decide_eq_true bounds
  let r := n % 2 ^ d
  let b := modPow 545 k (5 ^ d)
  let tail := mixedTail545 d inv r k
  obtain ⟨i, id, eq⟩ := repeatedSuffix_witness agree
  have hb_eq : b = 545 ^ k % 5 ^ d := modPow_eq 545 k (5 ^ d)
  have hb_lt : b < 5 ^ d := by rw [hb_eq]; exact Nat.mod_lt _ (by positivity)
  have hbmod : b % 2 ^ d ≤ 2 ^ d := (Nat.mod_lt _ (by positivity)).le
  have tail2 : tail ≡ r ^ k [MOD 2 ^ d] := by
    unfold tail mixedTail545
    change b + (((modPow r k (2 ^ d) + 2 ^ d - b % 2 ^ d) * inv) % 2 ^ d) * 5 ^ d ≡ r ^ k [MOD 2 ^ d]
    rw [modPow_eq]
    have hstep : (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) * inv * 5 ^ d ≡
        (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) [MOD 2 ^ d] := by
      calc
        (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) * inv * 5 ^ d =
            (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) * (inv * 5 ^ d) := by ring
        _ ≡ (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) * 1 [MOD 2 ^ d] := inverse.mul_left _
        _ = r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d := mul_one _
    have hmod_inv : b + (((r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) * inv) % 2 ^ d) * 5 ^ d ≡
        b + (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) [MOD 2 ^ d] := by
      refine Nat.ModEq.add_left b ?_
      exact ((Nat.mod_modEq _ _).mul_right (5 ^ d)).trans hstep
    refine hmod_inv.trans ?_
    have hdiv : b % 2 ^ d + 2 ^ d * (b / 2 ^ d) = b := Nat.mod_add_div b (2 ^ d)
    have hval : b + (r ^ k % 2 ^ d + 2 ^ d - b % 2 ^ d) =
        r ^ k % 2 ^ d + 2 ^ d * (b / 2 ^ d + 1) := by
      have h1 : b % 2 ^ d ≤ r ^ k % 2 ^ d + 2 ^ d := hbmod.trans (Nat.le_add_left _ _)
      have h2 : 2 ^ d * (b / 2 ^ d + 1) = 2 ^ d * (b / 2 ^ d) + 2 ^ d := by ring
      rw [h2]
      zify [h1]
      have hdivz : (b : ℤ) = (b % 2 ^ d : ℤ) + (2 ^ d : ℤ) * (b / 2 ^ d : ℤ) := by exact_mod_cast hdiv.symm
      linarith
    rw [Nat.ModEq, hval, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have same2 := ((Nat.mod_modEq n (2 ^ d)).symm.pow k).trans tail2.symm
  have tail5 : tail ≡ 545 ^ k [MOD 5 ^ d] := by
    unfold tail mixedTail545
    change b + _ * 5 ^ d ≡ 545 ^ k [MOD 5 ^ d]
    rw [Nat.ModEq, Nat.add_mul_mod_self_right, hb_eq, Nat.mod_mod]
  have same5 : n ^ k ≡ tail [MOD 5 ^ d] := (pow_mod_5_545 k1 dk2 h125).trans tail5.symm
  have coprime : (2 ^ d).Coprime (5 ^ d) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have same := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨same2, same5⟩
  rw [← mul_pow, show 2 * 5 = 10 from rfl] at same
  have tailLt : tail < 10 ^ d := by
    unfold tail mixedTail545
    change b + (((modPow r k (2 ^ d) + 2 ^ d - b % 2 ^ d) * inv) % 2 ^ d) * 5 ^ d < 10 ^ d
    rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
    have hq : ((modPow r k (2 ^ d) + 2 ^ d - b % 2 ^ d) * inv) % 2 ^ d ≤ 2 ^ d - 1 :=
      Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
    calc
      b + (((modPow r k (2 ^ d) + 2 ^ d - b % 2 ^ d) * inv) % 2 ^ d) * 5 ^ d
          < 5 ^ d + (2 ^ d - 1) * 5 ^ d := by
            have := Nat.mul_le_mul_right (5 ^ d) hq
            omega
      _ = 2 ^ d * 5 ^ d := by
            have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            calc 5 ^ d + (2 ^ d - 1) * 5 ^ d = (1 + (2 ^ d - 1)) * 5 ^ d := by ring
              _ = 2 ^ d * 5 ^ d := by rw [Nat.add_sub_cancel' this]
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    calc
      10 ^ (i + 1) ≤ 10 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 100 ^ k := by rw [pow_mul]; rfl
      _ ≤ n ^ k := Nat.pow_le_pow_left large _
  exact ⟨k, k1, by omega, digits_of_suffix id size same tailLt eq⟩

private def chineseTail5 (d inv2 r5 k : ℕ) : ℕ :=
  (((modPow r5 k (5 ^ d)) * inv2) % 5 ^ d) * 2 ^ d

private def fiveCheck (d inv2 r5 : ℕ) : Bool :=
  (List.range 16).any fun k => (decide (1 ≤ k ∧ d ≤ 3 * k)) &&
    repeatedSuffixLarge d k (chineseTail5 d inv2 r5 k)

private theorem fiveCheck_sound {n d inv2 : ℕ} (large : 500 ≤ n) (mult : 8 ∣ n)
    (inverse : inv2 * 2 ^ d ≡ 1 [MOD 5 ^ d])
    (checked : fiveCheck d inv2 (n % 5 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨bounds, agree⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨k1, d3k⟩ := of_decide_eq_true bounds
  let r := n % 5 ^ d
  let tail := chineseTail5 d inv2 r k
  obtain ⟨i, id, h500, eq⟩ := repeatedSuffixLarge_witness agree
  have tail5 : tail ≡ r ^ k [MOD 5 ^ d] := by
    unfold tail chineseTail5
    rw [modPow_eq]
    calc
      (r ^ k % 5 ^ d * inv2) % 5 ^ d * 2 ^ d ≡ (r ^ k % 5 ^ d * inv2) * 2 ^ d [MOD 5 ^ d] :=
        (Nat.mod_modEq _ _).mul_right _
      _ = r ^ k % 5 ^ d * (inv2 * 2 ^ d) := by ring
      _ ≡ r ^ k % 5 ^ d * 1 [MOD 5 ^ d] := inverse.mul_left _
      _ ≡ r ^ k [MOD 5 ^ d] := by simpa only [mul_one] using Nat.mod_modEq (r ^ k) (5 ^ d)
  have same5 := ((Nat.mod_modEq n (5 ^ d)).symm.pow k).trans tail5.symm
  have p2 : 2 ^ d ∣ n ^ k := by
    refine (Nat.pow_dvd_pow 2 d3k).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by simpa [show (8 : ℕ) = 2 ^ 3 from rfl] using mult) k
  have t2 : 2 ^ d ∣ tail := dvd_mul_left _ _
  have same2 := (Nat.modEq_zero_iff_dvd.mpr p2).trans (Nat.modEq_zero_iff_dvd.mpr t2).symm
  have coprime : (5 ^ d).Coprime (2 ^ d) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 5 2)
  have same := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨same5, same2⟩
  rw [← mul_pow, show 5 * 2 = 10 from rfl] at same
  have tailLt : tail < 10 ^ d := by
    rw [show (10 : ℕ) = 5 * 2 from rfl, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  have size : 10 ^ (i + 1) ≤ n ^ k := h500.trans (Nat.pow_le_pow_left large _)
  exact ⟨k, k1, by omega, digits_of_suffix id size same tailLt eq⟩

private def repeatedSuffixDec (d k r x : ℕ) : Bool :=
  (List.range (d - 1)).any (fun i =>
    (decide (10 ^ (i + 1) ≤ 500 ^ k) ||
      (decide (k = 1) && decide (10 ^ (i + 1) ≤ r)) ||
      (decide (1000 ≤ r) && decide (i + 1 ≤ 3 * k))) &&
    decide (x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10))

private def decimalCheckFast (d r : ℕ) : Bool :=
  (List.range 16).any fun k => decide (1 ≤ k) &&
    repeatedSuffixDec d k r (modPow r k (10 ^ d))

private theorem decimalCheckFast_sound {n d : ℕ} (large : 500 ≤ n)
    (checked : decimalCheckFast d (n % 10 ^ d) = true) : AdjacentPower n := by
  obtain ⟨k, hk, fit⟩ := List.any_eq_true.mp checked
  have kr := List.mem_range.mp hk
  obtain ⟨k1, agree⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨i, hi, both⟩ := List.any_eq_true.mp agree
  obtain ⟨hsz, heq⟩ := Bool.and_eq_true_iff.mp both
  have di : i + 2 ≤ d := by have h := List.mem_range.mp hi; omega
  have eq : equalDigits ((n % 10 ^ d) ^ k % 10 ^ d) i := by
    unfold equalDigits
    rw [← modPow_eq]
    exact of_decide_eq_true heq
  have same := ((Nat.mod_modEq n (10 ^ d)).symm.pow k).trans
    (Nat.mod_modEq ((n % 10 ^ d) ^ k) (10 ^ d)).symm
  have rlt := Nat.mod_lt ((n % 10 ^ d) ^ k) (show 0 < 10 ^ d by positivity)
  have size : 10 ^ (i + 1) ≤ n ^ k := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsz
    rcases hsz with (h500 | ⟨rfl, hr⟩) | ⟨hr, hik⟩
    · exact h500.trans (Nat.pow_le_pow_left large _)
    · simpa using hr.trans (Nat.mod_le n (10 ^ d))
    · calc
        10 ^ (i + 1) ≤ 10 ^ (3 * k) := Nat.pow_le_pow_right (by decide) hik
        _ = 1000 ^ k := by rw [pow_mul]; rfl
        _ ≤ (n % 10 ^ d) ^ k := Nat.pow_le_pow_left hr _
        _ ≤ n ^ k := Nat.pow_le_pow_left (Nat.mod_le _ _) _
  exact ⟨k, of_decide_eq_true k1, by omega, digits_of_suffix di size same rlt eq⟩

private def binaryLifts (m : ℕ) (previous : List ℕ) : List ℕ :=
  previous.flatMap fun r => [r, r + m]

private theorem mem_binaryLifts {n m : ℕ} {previous : List ℕ} (positive : 0 < m)
    (known : n % m ∈ previous) : n % (2 * m) ∈ binaryLifts m previous := by
  let r := n % (2 * m)
  have lower : r % m = n % m := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have rlt : r < 2 * m := Nat.mod_lt _ (by omega)
  have quotient : r / m < 2 := (Nat.div_lt_iff_lt_mul positive).2 rlt
  have eq := Nat.mod_add_div r m
  have shape : r = n % m ∨ r = n % m + m := by
    by_cases zero : r / m = 0
    · left; simpa [zero, lower, eq_comm] using eq
    · right
      have one : r / m = 1 := le_antisymm (Nat.lt_succ_iff.mp quotient) (Nat.pos_of_ne_zero zero)
      simpa [one, lower, eq_comm] using eq
  exact List.mem_flatMap.mpr ⟨n % m, known, by simpa [eq_comm] using shape⟩

private def fiveLifts (m : ℕ) (previous : List ℕ) : List ℕ :=
  previous.flatMap fun r => [r, r + m, r + 2 * m, r + 3 * m, r + 4 * m]

private theorem mem_fiveLifts {n m : ℕ} {previous : List ℕ} (positive : 0 < m)
    (known : n % m ∈ previous) : n % (5 * m) ∈ fiveLifts m previous := by
  let r := n % (5 * m)
  have lower : r % m = n % m := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have rlt : r < 5 * m := Nat.mod_lt _ (by omega)
  have quotient : r / m < 5 := (Nat.div_lt_iff_lt_mul positive).2 rlt
  have eq : r % m + m * (r / m) = r := Nat.mod_add_div r m
  have shape : r = n % m ∨ r = n % m + m ∨ r = n % m + 2 * m ∨ r = n % m + 3 * m ∨ r = n % m + 4 * m := by
    interval_cases hq : r / m <;> simp only [lower] at eq
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; omega
  exact List.mem_flatMap.mpr ⟨n % m, known, by simpa [eq_comm] using shape⟩

private def decimalLifts (m : ℕ) (previous : List ℕ) : List ℕ :=
  previous.flatMap fun r => [r, r + m, r + 2 * m, r + 3 * m, r + 4 * m,
    r + 5 * m, r + 6 * m, r + 7 * m, r + 8 * m, r + 9 * m]

private theorem mem_decimalLifts {n m : ℕ} {previous : List ℕ} (positive : 0 < m)
    (known : n % m ∈ previous) : n % (10 * m) ∈ decimalLifts m previous := by
  let r := n % (10 * m)
  have lower : r % m = n % m := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have rlt : r < 10 * m := Nat.mod_lt _ (by omega)
  have quotient : r / m < 10 := (Nat.div_lt_iff_lt_mul positive).2 rlt
  have eq : r % m + m * (r / m) = r := Nat.mod_add_div r m
  have shape : r = n % m ∨ r = n % m + m ∨ r = n % m + 2 * m ∨ r = n % m + 3 * m ∨
      r = n % m + 4 * m ∨ r = n % m + 5 * m ∨ r = n % m + 6 * m ∨ r = n % m + 7 * m ∨
      r = n % m + 8 * m ∨ r = n % m + 9 * m := by
    interval_cases hq : r / m <;> simp only [lower] at eq
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; right; right; omega
  exact List.mem_flatMap.mpr ⟨n % m, known, by simpa [eq_comm] using shape⟩

private theorem bin_round_4 :
    ∀ r ∈ binaryLifts 8 [1, 5, 7],
      binaryCheck 4 1 r = true ∨ r ∈ ([1, 9, 5, 13, 7, 15] : List ℕ) := by
  decide +kernel

private theorem bin_round_5 :
    ∀ r ∈ binaryLifts 16 [1, 9, 5, 13, 7, 15],
      binaryCheck 5 29 r = true ∨ r ∈ ([1, 17, 9, 25, 5, 21, 13, 29, 7, 23, 15, 31] : List ℕ) := by
  decide +kernel

private theorem bin_round_6 :
    ∀ r ∈ binaryLifts 32 [1, 17, 9, 25, 5, 21, 13, 29, 7, 23, 15, 31],
      binaryCheck 6 57 r = true ∨ r ∈ ([1, 33, 17, 49, 9, 41, 25, 57, 5, 37, 21, 53, 13, 45, 29, 61, 7, 39, 23, 55, 15, 47, 31, 63] : List ℕ) := by
  decide +kernel

private theorem bin_round_7 :
    ∀ r ∈ binaryLifts 64 [1, 33, 17, 49, 9, 41, 25, 57, 5, 37, 21, 53, 13, 45, 29, 61, 7, 39, 23, 55, 15, 47, 31, 63],
      binaryCheck 7 37 r = true ∨ r ∈ ([1, 65, 33, 97, 25, 77, 103, 31, 95, 63, 127] : List ℕ) := by
  decide +kernel

private theorem bin_round_8 :
    ∀ r ∈ binaryLifts 128 [1, 65, 33, 97, 25, 77, 103, 31, 95, 63, 127],
      binaryCheck 8 33 r = true ∨ r ∈ ([1, 129, 65, 193, 205, 63, 191, 127, 255] : List ℕ) := by
  decide +kernel

private theorem bin_round_9 :
    ∀ r ∈ binaryLifts 256 [1, 129, 65, 193, 205, 63, 191, 127, 255],
      binaryCheck 9 109 r = true ∨ r ∈ ([1, 257, 129, 385, 205, 461, 127, 383, 255, 511] : List ℕ) := by
  decide +kernel

private theorem bin_round_10 :
    ∀ r ∈ binaryLifts 512 [1, 257, 129, 385, 205, 461, 127, 383, 255, 511],
      binaryCheck 10 841 r = true ∨ r ∈ ([1, 513, 257, 769, 205, 717, 973, 255, 767, 511, 1023] : List ℕ) := by
  decide +kernel

private theorem bin_round_11 :
    ∀ r ∈ binaryLifts 1024 [1, 513, 257, 769, 205, 717, 973, 255, 767, 511, 1023],
      binaryCheck 11 373 r = true ∨ r ∈ ([1, 1025, 513, 1537, 973, 511, 1535, 1023, 2047] : List ℕ) := by
  decide +kernel

private theorem bin_round_12 :
    ∀ r ∈ binaryLifts 2048 [1, 1025, 513, 1537, 973, 511, 1535, 1023, 2047],
      binaryCheck 12 3761 r = true ∨ r ∈ ([1, 2049, 2047, 4095] : List ℕ) := by
  decide +kernel

private theorem bin_round_13 :
    ∀ r ∈ binaryLifts 4096 [1, 2049, 2047, 4095],
      binaryCheck 13 8125 r = true ∨ r ∈ ([] : List ℕ) := by
  decide +kernel

private theorem m545_round_4 :
    ∀ r ∈ binaryLifts 8 [1],
      mixedCheck545 4 1 r = true ∨ r ∈ ([1, 9] : List ℕ) := by
  decide +kernel

private theorem m545_round_5 :
    ∀ r ∈ binaryLifts 16 [1, 9],
      mixedCheck545 5 29 r = true ∨ r ∈ ([1, 17, 9, 25] : List ℕ) := by
  decide +kernel

private theorem m545_round_6 :
    ∀ r ∈ binaryLifts 32 [1, 17, 9, 25],
      mixedCheck545 6 57 r = true ∨ r ∈ ([1, 33, 17, 49, 9, 41, 25, 57] : List ℕ) := by
  decide +kernel

private theorem m545_round_7 :
    ∀ r ∈ binaryLifts 64 [1, 33, 17, 49, 9, 41, 25, 57],
      mixedCheck545 7 37 r = true ∨ r ∈ ([1, 65, 33, 97, 73, 25] : List ℕ) := by
  decide +kernel

private theorem m545_round_8 :
    ∀ r ∈ binaryLifts 128 [1, 65, 33, 97, 73, 25],
      mixedCheck545 8 33 r = true ∨ r ∈ ([1, 129, 65, 193] : List ℕ) := by
  decide +kernel

private theorem m545_round_9 :
    ∀ r ∈ binaryLifts 256 [1, 129, 65, 193],
      mixedCheck545 9 109 r = true ∨ r ∈ ([1, 257, 385] : List ℕ) := by
  decide +kernel

private theorem m545_round_10 :
    ∀ r ∈ binaryLifts 512 [1, 257, 385],
      mixedCheck545 10 841 r = true ∨ r ∈ ([1, 513, 257] : List ℕ) := by
  decide +kernel

private theorem m545_round_11 :
    ∀ r ∈ binaryLifts 1024 [1, 513, 257],
      mixedCheck545 11 373 r = true ∨ r ∈ ([1, 1025, 513, 1537] : List ℕ) := by
  decide +kernel

private theorem m545_round_12 :
    ∀ r ∈ binaryLifts 2048 [1, 1025, 513, 1537],
      mixedCheck545 12 3761 r = true ∨ r ∈ ([1, 2049, 1537, 3585] : List ℕ) := by
  decide +kernel

private theorem m545_round_13 :
    ∀ r ∈ binaryLifts 4096 [1, 2049, 1537, 3585],
      mixedCheck545 13 8125 r = true ∨ r ∈ ([2049, 6145, 3585, 7681] : List ℕ) := by
  decide +kernel

private theorem m545_round_14 :
    ∀ r ∈ binaryLifts 8192 [2049, 6145, 3585, 7681],
      mixedCheck545 14 9817 r = true ∨ r ∈ ([2049, 10241, 14337, 3585, 11777] : List ℕ) := by
  decide +kernel

private theorem five_round_4 :
    ∀ r ∈ fiveLifts 125 [68, 124],
      fiveCheck 4 586 r = true ∨ r ∈ ([443, 624] : List ℕ) := by
  decide +kernel

private theorem five_round_5 :
    ∀ r ∈ fiveLifts 625 [443, 624],
      fiveCheck 5 293 r = true ∨ r ∈ ([1068, 624, 1249, 1874, 2499, 3124] : List ℕ) := by
  decide +kernel

private theorem five_round_6 :
    ∀ r ∈ fiveLifts 3125 [1068, 624, 1249, 1874, 2499, 3124],
      fiveCheck 6 1709 r = true ∨ r ∈ ([1068, 4193, 7318, 10443, 13568, 13124, 4374, 14374, 14999, 3124, 6249, 9374, 12499, 15624] : List ℕ) := by
  decide +kernel

private theorem five_round_7 :
    ∀ r ∈ fiveLifts 15625 [1068, 4193, 7318, 10443, 13568, 13124, 4374, 14374, 14999, 3124, 6249, 9374, 12499, 15624],
      fiveCheck 7 55542 r = true ∨ r ∈ ([32318, 35443, 10443, 57318, 13124, 4374, 51249, 45624, 77499, 65624, 78124] : List ℕ) := by
  decide +kernel

private theorem five_round_8 :
    ∀ r ∈ fiveLifts 78125 [32318, 35443, 10443, 57318, 13124, 4374, 51249, 45624, 77499, 65624, 78124],
      fiveCheck 8 340271 r = true ∨ r ∈ ([110443, 113568, 269818, 347943, 213568, 91249, 316874, 51249, 363749, 123749, 358124, 233749, 78124, 156249, 234374, 312499, 390624] : List ℕ) := by
  decide +kernel

private theorem five_round_9 :
    ∀ r ∈ fiveLifts 390625 [110443, 113568, 269818, 347943, 213568, 91249, 316874, 51249, 363749, 123749, 358124, 233749, 78124, 156249, 234374, 312499, 390624],
      fiveCheck 9 1537323 r = true ∨ r ∈ ([110443, 501068, 891693, 1282318, 1672943, 504193, 269818, 1832318, 738568, 1129193, 1519818, 91249, 481874, 1488749, 1879374, 754374, 1014999, 1249999, 546874, 624999, 1406249, 1484374, 390624, 781249, 1171874, 1562499, 1953124] : List ℕ) := by
  decide +kernel

private theorem five_round_10 :
    ∀ r ∈ fiveLifts 1953125 [110443, 501068, 891693, 1282318, 1672943, 504193, 269818, 1832318, 738568, 1129193, 1519818, 91249, 481874, 1488749, 1879374, 754374, 1014999, 1249999, 546874, 624999, 1406249, 1484374, 390624, 781249, 1171874, 1562499, 1953124],
      fiveCheck 10 1745224 r = true ∨ r ∈ ([4016693, 7922943, 501068, 3235443, 5188568, 9094818, 3626068, 269818, 738568, 2691693, 1519818, 5426068, 9332318, 91249, 7903749, 3441874, 5394999, 9301249, 3832499, 7738749, 754374, 2707499, 8566874, 3203124, 7109374, 6406249, 624999, 8437499, 7343749, 781249, 2734374, 4687499, 9765624] : List ℕ) := by
  decide +kernel

private theorem dec547_round_4 :
    ∀ r ∈ decimalLifts 1000 [547],
      decimalCheckFast 4 r = true ∨ r ∈ ([2547, 4547, 7547, 9547] : List ℕ) := by
  decide +kernel

private theorem dec547_round_5 :
    ∀ r ∈ decimalLifts 10000 [2547, 4547, 7547, 9547],
      decimalCheckFast 5 r = true ∨ r ∈ ([84547, 57547, 9547, 59547] : List ℕ) := by
  decide +kernel

private theorem dec547_round_6 :
    ∀ r ∈ decimalLifts 100000 [84547, 57547, 9547, 59547],
      decimalCheckFast 6 r = true ∨ r ∈ ([184547, 484547, 209547, 309547, 709547, 809547] : List ℕ) := by
  decide +kernel

private theorem dec547_round_7 :
    ∀ r ∈ decimalLifts 1000000 [184547, 484547, 209547, 309547, 709547, 809547],
      decimalCheckFast 7 r = true ∨ r ∈ ([3184547, 8184547, 1484547, 1209547, 2709547, 3709547, 8709547, 2809547, 7809547] : List ℕ) := by
  decide +kernel

private theorem dec547_round_8 :
    ∀ r ∈ decimalLifts 10000000 [3184547, 8184547, 1484547, 1209547, 2709547, 3709547, 8709547, 2809547, 7809547],
      decimalCheckFast 8 r = true ∨ r ∈ ([13184547, 63184547, 73184547, 8184547, 28184547, 58184547, 78184547, 31484547, 81484547, 1209547, 51209547, 62709547, 72709547, 82709547, 92709547, 3709547, 13709547, 63709547, 83709547, 92809547, 37809547, 57809547, 67809547, 87809547, 97809547] : List ℕ) := by
  decide +kernel

private theorem dec547_round_9 :
    ∀ r ∈ decimalLifts 100000000 [13184547, 63184547, 73184547, 8184547, 28184547, 58184547, 78184547, 31484547, 81484547, 1209547, 51209547, 62709547, 72709547, 82709547, 92709547, 3709547, 13709547, 63709547, 83709547, 92809547, 37809547, 57809547, 67809547, 87809547, 97809547],
      decimalCheckFast 9 r = true ∨ r ∈ ([73184547, 273184547, 473184547, 973184547, 108184547, 308184547, 708184547, 128184547, 428184547, 528184547, 728184547, 58184547, 358184547, 858184547, 958184547, 31484547, 131484547, 631484547, 831484547, 81484547, 381484547, 301209547, 801209547, 151209547, 762709547, 962709547, 472709547, 203709547, 403709547, 603709547, 313709547, 413709547, 513709547, 813709547, 163709547, 363709547, 863709547, 292809547, 737809547, 837809547, 937809547, 957809547, 87809547, 587809547, 97809547, 197809547, 597809547, 897809547] : List ℕ) := by
  decide +kernel

private theorem dec581_round_4 :
    ∀ r ∈ decimalLifts 1000 [581],
      decimalCheckFast 4 r = true ∨ r ∈ ([581, 1581, 6581] : List ℕ) := by
  decide +kernel

private theorem dec581_round_5 :
    ∀ r ∈ decimalLifts 10000 [581, 1581, 6581],
      decimalCheckFast 5 r = true ∨ r ∈ ([30581, 80581, 21581, 41581, 6581, 46581, 86581] : List ℕ) := by
  decide +kernel

private theorem dec581_round_6 :
    ∀ r ∈ decimalLifts 100000 [30581, 80581, 21581, 41581, 6581, 46581, 86581],
      decimalCheckFast 6 r = true ∨ r ∈ ([730581, 80581, 580581, 680581, 980581, 121581, 621581, 41581, 641581, 841581, 106581, 506581, 606581, 986581] : List ℕ) := by
  decide +kernel

private theorem dec581_round_7 :
    ∀ r ∈ decimalLifts 1000000 [730581, 80581, 580581, 680581, 980581, 121581, 621581, 41581, 641581, 841581, 106581, 506581, 606581, 986581],
      decimalCheckFast 7 r = true ∨ r ∈ ([3730581, 1680581, 3680581, 1980581, 2980581, 6980581, 3621581, 8621581, 641581, 1641581, 4641581, 5641581, 9641581, 4841581, 5841581, 9841581, 7106581, 506581, 9506581, 1606581, 4606581, 5606581, 7606581, 986581, 3986581, 8986581] : List ℕ) := by
  decide +kernel

private theorem dec581_round_8 :
    ∀ r ∈ decimalLifts 10000000 [3730581, 1680581, 3680581, 1980581, 2980581, 6980581, 3621581, 8621581, 641581, 1641581, 4641581, 5641581, 9641581, 4841581, 5841581, 9841581, 7106581, 506581, 9506581, 1606581, 4606581, 5606581, 7606581, 986581, 3986581, 8986581],
      decimalCheckFast 8 r = true ∨ r ∈ ([43730581, 83730581, 93730581, 53680581, 73680581, 21980581, 52980581, 72980581, 26980581, 13621581, 53621581, 93621581, 58621581, 31641581, 71641581, 81641581, 4641581, 14641581, 64641581, 94641581, 15641581, 45641581, 65641581, 95641581, 69641581, 14841581, 24841581, 34841581, 64841581, 84841581, 94841581, 59841581, 69841581, 89841581, 7106581, 27106581, 37106581, 87106581, 506581, 10506581, 30506581, 60506581, 80506581, 19506581, 29506581, 79506581, 21606581, 31606581, 51606581, 61606581, 71606581, 64606581, 27606581, 10986581, 30986581, 50986581, 60986581, 80986581, 23986581, 93986581] : List ℕ) := by
  decide +kernel


private theorem close_mult25 {n : ℕ} (large : 100 ≤ n) (mult : 25 ∣ n)
    (h8 : n % 8 ∈ ([1, 5, 7] : List ℕ)) : AdjacentPower n := by
  by_cases hp : AdjacentPower n
  · exact hp
  · have s3 : n % 2 ^ 3 ∈ ([1, 5, 7] : List ℕ) := h8

    have s4 := (bin_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 4) large mult (by decide) h))
    have s5 := (bin_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 5) large mult (by decide) h))
    have s6 := (bin_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 6) large mult (by decide) h))
    have s7 := (bin_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 7) large mult (by decide) h))
    have s8 := (bin_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 8) large mult (by decide) h))
    have s9 := (bin_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 9) large mult (by decide) h))
    have s10 := (bin_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 10) large mult (by decide) h))
    have s11 := (bin_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 11) large mult (by decide) h))
    have s12 := (bin_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 12) large mult (by decide) h))
    have s13 := (bin_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
      (fun h => hp (binaryCheck_sound (d := 13) large mult (by decide) h))
    simp at s13

/-- Remaining 5 residues mod `2^14 = 16384` in the `545 mod 1000` branch (99.756% eliminated). -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 545 → n % 16384 ∈ ([2049, 10241, 14337, 3585, 11777] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Remaining 33 residues mod `5^10 = 9765625` in the `568` and `624` mod-1000 branches (99.979% eliminated). -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([568, 624] : List ℕ) →
    n % 9765625 ∈ ([4016693, 7922943, 501068, 3235443, 5188568, 9094818, 3626068, 269818, 738568, 2691693, 1519818, 5426068, 9332318, 91249, 7903749, 3441874, 5394999, 9301249, 3832499, 7738749, 754374, 2707499, 8566874, 3203124, 7109374, 6406249, 624999, 8437499, 7343749, 781249, 2734374, 4687499, 9765624] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Remaining 32 residues mod `10^9` in the `547 mod 1000` branch (99.9968% eliminated). -/
def H3 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 547 → n % 1000000000 ∈ ([73184547, 273184547, 473184547, 973184547, 108184547, 308184547, 708184547, 128184547, 428184547, 528184547, 728184547, 58184547, 358184547, 858184547, 958184547, 31484547, 131484547, 631484547, 831484547, 81484547, 381484547, 301209547, 801209547, 151209547, 762709547, 962709547, 472709547, 203709547, 403709547, 603709547, 313709547, 413709547, 513709547, 813709547, 163709547, 363709547, 863709547, 292809547, 737809547, 837809547, 937809547, 957809547, 87809547, 587809547, 97809547, 197809547, 597809547, 897809547] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Remaining 52 residues mod `10^8` in the `581 mod 1000` branch (99.948% eliminated). -/
def H4 : Prop := ∀ n : ℕ, 2 < n → n % 1000 = 581 → n % 100000000 ∈ ([43730581, 83730581, 93730581, 53680581, 73680581, 21980581, 52980581, 72980581, 26980581, 13621581, 53621581, 93621581, 58621581, 31641581, 71641581, 81641581, 4641581, 14641581, 64641581, 94641581, 15641581, 45641581, 65641581, 95641581, 69641581, 14841581, 24841581, 34841581, 64841581, 84841581, 94841581, 59841581, 69841581, 89841581, 7106581, 27106581, 37106581, 87106581, 506581, 10506581, 30506581, 60506581, 80506581, 19506581, 29506581, 79506581, 21606581, 31606581, 51606581, 61606581, 71606581, 64606581, 27606581, 10986581, 30986581, 50986581, 60986581, 80986581, 23986581, 93986581] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a217157_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hn hr
  have large100 : 100 ≤ n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> omega
  have large500 : 500 ≤ n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h525 | h545 | h547 | h568 | h575 | h581 | h624 | h625
  · exact close_mult25 large100 (by omega) (by rw [show n % 8 = (n % 1000) % 8 by omega, h525]; decide)
  · by_cases hp : AdjacentPower n
    · exact hp
    · have h125 : n ≡ 545 [MOD 125] := by rw [Nat.ModEq, show n % 125 = (n % 1000) % 125 by omega, h545]
      have s3 : n % 2 ^ 3 ∈ ([1] : List ℕ) := by rw [show n % 2 ^ 3 = (n % 1000) % 8 by omega, h545]; decide

      have s4 := (m545_round_4 _ (mem_binaryLifts (by decide) s3)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 4) large100 h125 (by decide) h))
      have s5 := (m545_round_5 _ (mem_binaryLifts (by decide) s4)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 5) large100 h125 (by decide) h))
      have s6 := (m545_round_6 _ (mem_binaryLifts (by decide) s5)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 6) large100 h125 (by decide) h))
      have s7 := (m545_round_7 _ (mem_binaryLifts (by decide) s6)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 7) large100 h125 (by decide) h))
      have s8 := (m545_round_8 _ (mem_binaryLifts (by decide) s7)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 8) large100 h125 (by decide) h))
      have s9 := (m545_round_9 _ (mem_binaryLifts (by decide) s8)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 9) large100 h125 (by decide) h))
      have s10 := (m545_round_10 _ (mem_binaryLifts (by decide) s9)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 10) large100 h125 (by decide) h))
      have s11 := (m545_round_11 _ (mem_binaryLifts (by decide) s10)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 11) large100 h125 (by decide) h))
      have s12 := (m545_round_12 _ (mem_binaryLifts (by decide) s11)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 12) large100 h125 (by decide) h))
      have s13 := (m545_round_13 _ (mem_binaryLifts (by decide) s12)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 13) large100 h125 (by decide) h))
      have s14 := (m545_round_14 _ (mem_binaryLifts (by decide) s13)).resolve_left
        (fun h => hp (mixedCheck545_sound (d := 14) large100 h125 (by decide) h))
      exact h1 n hn h545 s14
  · by_cases hp : AdjacentPower n
    · exact hp
    · have s3 : n % 10 ^ 3 ∈ ([547] : List ℕ) := by simpa using h547

      have s4 := (dec547_round_4 _ (mem_decimalLifts (by decide) s3)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 4) large500 h))
      have s5 := (dec547_round_5 _ (mem_decimalLifts (by decide) s4)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 5) large500 h))
      have s6 := (dec547_round_6 _ (mem_decimalLifts (by decide) s5)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 6) large500 h))
      have s7 := (dec547_round_7 _ (mem_decimalLifts (by decide) s6)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 7) large500 h))
      have s8 := (dec547_round_8 _ (mem_decimalLifts (by decide) s7)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 8) large500 h))
      have s9 := (dec547_round_9 _ (mem_decimalLifts (by decide) s8)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 9) large500 h))
      exact h3 n hn h547 s9
  · by_cases hp : AdjacentPower n
    · exact hp
    · have mult8 : 8 ∣ n := by omega
      have s3 : n % 5 ^ 3 ∈ ([68, 124] : List ℕ) := by
        rw [show n % 5 ^ 3 = (n % 1000) % 125 by omega, h568]; decide

      have s4 := (five_round_4 _ (mem_fiveLifts (by decide) s3)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 4) large500 mult8 (by decide) h))
      have s5 := (five_round_5 _ (mem_fiveLifts (by decide) s4)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 5) large500 mult8 (by decide) h))
      have s6 := (five_round_6 _ (mem_fiveLifts (by decide) s5)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 6) large500 mult8 (by decide) h))
      have s7 := (five_round_7 _ (mem_fiveLifts (by decide) s6)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 7) large500 mult8 (by decide) h))
      have s8 := (five_round_8 _ (mem_fiveLifts (by decide) s7)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 8) large500 mult8 (by decide) h))
      have s9 := (five_round_9 _ (mem_fiveLifts (by decide) s8)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 9) large500 mult8 (by decide) h))
      have s10 := (five_round_10 _ (mem_fiveLifts (by decide) s9)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 10) large500 mult8 (by decide) h))
      exact h2 n hn (by simp [h568]) s10
  · exact close_mult25 large100 (by omega) (by rw [show n % 8 = (n % 1000) % 8 by omega, h575]; decide)
  · by_cases hp : AdjacentPower n
    · exact hp
    · have s3 : n % 10 ^ 3 ∈ ([581] : List ℕ) := by simpa using h581

      have s4 := (dec581_round_4 _ (mem_decimalLifts (by decide) s3)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 4) large500 h))
      have s5 := (dec581_round_5 _ (mem_decimalLifts (by decide) s4)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 5) large500 h))
      have s6 := (dec581_round_6 _ (mem_decimalLifts (by decide) s5)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 6) large500 h))
      have s7 := (dec581_round_7 _ (mem_decimalLifts (by decide) s6)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 7) large500 h))
      have s8 := (dec581_round_8 _ (mem_decimalLifts (by decide) s7)).resolve_left
        (fun h => hp (decimalCheckFast_sound (d := 8) large500 h))
      exact h4 n hn h581 s8
  · by_cases hp : AdjacentPower n
    · exact hp
    · have mult8 : 8 ∣ n := by omega
      have s3 : n % 5 ^ 3 ∈ ([68, 124] : List ℕ) := by
        rw [show n % 5 ^ 3 = (n % 1000) % 125 by omega, h624]; decide

      have s4 := (five_round_4 _ (mem_fiveLifts (by decide) s3)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 4) large500 mult8 (by decide) h))
      have s5 := (five_round_5 _ (mem_fiveLifts (by decide) s4)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 5) large500 mult8 (by decide) h))
      have s6 := (five_round_6 _ (mem_fiveLifts (by decide) s5)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 6) large500 mult8 (by decide) h))
      have s7 := (five_round_7 _ (mem_fiveLifts (by decide) s6)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 7) large500 mult8 (by decide) h))
      have s8 := (five_round_8 _ (mem_fiveLifts (by decide) s7)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 8) large500 mult8 (by decide) h))
      have s9 := (five_round_9 _ (mem_fiveLifts (by decide) s8)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 9) large500 mult8 (by decide) h))
      have s10 := (five_round_10 _ (mem_fiveLifts (by decide) s9)).resolve_left
        (fun h => hp (fiveCheck_sound (d := 10) large500 mult8 (by decide) h))
      exact h2 n hn (by simp [h624]) s10
  · exact close_mult25 large100 (by omega) (by rw [show n % 8 = (n % 1000) % 8 by omega, h625]; decide)

end OMA.R_oeis_a217157_R1_H3_R1_H1_R1
