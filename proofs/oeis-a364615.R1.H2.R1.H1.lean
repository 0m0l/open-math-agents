import OMAReductions.R_oeis_a364615_R1_H2_R1

-- Credit: @damred
-- The eight windows and their endpoints are suggested in the parent
-- reduction by @Genovia35. Check their digit sums by splitting decimal
-- blocks in half, so even the longest computation has depth only 15.
namespace DecimalWindows

private def total : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n =>
    let b := 10 ^ (2 ^ d)
    total d (n % b) + total d (n / b)

private theorem sum_step (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.sum_cons]

-- Leading zeros in a block do not affect its sum.
private theorem sum_block (l : List ℕ) (hl : ∀ a ∈ l, a < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 l)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [sum_step, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ (by decide : 0 < 10), Nat.div_eq_of_lt ha, Nat.zero_add,
      ih (fun x hx => hl x (by simp [hx])), List.sum_cons]

private theorem split_sum (n w : ℕ) :
    (Nat.digits 10 (n % 10 ^ w)).sum + (Nat.digits 10 (n / 10 ^ w)).sum =
      (Nat.digits 10 n).sum := by
  rw [Nat.self_mod_pow_eq_ofDigits_take w n (by decide : 2 ≤ 10),
    Nat.self_div_pow_eq_ofDigits_drop w n (by decide : 2 ≤ 10),
    sum_block _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take h)),
    sum_block _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_drop h)),
    ← List.sum_append, List.take_append_drop]

private theorem total_eq (d n : ℕ) (h : n < 10 ^ (2 ^ d)) :
    total d n = (Nat.digits 10 n).sum := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero, pow_one] at h
    rw [total, sum_step, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_two, pow_add] at h
    have pos : 0 < 10 ^ (2 ^ d) := by positivity
    simp only [total, ih _ (Nat.mod_lt n pos), ih _ ((Nat.div_lt_iff_lt_mul pos).mpr h),
      split_sum]

private def hit (j : ℕ) : Prop :=
  |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1

private theorem certify (j d w s : ℕ)
    (lo : 10 ^ (w - 1) ≤ 2 ^ j) (hi : 2 ^ j < 10 ^ w) (width : w ≤ 2 ^ d)
    (digits : total d (2 ^ j) = s) (score : |2 * (s : ℤ) - 9 * w| = 1) : hit j := by
  have he : (Nat.digits 10 (2 ^ j)).length = w := by
    have a := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr lo
    have b := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hi
    omega
  rw [total_eq d _ (hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) width))] at digits
  unfold hit
  rw [he, digits]
  exact score

set_option maxHeartbeats 2000000 in
private theorem at911 : hit 911 := by
  apply certify 911 9 275 1238 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at1814 : hit 1814 := by
  apply certify 1814 10 547 2461 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at3365 : hit 3365 := by
  apply certify 3365 10 1013 4559 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at6467 : hit 6467 := by
  apply certify 6467 11 1947 8762 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at12653 : hit 12653 := by
  apply certify 12653 12 3809 17141 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at24158 : hit 24158 := by
  apply certify 24158 13 7273 32728 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at48038 : hit 48038 := by
  apply certify 48038 14 14461 65074 <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at93992 : hit 93992 := by
  apply certify 93992 15 28295 127327 <;> decide +kernel

end DecimalWindows

open DecimalWindows

theorem OMA.solution : OMA.R_oeis_a364615_R1_H2_R1.H1 := by
  intro k lo hi
  by_cases h1814 : k ≤ 1814
  · exact ⟨911, by omega, by omega, at911⟩
  by_cases h3365 : k ≤ 3365
  · exact ⟨1814, by omega, by omega, at1814⟩
  by_cases h6467 : k ≤ 6467
  · exact ⟨3365, by omega, by omega, at3365⟩
  by_cases h12653 : k ≤ 12653
  · exact ⟨6467, by omega, by omega, at6467⟩
  by_cases h24158 : k ≤ 24158
  · exact ⟨12653, by omega, by omega, at12653⟩
  by_cases h48038 : k ≤ 48038
  · exact ⟨24158, by omega, by omega, at24158⟩
  by_cases h93992 : k ≤ 93992
  · exact ⟨48038, by omega, by omega, at48038⟩
  exact ⟨93992, by omega, by omega, at93992⟩
