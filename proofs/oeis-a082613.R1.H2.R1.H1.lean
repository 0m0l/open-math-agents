import OMAReductions.R_oeis_a082613_R1_H2_R1

-- Step oeis-a082613.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a082613.R1.H2.R1
-- Credit: @sdphadke
-- Exponents 51 through 80 are covered by four explicit decimal palindromes,
-- one per interval [51,58], [59,66], [67,74], [75,80]: each is divisible by
-- 2 raised to the interval's upper endpoint and at most 5 raised to its
-- lower endpoint. Since p ≥ 5 and p^n ∣ P with P > 0, the witness is ≤ P.

private lemma aux {n p P y a b : ℕ} (hp5 : 5 ≤ p) (hP : 0 < P) (hdvd : p ^ n ∣ P)
    (hy : 0 < y) (hpal : OMA.S_oeis_a082613.IsDecimalPalindrome y)
    (hdiv : 2 ^ b ∣ y) (hle : y ≤ 5 ^ a) (ha : a ≤ n) (hb : n ≤ b) :
    ∃ y : ℕ, 0 < y ∧ OMA.S_oeis_a082613.IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P := by
  refine ⟨y, hy, hpal, dvd_trans (pow_dvd_pow 2 hb) hdiv, ?_⟩
  calc y ≤ 5 ^ a := hle
    _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) ha
    _ ≤ p ^ n := Nat.pow_le_pow_left hp5 n
    _ ≤ P := Nat.le_of_dvd hP hdvd

theorem OMA.solution : OMA.R_oeis_a082613_R1_H2_R1.H1 := by
  intro n p P hn1 hn2 hp hP _hPbound _hpal hdvd
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  rcases le_or_gt n 58 with h | h
  · exact aux (y := 65438652835671919791917653825683456) (a := 51) (b := 58)
      hp5 hP hdvd (by norm_num) (by unfold OMA.S_oeis_a082613.IsDecimalPalindrome; decide) (by decide) (by norm_num) (by omega) h
  rcases le_or_gt n 66 with h' | h'
  · exact aux (y := 65242660805895436437673463459850806624256) (a := 59) (b := 66)
      hp5 hP hdvd (by norm_num) (by unfold OMA.S_oeis_a082613.IsDecimalPalindrome; decide) (by decide) (by norm_num) (by omega) h'
  rcases le_or_gt n 74 with h'' | h''
  · exact aux (y := 2576229691324858623941881493268584231969226752) (a := 67) (b := 74)
      hp5 hP hdvd (by norm_num) (by unfold OMA.S_oeis_a082613.IsDecimalPalindrome; decide) (by decide) (by norm_num) (by omega) h''
  · exact aux (y := 2551592165432418434332386666832334348142345612951552) (a := 75) (b := 80)
      hp5 hP hdvd (by norm_num) (by unfold OMA.S_oeis_a082613.IsDecimalPalindrome; decide) (by decide) (by norm_num) (by omega) hn2
