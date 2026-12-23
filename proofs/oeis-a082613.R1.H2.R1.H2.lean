import OMAReductions.R_oeis_a082613_R1_H2_R1

open OMA.S_oeis_a082613

namespace OMA

private theorem palindrome_interval {n a b y : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (cert : 0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧
      y % (2 ^ b) = 0 ∧ y ≤ 5 ^ a) :
    ∃ w : ℕ, 0 < w ∧ IsDecimalPalindrome w ∧ 2 ^ n ∣ w ∧ w ≤ 5 ^ n := by
  exact ⟨y, cert.1, cert.2.1, (pow_dvd_pow 2 hb).trans (Nat.dvd_of_mod_eq_zero cert.2.2.1),
    cert.2.2.2.trans (Nat.pow_le_pow_right (by decide) ha)⟩

end OMA

theorem OMA.solution : OMA.R_oeis_a082613_R1_H2_R1.H2 := by
  intro n p P hn hmax hp hP _ _ hdvd
  have witnesses : ∃ w : ℕ, 0 < w ∧ IsDecimalPalindrome w ∧ 2 ^ n ∣ w ∧ w ≤ 5 ^ n := by
    by_cases h91 : n ≤ 91
    · exact OMA.palindrome_interval (a := 81) (b := 91)
        (y := 274372765843650881161637232575232736161188056348567273472) (by omega) h91 (by decide)
    by_cases h102 : n ≤ 102
    · exact OMA.palindrome_interval (a := 92) (b := 102)
        (y := 2574345583328435134857631868743773478681367584315348233855434752) (by omega) h102 (by decide)
    by_cases h113 : n ≤ 113
    · exact OMA.palindrome_interval (a := 103) (b := 113)
        (y := 234457482327844395968623221537716763367617735122326869593448723284754432) (by omega) h113 (by decide)
    exact OMA.palindrome_interval (a := 114) (b := 120)
      (y := 27853534645077861553463274508678730725277252703787680547236435516877054643535872) (by omega) hmax (by decide)
  obtain ⟨w, hw, hpal, hdiv, hle⟩ := witnesses
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  exact ⟨w, hw, hpal, hdiv, hle.trans ((Nat.pow_le_pow_left hp5 n).trans (Nat.le_of_dvd hP hdvd))⟩
