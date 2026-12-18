import OMAReductions.R_oeis_a351228_R1

namespace OMA.Sol_oeis_a351228_R1_H1

open OMA.S_oeis_a351228

theorem ad_eq (n : ℕ) :
    ad n = ∑ p ∈ n.primeFactorsList.toFinset, n.primeFactorsList.count p * (n / p) := by
  unfold ad Nat.primeFactors
  simp_rw [Nat.primeFactorsList_count_eq]

theorem D0 : ad 0 = 0 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E0 : A276086 0 = 1 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D1 : ad 1 = 0 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E1 : A276086 1 = 2 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D2 : ad 2 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E2 : A276086 2 = 3 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D3 : ad 3 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E3 : A276086 3 = 6 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D4 : ad 4 = 4 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E4 : A276086 4 = 9 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D5 : ad 5 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E5 : A276086 5 = 18 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D6 : ad 6 = 5 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E6 : A276086 6 = 5 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D7 : ad 7 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E7 : A276086 7 = 10 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D8 : ad 8 = 12 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E8 : A276086 8 = 15 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D9 : ad 9 = 6 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E9 : A276086 9 = 30 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D10 : ad 10 = 7 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E10 : A276086 10 = 45 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D11 : ad 11 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E11 : A276086 11 = 90 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D12 : ad 12 = 16 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E12 : A276086 12 = 25 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D13 : ad 13 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E13 : A276086 13 = 50 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D14 : ad 14 = 9 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E14 : A276086 14 = 75 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D15 : ad 15 = 8 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E15 : A276086 15 = 150 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D16 : ad 16 = 32 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E16 : A276086 16 = 225 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D17 : ad 17 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E17 : A276086 17 = 450 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D18 : ad 18 = 21 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E18 : A276086 18 = 125 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D19 : ad 19 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E19 : A276086 19 = 250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D20 : ad 20 = 24 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E20 : A276086 20 = 375 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D21 : ad 21 = 10 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E21 : A276086 21 = 750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D22 : ad 22 = 13 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E22 : A276086 22 = 1125 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D23 : ad 23 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E23 : A276086 23 = 2250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D24 : ad 24 = 44 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E24 : A276086 24 = 625 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D25 : ad 25 = 10 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E25 : A276086 25 = 1250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D26 : ad 26 = 15 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E26 : A276086 26 = 1875 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D27 : ad 27 = 27 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E27 : A276086 27 = 3750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D28 : ad 28 = 32 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E28 : A276086 28 = 5625 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D29 : ad 29 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E29 : A276086 29 = 11250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D30 : ad 30 = 31 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E30 : A276086 30 = 7 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D31 : ad 31 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E31 : A276086 31 = 14 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D32 : ad 32 = 80 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E32 : A276086 32 = 21 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D33 : ad 33 = 14 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E33 : A276086 33 = 42 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D34 : ad 34 = 19 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E34 : A276086 34 = 63 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D35 : ad 35 = 12 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E35 : A276086 35 = 126 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D36 : ad 36 = 60 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E36 : A276086 36 = 35 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D37 : ad 37 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E37 : A276086 37 = 70 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D38 : ad 38 = 21 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E38 : A276086 38 = 105 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D39 : ad 39 = 16 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E39 : A276086 39 = 210 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D40 : ad 40 = 68 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E40 : A276086 40 = 315 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D41 : ad 41 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E41 : A276086 41 = 630 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D42 : ad 42 = 41 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E42 : A276086 42 = 175 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D43 : ad 43 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E43 : A276086 43 = 350 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D44 : ad 44 = 48 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E44 : A276086 44 = 525 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D45 : ad 45 = 39 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E45 : A276086 45 = 1050 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D46 : ad 46 = 25 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E46 : A276086 46 = 1575 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D47 : ad 47 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E47 : A276086 47 = 3150 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D48 : ad 48 = 112 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E48 : A276086 48 = 875 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D49 : ad 49 = 14 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E49 : A276086 49 = 1750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D50 : ad 50 = 45 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E50 : A276086 50 = 2625 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D51 : ad 51 = 20 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E51 : A276086 51 = 5250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D52 : ad 52 = 56 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E52 : A276086 52 = 7875 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D53 : ad 53 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E53 : A276086 53 = 15750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D54 : ad 54 = 81 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E54 : A276086 54 = 4375 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D55 : ad 55 = 16 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E55 : A276086 55 = 8750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D56 : ad 56 = 92 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E56 : A276086 56 = 13125 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D57 : ad 57 = 22 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E57 : A276086 57 = 26250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D58 : ad 58 = 31 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E58 : A276086 58 = 39375 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D59 : ad 59 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E59 : A276086 59 = 78750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D60 : ad 60 = 92 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E60 : A276086 60 = 49 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D61 : ad 61 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E61 : A276086 61 = 98 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D62 : ad 62 = 33 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E62 : A276086 62 = 147 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D63 : ad 63 = 51 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E63 : A276086 63 = 294 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D64 : ad 64 = 192 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E64 : A276086 64 = 441 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D65 : ad 65 = 18 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E65 : A276086 65 = 882 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D66 : ad 66 = 61 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E66 : A276086 66 = 245 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D67 : ad 67 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E67 : A276086 67 = 490 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D68 : ad 68 = 72 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E68 : A276086 68 = 735 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D69 : ad 69 = 26 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E69 : A276086 69 = 1470 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D70 : ad 70 = 59 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E70 : A276086 70 = 2205 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D71 : ad 71 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E71 : A276086 71 = 4410 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D72 : ad 72 = 156 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E72 : A276086 72 = 1225 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D73 : ad 73 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E73 : A276086 73 = 2450 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D74 : ad 74 = 39 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E74 : A276086 74 = 3675 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D75 : ad 75 = 55 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E75 : A276086 75 = 7350 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D76 : ad 76 = 80 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E76 : A276086 76 = 11025 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D77 : ad 77 = 18 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E77 : A276086 77 = 22050 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D78 : ad 78 = 71 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E78 : A276086 78 = 6125 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D79 : ad 79 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E79 : A276086 79 = 12250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D80 : ad 80 = 176 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E80 : A276086 80 = 18375 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D81 : ad 81 = 108 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E81 : A276086 81 = 36750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D82 : ad 82 = 43 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E82 : A276086 82 = 55125 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D83 : ad 83 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E83 : A276086 83 = 110250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D84 : ad 84 = 124 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E84 : A276086 84 = 30625 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D85 : ad 85 = 22 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E85 : A276086 85 = 61250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D86 : ad 86 = 45 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E86 : A276086 86 = 91875 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D87 : ad 87 = 32 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E87 : A276086 87 = 183750 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D88 : ad 88 = 140 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E88 : A276086 88 = 275625 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D89 : ad 89 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E89 : A276086 89 = 551250 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D90 : ad 90 = 123 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E90 : A276086 90 = 343 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D91 : ad 91 = 20 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E91 : A276086 91 = 686 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D92 : ad 92 = 96 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E92 : A276086 92 = 1029 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D93 : ad 93 = 34 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E93 : A276086 93 = 2058 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D94 : ad 94 = 49 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E94 : A276086 94 = 3087 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D95 : ad 95 = 24 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E95 : A276086 95 = 6174 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D96 : ad 96 = 272 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E96 : A276086 96 = 1715 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D97 : ad 97 = 1 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E97 : A276086 97 = 3430 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D98 : ad 98 = 77 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E98 : A276086 98 = 5145 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D99 : ad 99 = 75 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E99 : A276086 99 = 10290 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
theorem D100 : ad 100 = 140 := by
  rw [ad_eq]; simp [Nat.primeFactorsList_ofNat]
theorem E100 : A276086 100 = 15435 := by
  simp [A276086, pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

end OMA.Sol_oeis_a351228_R1_H1

open OMA.Sol_oeis_a351228_R1_H1 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a351228_R1.H1 := by
  intro k hk
  interval_cases k
  · exact ⟨fun h => absurd (h.symm.trans D0).symm (by rw [E0]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D1).symm (by rw [E1]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D2).symm (by rw [E2]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D3).symm (by rw [E3]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D4).symm (by rw [E4]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D5).symm (by rw [E5]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun _ => rfl, fun _ => by rw [D6, E6]⟩
  · exact ⟨fun h => absurd (h.symm.trans D7).symm (by rw [E7]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D8).symm (by rw [E8]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D9).symm (by rw [E9]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D10).symm (by rw [E10]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D11).symm (by rw [E11]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D12).symm (by rw [E12]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D13).symm (by rw [E13]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D14).symm (by rw [E14]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D15).symm (by rw [E15]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D16).symm (by rw [E16]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D17).symm (by rw [E17]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D18).symm (by rw [E18]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D19).symm (by rw [E19]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D20).symm (by rw [E20]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D21).symm (by rw [E21]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D22).symm (by rw [E22]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D23).symm (by rw [E23]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D24).symm (by rw [E24]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D25).symm (by rw [E25]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D26).symm (by rw [E26]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D27).symm (by rw [E27]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D28).symm (by rw [E28]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D29).symm (by rw [E29]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D30).symm (by rw [E30]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D31).symm (by rw [E31]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D32).symm (by rw [E32]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D33).symm (by rw [E33]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D34).symm (by rw [E34]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D35).symm (by rw [E35]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D36).symm (by rw [E36]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D37).symm (by rw [E37]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D38).symm (by rw [E38]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D39).symm (by rw [E39]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D40).symm (by rw [E40]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D41).symm (by rw [E41]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D42).symm (by rw [E42]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D43).symm (by rw [E43]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D44).symm (by rw [E44]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D45).symm (by rw [E45]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D46).symm (by rw [E46]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D47).symm (by rw [E47]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D48).symm (by rw [E48]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D49).symm (by rw [E49]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D50).symm (by rw [E50]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D51).symm (by rw [E51]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D52).symm (by rw [E52]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D53).symm (by rw [E53]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D54).symm (by rw [E54]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D55).symm (by rw [E55]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D56).symm (by rw [E56]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D57).symm (by rw [E57]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D58).symm (by rw [E58]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D59).symm (by rw [E59]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D60).symm (by rw [E60]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D61).symm (by rw [E61]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D62).symm (by rw [E62]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D63).symm (by rw [E63]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D64).symm (by rw [E64]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D65).symm (by rw [E65]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D66).symm (by rw [E66]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D67).symm (by rw [E67]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D68).symm (by rw [E68]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D69).symm (by rw [E69]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D70).symm (by rw [E70]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D71).symm (by rw [E71]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D72).symm (by rw [E72]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D73).symm (by rw [E73]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D74).symm (by rw [E74]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D75).symm (by rw [E75]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D76).symm (by rw [E76]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D77).symm (by rw [E77]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D78).symm (by rw [E78]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D79).symm (by rw [E79]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D80).symm (by rw [E80]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D81).symm (by rw [E81]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D82).symm (by rw [E82]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D83).symm (by rw [E83]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D84).symm (by rw [E84]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D85).symm (by rw [E85]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D86).symm (by rw [E86]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D87).symm (by rw [E87]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D88).symm (by rw [E88]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D89).symm (by rw [E89]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D90).symm (by rw [E90]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D91).symm (by rw [E91]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D92).symm (by rw [E92]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D93).symm (by rw [E93]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D94).symm (by rw [E94]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D95).symm (by rw [E95]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D96).symm (by rw [E96]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D97).symm (by rw [E97]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D98).symm (by rw [E98]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D99).symm (by rw [E99]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D100).symm (by rw [E100]; norm_num), fun h => absurd h (by norm_num)⟩
