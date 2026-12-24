import OMAReductions.R_oeis_a073411_R2
import Mathlib

/-
  Every r with 6 ≤ r ≤ 155: if r is a prime ≡ 2 mod 3, 2r is a sum of two distinct odd primes.
  The leftover is every r > 155.
-/

namespace OMA.R_oeis_a073411_R2_H2_R1

private theorem exists_6 (hp : Nat.Prime 6) (hm : 6 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 6 :=
  absurd hp (by norm_num)
private theorem exists_7 (hp : Nat.Prime 7) (hm : 7 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 7 :=
  absurd hm (by decide)
private theorem exists_8 (hp : Nat.Prime 8) (hm : 8 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 8 :=
  absurd hp (by norm_num)
private theorem exists_9 (hp : Nat.Prime 9) (hm : 9 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 9 :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (hm : 10 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 10 :=
  absurd hp (by norm_num)
private theorem exists_11 (hp : Nat.Prime 11) (hm : 11 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 11 :=
  ⟨3, 19, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_12 (hp : Nat.Prime 12) (hm : 12 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 12 :=
  absurd hp (by norm_num)
private theorem exists_13 (hp : Nat.Prime 13) (hm : 13 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 13 :=
  absurd hm (by decide)
private theorem exists_14 (hp : Nat.Prime 14) (hm : 14 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 14 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (hm : 15 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 15 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (hm : 16 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 16 :=
  absurd hp (by norm_num)
private theorem exists_17 (hp : Nat.Prime 17) (hm : 17 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 17 :=
  ⟨3, 31, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_18 (hp : Nat.Prime 18) (hm : 18 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 18 :=
  absurd hp (by norm_num)
private theorem exists_19 (hp : Nat.Prime 19) (hm : 19 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 19 :=
  absurd hm (by decide)
private theorem exists_20 (hp : Nat.Prime 20) (hm : 20 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 20 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (hm : 21 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 21 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (hm : 22 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 22 :=
  absurd hp (by norm_num)
private theorem exists_23 (hp : Nat.Prime 23) (hm : 23 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 23 :=
  ⟨3, 43, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_24 (hp : Nat.Prime 24) (hm : 24 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 24 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (hm : 25 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 25 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (hm : 26 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 26 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (hm : 27 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 27 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (hm : 28 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 28 :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) (hm : 29 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 29 :=
  ⟨5, 53, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) (hm : 30 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 30 :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) (hm : 31 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 31 :=
  absurd hm (by decide)
private theorem exists_32 (hp : Nat.Prime 32) (hm : 32 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 32 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (hm : 33 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 33 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (hm : 34 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 34 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (hm : 35 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 35 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (hm : 36 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 36 :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) (hm : 37 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 37 :=
  absurd hm (by decide)
private theorem exists_38 (hp : Nat.Prime 38) (hm : 38 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 38 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (hm : 39 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 39 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (hm : 40 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 40 :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) (hm : 41 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 41 :=
  ⟨3, 79, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) (hm : 42 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 42 :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) (hm : 43 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 43 :=
  absurd hm (by decide)
private theorem exists_44 (hp : Nat.Prime 44) (hm : 44 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 44 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (hm : 45 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 45 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (hm : 46 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 46 :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) (hm : 47 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 47 :=
  ⟨5, 89, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (hm : 48 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 48 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (hm : 49 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 49 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (hm : 50 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 50 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (hm : 51 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 51 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (hm : 52 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 52 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) (hm : 53 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 53 :=
  ⟨3, 103, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) (hm : 54 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 54 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (hm : 55 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 55 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (hm : 56 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 56 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (hm : 57 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 57 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (hm : 58 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 58 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) (hm : 59 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 59 :=
  ⟨5, 113, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (hm : 60 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 60 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) (hm : 61 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 61 :=
  absurd hm (by decide)
private theorem exists_62 (hp : Nat.Prime 62) (hm : 62 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 62 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (hm : 63 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 63 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (hm : 64 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 64 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (hm : 65 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 65 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (hm : 66 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 66 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) (hm : 67 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 67 :=
  absurd hm (by decide)
private theorem exists_68 (hp : Nat.Prime 68) (hm : 68 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 68 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (hm : 69 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 69 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (hm : 70 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 70 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) (hm : 71 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 71 :=
  ⟨3, 139, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) (hm : 72 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 72 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) (hm : 73 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 73 :=
  absurd hm (by decide)
private theorem exists_74 (hp : Nat.Prime 74) (hm : 74 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 74 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (hm : 75 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 75 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (hm : 76 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 76 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (hm : 77 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 77 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (hm : 78 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 78 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) (hm : 79 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 79 :=
  absurd hm (by decide)
private theorem exists_80 (hp : Nat.Prime 80) (hm : 80 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 80 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (hm : 81 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 81 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (hm : 82 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 82 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) (hm : 83 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 83 :=
  ⟨3, 163, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) (hm : 84 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 84 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (hm : 85 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 85 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (hm : 86 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 86 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (hm : 87 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 87 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (hm : 88 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 88 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) (hm : 89 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 89 :=
  ⟨5, 173, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (hm : 90 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 90 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (hm : 91 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 91 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (hm : 92 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 92 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (hm : 93 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 93 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (hm : 94 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 94 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (hm : 95 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 95 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (hm : 96 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 96 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) (hm : 97 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 97 :=
  absurd hm (by decide)
private theorem exists_98 (hp : Nat.Prime 98) (hm : 98 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 98 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (hm : 99 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 99 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (hm : 100 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 100 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) (hm : 101 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 101 :=
  ⟨3, 199, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) (hm : 102 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) (hm : 103 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 103 :=
  absurd hm (by decide)
private theorem exists_104 (hp : Nat.Prime 104) (hm : 104 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (hm : 105 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (hm : 106 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) (hm : 107 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 107 :=
  ⟨3, 211, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) (hm : 108 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) (hm : 109 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 109 :=
  absurd hm (by decide)
private theorem exists_110 (hp : Nat.Prime 110) (hm : 110 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (hm : 111 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (hm : 112 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) (hm : 113 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 113 :=
  ⟨3, 223, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) (hm : 114 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (hm : 115 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (hm : 116 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (hm : 117 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (hm : 118 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (hm : 119 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (hm : 120 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (hm : 121 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (hm : 122 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (hm : 123 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (hm : 124 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (hm : 125 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (hm : 126 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) (hm : 127 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 127 :=
  absurd hm (by decide)
private theorem exists_128 (hp : Nat.Prime 128) (hm : 128 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (hm : 129 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (hm : 130 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) (hm : 131 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (hm : 132 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (hm : 133 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (hm : 134 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (hm : 135 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (hm : 136 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) (hm : 137 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 137 :=
  ⟨3, 271, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) (hm : 138 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) (hm : 139 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 139 :=
  absurd hm (by decide)
private theorem exists_140 (hp : Nat.Prime 140) (hm : 140 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (hm : 141 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (hm : 142 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (hm : 143 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (hm : 144 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (hm : 145 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (hm : 146 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (hm : 147 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (hm : 148 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) (hm : 149 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (hm : 150 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) (hm : 151 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 151 :=
  absurd hm (by decide)
private theorem exists_152 (hp : Nat.Prime 152) (hm : 152 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (hm : 153 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (hm : 154 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 154 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (hm : 155 % 3 = 2) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * 155 :=
  absurd hp (by norm_num)
private theorem exists_block_6_25 (r : ℕ) (hlo : 6 ≤ r) (hhi : r ≤ 25) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_6 hp hm
  · exact exists_7 hp hm
  · exact exists_8 hp hm
  · exact exists_9 hp hm
  · exact exists_10 hp hm
  · exact exists_11 hp hm
  · exact exists_12 hp hm
  · exact exists_13 hp hm
  · exact exists_14 hp hm
  · exact exists_15 hp hm
  · exact exists_16 hp hm
  · exact exists_17 hp hm
  · exact exists_18 hp hm
  · exact exists_19 hp hm
  · exact exists_20 hp hm
  · exact exists_21 hp hm
  · exact exists_22 hp hm
  · exact exists_23 hp hm
  · exact exists_24 hp hm
  · exact exists_25 hp hm
private theorem exists_block_26_45 (r : ℕ) (hlo : 26 ≤ r) (hhi : r ≤ 45) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_26 hp hm
  · exact exists_27 hp hm
  · exact exists_28 hp hm
  · exact exists_29 hp hm
  · exact exists_30 hp hm
  · exact exists_31 hp hm
  · exact exists_32 hp hm
  · exact exists_33 hp hm
  · exact exists_34 hp hm
  · exact exists_35 hp hm
  · exact exists_36 hp hm
  · exact exists_37 hp hm
  · exact exists_38 hp hm
  · exact exists_39 hp hm
  · exact exists_40 hp hm
  · exact exists_41 hp hm
  · exact exists_42 hp hm
  · exact exists_43 hp hm
  · exact exists_44 hp hm
  · exact exists_45 hp hm
private theorem exists_block_46_65 (r : ℕ) (hlo : 46 ≤ r) (hhi : r ≤ 65) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_46 hp hm
  · exact exists_47 hp hm
  · exact exists_48 hp hm
  · exact exists_49 hp hm
  · exact exists_50 hp hm
  · exact exists_51 hp hm
  · exact exists_52 hp hm
  · exact exists_53 hp hm
  · exact exists_54 hp hm
  · exact exists_55 hp hm
  · exact exists_56 hp hm
  · exact exists_57 hp hm
  · exact exists_58 hp hm
  · exact exists_59 hp hm
  · exact exists_60 hp hm
  · exact exists_61 hp hm
  · exact exists_62 hp hm
  · exact exists_63 hp hm
  · exact exists_64 hp hm
  · exact exists_65 hp hm
private theorem exists_block_66_85 (r : ℕ) (hlo : 66 ≤ r) (hhi : r ≤ 85) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_66 hp hm
  · exact exists_67 hp hm
  · exact exists_68 hp hm
  · exact exists_69 hp hm
  · exact exists_70 hp hm
  · exact exists_71 hp hm
  · exact exists_72 hp hm
  · exact exists_73 hp hm
  · exact exists_74 hp hm
  · exact exists_75 hp hm
  · exact exists_76 hp hm
  · exact exists_77 hp hm
  · exact exists_78 hp hm
  · exact exists_79 hp hm
  · exact exists_80 hp hm
  · exact exists_81 hp hm
  · exact exists_82 hp hm
  · exact exists_83 hp hm
  · exact exists_84 hp hm
  · exact exists_85 hp hm
private theorem exists_block_86_105 (r : ℕ) (hlo : 86 ≤ r) (hhi : r ≤ 105) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_86 hp hm
  · exact exists_87 hp hm
  · exact exists_88 hp hm
  · exact exists_89 hp hm
  · exact exists_90 hp hm
  · exact exists_91 hp hm
  · exact exists_92 hp hm
  · exact exists_93 hp hm
  · exact exists_94 hp hm
  · exact exists_95 hp hm
  · exact exists_96 hp hm
  · exact exists_97 hp hm
  · exact exists_98 hp hm
  · exact exists_99 hp hm
  · exact exists_100 hp hm
  · exact exists_101 hp hm
  · exact exists_102 hp hm
  · exact exists_103 hp hm
  · exact exists_104 hp hm
  · exact exists_105 hp hm
private theorem exists_block_106_125 (r : ℕ) (hlo : 106 ≤ r) (hhi : r ≤ 125) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_106 hp hm
  · exact exists_107 hp hm
  · exact exists_108 hp hm
  · exact exists_109 hp hm
  · exact exists_110 hp hm
  · exact exists_111 hp hm
  · exact exists_112 hp hm
  · exact exists_113 hp hm
  · exact exists_114 hp hm
  · exact exists_115 hp hm
  · exact exists_116 hp hm
  · exact exists_117 hp hm
  · exact exists_118 hp hm
  · exact exists_119 hp hm
  · exact exists_120 hp hm
  · exact exists_121 hp hm
  · exact exists_122 hp hm
  · exact exists_123 hp hm
  · exact exists_124 hp hm
  · exact exists_125 hp hm
private theorem exists_block_126_145 (r : ℕ) (hlo : 126 ≤ r) (hhi : r ≤ 145) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_126 hp hm
  · exact exists_127 hp hm
  · exact exists_128 hp hm
  · exact exists_129 hp hm
  · exact exists_130 hp hm
  · exact exists_131 hp hm
  · exact exists_132 hp hm
  · exact exists_133 hp hm
  · exact exists_134 hp hm
  · exact exists_135 hp hm
  · exact exists_136 hp hm
  · exact exists_137 hp hm
  · exact exists_138 hp hm
  · exact exists_139 hp hm
  · exact exists_140 hp hm
  · exact exists_141 hp hm
  · exact exists_142 hp hm
  · exact exists_143 hp hm
  · exact exists_144 hp hm
  · exact exists_145 hp hm
private theorem exists_block_146_155 (r : ℕ) (hlo : 146 ≤ r) (hhi : r ≤ 155) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · exact exists_146 hp hm
  · exact exists_147 hp hm
  · exact exists_148 hp hm
  · exact exists_149 hp hm
  · exact exists_150 hp hm
  · exact exists_151 hp hm
  · exact exists_152 hp hm
  · exact exists_153 hp hm
  · exact exists_154 hp hm
  · exact exists_155 hp hm

private theorem exists_of_range (r : ℕ) (hn : 5 < r) (hN : r ≤ 155) (hp : r.Prime) (hm : r % 3 = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  rcases Nat.lt_or_ge r 26 with h26 | h26
  · exact exists_block_6_25 r (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h26) hp hm
  rcases Nat.lt_or_ge r 46 with h46 | h46
  · exact exists_block_26_45 r h26 (Nat.lt_succ_iff.mp h46) hp hm
  rcases Nat.lt_or_ge r 66 with h66 | h66
  · exact exists_block_46_65 r h46 (Nat.lt_succ_iff.mp h66) hp hm
  rcases Nat.lt_or_ge r 86 with h86 | h86
  · exact exists_block_66_85 r h66 (Nat.lt_succ_iff.mp h86) hp hm
  rcases Nat.lt_or_ge r 106 with h106 | h106
  · exact exists_block_86_105 r h86 (Nat.lt_succ_iff.mp h106) hp hm
  rcases Nat.lt_or_ge r 126 with h126 | h126
  · exact exists_block_106_125 r h106 (Nat.lt_succ_iff.mp h126) hp hm
  rcases Nat.lt_or_ge r 146 with h146 | h146
  · exact exists_block_126_145 r h126 (Nat.lt_succ_iff.mp h146) hp hm
  exact exists_block_146_155 r h146 hN hp hm

def H1 : Prop :=
  ∀ r : ℕ, 5 < r → r ≤ 155 → r.Prime → r % 3 = 2 → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

def H2 : Prop :=
  ∀ r : ℕ, 155 < r → r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

theorem H1_holds : H1 := by
  intro r hn hN hp hm
  exact exists_of_range r hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a073411_R2.H2 := by
  intro h1 h2 r hp hl hm hx hy
  rcases Nat.lt_or_ge 155 r with h | h
  · exact h2 r h hp hm hx hy
  · exact h1 r hl h hp hm

end OMA.R_oeis_a073411_R2_H2_R1
