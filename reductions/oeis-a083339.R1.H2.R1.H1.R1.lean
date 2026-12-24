import OMAReductions.R_oeis_a083339_R1_H2_R1
import Mathlib

/-
  Every k with 9 ≤ k ≤ 158: if k ≡ 3 mod 6, 2k = q + r with primes q ≡ 1, r ≡ 5 mod 6.
  The leftover is every k > 158.
-/

namespace OMA.R_oeis_a083339_R1_H2_R1_H1_R1

private theorem exists_9 (hm : 9 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 9 :=
  ⟨7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hm : 10 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 10 :=
  absurd hm (by decide)
private theorem exists_11 (hm : 11 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 11 :=
  absurd hm (by decide)
private theorem exists_12 (hm : 12 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 12 :=
  absurd hm (by decide)
private theorem exists_13 (hm : 13 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 13 :=
  absurd hm (by decide)
private theorem exists_14 (hm : 14 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 14 :=
  absurd hm (by decide)
private theorem exists_15 (hm : 15 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 15 :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hm : 16 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 16 :=
  absurd hm (by decide)
private theorem exists_17 (hm : 17 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 17 :=
  absurd hm (by decide)
private theorem exists_18 (hm : 18 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 18 :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 19 :=
  absurd hm (by decide)
private theorem exists_20 (hm : 20 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 20 :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 21 :=
  ⟨13, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hm : 22 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 22 :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 23 :=
  absurd hm (by decide)
private theorem exists_24 (hm : 24 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 24 :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 25 :=
  absurd hm (by decide)
private theorem exists_26 (hm : 26 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 26 :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 27 :=
  ⟨7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hm : 28 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 28 :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 29 :=
  absurd hm (by decide)
private theorem exists_30 (hm : 30 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 30 :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 31 :=
  absurd hm (by decide)
private theorem exists_32 (hm : 32 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 32 :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 33 :=
  ⟨7, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hm : 34 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 34 :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 35 :=
  absurd hm (by decide)
private theorem exists_36 (hm : 36 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 36 :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 37 :=
  absurd hm (by decide)
private theorem exists_38 (hm : 38 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 38 :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 39 :=
  ⟨7, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hm : 40 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 40 :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 41 :=
  absurd hm (by decide)
private theorem exists_42 (hm : 42 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 42 :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 43 :=
  absurd hm (by decide)
private theorem exists_44 (hm : 44 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 44 :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 45 :=
  ⟨7, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hm : 46 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 46 :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 47 :=
  absurd hm (by decide)
private theorem exists_48 (hm : 48 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 48 :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 49 :=
  absurd hm (by decide)
private theorem exists_50 (hm : 50 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 50 :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 51 :=
  ⟨13, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hm : 52 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 52 :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 53 :=
  absurd hm (by decide)
private theorem exists_54 (hm : 54 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 54 :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 55 :=
  absurd hm (by decide)
private theorem exists_56 (hm : 56 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 56 :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 57 :=
  ⟨7, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hm : 58 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 58 :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 59 :=
  absurd hm (by decide)
private theorem exists_60 (hm : 60 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 60 :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 61 :=
  absurd hm (by decide)
private theorem exists_62 (hm : 62 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 62 :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 63 :=
  ⟨13, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hm : 64 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 64 :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 65 :=
  absurd hm (by decide)
private theorem exists_66 (hm : 66 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 66 :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 67 :=
  absurd hm (by decide)
private theorem exists_68 (hm : 68 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 68 :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 69 :=
  ⟨7, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hm : 70 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 70 :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 71 :=
  absurd hm (by decide)
private theorem exists_72 (hm : 72 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 72 :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 73 :=
  absurd hm (by decide)
private theorem exists_74 (hm : 74 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 74 :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 75 :=
  ⟨13, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hm : 76 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 76 :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 77 :=
  absurd hm (by decide)
private theorem exists_78 (hm : 78 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 78 :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 79 :=
  absurd hm (by decide)
private theorem exists_80 (hm : 80 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 80 :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 81 :=
  ⟨13, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hm : 82 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 82 :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 83 :=
  absurd hm (by decide)
private theorem exists_84 (hm : 84 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 84 :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 85 :=
  absurd hm (by decide)
private theorem exists_86 (hm : 86 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 86 :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 87 :=
  ⟨7, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hm : 88 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 88 :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 89 :=
  absurd hm (by decide)
private theorem exists_90 (hm : 90 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 90 :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 91 :=
  absurd hm (by decide)
private theorem exists_92 (hm : 92 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 92 :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 93 :=
  ⟨7, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hm : 94 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 94 :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 95 :=
  absurd hm (by decide)
private theorem exists_96 (hm : 96 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 96 :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 97 :=
  absurd hm (by decide)
private theorem exists_98 (hm : 98 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 98 :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 99 :=
  ⟨7, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hm : 100 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 100 :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 101 :=
  absurd hm (by decide)
private theorem exists_102 (hm : 102 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 102 :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 103 :=
  absurd hm (by decide)
private theorem exists_104 (hm : 104 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 104 :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 105 :=
  ⟨13, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hm : 106 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 106 :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 107 :=
  absurd hm (by decide)
private theorem exists_108 (hm : 108 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 108 :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 109 :=
  absurd hm (by decide)
private theorem exists_110 (hm : 110 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 110 :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 111 :=
  ⟨31, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hm : 112 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 112 :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 113 :=
  absurd hm (by decide)
private theorem exists_114 (hm : 114 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 114 :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 115 :=
  absurd hm (by decide)
private theorem exists_116 (hm : 116 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 116 :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 117 :=
  ⟨7, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hm : 118 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 118 :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 119 :=
  absurd hm (by decide)
private theorem exists_120 (hm : 120 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 120 :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 121 :=
  absurd hm (by decide)
private theorem exists_122 (hm : 122 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 122 :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 123 :=
  ⟨7, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hm : 124 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 124 :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 125 :=
  absurd hm (by decide)
private theorem exists_126 (hm : 126 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 126 :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 127 :=
  absurd hm (by decide)
private theorem exists_128 (hm : 128 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 128 :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 129 :=
  ⟨7, 251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hm : 130 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 130 :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 131 :=
  absurd hm (by decide)
private theorem exists_132 (hm : 132 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 132 :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 133 :=
  absurd hm (by decide)
private theorem exists_134 (hm : 134 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 134 :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 135 :=
  ⟨7, 263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hm : 136 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 136 :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 137 :=
  absurd hm (by decide)
private theorem exists_138 (hm : 138 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 138 :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 139 :=
  absurd hm (by decide)
private theorem exists_140 (hm : 140 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 140 :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 141 :=
  ⟨13, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hm : 142 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 142 :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 143 :=
  absurd hm (by decide)
private theorem exists_144 (hm : 144 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 144 :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 145 :=
  absurd hm (by decide)
private theorem exists_146 (hm : 146 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 146 :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 147 :=
  ⟨13, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hm : 148 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 148 :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 149 :=
  absurd hm (by decide)
private theorem exists_150 (hm : 150 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 150 :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 151 :=
  absurd hm (by decide)
private theorem exists_152 (hm : 152 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 152 :=
  absurd hm (by decide)
private theorem exists_153 (hm : 153 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 153 :=
  ⟨13, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hm : 154 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 154 :=
  absurd hm (by decide)
private theorem exists_155 (hm : 155 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 155 :=
  absurd hm (by decide)
private theorem exists_156 (hm : 156 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 156 :=
  absurd hm (by decide)
private theorem exists_157 (hm : 157 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 157 :=
  absurd hm (by decide)
private theorem exists_158 (hm : 158 % 6 = 3) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * 158 :=
  absurd hm (by decide)
private theorem exists_block_9_28 (k : ℕ) (hlo : 9 ≤ k) (hhi : k ≤ 28) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_9 hm
  · exact exists_10 hm
  · exact exists_11 hm
  · exact exists_12 hm
  · exact exists_13 hm
  · exact exists_14 hm
  · exact exists_15 hm
  · exact exists_16 hm
  · exact exists_17 hm
  · exact exists_18 hm
  · exact exists_19 hm
  · exact exists_20 hm
  · exact exists_21 hm
  · exact exists_22 hm
  · exact exists_23 hm
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
  · exact exists_27 hm
  · exact exists_28 hm
private theorem exists_block_29_48 (k : ℕ) (hlo : 29 ≤ k) (hhi : k ≤ 48) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_29 hm
  · exact exists_30 hm
  · exact exists_31 hm
  · exact exists_32 hm
  · exact exists_33 hm
  · exact exists_34 hm
  · exact exists_35 hm
  · exact exists_36 hm
  · exact exists_37 hm
  · exact exists_38 hm
  · exact exists_39 hm
  · exact exists_40 hm
  · exact exists_41 hm
  · exact exists_42 hm
  · exact exists_43 hm
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
  · exact exists_47 hm
  · exact exists_48 hm
private theorem exists_block_49_68 (k : ℕ) (hlo : 49 ≤ k) (hhi : k ≤ 68) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_49 hm
  · exact exists_50 hm
  · exact exists_51 hm
  · exact exists_52 hm
  · exact exists_53 hm
  · exact exists_54 hm
  · exact exists_55 hm
  · exact exists_56 hm
  · exact exists_57 hm
  · exact exists_58 hm
  · exact exists_59 hm
  · exact exists_60 hm
  · exact exists_61 hm
  · exact exists_62 hm
  · exact exists_63 hm
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
private theorem exists_block_69_88 (k : ℕ) (hlo : 69 ≤ k) (hhi : k ≤ 88) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_69 hm
  · exact exists_70 hm
  · exact exists_71 hm
  · exact exists_72 hm
  · exact exists_73 hm
  · exact exists_74 hm
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
  · exact exists_80 hm
  · exact exists_81 hm
  · exact exists_82 hm
  · exact exists_83 hm
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
private theorem exists_block_89_108 (k : ℕ) (hlo : 89 ≤ k) (hhi : k ≤ 108) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_89 hm
  · exact exists_90 hm
  · exact exists_91 hm
  · exact exists_92 hm
  · exact exists_93 hm
  · exact exists_94 hm
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
  · exact exists_100 hm
  · exact exists_101 hm
  · exact exists_102 hm
  · exact exists_103 hm
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
private theorem exists_block_109_128 (k : ℕ) (hlo : 109 ≤ k) (hhi : k ≤ 128) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
  · exact exists_121 hm
  · exact exists_122 hm
  · exact exists_123 hm
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
private theorem exists_block_129_148 (k : ℕ) (hlo : 129 ≤ k) (hhi : k ≤ 148) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
  · exact exists_141 hm
  · exact exists_142 hm
  · exact exists_143 hm
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
private theorem exists_block_149_158 (k : ℕ) (hlo : 149 ≤ k) (hhi : k ≤ 158) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm

private theorem exists_of_range (k : ℕ) (hn : 8 < k) (hN : k ≤ 158) (hm : k % 6 = 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 29 with h29 | h29
  · exact exists_block_9_28 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h29) hm
  rcases Nat.lt_or_ge k 49 with h49 | h49
  · exact exists_block_29_48 k h29 (Nat.lt_succ_iff.mp h49) hm
  rcases Nat.lt_or_ge k 69 with h69 | h69
  · exact exists_block_49_68 k h49 (Nat.lt_succ_iff.mp h69) hm
  rcases Nat.lt_or_ge k 89 with h89 | h89
  · exact exists_block_69_88 k h69 (Nat.lt_succ_iff.mp h89) hm
  rcases Nat.lt_or_ge k 109 with h109 | h109
  · exact exists_block_89_108 k h89 (Nat.lt_succ_iff.mp h109) hm
  rcases Nat.lt_or_ge k 129 with h129 | h129
  · exact exists_block_109_128 k h109 (Nat.lt_succ_iff.mp h129) hm
  rcases Nat.lt_or_ge k 149 with h149 | h149
  · exact exists_block_129_148 k h129 (Nat.lt_succ_iff.mp h149) hm
  exact exists_block_149_158 k h149 hN hm

def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k ≤ 158 → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 158 < k → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hn hN hm
  exact exists_of_range k hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1.H1 := by
  intro h1 h2 k hl hm
  rcases Nat.lt_or_ge 158 k with h | h
  · exact h2 k h hm
  · exact h1 k hl h hm

end OMA.R_oeis_a083339_R1_H2_R1_H1_R1
