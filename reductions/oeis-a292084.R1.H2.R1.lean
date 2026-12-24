import OMAReductions.R_oeis_a292084_R1
import Mathlib

/-
  Every n with 2 ≤ n ≤ 151: if n is odd there are primes p, q with q ≡ 3 mod 4, q ≤ 4n - 3 and 2p + 1 = (2n - 1)q.
  The leftover is every n > 151.
-/

namespace OMA.R_oeis_a292084_R1_H2_R1

private theorem exists_2 (hm : 2 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 2 - 3 ∧ 2 * p + 1 = (2 * 2 - 1) * q :=
  absurd hm (by decide)
private theorem exists_3 (hm : 3 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 3 - 3 ∧ 2 * p + 1 = (2 * 3 - 1) * q :=
  ⟨7, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hm : 4 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 4 - 3 ∧ 2 * p + 1 = (2 * 4 - 1) * q :=
  absurd hm (by decide)
private theorem exists_5 (hm : 5 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 5 - 3 ∧ 2 * p + 1 = (2 * 5 - 1) * q :=
  ⟨13, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hm : 6 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 6 - 3 ∧ 2 * p + 1 = (2 * 6 - 1) * q :=
  absurd hm (by decide)
private theorem exists_7 (hm : 7 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 7 - 3 ∧ 2 * p + 1 = (2 * 7 - 1) * q :=
  ⟨19, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hm : 8 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 8 - 3 ∧ 2 * p + 1 = (2 * 8 - 1) * q :=
  absurd hm (by decide)
private theorem exists_9 (hm : 9 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 9 - 3 ∧ 2 * p + 1 = (2 * 9 - 1) * q :=
  ⟨59, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hm : 10 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 10 - 3 ∧ 2 * p + 1 = (2 * 10 - 1) * q :=
  absurd hm (by decide)
private theorem exists_11 (hm : 11 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 11 - 3 ∧ 2 * p + 1 = (2 * 11 - 1) * q :=
  ⟨31, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hm : 12 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 12 - 3 ∧ 2 * p + 1 = (2 * 12 - 1) * q :=
  absurd hm (by decide)
private theorem exists_13 (hm : 13 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 13 - 3 ∧ 2 * p + 1 = (2 * 13 - 1) * q :=
  ⟨37, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hm : 14 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 14 - 3 ∧ 2 * p + 1 = (2 * 14 - 1) * q :=
  absurd hm (by decide)
private theorem exists_15 (hm : 15 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 15 - 3 ∧ 2 * p + 1 = (2 * 15 - 1) * q :=
  ⟨43, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hm : 16 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 16 - 3 ∧ 2 * p + 1 = (2 * 16 - 1) * q :=
  absurd hm (by decide)
private theorem exists_17 (hm : 17 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 17 - 3 ∧ 2 * p + 1 = (2 * 17 - 1) * q :=
  ⟨181, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hm : 18 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 18 - 3 ∧ 2 * p + 1 = (2 * 18 - 1) * q :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 19 - 3 ∧ 2 * p + 1 = (2 * 19 - 1) * q :=
  ⟨1091, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hm : 20 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 20 - 3 ∧ 2 * p + 1 = (2 * 20 - 1) * q :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 21 - 3 ∧ 2 * p + 1 = (2 * 21 - 1) * q :=
  ⟨61, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hm : 22 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 22 - 3 ∧ 2 * p + 1 = (2 * 22 - 1) * q :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 23 - 3 ∧ 2 * p + 1 = (2 * 23 - 1) * q :=
  ⟨67, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hm : 24 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 24 - 3 ∧ 2 * p + 1 = (2 * 24 - 1) * q :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 25 - 3 ∧ 2 * p + 1 = (2 * 25 - 1) * q :=
  ⟨73, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hm : 26 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 26 - 3 ∧ 2 * p + 1 = (2 * 26 - 1) * q :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 27 - 3 ∧ 2 * p + 1 = (2 * 27 - 1) * q :=
  ⟨79, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hm : 28 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 28 - 3 ∧ 2 * p + 1 = (2 * 28 - 1) * q :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 29 - 3 ∧ 2 * p + 1 = (2 * 29 - 1) * q :=
  ⟨199, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hm : 30 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 30 - 3 ∧ 2 * p + 1 = (2 * 30 - 1) * q :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 31 - 3 ∧ 2 * p + 1 = (2 * 31 - 1) * q :=
  ⟨701, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hm : 32 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 32 - 3 ∧ 2 * p + 1 = (2 * 32 - 1) * q :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 33 - 3 ∧ 2 * p + 1 = (2 * 33 - 1) * q :=
  ⟨97, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hm : 34 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 34 - 3 ∧ 2 * p + 1 = (2 * 34 - 1) * q :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 35 - 3 ∧ 2 * p + 1 = (2 * 35 - 1) * q :=
  ⟨103, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hm : 36 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 36 - 3 ∧ 2 * p + 1 = (2 * 36 - 1) * q :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 37 - 3 ∧ 2 * p + 1 = (2 * 37 - 1) * q :=
  ⟨109, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hm : 38 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 38 - 3 ∧ 2 * p + 1 = (2 * 38 - 1) * q :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 39 - 3 ∧ 2 * p + 1 = (2 * 39 - 1) * q :=
  ⟨269, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hm : 40 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 40 - 3 ∧ 2 * p + 1 = (2 * 40 - 1) * q :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 41 - 3 ∧ 2 * p + 1 = (2 * 41 - 1) * q :=
  ⟨283, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hm : 42 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 42 - 3 ∧ 2 * p + 1 = (2 * 42 - 1) * q :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 43 - 3 ∧ 2 * p + 1 = (2 * 43 - 1) * q :=
  ⟨127, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hm : 44 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 44 - 3 ∧ 2 * p + 1 = (2 * 44 - 1) * q :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 45 - 3 ∧ 2 * p + 1 = (2 * 45 - 1) * q :=
  ⟨311, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hm : 46 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 46 - 3 ∧ 2 * p + 1 = (2 * 46 - 1) * q :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 47 - 3 ∧ 2 * p + 1 = (2 * 47 - 1) * q :=
  ⟨139, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hm : 48 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 48 - 3 ∧ 2 * p + 1 = (2 * 48 - 1) * q :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 49 - 3 ∧ 2 * p + 1 = (2 * 49 - 1) * q :=
  ⟨2861, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hm : 50 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 50 - 3 ∧ 2 * p + 1 = (2 * 50 - 1) * q :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 51 - 3 ∧ 2 * p + 1 = (2 * 51 - 1) * q :=
  ⟨151, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hm : 52 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 52 - 3 ∧ 2 * p + 1 = (2 * 52 - 1) * q :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 53 - 3 ∧ 2 * p + 1 = (2 * 53 - 1) * q :=
  ⟨157, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hm : 54 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 54 - 3 ∧ 2 * p + 1 = (2 * 54 - 1) * q :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 55 - 3 ∧ 2 * p + 1 = (2 * 55 - 1) * q :=
  ⟨163, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hm : 56 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 56 - 3 ∧ 2 * p + 1 = (2 * 56 - 1) * q :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 57 - 3 ∧ 2 * p + 1 = (2 * 57 - 1) * q :=
  ⟨4463, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hm : 58 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 58 - 3 ∧ 2 * p + 1 = (2 * 58 - 1) * q :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 59 - 3 ∧ 2 * p + 1 = (2 * 59 - 1) * q :=
  ⟨409, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hm : 60 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 60 - 3 ∧ 2 * p + 1 = (2 * 60 - 1) * q :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 61 - 3 ∧ 2 * p + 1 = (2 * 61 - 1) * q :=
  ⟨181, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hm : 62 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 62 - 3 ∧ 2 * p + 1 = (2 * 62 - 1) * q :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 63 - 3 ∧ 2 * p + 1 = (2 * 63 - 1) * q :=
  ⟨1187, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hm : 64 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 64 - 3 ∧ 2 * p + 1 = (2 * 64 - 1) * q :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 65 - 3 ∧ 2 * p + 1 = (2 * 65 - 1) * q :=
  ⟨193, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hm : 66 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 66 - 3 ∧ 2 * p + 1 = (2 * 66 - 1) * q :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 67 - 3 ∧ 2 * p + 1 = (2 * 67 - 1) * q :=
  ⟨199, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hm : 68 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 68 - 3 ∧ 2 * p + 1 = (2 * 68 - 1) * q :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 69 - 3 ∧ 2 * p + 1 = (2 * 69 - 1) * q :=
  ⟨479, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hm : 70 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 70 - 3 ∧ 2 * p + 1 = (2 * 70 - 1) * q :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 71 - 3 ∧ 2 * p + 1 = (2 * 71 - 1) * q :=
  ⟨211, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hm : 72 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 72 - 3 ∧ 2 * p + 1 = (2 * 72 - 1) * q :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 73 - 3 ∧ 2 * p + 1 = (2 * 73 - 1) * q :=
  ⟨797, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hm : 74 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 74 - 3 ∧ 2 * p + 1 = (2 * 74 - 1) * q :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 75 - 3 ∧ 2 * p + 1 = (2 * 75 - 1) * q :=
  ⟨223, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hm : 76 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 76 - 3 ∧ 2 * p + 1 = (2 * 76 - 1) * q :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 77 - 3 ∧ 2 * p + 1 = (2 * 77 - 1) * q :=
  ⟨229, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hm : 78 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 78 - 3 ∧ 2 * p + 1 = (2 * 78 - 1) * q :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 79 - 3 ∧ 2 * p + 1 = (2 * 79 - 1) * q :=
  ⟨863, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hm : 80 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 80 - 3 ∧ 2 * p + 1 = (2 * 80 - 1) * q :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 81 - 3 ∧ 2 * p + 1 = (2 * 81 - 1) * q :=
  ⟨241, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hm : 82 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 82 - 3 ∧ 2 * p + 1 = (2 * 82 - 1) * q :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 83 - 3 ∧ 2 * p + 1 = (2 * 83 - 1) * q :=
  ⟨577, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hm : 84 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 84 - 3 ∧ 2 * p + 1 = (2 * 84 - 1) * q :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 85 - 3 ∧ 2 * p + 1 = (2 * 85 - 1) * q :=
  ⟨929, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hm : 86 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 86 - 3 ∧ 2 * p + 1 = (2 * 86 - 1) * q :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 87 - 3 ∧ 2 * p + 1 = (2 * 87 - 1) * q :=
  ⟨3719, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hm : 88 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 88 - 3 ∧ 2 * p + 1 = (2 * 88 - 1) * q :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 89 - 3 ∧ 2 * p + 1 = (2 * 89 - 1) * q :=
  ⟨619, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hm : 90 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 90 - 3 ∧ 2 * p + 1 = (2 * 90 - 1) * q :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 91 - 3 ∧ 2 * p + 1 = (2 * 91 - 1) * q :=
  ⟨271, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hm : 92 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 92 - 3 ∧ 2 * p + 1 = (2 * 92 - 1) * q :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 93 - 3 ∧ 2 * p + 1 = (2 * 93 - 1) * q :=
  ⟨277, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hm : 94 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 94 - 3 ∧ 2 * p + 1 = (2 * 94 - 1) * q :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 95 - 3 ∧ 2 * p + 1 = (2 * 95 - 1) * q :=
  ⟨283, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hm : 96 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 96 - 3 ∧ 2 * p + 1 = (2 * 96 - 1) * q :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 97 - 3 ∧ 2 * p + 1 = (2 * 97 - 1) * q :=
  ⟨1061, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hm : 98 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 98 - 3 ∧ 2 * p + 1 = (2 * 98 - 1) * q :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 99 - 3 ∧ 2 * p + 1 = (2 * 99 - 1) * q :=
  ⟨1871, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hm : 100 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 100 - 3 ∧ 2 * p + 1 = (2 * 100 - 1) * q :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 101 - 3 ∧ 2 * p + 1 = (2 * 101 - 1) * q :=
  ⟨2311, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hm : 102 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 102 - 3 ∧ 2 * p + 1 = (2 * 102 - 1) * q :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 103 - 3 ∧ 2 * p + 1 = (2 * 103 - 1) * q :=
  ⟨307, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hm : 104 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 104 - 3 ∧ 2 * p + 1 = (2 * 104 - 1) * q :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 105 - 3 ∧ 2 * p + 1 = (2 * 105 - 1) * q :=
  ⟨313, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hm : 106 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 106 - 3 ∧ 2 * p + 1 = (2 * 106 - 1) * q :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 107 - 3 ∧ 2 * p + 1 = (2 * 107 - 1) * q :=
  ⟨1171, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hm : 108 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 108 - 3 ∧ 2 * p + 1 = (2 * 108 - 1) * q :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 109 - 3 ∧ 2 * p + 1 = (2 * 109 - 1) * q :=
  ⟨1193, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hm : 110 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 110 - 3 ∧ 2 * p + 1 = (2 * 110 - 1) * q :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 111 - 3 ∧ 2 * p + 1 = (2 * 111 - 1) * q :=
  ⟨331, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hm : 112 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 112 - 3 ∧ 2 * p + 1 = (2 * 112 - 1) * q :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 113 - 3 ∧ 2 * p + 1 = (2 * 113 - 1) * q :=
  ⟨337, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hm : 114 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 114 - 3 ∧ 2 * p + 1 = (2 * 114 - 1) * q :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 115 - 3 ∧ 2 * p + 1 = (2 * 115 - 1) * q :=
  ⟨1259, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hm : 116 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 116 - 3 ∧ 2 * p + 1 = (2 * 116 - 1) * q :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 117 - 3 ∧ 2 * p + 1 = (2 * 117 - 1) * q :=
  ⟨349, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hm : 118 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 118 - 3 ∧ 2 * p + 1 = (2 * 118 - 1) * q :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 119 - 3 ∧ 2 * p + 1 = (2 * 119 - 1) * q :=
  ⟨829, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 120 - 3 ∧ 2 * p + 1 = (2 * 120 - 1) * q :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 121 - 3 ∧ 2 * p + 1 = (2 * 121 - 1) * q :=
  ⟨7109, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hm : 122 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 122 - 3 ∧ 2 * p + 1 = (2 * 122 - 1) * q :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 123 - 3 ∧ 2 * p + 1 = (2 * 123 - 1) * q :=
  ⟨367, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hm : 124 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 124 - 3 ∧ 2 * p + 1 = (2 * 124 - 1) * q :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 125 - 3 ∧ 2 * p + 1 = (2 * 125 - 1) * q :=
  ⟨373, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hm : 126 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 126 - 3 ∧ 2 * p + 1 = (2 * 126 - 1) * q :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 127 - 3 ∧ 2 * p + 1 = (2 * 127 - 1) * q :=
  ⟨379, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hm : 128 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 128 - 3 ∧ 2 * p + 1 = (2 * 128 - 1) * q :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 129 - 3 ∧ 2 * p + 1 = (2 * 129 - 1) * q :=
  ⟨2441, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hm : 130 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 130 - 3 ∧ 2 * p + 1 = (2 * 130 - 1) * q :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 131 - 3 ∧ 2 * p + 1 = (2 * 131 - 1) * q :=
  ⟨3001, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hm : 132 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 132 - 3 ∧ 2 * p + 1 = (2 * 132 - 1) * q :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 133 - 3 ∧ 2 * p + 1 = (2 * 133 - 1) * q :=
  ⟨397, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hm : 134 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 134 - 3 ∧ 2 * p + 1 = (2 * 134 - 1) * q :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 135 - 3 ∧ 2 * p + 1 = (2 * 135 - 1) * q :=
  ⟨941, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hm : 136 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 136 - 3 ∧ 2 * p + 1 = (2 * 136 - 1) * q :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 137 - 3 ∧ 2 * p + 1 = (2 * 137 - 1) * q :=
  ⟨409, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hm : 138 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 138 - 3 ∧ 2 * p + 1 = (2 * 138 - 1) * q :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 139 - 3 ∧ 2 * p + 1 = (2 * 139 - 1) * q :=
  ⟨1523, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hm : 140 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 140 - 3 ∧ 2 * p + 1 = (2 * 140 - 1) * q :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 141 - 3 ∧ 2 * p + 1 = (2 * 141 - 1) * q :=
  ⟨421, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hm : 142 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 142 - 3 ∧ 2 * p + 1 = (2 * 142 - 1) * q :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 143 - 3 ∧ 2 * p + 1 = (2 * 143 - 1) * q :=
  ⟨997, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hm : 144 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 144 - 3 ∧ 2 * p + 1 = (2 * 144 - 1) * q :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 145 - 3 ∧ 2 * p + 1 = (2 * 145 - 1) * q :=
  ⟨433, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hm : 146 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 146 - 3 ∧ 2 * p + 1 = (2 * 146 - 1) * q :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 147 - 3 ∧ 2 * p + 1 = (2 * 147 - 1) * q :=
  ⟨439, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hm : 148 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 148 - 3 ∧ 2 * p + 1 = (2 * 148 - 1) * q :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 149 - 3 ∧ 2 * p + 1 = (2 * 149 - 1) * q :=
  ⟨1039, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hm : 150 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 150 - 3 ∧ 2 * p + 1 = (2 * 150 - 1) * q :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * 151 - 3 ∧ 2 * p + 1 = (2 * 151 - 1) * q :=
  ⟨3461, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_2 hm
  · exact exists_3 hm
  · exact exists_4 hm
  · exact exists_5 hm
  · exact exists_6 hm
  · exact exists_7 hm
  · exact exists_8 hm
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
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_22 hm
  · exact exists_23 hm
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
  · exact exists_27 hm
  · exact exists_28 hm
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
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_42 hm
  · exact exists_43 hm
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
  · exact exists_47 hm
  · exact exists_48 hm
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
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_62 hm
  · exact exists_63 hm
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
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
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_82 hm
  · exact exists_83 hm
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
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
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_102 hm
  · exact exists_103 hm
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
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
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_122 hm
  · exact exists_123 hm
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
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
private theorem exists_block_142_151 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 151) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_142 hm
  · exact exists_143 hm
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 151) (hm : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22) hm
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) hm
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) hm
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) hm
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) hm
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) hm
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) hm
  exact exists_block_142_151 n h142 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1.H2 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 151 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a292084_R1_H2_R1
