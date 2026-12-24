import OMAReductions.R_oeis_a083339_R1_H2_R1
import Mathlib

/-
  Every k with 3 ≤ k ≤ 152: if k ≡ 5 mod 6 and k, 2k-3 are composite, 2k = q + r with primes q, r ≡ 5 mod 6.
  The leftover is every k > 152.
-/

namespace OMA.R_oeis_a083339_R1_H2_R1_H3_R1

private theorem exists_3 (hm : 3 % 6 = 5) (hk : ¬ Nat.Prime 3) (hk2 : ¬ (2 * 3 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 3 :=
  absurd hm (by decide)
private theorem exists_4 (hm : 4 % 6 = 5) (hk : ¬ Nat.Prime 4) (hk2 : ¬ (2 * 4 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 4 :=
  absurd hm (by decide)
private theorem exists_5 (hm : 5 % 6 = 5) (hk : ¬ Nat.Prime 5) (hk2 : ¬ (2 * 5 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 5 :=
  (hk (by norm_num)).elim
private theorem exists_6 (hm : 6 % 6 = 5) (hk : ¬ Nat.Prime 6) (hk2 : ¬ (2 * 6 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 6 :=
  absurd hm (by decide)
private theorem exists_7 (hm : 7 % 6 = 5) (hk : ¬ Nat.Prime 7) (hk2 : ¬ (2 * 7 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 7 :=
  absurd hm (by decide)
private theorem exists_8 (hm : 8 % 6 = 5) (hk : ¬ Nat.Prime 8) (hk2 : ¬ (2 * 8 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 8 :=
  absurd hm (by decide)
private theorem exists_9 (hm : 9 % 6 = 5) (hk : ¬ Nat.Prime 9) (hk2 : ¬ (2 * 9 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 9 :=
  absurd hm (by decide)
private theorem exists_10 (hm : 10 % 6 = 5) (hk : ¬ Nat.Prime 10) (hk2 : ¬ (2 * 10 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 10 :=
  absurd hm (by decide)
private theorem exists_11 (hm : 11 % 6 = 5) (hk : ¬ Nat.Prime 11) (hk2 : ¬ (2 * 11 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 11 :=
  (hk (by norm_num)).elim
private theorem exists_12 (hm : 12 % 6 = 5) (hk : ¬ Nat.Prime 12) (hk2 : ¬ (2 * 12 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 12 :=
  absurd hm (by decide)
private theorem exists_13 (hm : 13 % 6 = 5) (hk : ¬ Nat.Prime 13) (hk2 : ¬ (2 * 13 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 13 :=
  absurd hm (by decide)
private theorem exists_14 (hm : 14 % 6 = 5) (hk : ¬ Nat.Prime 14) (hk2 : ¬ (2 * 14 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 14 :=
  absurd hm (by decide)
private theorem exists_15 (hm : 15 % 6 = 5) (hk : ¬ Nat.Prime 15) (hk2 : ¬ (2 * 15 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 15 :=
  absurd hm (by decide)
private theorem exists_16 (hm : 16 % 6 = 5) (hk : ¬ Nat.Prime 16) (hk2 : ¬ (2 * 16 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 16 :=
  absurd hm (by decide)
private theorem exists_17 (hm : 17 % 6 = 5) (hk : ¬ Nat.Prime 17) (hk2 : ¬ (2 * 17 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 17 :=
  (hk (by norm_num)).elim
private theorem exists_18 (hm : 18 % 6 = 5) (hk : ¬ Nat.Prime 18) (hk2 : ¬ (2 * 18 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 18 :=
  absurd hm (by decide)
private theorem exists_19 (hm : 19 % 6 = 5) (hk : ¬ Nat.Prime 19) (hk2 : ¬ (2 * 19 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 19 :=
  absurd hm (by decide)
private theorem exists_20 (hm : 20 % 6 = 5) (hk : ¬ Nat.Prime 20) (hk2 : ¬ (2 * 20 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 20 :=
  absurd hm (by decide)
private theorem exists_21 (hm : 21 % 6 = 5) (hk : ¬ Nat.Prime 21) (hk2 : ¬ (2 * 21 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 21 :=
  absurd hm (by decide)
private theorem exists_22 (hm : 22 % 6 = 5) (hk : ¬ Nat.Prime 22) (hk2 : ¬ (2 * 22 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 22 :=
  absurd hm (by decide)
private theorem exists_23 (hm : 23 % 6 = 5) (hk : ¬ Nat.Prime 23) (hk2 : ¬ (2 * 23 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 23 :=
  (hk (by norm_num)).elim
private theorem exists_24 (hm : 24 % 6 = 5) (hk : ¬ Nat.Prime 24) (hk2 : ¬ (2 * 24 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 24 :=
  absurd hm (by decide)
private theorem exists_25 (hm : 25 % 6 = 5) (hk : ¬ Nat.Prime 25) (hk2 : ¬ (2 * 25 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 25 :=
  absurd hm (by decide)
private theorem exists_26 (hm : 26 % 6 = 5) (hk : ¬ Nat.Prime 26) (hk2 : ¬ (2 * 26 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 26 :=
  absurd hm (by decide)
private theorem exists_27 (hm : 27 % 6 = 5) (hk : ¬ Nat.Prime 27) (hk2 : ¬ (2 * 27 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 27 :=
  absurd hm (by decide)
private theorem exists_28 (hm : 28 % 6 = 5) (hk : ¬ Nat.Prime 28) (hk2 : ¬ (2 * 28 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 28 :=
  absurd hm (by decide)
private theorem exists_29 (hm : 29 % 6 = 5) (hk : ¬ Nat.Prime 29) (hk2 : ¬ (2 * 29 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 29 :=
  (hk (by norm_num)).elim
private theorem exists_30 (hm : 30 % 6 = 5) (hk : ¬ Nat.Prime 30) (hk2 : ¬ (2 * 30 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 30 :=
  absurd hm (by decide)
private theorem exists_31 (hm : 31 % 6 = 5) (hk : ¬ Nat.Prime 31) (hk2 : ¬ (2 * 31 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 31 :=
  absurd hm (by decide)
private theorem exists_32 (hm : 32 % 6 = 5) (hk : ¬ Nat.Prime 32) (hk2 : ¬ (2 * 32 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 32 :=
  absurd hm (by decide)
private theorem exists_33 (hm : 33 % 6 = 5) (hk : ¬ Nat.Prime 33) (hk2 : ¬ (2 * 33 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 33 :=
  absurd hm (by decide)
private theorem exists_34 (hm : 34 % 6 = 5) (hk : ¬ Nat.Prime 34) (hk2 : ¬ (2 * 34 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 34 :=
  absurd hm (by decide)
private theorem exists_35 (hm : 35 % 6 = 5) (hk : ¬ Nat.Prime 35) (hk2 : ¬ (2 * 35 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 35 :=
  (hk2 (by norm_num)).elim
private theorem exists_36 (hm : 36 % 6 = 5) (hk : ¬ Nat.Prime 36) (hk2 : ¬ (2 * 36 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 36 :=
  absurd hm (by decide)
private theorem exists_37 (hm : 37 % 6 = 5) (hk : ¬ Nat.Prime 37) (hk2 : ¬ (2 * 37 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 37 :=
  absurd hm (by decide)
private theorem exists_38 (hm : 38 % 6 = 5) (hk : ¬ Nat.Prime 38) (hk2 : ¬ (2 * 38 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 38 :=
  absurd hm (by decide)
private theorem exists_39 (hm : 39 % 6 = 5) (hk : ¬ Nat.Prime 39) (hk2 : ¬ (2 * 39 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 39 :=
  absurd hm (by decide)
private theorem exists_40 (hm : 40 % 6 = 5) (hk : ¬ Nat.Prime 40) (hk2 : ¬ (2 * 40 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 40 :=
  absurd hm (by decide)
private theorem exists_41 (hm : 41 % 6 = 5) (hk : ¬ Nat.Prime 41) (hk2 : ¬ (2 * 41 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 41 :=
  (hk (by norm_num)).elim
private theorem exists_42 (hm : 42 % 6 = 5) (hk : ¬ Nat.Prime 42) (hk2 : ¬ (2 * 42 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 42 :=
  absurd hm (by decide)
private theorem exists_43 (hm : 43 % 6 = 5) (hk : ¬ Nat.Prime 43) (hk2 : ¬ (2 * 43 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 43 :=
  absurd hm (by decide)
private theorem exists_44 (hm : 44 % 6 = 5) (hk : ¬ Nat.Prime 44) (hk2 : ¬ (2 * 44 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 44 :=
  absurd hm (by decide)
private theorem exists_45 (hm : 45 % 6 = 5) (hk : ¬ Nat.Prime 45) (hk2 : ¬ (2 * 45 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 45 :=
  absurd hm (by decide)
private theorem exists_46 (hm : 46 % 6 = 5) (hk : ¬ Nat.Prime 46) (hk2 : ¬ (2 * 46 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 46 :=
  absurd hm (by decide)
private theorem exists_47 (hm : 47 % 6 = 5) (hk : ¬ Nat.Prime 47) (hk2 : ¬ (2 * 47 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 47 :=
  (hk (by norm_num)).elim
private theorem exists_48 (hm : 48 % 6 = 5) (hk : ¬ Nat.Prime 48) (hk2 : ¬ (2 * 48 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 48 :=
  absurd hm (by decide)
private theorem exists_49 (hm : 49 % 6 = 5) (hk : ¬ Nat.Prime 49) (hk2 : ¬ (2 * 49 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 49 :=
  absurd hm (by decide)
private theorem exists_50 (hm : 50 % 6 = 5) (hk : ¬ Nat.Prime 50) (hk2 : ¬ (2 * 50 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 50 :=
  absurd hm (by decide)
private theorem exists_51 (hm : 51 % 6 = 5) (hk : ¬ Nat.Prime 51) (hk2 : ¬ (2 * 51 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 51 :=
  absurd hm (by decide)
private theorem exists_52 (hm : 52 % 6 = 5) (hk : ¬ Nat.Prime 52) (hk2 : ¬ (2 * 52 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 52 :=
  absurd hm (by decide)
private theorem exists_53 (hm : 53 % 6 = 5) (hk : ¬ Nat.Prime 53) (hk2 : ¬ (2 * 53 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 53 :=
  (hk (by norm_num)).elim
private theorem exists_54 (hm : 54 % 6 = 5) (hk : ¬ Nat.Prime 54) (hk2 : ¬ (2 * 54 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 54 :=
  absurd hm (by decide)
private theorem exists_55 (hm : 55 % 6 = 5) (hk : ¬ Nat.Prime 55) (hk2 : ¬ (2 * 55 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 55 :=
  absurd hm (by decide)
private theorem exists_56 (hm : 56 % 6 = 5) (hk : ¬ Nat.Prime 56) (hk2 : ¬ (2 * 56 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 56 :=
  absurd hm (by decide)
private theorem exists_57 (hm : 57 % 6 = 5) (hk : ¬ Nat.Prime 57) (hk2 : ¬ (2 * 57 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 57 :=
  absurd hm (by decide)
private theorem exists_58 (hm : 58 % 6 = 5) (hk : ¬ Nat.Prime 58) (hk2 : ¬ (2 * 58 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 58 :=
  absurd hm (by decide)
private theorem exists_59 (hm : 59 % 6 = 5) (hk : ¬ Nat.Prime 59) (hk2 : ¬ (2 * 59 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 59 :=
  (hk (by norm_num)).elim
private theorem exists_60 (hm : 60 % 6 = 5) (hk : ¬ Nat.Prime 60) (hk2 : ¬ (2 * 60 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 60 :=
  absurd hm (by decide)
private theorem exists_61 (hm : 61 % 6 = 5) (hk : ¬ Nat.Prime 61) (hk2 : ¬ (2 * 61 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 61 :=
  absurd hm (by decide)
private theorem exists_62 (hm : 62 % 6 = 5) (hk : ¬ Nat.Prime 62) (hk2 : ¬ (2 * 62 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 62 :=
  absurd hm (by decide)
private theorem exists_63 (hm : 63 % 6 = 5) (hk : ¬ Nat.Prime 63) (hk2 : ¬ (2 * 63 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 63 :=
  absurd hm (by decide)
private theorem exists_64 (hm : 64 % 6 = 5) (hk : ¬ Nat.Prime 64) (hk2 : ¬ (2 * 64 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 64 :=
  absurd hm (by decide)
private theorem exists_65 (hm : 65 % 6 = 5) (hk : ¬ Nat.Prime 65) (hk2 : ¬ (2 * 65 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 65 :=
  (hk2 (by norm_num)).elim
private theorem exists_66 (hm : 66 % 6 = 5) (hk : ¬ Nat.Prime 66) (hk2 : ¬ (2 * 66 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 66 :=
  absurd hm (by decide)
private theorem exists_67 (hm : 67 % 6 = 5) (hk : ¬ Nat.Prime 67) (hk2 : ¬ (2 * 67 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 67 :=
  absurd hm (by decide)
private theorem exists_68 (hm : 68 % 6 = 5) (hk : ¬ Nat.Prime 68) (hk2 : ¬ (2 * 68 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 68 :=
  absurd hm (by decide)
private theorem exists_69 (hm : 69 % 6 = 5) (hk : ¬ Nat.Prime 69) (hk2 : ¬ (2 * 69 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 69 :=
  absurd hm (by decide)
private theorem exists_70 (hm : 70 % 6 = 5) (hk : ¬ Nat.Prime 70) (hk2 : ¬ (2 * 70 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 70 :=
  absurd hm (by decide)
private theorem exists_71 (hm : 71 % 6 = 5) (hk : ¬ Nat.Prime 71) (hk2 : ¬ (2 * 71 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 71 :=
  (hk (by norm_num)).elim
private theorem exists_72 (hm : 72 % 6 = 5) (hk : ¬ Nat.Prime 72) (hk2 : ¬ (2 * 72 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 72 :=
  absurd hm (by decide)
private theorem exists_73 (hm : 73 % 6 = 5) (hk : ¬ Nat.Prime 73) (hk2 : ¬ (2 * 73 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 73 :=
  absurd hm (by decide)
private theorem exists_74 (hm : 74 % 6 = 5) (hk : ¬ Nat.Prime 74) (hk2 : ¬ (2 * 74 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 74 :=
  absurd hm (by decide)
private theorem exists_75 (hm : 75 % 6 = 5) (hk : ¬ Nat.Prime 75) (hk2 : ¬ (2 * 75 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 75 :=
  absurd hm (by decide)
private theorem exists_76 (hm : 76 % 6 = 5) (hk : ¬ Nat.Prime 76) (hk2 : ¬ (2 * 76 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 76 :=
  absurd hm (by decide)
private theorem exists_77 (hm : 77 % 6 = 5) (hk : ¬ Nat.Prime 77) (hk2 : ¬ (2 * 77 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 77 :=
  (hk2 (by norm_num)).elim
private theorem exists_78 (hm : 78 % 6 = 5) (hk : ¬ Nat.Prime 78) (hk2 : ¬ (2 * 78 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 78 :=
  absurd hm (by decide)
private theorem exists_79 (hm : 79 % 6 = 5) (hk : ¬ Nat.Prime 79) (hk2 : ¬ (2 * 79 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 79 :=
  absurd hm (by decide)
private theorem exists_80 (hm : 80 % 6 = 5) (hk : ¬ Nat.Prime 80) (hk2 : ¬ (2 * 80 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 80 :=
  absurd hm (by decide)
private theorem exists_81 (hm : 81 % 6 = 5) (hk : ¬ Nat.Prime 81) (hk2 : ¬ (2 * 81 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 81 :=
  absurd hm (by decide)
private theorem exists_82 (hm : 82 % 6 = 5) (hk : ¬ Nat.Prime 82) (hk2 : ¬ (2 * 82 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 82 :=
  absurd hm (by decide)
private theorem exists_83 (hm : 83 % 6 = 5) (hk : ¬ Nat.Prime 83) (hk2 : ¬ (2 * 83 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 83 :=
  (hk (by norm_num)).elim
private theorem exists_84 (hm : 84 % 6 = 5) (hk : ¬ Nat.Prime 84) (hk2 : ¬ (2 * 84 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 84 :=
  absurd hm (by decide)
private theorem exists_85 (hm : 85 % 6 = 5) (hk : ¬ Nat.Prime 85) (hk2 : ¬ (2 * 85 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 85 :=
  absurd hm (by decide)
private theorem exists_86 (hm : 86 % 6 = 5) (hk : ¬ Nat.Prime 86) (hk2 : ¬ (2 * 86 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 86 :=
  absurd hm (by decide)
private theorem exists_87 (hm : 87 % 6 = 5) (hk : ¬ Nat.Prime 87) (hk2 : ¬ (2 * 87 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 87 :=
  absurd hm (by decide)
private theorem exists_88 (hm : 88 % 6 = 5) (hk : ¬ Nat.Prime 88) (hk2 : ¬ (2 * 88 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 88 :=
  absurd hm (by decide)
private theorem exists_89 (hm : 89 % 6 = 5) (hk : ¬ Nat.Prime 89) (hk2 : ¬ (2 * 89 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 89 :=
  (hk (by norm_num)).elim
private theorem exists_90 (hm : 90 % 6 = 5) (hk : ¬ Nat.Prime 90) (hk2 : ¬ (2 * 90 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 90 :=
  absurd hm (by decide)
private theorem exists_91 (hm : 91 % 6 = 5) (hk : ¬ Nat.Prime 91) (hk2 : ¬ (2 * 91 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 91 :=
  absurd hm (by decide)
private theorem exists_92 (hm : 92 % 6 = 5) (hk : ¬ Nat.Prime 92) (hk2 : ¬ (2 * 92 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 92 :=
  absurd hm (by decide)
private theorem exists_93 (hm : 93 % 6 = 5) (hk : ¬ Nat.Prime 93) (hk2 : ¬ (2 * 93 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 93 :=
  absurd hm (by decide)
private theorem exists_94 (hm : 94 % 6 = 5) (hk : ¬ Nat.Prime 94) (hk2 : ¬ (2 * 94 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 94 :=
  absurd hm (by decide)
private theorem exists_95 (hm : 95 % 6 = 5) (hk : ¬ Nat.Prime 95) (hk2 : ¬ (2 * 95 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 95 :=
  ⟨11, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hm : 96 % 6 = 5) (hk : ¬ Nat.Prime 96) (hk2 : ¬ (2 * 96 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 96 :=
  absurd hm (by decide)
private theorem exists_97 (hm : 97 % 6 = 5) (hk : ¬ Nat.Prime 97) (hk2 : ¬ (2 * 97 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 97 :=
  absurd hm (by decide)
private theorem exists_98 (hm : 98 % 6 = 5) (hk : ¬ Nat.Prime 98) (hk2 : ¬ (2 * 98 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 98 :=
  absurd hm (by decide)
private theorem exists_99 (hm : 99 % 6 = 5) (hk : ¬ Nat.Prime 99) (hk2 : ¬ (2 * 99 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 99 :=
  absurd hm (by decide)
private theorem exists_100 (hm : 100 % 6 = 5) (hk : ¬ Nat.Prime 100) (hk2 : ¬ (2 * 100 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 100 :=
  absurd hm (by decide)
private theorem exists_101 (hm : 101 % 6 = 5) (hk : ¬ Nat.Prime 101) (hk2 : ¬ (2 * 101 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 101 :=
  (hk (by norm_num)).elim
private theorem exists_102 (hm : 102 % 6 = 5) (hk : ¬ Nat.Prime 102) (hk2 : ¬ (2 * 102 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 102 :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 6 = 5) (hk : ¬ Nat.Prime 103) (hk2 : ¬ (2 * 103 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 103 :=
  absurd hm (by decide)
private theorem exists_104 (hm : 104 % 6 = 5) (hk : ¬ Nat.Prime 104) (hk2 : ¬ (2 * 104 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 104 :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 6 = 5) (hk : ¬ Nat.Prime 105) (hk2 : ¬ (2 * 105 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 105 :=
  absurd hm (by decide)
private theorem exists_106 (hm : 106 % 6 = 5) (hk : ¬ Nat.Prime 106) (hk2 : ¬ (2 * 106 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 106 :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 6 = 5) (hk : ¬ Nat.Prime 107) (hk2 : ¬ (2 * 107 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 107 :=
  (hk (by norm_num)).elim
private theorem exists_108 (hm : 108 % 6 = 5) (hk : ¬ Nat.Prime 108) (hk2 : ¬ (2 * 108 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 108 :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 6 = 5) (hk : ¬ Nat.Prime 109) (hk2 : ¬ (2 * 109 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 109 :=
  absurd hm (by decide)
private theorem exists_110 (hm : 110 % 6 = 5) (hk : ¬ Nat.Prime 110) (hk2 : ¬ (2 * 110 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 110 :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 6 = 5) (hk : ¬ Nat.Prime 111) (hk2 : ¬ (2 * 111 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 111 :=
  absurd hm (by decide)
private theorem exists_112 (hm : 112 % 6 = 5) (hk : ¬ Nat.Prime 112) (hk2 : ¬ (2 * 112 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 112 :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 6 = 5) (hk : ¬ Nat.Prime 113) (hk2 : ¬ (2 * 113 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 113 :=
  (hk (by norm_num)).elim
private theorem exists_114 (hm : 114 % 6 = 5) (hk : ¬ Nat.Prime 114) (hk2 : ¬ (2 * 114 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 114 :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 6 = 5) (hk : ¬ Nat.Prime 115) (hk2 : ¬ (2 * 115 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 115 :=
  absurd hm (by decide)
private theorem exists_116 (hm : 116 % 6 = 5) (hk : ¬ Nat.Prime 116) (hk2 : ¬ (2 * 116 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 116 :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 6 = 5) (hk : ¬ Nat.Prime 117) (hk2 : ¬ (2 * 117 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 117 :=
  absurd hm (by decide)
private theorem exists_118 (hm : 118 % 6 = 5) (hk : ¬ Nat.Prime 118) (hk2 : ¬ (2 * 118 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 118 :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 6 = 5) (hk : ¬ Nat.Prime 119) (hk2 : ¬ (2 * 119 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 119 :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 6 = 5) (hk : ¬ Nat.Prime 120) (hk2 : ¬ (2 * 120 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 120 :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 6 = 5) (hk : ¬ Nat.Prime 121) (hk2 : ¬ (2 * 121 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 121 :=
  absurd hm (by decide)
private theorem exists_122 (hm : 122 % 6 = 5) (hk : ¬ Nat.Prime 122) (hk2 : ¬ (2 * 122 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 122 :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 6 = 5) (hk : ¬ Nat.Prime 123) (hk2 : ¬ (2 * 123 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 123 :=
  absurd hm (by decide)
private theorem exists_124 (hm : 124 % 6 = 5) (hk : ¬ Nat.Prime 124) (hk2 : ¬ (2 * 124 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 124 :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 6 = 5) (hk : ¬ Nat.Prime 125) (hk2 : ¬ (2 * 125 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 125 :=
  ⟨11, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hm : 126 % 6 = 5) (hk : ¬ Nat.Prime 126) (hk2 : ¬ (2 * 126 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 126 :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 6 = 5) (hk : ¬ Nat.Prime 127) (hk2 : ¬ (2 * 127 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 127 :=
  absurd hm (by decide)
private theorem exists_128 (hm : 128 % 6 = 5) (hk : ¬ Nat.Prime 128) (hk2 : ¬ (2 * 128 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 128 :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 6 = 5) (hk : ¬ Nat.Prime 129) (hk2 : ¬ (2 * 129 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 129 :=
  absurd hm (by decide)
private theorem exists_130 (hm : 130 % 6 = 5) (hk : ¬ Nat.Prime 130) (hk2 : ¬ (2 * 130 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 130 :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 6 = 5) (hk : ¬ Nat.Prime 131) (hk2 : ¬ (2 * 131 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 131 :=
  (hk (by norm_num)).elim
private theorem exists_132 (hm : 132 % 6 = 5) (hk : ¬ Nat.Prime 132) (hk2 : ¬ (2 * 132 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 132 :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 6 = 5) (hk : ¬ Nat.Prime 133) (hk2 : ¬ (2 * 133 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 133 :=
  absurd hm (by decide)
private theorem exists_134 (hm : 134 % 6 = 5) (hk : ¬ Nat.Prime 134) (hk2 : ¬ (2 * 134 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 134 :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 6 = 5) (hk : ¬ Nat.Prime 135) (hk2 : ¬ (2 * 135 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 135 :=
  absurd hm (by decide)
private theorem exists_136 (hm : 136 % 6 = 5) (hk : ¬ Nat.Prime 136) (hk2 : ¬ (2 * 136 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 136 :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 6 = 5) (hk : ¬ Nat.Prime 137) (hk2 : ¬ (2 * 137 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 137 :=
  (hk (by norm_num)).elim
private theorem exists_138 (hm : 138 % 6 = 5) (hk : ¬ Nat.Prime 138) (hk2 : ¬ (2 * 138 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 138 :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 6 = 5) (hk : ¬ Nat.Prime 139) (hk2 : ¬ (2 * 139 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 139 :=
  absurd hm (by decide)
private theorem exists_140 (hm : 140 % 6 = 5) (hk : ¬ Nat.Prime 140) (hk2 : ¬ (2 * 140 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 140 :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 6 = 5) (hk : ¬ Nat.Prime 141) (hk2 : ¬ (2 * 141 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 141 :=
  absurd hm (by decide)
private theorem exists_142 (hm : 142 % 6 = 5) (hk : ¬ Nat.Prime 142) (hk2 : ¬ (2 * 142 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 142 :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 6 = 5) (hk : ¬ Nat.Prime 143) (hk2 : ¬ (2 * 143 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 143 :=
  (hk2 (by norm_num)).elim
private theorem exists_144 (hm : 144 % 6 = 5) (hk : ¬ Nat.Prime 144) (hk2 : ¬ (2 * 144 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 144 :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 6 = 5) (hk : ¬ Nat.Prime 145) (hk2 : ¬ (2 * 145 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 145 :=
  absurd hm (by decide)
private theorem exists_146 (hm : 146 % 6 = 5) (hk : ¬ Nat.Prime 146) (hk2 : ¬ (2 * 146 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 146 :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 6 = 5) (hk : ¬ Nat.Prime 147) (hk2 : ¬ (2 * 147 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 147 :=
  absurd hm (by decide)
private theorem exists_148 (hm : 148 % 6 = 5) (hk : ¬ Nat.Prime 148) (hk2 : ¬ (2 * 148 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 148 :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 6 = 5) (hk : ¬ Nat.Prime 149) (hk2 : ¬ (2 * 149 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 149 :=
  (hk (by norm_num)).elim
private theorem exists_150 (hm : 150 % 6 = 5) (hk : ¬ Nat.Prime 150) (hk2 : ¬ (2 * 150 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 150 :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 6 = 5) (hk : ¬ Nat.Prime 151) (hk2 : ¬ (2 * 151 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 151 :=
  absurd hm (by decide)
private theorem exists_152 (hm : 152 % 6 = 5) (hk : ¬ Nat.Prime 152) (hk2 : ¬ (2 * 152 - 3).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * 152 :=
  absurd hm (by decide)
private theorem exists_block_3_22 (k : ℕ) (hlo : 3 ≤ k) (hhi : k ≤ 22) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_3 hm hk hk2
  · exact exists_4 hm hk hk2
  · exact exists_5 hm hk hk2
  · exact exists_6 hm hk hk2
  · exact exists_7 hm hk hk2
  · exact exists_8 hm hk hk2
  · exact exists_9 hm hk hk2
  · exact exists_10 hm hk hk2
  · exact exists_11 hm hk hk2
  · exact exists_12 hm hk hk2
  · exact exists_13 hm hk hk2
  · exact exists_14 hm hk hk2
  · exact exists_15 hm hk hk2
  · exact exists_16 hm hk hk2
  · exact exists_17 hm hk hk2
  · exact exists_18 hm hk hk2
  · exact exists_19 hm hk hk2
  · exact exists_20 hm hk hk2
  · exact exists_21 hm hk hk2
  · exact exists_22 hm hk hk2
private theorem exists_block_23_42 (k : ℕ) (hlo : 23 ≤ k) (hhi : k ≤ 42) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_23 hm hk hk2
  · exact exists_24 hm hk hk2
  · exact exists_25 hm hk hk2
  · exact exists_26 hm hk hk2
  · exact exists_27 hm hk hk2
  · exact exists_28 hm hk hk2
  · exact exists_29 hm hk hk2
  · exact exists_30 hm hk hk2
  · exact exists_31 hm hk hk2
  · exact exists_32 hm hk hk2
  · exact exists_33 hm hk hk2
  · exact exists_34 hm hk hk2
  · exact exists_35 hm hk hk2
  · exact exists_36 hm hk hk2
  · exact exists_37 hm hk hk2
  · exact exists_38 hm hk hk2
  · exact exists_39 hm hk hk2
  · exact exists_40 hm hk hk2
  · exact exists_41 hm hk hk2
  · exact exists_42 hm hk hk2
private theorem exists_block_43_62 (k : ℕ) (hlo : 43 ≤ k) (hhi : k ≤ 62) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_43 hm hk hk2
  · exact exists_44 hm hk hk2
  · exact exists_45 hm hk hk2
  · exact exists_46 hm hk hk2
  · exact exists_47 hm hk hk2
  · exact exists_48 hm hk hk2
  · exact exists_49 hm hk hk2
  · exact exists_50 hm hk hk2
  · exact exists_51 hm hk hk2
  · exact exists_52 hm hk hk2
  · exact exists_53 hm hk hk2
  · exact exists_54 hm hk hk2
  · exact exists_55 hm hk hk2
  · exact exists_56 hm hk hk2
  · exact exists_57 hm hk hk2
  · exact exists_58 hm hk hk2
  · exact exists_59 hm hk hk2
  · exact exists_60 hm hk hk2
  · exact exists_61 hm hk hk2
  · exact exists_62 hm hk hk2
private theorem exists_block_63_82 (k : ℕ) (hlo : 63 ≤ k) (hhi : k ≤ 82) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_63 hm hk hk2
  · exact exists_64 hm hk hk2
  · exact exists_65 hm hk hk2
  · exact exists_66 hm hk hk2
  · exact exists_67 hm hk hk2
  · exact exists_68 hm hk hk2
  · exact exists_69 hm hk hk2
  · exact exists_70 hm hk hk2
  · exact exists_71 hm hk hk2
  · exact exists_72 hm hk hk2
  · exact exists_73 hm hk hk2
  · exact exists_74 hm hk hk2
  · exact exists_75 hm hk hk2
  · exact exists_76 hm hk hk2
  · exact exists_77 hm hk hk2
  · exact exists_78 hm hk hk2
  · exact exists_79 hm hk hk2
  · exact exists_80 hm hk hk2
  · exact exists_81 hm hk hk2
  · exact exists_82 hm hk hk2
private theorem exists_block_83_102 (k : ℕ) (hlo : 83 ≤ k) (hhi : k ≤ 102) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_83 hm hk hk2
  · exact exists_84 hm hk hk2
  · exact exists_85 hm hk hk2
  · exact exists_86 hm hk hk2
  · exact exists_87 hm hk hk2
  · exact exists_88 hm hk hk2
  · exact exists_89 hm hk hk2
  · exact exists_90 hm hk hk2
  · exact exists_91 hm hk hk2
  · exact exists_92 hm hk hk2
  · exact exists_93 hm hk hk2
  · exact exists_94 hm hk hk2
  · exact exists_95 hm hk hk2
  · exact exists_96 hm hk hk2
  · exact exists_97 hm hk hk2
  · exact exists_98 hm hk hk2
  · exact exists_99 hm hk hk2
  · exact exists_100 hm hk hk2
  · exact exists_101 hm hk hk2
  · exact exists_102 hm hk hk2
private theorem exists_block_103_122 (k : ℕ) (hlo : 103 ≤ k) (hhi : k ≤ 122) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_103 hm hk hk2
  · exact exists_104 hm hk hk2
  · exact exists_105 hm hk hk2
  · exact exists_106 hm hk hk2
  · exact exists_107 hm hk hk2
  · exact exists_108 hm hk hk2
  · exact exists_109 hm hk hk2
  · exact exists_110 hm hk hk2
  · exact exists_111 hm hk hk2
  · exact exists_112 hm hk hk2
  · exact exists_113 hm hk hk2
  · exact exists_114 hm hk hk2
  · exact exists_115 hm hk hk2
  · exact exists_116 hm hk hk2
  · exact exists_117 hm hk hk2
  · exact exists_118 hm hk hk2
  · exact exists_119 hm hk hk2
  · exact exists_120 hm hk hk2
  · exact exists_121 hm hk hk2
  · exact exists_122 hm hk hk2
private theorem exists_block_123_142 (k : ℕ) (hlo : 123 ≤ k) (hhi : k ≤ 142) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_123 hm hk hk2
  · exact exists_124 hm hk hk2
  · exact exists_125 hm hk hk2
  · exact exists_126 hm hk hk2
  · exact exists_127 hm hk hk2
  · exact exists_128 hm hk hk2
  · exact exists_129 hm hk hk2
  · exact exists_130 hm hk hk2
  · exact exists_131 hm hk hk2
  · exact exists_132 hm hk hk2
  · exact exists_133 hm hk hk2
  · exact exists_134 hm hk hk2
  · exact exists_135 hm hk hk2
  · exact exists_136 hm hk hk2
  · exact exists_137 hm hk hk2
  · exact exists_138 hm hk hk2
  · exact exists_139 hm hk hk2
  · exact exists_140 hm hk hk2
  · exact exists_141 hm hk hk2
  · exact exists_142 hm hk hk2
private theorem exists_block_143_152 (k : ℕ) (hlo : 143 ≤ k) (hhi : k ≤ 152) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  interval_cases k
  · exact exists_143 hm hk hk2
  · exact exists_144 hm hk hk2
  · exact exists_145 hm hk hk2
  · exact exists_146 hm hk hk2
  · exact exists_147 hm hk hk2
  · exact exists_148 hm hk hk2
  · exact exists_149 hm hk hk2
  · exact exists_150 hm hk hk2
  · exact exists_151 hm hk hk2
  · exact exists_152 hm hk hk2

private theorem exists_of_range (k : ℕ) (hn : 2 < k) (hN : k ≤ 152) (hm : k % 6 = 5) (hk : ¬ k.Prime) (hk2 : ¬ (2 * k - 3).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k := by
  rcases Nat.lt_or_ge k 23 with h23 | h23
  · exact exists_block_3_22 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h23) hm hk hk2
  rcases Nat.lt_or_ge k 43 with h43 | h43
  · exact exists_block_23_42 k h23 (Nat.lt_succ_iff.mp h43) hm hk hk2
  rcases Nat.lt_or_ge k 63 with h63 | h63
  · exact exists_block_43_62 k h43 (Nat.lt_succ_iff.mp h63) hm hk hk2
  rcases Nat.lt_or_ge k 83 with h83 | h83
  · exact exists_block_63_82 k h63 (Nat.lt_succ_iff.mp h83) hm hk hk2
  rcases Nat.lt_or_ge k 103 with h103 | h103
  · exact exists_block_83_102 k h83 (Nat.lt_succ_iff.mp h103) hm hk hk2
  rcases Nat.lt_or_ge k 123 with h123 | h123
  · exact exists_block_103_122 k h103 (Nat.lt_succ_iff.mp h123) hm hk hk2
  rcases Nat.lt_or_ge k 143 with h143 | h143
  · exact exists_block_123_142 k h123 (Nat.lt_succ_iff.mp h143) hm hk hk2
  exact exists_block_143_152 k h143 hN hm hk hk2

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 152 → k % 6 = 5 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 152 < k → k % 6 = 5 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hn hN hm hk hk2
  exact exists_of_range k hn hN hm hk hk2

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1.H3 := by
  intro h1 h2 k hl hm hk hk2
  rcases Nat.lt_or_ge 152 k with h | h
  · exact h2 k h hm hk hk2
  · exact h1 k hl h hm hk hk2

end OMA.R_oeis_a083339_R1_H2_R1_H3_R1
