import OMAReductions.R_oeis_a258802_R1
import Mathlib

/-
  Explicit base-swap witnesses for primes p ≡ 1 (mod 4) with 7 ≤ p ≤ 400 of H1 of oeis-a258802.R1.
  The leftover is the same statement for primes p > 400.
-/

namespace OMA.R_oeis_a258802_R1_H1_R1

private theorem exists_7 (hp : Nat.Prime 7) (hm : 7 % 4 = 1) (h1 : ¬ (2 * 7 - 3).Prime) (h2 : ¬ (3 * 7 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 7 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_8 (hp : Nat.Prime 8) (hm : 8 % 4 = 1) (h1 : ¬ (2 * 8 - 3).Prime) (h2 : ¬ (3 * 8 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 8 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_9 (hp : Nat.Prime 9) (hm : 9 % 4 = 1) (h1 : ¬ (2 * 9 - 3).Prime) (h2 : ¬ (3 * 9 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 9 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_10 (hp : Nat.Prime 10) (hm : 10 % 4 = 1) (h1 : ¬ (2 * 10 - 3).Prime) (h2 : ¬ (3 * 10 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 10 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_11 (hp : Nat.Prime 11) (hm : 11 % 4 = 1) (h1 : ¬ (2 * 11 - 3).Prime) (h2 : ¬ (3 * 11 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 11 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_12 (hp : Nat.Prime 12) (hm : 12 % 4 = 1) (h1 : ¬ (2 * 12 - 3).Prime) (h2 : ¬ (3 * 12 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 12 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_13 (hp : Nat.Prime 13) (hm : 13 % 4 = 1) (h1 : ¬ (2 * 13 - 3).Prime) (h2 : ¬ (3 * 13 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 13 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_14 (hp : Nat.Prime 14) (hm : 14 % 4 = 1) (h1 : ¬ (2 * 14 - 3).Prime) (h2 : ¬ (3 * 14 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 14 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_15 (hp : Nat.Prime 15) (hm : 15 % 4 = 1) (h1 : ¬ (2 * 15 - 3).Prime) (h2 : ¬ (3 * 15 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 15 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_16 (hp : Nat.Prime 16) (hm : 16 % 4 = 1) (h1 : ¬ (2 * 16 - 3).Prime) (h2 : ¬ (3 * 16 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 16 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_17 (hp : Nat.Prime 17) (hm : 17 % 4 = 1) (h1 : ¬ (2 * 17 - 3).Prime) (h2 : ¬ (3 * 17 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 17 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_18 (hp : Nat.Prime 18) (hm : 18 % 4 = 1) (h1 : ¬ (2 * 18 - 3).Prime) (h2 : ¬ (3 * 18 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 18 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_19 (hp : Nat.Prime 19) (hm : 19 % 4 = 1) (h1 : ¬ (2 * 19 - 3).Prime) (h2 : ¬ (3 * 19 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 19 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_20 (hp : Nat.Prime 20) (hm : 20 % 4 = 1) (h1 : ¬ (2 * 20 - 3).Prime) (h2 : ¬ (3 * 20 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 20 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_21 (hp : Nat.Prime 21) (hm : 21 % 4 = 1) (h1 : ¬ (2 * 21 - 3).Prime) (h2 : ¬ (3 * 21 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 21 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (hm : 22 % 4 = 1) (h1 : ¬ (2 * 22 - 3).Prime) (h2 : ¬ (3 * 22 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 22 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_23 (hp : Nat.Prime 23) (hm : 23 % 4 = 1) (h1 : ¬ (2 * 23 - 3).Prime) (h2 : ¬ (3 * 23 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 23 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_24 (hp : Nat.Prime 24) (hm : 24 % 4 = 1) (h1 : ¬ (2 * 24 - 3).Prime) (h2 : ¬ (3 * 24 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 24 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_25 (hp : Nat.Prime 25) (hm : 25 % 4 = 1) (h1 : ¬ (2 * 25 - 3).Prime) (h2 : ¬ (3 * 25 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 25 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (hm : 26 % 4 = 1) (h1 : ¬ (2 * 26 - 3).Prime) (h2 : ¬ (3 * 26 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 26 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_27 (hp : Nat.Prime 27) (hm : 27 % 4 = 1) (h1 : ¬ (2 * 27 - 3).Prime) (h2 : ¬ (3 * 27 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 27 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_28 (hp : Nat.Prime 28) (hm : 28 % 4 = 1) (h1 : ¬ (2 * 28 - 3).Prime) (h2 : ¬ (3 * 28 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 28 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_29 (hp : Nat.Prime 29) (hm : 29 % 4 = 1) (h1 : ¬ (2 * 29 - 3).Prime) (h2 : ¬ (3 * 29 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 29 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h2
private theorem exists_30 (hp : Nat.Prime 30) (hm : 30 % 4 = 1) (h1 : ¬ (2 * 30 - 3).Prime) (h2 : ¬ (3 * 30 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 30 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_31 (hp : Nat.Prime 31) (hm : 31 % 4 = 1) (h1 : ¬ (2 * 31 - 3).Prime) (h2 : ¬ (3 * 31 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 31 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_32 (hp : Nat.Prime 32) (hm : 32 % 4 = 1) (h1 : ¬ (2 * 32 - 3).Prime) (h2 : ¬ (3 * 32 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 32 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_33 (hp : Nat.Prime 33) (hm : 33 % 4 = 1) (h1 : ¬ (2 * 33 - 3).Prime) (h2 : ¬ (3 * 33 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 33 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (hm : 34 % 4 = 1) (h1 : ¬ (2 * 34 - 3).Prime) (h2 : ¬ (3 * 34 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 34 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_35 (hp : Nat.Prime 35) (hm : 35 % 4 = 1) (h1 : ¬ (2 * 35 - 3).Prime) (h2 : ¬ (3 * 35 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 35 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_36 (hp : Nat.Prime 36) (hm : 36 % 4 = 1) (h1 : ¬ (2 * 36 - 3).Prime) (h2 : ¬ (3 * 36 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 36 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_37 (hp : Nat.Prime 37) (hm : 37 % 4 = 1) (h1 : ¬ (2 * 37 - 3).Prime) (h2 : ¬ (3 * 37 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 37 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_38 (hp : Nat.Prime 38) (hm : 38 % 4 = 1) (h1 : ¬ (2 * 38 - 3).Prime) (h2 : ¬ (3 * 38 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 38 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_39 (hp : Nat.Prime 39) (hm : 39 % 4 = 1) (h1 : ¬ (2 * 39 - 3).Prime) (h2 : ¬ (3 * 39 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 39 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_40 (hp : Nat.Prime 40) (hm : 40 % 4 = 1) (h1 : ¬ (2 * 40 - 3).Prime) (h2 : ¬ (3 * 40 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 40 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_41 (hp : Nat.Prime 41) (hm : 41 % 4 = 1) (h1 : ¬ (2 * 41 - 3).Prime) (h2 : ¬ (3 * 41 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 41 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_42 (hp : Nat.Prime 42) (hm : 42 % 4 = 1) (h1 : ¬ (2 * 42 - 3).Prime) (h2 : ¬ (3 * 42 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 42 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_43 (hp : Nat.Prime 43) (hm : 43 % 4 = 1) (h1 : ¬ (2 * 43 - 3).Prime) (h2 : ¬ (3 * 43 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 43 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_44 (hp : Nat.Prime 44) (hm : 44 % 4 = 1) (h1 : ¬ (2 * 44 - 3).Prime) (h2 : ¬ (3 * 44 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 44 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_45 (hp : Nat.Prime 45) (hm : 45 % 4 = 1) (h1 : ¬ (2 * 45 - 3).Prime) (h2 : ¬ (3 * 45 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 45 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (hm : 46 % 4 = 1) (h1 : ¬ (2 * 46 - 3).Prime) (h2 : ¬ (3 * 46 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 46 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_47 (hp : Nat.Prime 47) (hm : 47 % 4 = 1) (h1 : ¬ (2 * 47 - 3).Prime) (h2 : ¬ (3 * 47 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 47 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_48 (hp : Nat.Prime 48) (hm : 48 % 4 = 1) (h1 : ¬ (2 * 48 - 3).Prime) (h2 : ¬ (3 * 48 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 48 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_49 (hp : Nat.Prime 49) (hm : 49 % 4 = 1) (h1 : ¬ (2 * 49 - 3).Prime) (h2 : ¬ (3 * 49 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 49 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (hm : 50 % 4 = 1) (h1 : ¬ (2 * 50 - 3).Prime) (h2 : ¬ (3 * 50 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 50 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_51 (hp : Nat.Prime 51) (hm : 51 % 4 = 1) (h1 : ¬ (2 * 51 - 3).Prime) (h2 : ¬ (3 * 51 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 51 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_52 (hp : Nat.Prime 52) (hm : 52 % 4 = 1) (h1 : ¬ (2 * 52 - 3).Prime) (h2 : ¬ (3 * 52 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 52 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_53 (hp : Nat.Prime 53) (hm : 53 % 4 = 1) (h1 : ¬ (2 * 53 - 3).Prime) (h2 : ¬ (3 * 53 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 53 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_54 (hp : Nat.Prime 54) (hm : 54 % 4 = 1) (h1 : ¬ (2 * 54 - 3).Prime) (h2 : ¬ (3 * 54 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 54 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_55 (hp : Nat.Prime 55) (hm : 55 % 4 = 1) (h1 : ¬ (2 * 55 - 3).Prime) (h2 : ¬ (3 * 55 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 55 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_56 (hp : Nat.Prime 56) (hm : 56 % 4 = 1) (h1 : ¬ (2 * 56 - 3).Prime) (h2 : ¬ (3 * 56 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 56 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_57 (hp : Nat.Prime 57) (hm : 57 % 4 = 1) (h1 : ¬ (2 * 57 - 3).Prime) (h2 : ¬ (3 * 57 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 57 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (hm : 58 % 4 = 1) (h1 : ¬ (2 * 58 - 3).Prime) (h2 : ¬ (3 * 58 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 58 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_59 (hp : Nat.Prime 59) (hm : 59 % 4 = 1) (h1 : ¬ (2 * 59 - 3).Prime) (h2 : ¬ (3 * 59 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 59 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_60 (hp : Nat.Prime 60) (hm : 60 % 4 = 1) (h1 : ¬ (2 * 60 - 3).Prime) (h2 : ¬ (3 * 60 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 60 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_61 (hp : Nat.Prime 61) (hm : 61 % 4 = 1) (h1 : ¬ (2 * 61 - 3).Prime) (h2 : ¬ (3 * 61 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 61 = c + b * d ∧ (d + b * c).Prime :=
  ⟨8, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) (hm : 62 % 4 = 1) (h1 : ¬ (2 * 62 - 3).Prime) (h2 : ¬ (3 * 62 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 62 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_63 (hp : Nat.Prime 63) (hm : 63 % 4 = 1) (h1 : ¬ (2 * 63 - 3).Prime) (h2 : ¬ (3 * 63 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 63 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_64 (hp : Nat.Prime 64) (hm : 64 % 4 = 1) (h1 : ¬ (2 * 64 - 3).Prime) (h2 : ¬ (3 * 64 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 64 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_65 (hp : Nat.Prime 65) (hm : 65 % 4 = 1) (h1 : ¬ (2 * 65 - 3).Prime) (h2 : ¬ (3 * 65 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 65 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (hm : 66 % 4 = 1) (h1 : ¬ (2 * 66 - 3).Prime) (h2 : ¬ (3 * 66 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 66 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_67 (hp : Nat.Prime 67) (hm : 67 % 4 = 1) (h1 : ¬ (2 * 67 - 3).Prime) (h2 : ¬ (3 * 67 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 67 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_68 (hp : Nat.Prime 68) (hm : 68 % 4 = 1) (h1 : ¬ (2 * 68 - 3).Prime) (h2 : ¬ (3 * 68 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 68 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_69 (hp : Nat.Prime 69) (hm : 69 % 4 = 1) (h1 : ¬ (2 * 69 - 3).Prime) (h2 : ¬ (3 * 69 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 69 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (hm : 70 % 4 = 1) (h1 : ¬ (2 * 70 - 3).Prime) (h2 : ¬ (3 * 70 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 70 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_71 (hp : Nat.Prime 71) (hm : 71 % 4 = 1) (h1 : ¬ (2 * 71 - 3).Prime) (h2 : ¬ (3 * 71 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 71 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_72 (hp : Nat.Prime 72) (hm : 72 % 4 = 1) (h1 : ¬ (2 * 72 - 3).Prime) (h2 : ¬ (3 * 72 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 72 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_73 (hp : Nat.Prime 73) (hm : 73 % 4 = 1) (h1 : ¬ (2 * 73 - 3).Prime) (h2 : ¬ (3 * 73 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 73 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h2
private theorem exists_74 (hp : Nat.Prime 74) (hm : 74 % 4 = 1) (h1 : ¬ (2 * 74 - 3).Prime) (h2 : ¬ (3 * 74 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 74 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_75 (hp : Nat.Prime 75) (hm : 75 % 4 = 1) (h1 : ¬ (2 * 75 - 3).Prime) (h2 : ¬ (3 * 75 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 75 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_76 (hp : Nat.Prime 76) (hm : 76 % 4 = 1) (h1 : ¬ (2 * 76 - 3).Prime) (h2 : ¬ (3 * 76 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 76 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_77 (hp : Nat.Prime 77) (hm : 77 % 4 = 1) (h1 : ¬ (2 * 77 - 3).Prime) (h2 : ¬ (3 * 77 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 77 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (hm : 78 % 4 = 1) (h1 : ¬ (2 * 78 - 3).Prime) (h2 : ¬ (3 * 78 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 78 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_79 (hp : Nat.Prime 79) (hm : 79 % 4 = 1) (h1 : ¬ (2 * 79 - 3).Prime) (h2 : ¬ (3 * 79 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 79 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_80 (hp : Nat.Prime 80) (hm : 80 % 4 = 1) (h1 : ¬ (2 * 80 - 3).Prime) (h2 : ¬ (3 * 80 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 80 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_81 (hp : Nat.Prime 81) (hm : 81 % 4 = 1) (h1 : ¬ (2 * 81 - 3).Prime) (h2 : ¬ (3 * 81 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 81 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (hm : 82 % 4 = 1) (h1 : ¬ (2 * 82 - 3).Prime) (h2 : ¬ (3 * 82 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 82 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_83 (hp : Nat.Prime 83) (hm : 83 % 4 = 1) (h1 : ¬ (2 * 83 - 3).Prime) (h2 : ¬ (3 * 83 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 83 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_84 (hp : Nat.Prime 84) (hm : 84 % 4 = 1) (h1 : ¬ (2 * 84 - 3).Prime) (h2 : ¬ (3 * 84 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 84 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_85 (hp : Nat.Prime 85) (hm : 85 % 4 = 1) (h1 : ¬ (2 * 85 - 3).Prime) (h2 : ¬ (3 * 85 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 85 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (hm : 86 % 4 = 1) (h1 : ¬ (2 * 86 - 3).Prime) (h2 : ¬ (3 * 86 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 86 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_87 (hp : Nat.Prime 87) (hm : 87 % 4 = 1) (h1 : ¬ (2 * 87 - 3).Prime) (h2 : ¬ (3 * 87 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 87 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_88 (hp : Nat.Prime 88) (hm : 88 % 4 = 1) (h1 : ¬ (2 * 88 - 3).Prime) (h2 : ¬ (3 * 88 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 88 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_89 (hp : Nat.Prime 89) (hm : 89 % 4 = 1) (h1 : ¬ (2 * 89 - 3).Prime) (h2 : ¬ (3 * 89 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 89 = c + b * d ∧ (d + b * c).Prime :=
  ⟨11, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (hm : 90 % 4 = 1) (h1 : ¬ (2 * 90 - 3).Prime) (h2 : ¬ (3 * 90 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 90 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_91 (hp : Nat.Prime 91) (hm : 91 % 4 = 1) (h1 : ¬ (2 * 91 - 3).Prime) (h2 : ¬ (3 * 91 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 91 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_92 (hp : Nat.Prime 92) (hm : 92 % 4 = 1) (h1 : ¬ (2 * 92 - 3).Prime) (h2 : ¬ (3 * 92 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 92 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_93 (hp : Nat.Prime 93) (hm : 93 % 4 = 1) (h1 : ¬ (2 * 93 - 3).Prime) (h2 : ¬ (3 * 93 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 93 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (hm : 94 % 4 = 1) (h1 : ¬ (2 * 94 - 3).Prime) (h2 : ¬ (3 * 94 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 94 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_95 (hp : Nat.Prime 95) (hm : 95 % 4 = 1) (h1 : ¬ (2 * 95 - 3).Prime) (h2 : ¬ (3 * 95 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 95 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_96 (hp : Nat.Prime 96) (hm : 96 % 4 = 1) (h1 : ¬ (2 * 96 - 3).Prime) (h2 : ¬ (3 * 96 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 96 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_97 (hp : Nat.Prime 97) (hm : 97 % 4 = 1) (h1 : ¬ (2 * 97 - 3).Prime) (h2 : ¬ (3 * 97 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 97 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_98 (hp : Nat.Prime 98) (hm : 98 % 4 = 1) (h1 : ¬ (2 * 98 - 3).Prime) (h2 : ¬ (3 * 98 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 98 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_99 (hp : Nat.Prime 99) (hm : 99 % 4 = 1) (h1 : ¬ (2 * 99 - 3).Prime) (h2 : ¬ (3 * 99 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 99 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_100 (hp : Nat.Prime 100) (hm : 100 % 4 = 1) (h1 : ¬ (2 * 100 - 3).Prime) (h2 : ¬ (3 * 100 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 100 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_101 (hp : Nat.Prime 101) (hm : 101 % 4 = 1) (h1 : ¬ (2 * 101 - 3).Prime) (h2 : ¬ (3 * 101 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 101 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_102 (hp : Nat.Prime 102) (hm : 102 % 4 = 1) (h1 : ¬ (2 * 102 - 3).Prime) (h2 : ¬ (3 * 102 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 102 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_103 (hp : Nat.Prime 103) (hm : 103 % 4 = 1) (h1 : ¬ (2 * 103 - 3).Prime) (h2 : ¬ (3 * 103 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 103 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_104 (hp : Nat.Prime 104) (hm : 104 % 4 = 1) (h1 : ¬ (2 * 104 - 3).Prime) (h2 : ¬ (3 * 104 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 104 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_105 (hp : Nat.Prime 105) (hm : 105 % 4 = 1) (h1 : ¬ (2 * 105 - 3).Prime) (h2 : ¬ (3 * 105 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 105 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (hm : 106 % 4 = 1) (h1 : ¬ (2 * 106 - 3).Prime) (h2 : ¬ (3 * 106 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 106 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_107 (hp : Nat.Prime 107) (hm : 107 % 4 = 1) (h1 : ¬ (2 * 107 - 3).Prime) (h2 : ¬ (3 * 107 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 107 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_108 (hp : Nat.Prime 108) (hm : 108 % 4 = 1) (h1 : ¬ (2 * 108 - 3).Prime) (h2 : ¬ (3 * 108 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 108 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_109 (hp : Nat.Prime 109) (hm : 109 % 4 = 1) (h1 : ¬ (2 * 109 - 3).Prime) (h2 : ¬ (3 * 109 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 109 = c + b * d ∧ (d + b * c).Prime :=
  ⟨13, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) (hm : 110 % 4 = 1) (h1 : ¬ (2 * 110 - 3).Prime) (h2 : ¬ (3 * 110 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 110 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_111 (hp : Nat.Prime 111) (hm : 111 % 4 = 1) (h1 : ¬ (2 * 111 - 3).Prime) (h2 : ¬ (3 * 111 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 111 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_112 (hp : Nat.Prime 112) (hm : 112 % 4 = 1) (h1 : ¬ (2 * 112 - 3).Prime) (h2 : ¬ (3 * 112 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 112 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_113 (hp : Nat.Prime 113) (hm : 113 % 4 = 1) (h1 : ¬ (2 * 113 - 3).Prime) (h2 : ¬ (3 * 113 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 113 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_114 (hp : Nat.Prime 114) (hm : 114 % 4 = 1) (h1 : ¬ (2 * 114 - 3).Prime) (h2 : ¬ (3 * 114 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 114 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_115 (hp : Nat.Prime 115) (hm : 115 % 4 = 1) (h1 : ¬ (2 * 115 - 3).Prime) (h2 : ¬ (3 * 115 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 115 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_116 (hp : Nat.Prime 116) (hm : 116 % 4 = 1) (h1 : ¬ (2 * 116 - 3).Prime) (h2 : ¬ (3 * 116 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 116 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_117 (hp : Nat.Prime 117) (hm : 117 % 4 = 1) (h1 : ¬ (2 * 117 - 3).Prime) (h2 : ¬ (3 * 117 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 117 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (hm : 118 % 4 = 1) (h1 : ¬ (2 * 118 - 3).Prime) (h2 : ¬ (3 * 118 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 118 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_119 (hp : Nat.Prime 119) (hm : 119 % 4 = 1) (h1 : ¬ (2 * 119 - 3).Prime) (h2 : ¬ (3 * 119 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 119 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_120 (hp : Nat.Prime 120) (hm : 120 % 4 = 1) (h1 : ¬ (2 * 120 - 3).Prime) (h2 : ¬ (3 * 120 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 120 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_121 (hp : Nat.Prime 121) (hm : 121 % 4 = 1) (h1 : ¬ (2 * 121 - 3).Prime) (h2 : ¬ (3 * 121 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 121 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (hm : 122 % 4 = 1) (h1 : ¬ (2 * 122 - 3).Prime) (h2 : ¬ (3 * 122 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 122 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_123 (hp : Nat.Prime 123) (hm : 123 % 4 = 1) (h1 : ¬ (2 * 123 - 3).Prime) (h2 : ¬ (3 * 123 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 123 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_124 (hp : Nat.Prime 124) (hm : 124 % 4 = 1) (h1 : ¬ (2 * 124 - 3).Prime) (h2 : ¬ (3 * 124 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 124 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_125 (hp : Nat.Prime 125) (hm : 125 % 4 = 1) (h1 : ¬ (2 * 125 - 3).Prime) (h2 : ¬ (3 * 125 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 125 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (hm : 126 % 4 = 1) (h1 : ¬ (2 * 126 - 3).Prime) (h2 : ¬ (3 * 126 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 126 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_127 (hp : Nat.Prime 127) (hm : 127 % 4 = 1) (h1 : ¬ (2 * 127 - 3).Prime) (h2 : ¬ (3 * 127 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 127 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_128 (hp : Nat.Prime 128) (hm : 128 % 4 = 1) (h1 : ¬ (2 * 128 - 3).Prime) (h2 : ¬ (3 * 128 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 128 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_129 (hp : Nat.Prime 129) (hm : 129 % 4 = 1) (h1 : ¬ (2 * 129 - 3).Prime) (h2 : ¬ (3 * 129 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 129 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (hm : 130 % 4 = 1) (h1 : ¬ (2 * 130 - 3).Prime) (h2 : ¬ (3 * 130 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 130 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_131 (hp : Nat.Prime 131) (hm : 131 % 4 = 1) (h1 : ¬ (2 * 131 - 3).Prime) (h2 : ¬ (3 * 131 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 131 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_132 (hp : Nat.Prime 132) (hm : 132 % 4 = 1) (h1 : ¬ (2 * 132 - 3).Prime) (h2 : ¬ (3 * 132 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 132 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_133 (hp : Nat.Prime 133) (hm : 133 % 4 = 1) (h1 : ¬ (2 * 133 - 3).Prime) (h2 : ¬ (3 * 133 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 133 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (hm : 134 % 4 = 1) (h1 : ¬ (2 * 134 - 3).Prime) (h2 : ¬ (3 * 134 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 134 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_135 (hp : Nat.Prime 135) (hm : 135 % 4 = 1) (h1 : ¬ (2 * 135 - 3).Prime) (h2 : ¬ (3 * 135 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 135 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_136 (hp : Nat.Prime 136) (hm : 136 % 4 = 1) (h1 : ¬ (2 * 136 - 3).Prime) (h2 : ¬ (3 * 136 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 136 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_137 (hp : Nat.Prime 137) (hm : 137 % 4 = 1) (h1 : ¬ (2 * 137 - 3).Prime) (h2 : ¬ (3 * 137 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 137 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_138 (hp : Nat.Prime 138) (hm : 138 % 4 = 1) (h1 : ¬ (2 * 138 - 3).Prime) (h2 : ¬ (3 * 138 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 138 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_139 (hp : Nat.Prime 139) (hm : 139 % 4 = 1) (h1 : ¬ (2 * 139 - 3).Prime) (h2 : ¬ (3 * 139 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 139 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_140 (hp : Nat.Prime 140) (hm : 140 % 4 = 1) (h1 : ¬ (2 * 140 - 3).Prime) (h2 : ¬ (3 * 140 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 140 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_141 (hp : Nat.Prime 141) (hm : 141 % 4 = 1) (h1 : ¬ (2 * 141 - 3).Prime) (h2 : ¬ (3 * 141 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 141 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (hm : 142 % 4 = 1) (h1 : ¬ (2 * 142 - 3).Prime) (h2 : ¬ (3 * 142 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 142 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_143 (hp : Nat.Prime 143) (hm : 143 % 4 = 1) (h1 : ¬ (2 * 143 - 3).Prime) (h2 : ¬ (3 * 143 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 143 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_144 (hp : Nat.Prime 144) (hm : 144 % 4 = 1) (h1 : ¬ (2 * 144 - 3).Prime) (h2 : ¬ (3 * 144 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 144 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_145 (hp : Nat.Prime 145) (hm : 145 % 4 = 1) (h1 : ¬ (2 * 145 - 3).Prime) (h2 : ¬ (3 * 145 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 145 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (hm : 146 % 4 = 1) (h1 : ¬ (2 * 146 - 3).Prime) (h2 : ¬ (3 * 146 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 146 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_147 (hp : Nat.Prime 147) (hm : 147 % 4 = 1) (h1 : ¬ (2 * 147 - 3).Prime) (h2 : ¬ (3 * 147 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 147 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_148 (hp : Nat.Prime 148) (hm : 148 % 4 = 1) (h1 : ¬ (2 * 148 - 3).Prime) (h2 : ¬ (3 * 148 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 148 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_149 (hp : Nat.Prime 149) (hm : 149 % 4 = 1) (h1 : ¬ (2 * 149 - 3).Prime) (h2 : ¬ (3 * 149 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 149 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h2
private theorem exists_150 (hp : Nat.Prime 150) (hm : 150 % 4 = 1) (h1 : ¬ (2 * 150 - 3).Prime) (h2 : ¬ (3 * 150 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 150 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_151 (hp : Nat.Prime 151) (hm : 151 % 4 = 1) (h1 : ¬ (2 * 151 - 3).Prime) (h2 : ¬ (3 * 151 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 151 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_152 (hp : Nat.Prime 152) (hm : 152 % 4 = 1) (h1 : ¬ (2 * 152 - 3).Prime) (h2 : ¬ (3 * 152 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 152 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_153 (hp : Nat.Prime 153) (hm : 153 % 4 = 1) (h1 : ¬ (2 * 153 - 3).Prime) (h2 : ¬ (3 * 153 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 153 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (hm : 154 % 4 = 1) (h1 : ¬ (2 * 154 - 3).Prime) (h2 : ¬ (3 * 154 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 154 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_155 (hp : Nat.Prime 155) (hm : 155 % 4 = 1) (h1 : ¬ (2 * 155 - 3).Prime) (h2 : ¬ (3 * 155 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 155 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_156 (hp : Nat.Prime 156) (hm : 156 % 4 = 1) (h1 : ¬ (2 * 156 - 3).Prime) (h2 : ¬ (3 * 156 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 156 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_157 (hp : Nat.Prime 157) (hm : 157 % 4 = 1) (h1 : ¬ (2 * 157 - 3).Prime) (h2 : ¬ (3 * 157 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 157 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_158 (hp : Nat.Prime 158) (hm : 158 % 4 = 1) (h1 : ¬ (2 * 158 - 3).Prime) (h2 : ¬ (3 * 158 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 158 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_159 (hp : Nat.Prime 159) (hm : 159 % 4 = 1) (h1 : ¬ (2 * 159 - 3).Prime) (h2 : ¬ (3 * 159 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 159 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_160 (hp : Nat.Prime 160) (hm : 160 % 4 = 1) (h1 : ¬ (2 * 160 - 3).Prime) (h2 : ¬ (3 * 160 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 160 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_161 (hp : Nat.Prime 161) (hm : 161 % 4 = 1) (h1 : ¬ (2 * 161 - 3).Prime) (h2 : ¬ (3 * 161 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 161 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (hm : 162 % 4 = 1) (h1 : ¬ (2 * 162 - 3).Prime) (h2 : ¬ (3 * 162 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 162 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_163 (hp : Nat.Prime 163) (hm : 163 % 4 = 1) (h1 : ¬ (2 * 163 - 3).Prime) (h2 : ¬ (3 * 163 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 163 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_164 (hp : Nat.Prime 164) (hm : 164 % 4 = 1) (h1 : ¬ (2 * 164 - 3).Prime) (h2 : ¬ (3 * 164 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 164 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_165 (hp : Nat.Prime 165) (hm : 165 % 4 = 1) (h1 : ¬ (2 * 165 - 3).Prime) (h2 : ¬ (3 * 165 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 165 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (hm : 166 % 4 = 1) (h1 : ¬ (2 * 166 - 3).Prime) (h2 : ¬ (3 * 166 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 166 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_167 (hp : Nat.Prime 167) (hm : 167 % 4 = 1) (h1 : ¬ (2 * 167 - 3).Prime) (h2 : ¬ (3 * 167 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 167 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_168 (hp : Nat.Prime 168) (hm : 168 % 4 = 1) (h1 : ¬ (2 * 168 - 3).Prime) (h2 : ¬ (3 * 168 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 168 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_169 (hp : Nat.Prime 169) (hm : 169 % 4 = 1) (h1 : ¬ (2 * 169 - 3).Prime) (h2 : ¬ (3 * 169 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 169 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (hm : 170 % 4 = 1) (h1 : ¬ (2 * 170 - 3).Prime) (h2 : ¬ (3 * 170 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 170 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_171 (hp : Nat.Prime 171) (hm : 171 % 4 = 1) (h1 : ¬ (2 * 171 - 3).Prime) (h2 : ¬ (3 * 171 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 171 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_172 (hp : Nat.Prime 172) (hm : 172 % 4 = 1) (h1 : ¬ (2 * 172 - 3).Prime) (h2 : ¬ (3 * 172 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 172 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_173 (hp : Nat.Prime 173) (hm : 173 % 4 = 1) (h1 : ¬ (2 * 173 - 3).Prime) (h2 : ¬ (3 * 173 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 173 = c + b * d ∧ (d + b * c).Prime :=
  ⟨15, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (hm : 174 % 4 = 1) (h1 : ¬ (2 * 174 - 3).Prime) (h2 : ¬ (3 * 174 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 174 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_175 (hp : Nat.Prime 175) (hm : 175 % 4 = 1) (h1 : ¬ (2 * 175 - 3).Prime) (h2 : ¬ (3 * 175 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 175 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_176 (hp : Nat.Prime 176) (hm : 176 % 4 = 1) (h1 : ¬ (2 * 176 - 3).Prime) (h2 : ¬ (3 * 176 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 176 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_177 (hp : Nat.Prime 177) (hm : 177 % 4 = 1) (h1 : ¬ (2 * 177 - 3).Prime) (h2 : ¬ (3 * 177 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 177 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (hm : 178 % 4 = 1) (h1 : ¬ (2 * 178 - 3).Prime) (h2 : ¬ (3 * 178 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 178 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_179 (hp : Nat.Prime 179) (hm : 179 % 4 = 1) (h1 : ¬ (2 * 179 - 3).Prime) (h2 : ¬ (3 * 179 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 179 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_180 (hp : Nat.Prime 180) (hm : 180 % 4 = 1) (h1 : ¬ (2 * 180 - 3).Prime) (h2 : ¬ (3 * 180 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 180 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_181 (hp : Nat.Prime 181) (hm : 181 % 4 = 1) (h1 : ¬ (2 * 181 - 3).Prime) (h2 : ¬ (3 * 181 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 181 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_182 (hp : Nat.Prime 182) (hm : 182 % 4 = 1) (h1 : ¬ (2 * 182 - 3).Prime) (h2 : ¬ (3 * 182 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 182 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_183 (hp : Nat.Prime 183) (hm : 183 % 4 = 1) (h1 : ¬ (2 * 183 - 3).Prime) (h2 : ¬ (3 * 183 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 183 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_184 (hp : Nat.Prime 184) (hm : 184 % 4 = 1) (h1 : ¬ (2 * 184 - 3).Prime) (h2 : ¬ (3 * 184 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 184 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_185 (hp : Nat.Prime 185) (hm : 185 % 4 = 1) (h1 : ¬ (2 * 185 - 3).Prime) (h2 : ¬ (3 * 185 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 185 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (hm : 186 % 4 = 1) (h1 : ¬ (2 * 186 - 3).Prime) (h2 : ¬ (3 * 186 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 186 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_187 (hp : Nat.Prime 187) (hm : 187 % 4 = 1) (h1 : ¬ (2 * 187 - 3).Prime) (h2 : ¬ (3 * 187 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 187 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_188 (hp : Nat.Prime 188) (hm : 188 % 4 = 1) (h1 : ¬ (2 * 188 - 3).Prime) (h2 : ¬ (3 * 188 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 188 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_189 (hp : Nat.Prime 189) (hm : 189 % 4 = 1) (h1 : ¬ (2 * 189 - 3).Prime) (h2 : ¬ (3 * 189 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 189 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (hm : 190 % 4 = 1) (h1 : ¬ (2 * 190 - 3).Prime) (h2 : ¬ (3 * 190 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 190 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_191 (hp : Nat.Prime 191) (hm : 191 % 4 = 1) (h1 : ¬ (2 * 191 - 3).Prime) (h2 : ¬ (3 * 191 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 191 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_192 (hp : Nat.Prime 192) (hm : 192 % 4 = 1) (h1 : ¬ (2 * 192 - 3).Prime) (h2 : ¬ (3 * 192 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 192 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_193 (hp : Nat.Prime 193) (hm : 193 % 4 = 1) (h1 : ¬ (2 * 193 - 3).Prime) (h2 : ¬ (3 * 193 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 193 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_194 (hp : Nat.Prime 194) (hm : 194 % 4 = 1) (h1 : ¬ (2 * 194 - 3).Prime) (h2 : ¬ (3 * 194 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 194 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_195 (hp : Nat.Prime 195) (hm : 195 % 4 = 1) (h1 : ¬ (2 * 195 - 3).Prime) (h2 : ¬ (3 * 195 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 195 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_196 (hp : Nat.Prime 196) (hm : 196 % 4 = 1) (h1 : ¬ (2 * 196 - 3).Prime) (h2 : ¬ (3 * 196 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 196 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_197 (hp : Nat.Prime 197) (hm : 197 % 4 = 1) (h1 : ¬ (2 * 197 - 3).Prime) (h2 : ¬ (3 * 197 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 197 = c + b * d ∧ (d + b * c).Prime :=
  ⟨15, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (hm : 198 % 4 = 1) (h1 : ¬ (2 * 198 - 3).Prime) (h2 : ¬ (3 * 198 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 198 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_199 (hp : Nat.Prime 199) (hm : 199 % 4 = 1) (h1 : ¬ (2 * 199 - 3).Prime) (h2 : ¬ (3 * 199 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 199 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_200 (hp : Nat.Prime 200) (hm : 200 % 4 = 1) (h1 : ¬ (2 * 200 - 3).Prime) (h2 : ¬ (3 * 200 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 200 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_201 (hp : Nat.Prime 201) (hm : 201 % 4 = 1) (h1 : ¬ (2 * 201 - 3).Prime) (h2 : ¬ (3 * 201 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 201 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) (hm : 202 % 4 = 1) (h1 : ¬ (2 * 202 - 3).Prime) (h2 : ¬ (3 * 202 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 202 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_203 (hp : Nat.Prime 203) (hm : 203 % 4 = 1) (h1 : ¬ (2 * 203 - 3).Prime) (h2 : ¬ (3 * 203 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 203 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_204 (hp : Nat.Prime 204) (hm : 204 % 4 = 1) (h1 : ¬ (2 * 204 - 3).Prime) (h2 : ¬ (3 * 204 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 204 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_205 (hp : Nat.Prime 205) (hm : 205 % 4 = 1) (h1 : ¬ (2 * 205 - 3).Prime) (h2 : ¬ (3 * 205 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 205 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) (hm : 206 % 4 = 1) (h1 : ¬ (2 * 206 - 3).Prime) (h2 : ¬ (3 * 206 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 206 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_207 (hp : Nat.Prime 207) (hm : 207 % 4 = 1) (h1 : ¬ (2 * 207 - 3).Prime) (h2 : ¬ (3 * 207 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 207 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_208 (hp : Nat.Prime 208) (hm : 208 % 4 = 1) (h1 : ¬ (2 * 208 - 3).Prime) (h2 : ¬ (3 * 208 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 208 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_209 (hp : Nat.Prime 209) (hm : 209 % 4 = 1) (h1 : ¬ (2 * 209 - 3).Prime) (h2 : ¬ (3 * 209 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 209 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) (hm : 210 % 4 = 1) (h1 : ¬ (2 * 210 - 3).Prime) (h2 : ¬ (3 * 210 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 210 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_211 (hp : Nat.Prime 211) (hm : 211 % 4 = 1) (h1 : ¬ (2 * 211 - 3).Prime) (h2 : ¬ (3 * 211 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 211 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_212 (hp : Nat.Prime 212) (hm : 212 % 4 = 1) (h1 : ¬ (2 * 212 - 3).Prime) (h2 : ¬ (3 * 212 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 212 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_213 (hp : Nat.Prime 213) (hm : 213 % 4 = 1) (h1 : ¬ (2 * 213 - 3).Prime) (h2 : ¬ (3 * 213 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 213 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) (hm : 214 % 4 = 1) (h1 : ¬ (2 * 214 - 3).Prime) (h2 : ¬ (3 * 214 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 214 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_215 (hp : Nat.Prime 215) (hm : 215 % 4 = 1) (h1 : ¬ (2 * 215 - 3).Prime) (h2 : ¬ (3 * 215 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 215 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_216 (hp : Nat.Prime 216) (hm : 216 % 4 = 1) (h1 : ¬ (2 * 216 - 3).Prime) (h2 : ¬ (3 * 216 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 216 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_217 (hp : Nat.Prime 217) (hm : 217 % 4 = 1) (h1 : ¬ (2 * 217 - 3).Prime) (h2 : ¬ (3 * 217 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 217 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) (hm : 218 % 4 = 1) (h1 : ¬ (2 * 218 - 3).Prime) (h2 : ¬ (3 * 218 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 218 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_219 (hp : Nat.Prime 219) (hm : 219 % 4 = 1) (h1 : ¬ (2 * 219 - 3).Prime) (h2 : ¬ (3 * 219 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 219 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_220 (hp : Nat.Prime 220) (hm : 220 % 4 = 1) (h1 : ¬ (2 * 220 - 3).Prime) (h2 : ¬ (3 * 220 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 220 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_221 (hp : Nat.Prime 221) (hm : 221 % 4 = 1) (h1 : ¬ (2 * 221 - 3).Prime) (h2 : ¬ (3 * 221 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 221 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) (hm : 222 % 4 = 1) (h1 : ¬ (2 * 222 - 3).Prime) (h2 : ¬ (3 * 222 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 222 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_223 (hp : Nat.Prime 223) (hm : 223 % 4 = 1) (h1 : ¬ (2 * 223 - 3).Prime) (h2 : ¬ (3 * 223 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 223 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_224 (hp : Nat.Prime 224) (hm : 224 % 4 = 1) (h1 : ¬ (2 * 224 - 3).Prime) (h2 : ¬ (3 * 224 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 224 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_225 (hp : Nat.Prime 225) (hm : 225 % 4 = 1) (h1 : ¬ (2 * 225 - 3).Prime) (h2 : ¬ (3 * 225 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 225 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) (hm : 226 % 4 = 1) (h1 : ¬ (2 * 226 - 3).Prime) (h2 : ¬ (3 * 226 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 226 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_227 (hp : Nat.Prime 227) (hm : 227 % 4 = 1) (h1 : ¬ (2 * 227 - 3).Prime) (h2 : ¬ (3 * 227 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 227 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_228 (hp : Nat.Prime 228) (hm : 228 % 4 = 1) (h1 : ¬ (2 * 228 - 3).Prime) (h2 : ¬ (3 * 228 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 228 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_229 (hp : Nat.Prime 229) (hm : 229 % 4 = 1) (h1 : ¬ (2 * 229 - 3).Prime) (h2 : ¬ (3 * 229 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 229 = c + b * d ∧ (d + b * c).Prime :=
  ⟨17, 8, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) (hm : 230 % 4 = 1) (h1 : ¬ (2 * 230 - 3).Prime) (h2 : ¬ (3 * 230 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 230 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_231 (hp : Nat.Prime 231) (hm : 231 % 4 = 1) (h1 : ¬ (2 * 231 - 3).Prime) (h2 : ¬ (3 * 231 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 231 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_232 (hp : Nat.Prime 232) (hm : 232 % 4 = 1) (h1 : ¬ (2 * 232 - 3).Prime) (h2 : ¬ (3 * 232 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 232 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_233 (hp : Nat.Prime 233) (hm : 233 % 4 = 1) (h1 : ¬ (2 * 233 - 3).Prime) (h2 : ¬ (3 * 233 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 233 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_234 (hp : Nat.Prime 234) (hm : 234 % 4 = 1) (h1 : ¬ (2 * 234 - 3).Prime) (h2 : ¬ (3 * 234 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 234 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_235 (hp : Nat.Prime 235) (hm : 235 % 4 = 1) (h1 : ¬ (2 * 235 - 3).Prime) (h2 : ¬ (3 * 235 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 235 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_236 (hp : Nat.Prime 236) (hm : 236 % 4 = 1) (h1 : ¬ (2 * 236 - 3).Prime) (h2 : ¬ (3 * 236 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 236 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_237 (hp : Nat.Prime 237) (hm : 237 % 4 = 1) (h1 : ¬ (2 * 237 - 3).Prime) (h2 : ¬ (3 * 237 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 237 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) (hm : 238 % 4 = 1) (h1 : ¬ (2 * 238 - 3).Prime) (h2 : ¬ (3 * 238 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 238 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_239 (hp : Nat.Prime 239) (hm : 239 % 4 = 1) (h1 : ¬ (2 * 239 - 3).Prime) (h2 : ¬ (3 * 239 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 239 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_240 (hp : Nat.Prime 240) (hm : 240 % 4 = 1) (h1 : ¬ (2 * 240 - 3).Prime) (h2 : ¬ (3 * 240 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 240 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_241 (hp : Nat.Prime 241) (hm : 241 % 4 = 1) (h1 : ¬ (2 * 241 - 3).Prime) (h2 : ¬ (3 * 241 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 241 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_242 (hp : Nat.Prime 242) (hm : 242 % 4 = 1) (h1 : ¬ (2 * 242 - 3).Prime) (h2 : ¬ (3 * 242 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 242 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_243 (hp : Nat.Prime 243) (hm : 243 % 4 = 1) (h1 : ¬ (2 * 243 - 3).Prime) (h2 : ¬ (3 * 243 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 243 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_244 (hp : Nat.Prime 244) (hm : 244 % 4 = 1) (h1 : ¬ (2 * 244 - 3).Prime) (h2 : ¬ (3 * 244 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 244 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_245 (hp : Nat.Prime 245) (hm : 245 % 4 = 1) (h1 : ¬ (2 * 245 - 3).Prime) (h2 : ¬ (3 * 245 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 245 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) (hm : 246 % 4 = 1) (h1 : ¬ (2 * 246 - 3).Prime) (h2 : ¬ (3 * 246 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 246 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_247 (hp : Nat.Prime 247) (hm : 247 % 4 = 1) (h1 : ¬ (2 * 247 - 3).Prime) (h2 : ¬ (3 * 247 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 247 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_248 (hp : Nat.Prime 248) (hm : 248 % 4 = 1) (h1 : ¬ (2 * 248 - 3).Prime) (h2 : ¬ (3 * 248 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 248 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_249 (hp : Nat.Prime 249) (hm : 249 % 4 = 1) (h1 : ¬ (2 * 249 - 3).Prime) (h2 : ¬ (3 * 249 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 249 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) (hm : 250 % 4 = 1) (h1 : ¬ (2 * 250 - 3).Prime) (h2 : ¬ (3 * 250 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 250 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_251 (hp : Nat.Prime 251) (hm : 251 % 4 = 1) (h1 : ¬ (2 * 251 - 3).Prime) (h2 : ¬ (3 * 251 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 251 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_252 (hp : Nat.Prime 252) (hm : 252 % 4 = 1) (h1 : ¬ (2 * 252 - 3).Prime) (h2 : ¬ (3 * 252 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 252 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_253 (hp : Nat.Prime 253) (hm : 253 % 4 = 1) (h1 : ¬ (2 * 253 - 3).Prime) (h2 : ¬ (3 * 253 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 253 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) (hm : 254 % 4 = 1) (h1 : ¬ (2 * 254 - 3).Prime) (h2 : ¬ (3 * 254 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 254 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_255 (hp : Nat.Prime 255) (hm : 255 % 4 = 1) (h1 : ¬ (2 * 255 - 3).Prime) (h2 : ¬ (3 * 255 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 255 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_256 (hp : Nat.Prime 256) (hm : 256 % 4 = 1) (h1 : ¬ (2 * 256 - 3).Prime) (h2 : ¬ (3 * 256 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 256 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_257 (hp : Nat.Prime 257) (hm : 257 % 4 = 1) (h1 : ¬ (2 * 257 - 3).Prime) (h2 : ¬ (3 * 257 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 257 = c + b * d ∧ (d + b * c).Prime :=
  ⟨23, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) (hm : 258 % 4 = 1) (h1 : ¬ (2 * 258 - 3).Prime) (h2 : ¬ (3 * 258 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 258 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_259 (hp : Nat.Prime 259) (hm : 259 % 4 = 1) (h1 : ¬ (2 * 259 - 3).Prime) (h2 : ¬ (3 * 259 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 259 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_260 (hp : Nat.Prime 260) (hm : 260 % 4 = 1) (h1 : ¬ (2 * 260 - 3).Prime) (h2 : ¬ (3 * 260 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 260 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_261 (hp : Nat.Prime 261) (hm : 261 % 4 = 1) (h1 : ¬ (2 * 261 - 3).Prime) (h2 : ¬ (3 * 261 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 261 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) (hm : 262 % 4 = 1) (h1 : ¬ (2 * 262 - 3).Prime) (h2 : ¬ (3 * 262 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 262 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_263 (hp : Nat.Prime 263) (hm : 263 % 4 = 1) (h1 : ¬ (2 * 263 - 3).Prime) (h2 : ¬ (3 * 263 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 263 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_264 (hp : Nat.Prime 264) (hm : 264 % 4 = 1) (h1 : ¬ (2 * 264 - 3).Prime) (h2 : ¬ (3 * 264 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 264 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_265 (hp : Nat.Prime 265) (hm : 265 % 4 = 1) (h1 : ¬ (2 * 265 - 3).Prime) (h2 : ¬ (3 * 265 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 265 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) (hm : 266 % 4 = 1) (h1 : ¬ (2 * 266 - 3).Prime) (h2 : ¬ (3 * 266 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 266 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_267 (hp : Nat.Prime 267) (hm : 267 % 4 = 1) (h1 : ¬ (2 * 267 - 3).Prime) (h2 : ¬ (3 * 267 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 267 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_268 (hp : Nat.Prime 268) (hm : 268 % 4 = 1) (h1 : ¬ (2 * 268 - 3).Prime) (h2 : ¬ (3 * 268 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 268 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_269 (hp : Nat.Prime 269) (hm : 269 % 4 = 1) (h1 : ¬ (2 * 269 - 3).Prime) (h2 : ¬ (3 * 269 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 269 = c + b * d ∧ (d + b * c).Prime :=
  ⟨19, 3, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) (hm : 270 % 4 = 1) (h1 : ¬ (2 * 270 - 3).Prime) (h2 : ¬ (3 * 270 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 270 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_271 (hp : Nat.Prime 271) (hm : 271 % 4 = 1) (h1 : ¬ (2 * 271 - 3).Prime) (h2 : ¬ (3 * 271 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 271 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_272 (hp : Nat.Prime 272) (hm : 272 % 4 = 1) (h1 : ¬ (2 * 272 - 3).Prime) (h2 : ¬ (3 * 272 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 272 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_273 (hp : Nat.Prime 273) (hm : 273 % 4 = 1) (h1 : ¬ (2 * 273 - 3).Prime) (h2 : ¬ (3 * 273 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 273 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) (hm : 274 % 4 = 1) (h1 : ¬ (2 * 274 - 3).Prime) (h2 : ¬ (3 * 274 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 274 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_275 (hp : Nat.Prime 275) (hm : 275 % 4 = 1) (h1 : ¬ (2 * 275 - 3).Prime) (h2 : ¬ (3 * 275 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 275 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_276 (hp : Nat.Prime 276) (hm : 276 % 4 = 1) (h1 : ¬ (2 * 276 - 3).Prime) (h2 : ¬ (3 * 276 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 276 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_277 (hp : Nat.Prime 277) (hm : 277 % 4 = 1) (h1 : ¬ (2 * 277 - 3).Prime) (h2 : ¬ (3 * 277 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 277 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h2
private theorem exists_278 (hp : Nat.Prime 278) (hm : 278 % 4 = 1) (h1 : ¬ (2 * 278 - 3).Prime) (h2 : ¬ (3 * 278 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 278 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_279 (hp : Nat.Prime 279) (hm : 279 % 4 = 1) (h1 : ¬ (2 * 279 - 3).Prime) (h2 : ¬ (3 * 279 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 279 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_280 (hp : Nat.Prime 280) (hm : 280 % 4 = 1) (h1 : ¬ (2 * 280 - 3).Prime) (h2 : ¬ (3 * 280 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 280 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_281 (hp : Nat.Prime 281) (hm : 281 % 4 = 1) (h1 : ¬ (2 * 281 - 3).Prime) (h2 : ¬ (3 * 281 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 281 = c + b * d ∧ (d + b * c).Prime :=
  ⟨21, 8, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) (hm : 282 % 4 = 1) (h1 : ¬ (2 * 282 - 3).Prime) (h2 : ¬ (3 * 282 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 282 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_283 (hp : Nat.Prime 283) (hm : 283 % 4 = 1) (h1 : ¬ (2 * 283 - 3).Prime) (h2 : ¬ (3 * 283 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 283 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_284 (hp : Nat.Prime 284) (hm : 284 % 4 = 1) (h1 : ¬ (2 * 284 - 3).Prime) (h2 : ¬ (3 * 284 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 284 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_285 (hp : Nat.Prime 285) (hm : 285 % 4 = 1) (h1 : ¬ (2 * 285 - 3).Prime) (h2 : ¬ (3 * 285 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 285 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) (hm : 286 % 4 = 1) (h1 : ¬ (2 * 286 - 3).Prime) (h2 : ¬ (3 * 286 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 286 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_287 (hp : Nat.Prime 287) (hm : 287 % 4 = 1) (h1 : ¬ (2 * 287 - 3).Prime) (h2 : ¬ (3 * 287 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 287 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_288 (hp : Nat.Prime 288) (hm : 288 % 4 = 1) (h1 : ¬ (2 * 288 - 3).Prime) (h2 : ¬ (3 * 288 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 288 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_289 (hp : Nat.Prime 289) (hm : 289 % 4 = 1) (h1 : ¬ (2 * 289 - 3).Prime) (h2 : ¬ (3 * 289 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 289 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) (hm : 290 % 4 = 1) (h1 : ¬ (2 * 290 - 3).Prime) (h2 : ¬ (3 * 290 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 290 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_291 (hp : Nat.Prime 291) (hm : 291 % 4 = 1) (h1 : ¬ (2 * 291 - 3).Prime) (h2 : ¬ (3 * 291 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 291 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_292 (hp : Nat.Prime 292) (hm : 292 % 4 = 1) (h1 : ¬ (2 * 292 - 3).Prime) (h2 : ¬ (3 * 292 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 292 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_293 (hp : Nat.Prime 293) (hm : 293 % 4 = 1) (h1 : ¬ (2 * 293 - 3).Prime) (h2 : ¬ (3 * 293 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 293 = c + b * d ∧ (d + b * c).Prime :=
  ⟨19, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) (hm : 294 % 4 = 1) (h1 : ¬ (2 * 294 - 3).Prime) (h2 : ¬ (3 * 294 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 294 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_295 (hp : Nat.Prime 295) (hm : 295 % 4 = 1) (h1 : ¬ (2 * 295 - 3).Prime) (h2 : ¬ (3 * 295 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 295 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_296 (hp : Nat.Prime 296) (hm : 296 % 4 = 1) (h1 : ¬ (2 * 296 - 3).Prime) (h2 : ¬ (3 * 296 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 296 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_297 (hp : Nat.Prime 297) (hm : 297 % 4 = 1) (h1 : ¬ (2 * 297 - 3).Prime) (h2 : ¬ (3 * 297 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 297 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) (hm : 298 % 4 = 1) (h1 : ¬ (2 * 298 - 3).Prime) (h2 : ¬ (3 * 298 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 298 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_299 (hp : Nat.Prime 299) (hm : 299 % 4 = 1) (h1 : ¬ (2 * 299 - 3).Prime) (h2 : ¬ (3 * 299 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 299 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_300 (hp : Nat.Prime 300) (hm : 300 % 4 = 1) (h1 : ¬ (2 * 300 - 3).Prime) (h2 : ¬ (3 * 300 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 300 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_301 (hp : Nat.Prime 301) (hm : 301 % 4 = 1) (h1 : ¬ (2 * 301 - 3).Prime) (h2 : ¬ (3 * 301 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 301 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (hm : 302 % 4 = 1) (h1 : ¬ (2 * 302 - 3).Prime) (h2 : ¬ (3 * 302 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 302 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_303 (hp : Nat.Prime 303) (hm : 303 % 4 = 1) (h1 : ¬ (2 * 303 - 3).Prime) (h2 : ¬ (3 * 303 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 303 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_304 (hp : Nat.Prime 304) (hm : 304 % 4 = 1) (h1 : ¬ (2 * 304 - 3).Prime) (h2 : ¬ (3 * 304 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 304 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_305 (hp : Nat.Prime 305) (hm : 305 % 4 = 1) (h1 : ¬ (2 * 305 - 3).Prime) (h2 : ¬ (3 * 305 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 305 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (hm : 306 % 4 = 1) (h1 : ¬ (2 * 306 - 3).Prime) (h2 : ¬ (3 * 306 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 306 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_307 (hp : Nat.Prime 307) (hm : 307 % 4 = 1) (h1 : ¬ (2 * 307 - 3).Prime) (h2 : ¬ (3 * 307 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 307 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_308 (hp : Nat.Prime 308) (hm : 308 % 4 = 1) (h1 : ¬ (2 * 308 - 3).Prime) (h2 : ¬ (3 * 308 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 308 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_309 (hp : Nat.Prime 309) (hm : 309 % 4 = 1) (h1 : ¬ (2 * 309 - 3).Prime) (h2 : ¬ (3 * 309 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 309 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (hm : 310 % 4 = 1) (h1 : ¬ (2 * 310 - 3).Prime) (h2 : ¬ (3 * 310 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 310 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_311 (hp : Nat.Prime 311) (hm : 311 % 4 = 1) (h1 : ¬ (2 * 311 - 3).Prime) (h2 : ¬ (3 * 311 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 311 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_312 (hp : Nat.Prime 312) (hm : 312 % 4 = 1) (h1 : ¬ (2 * 312 - 3).Prime) (h2 : ¬ (3 * 312 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 312 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_313 (hp : Nat.Prime 313) (hm : 313 % 4 = 1) (h1 : ¬ (2 * 313 - 3).Prime) (h2 : ¬ (3 * 313 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 313 = c + b * d ∧ (d + b * c).Prime :=
  ⟨24, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) (hm : 314 % 4 = 1) (h1 : ¬ (2 * 314 - 3).Prime) (h2 : ¬ (3 * 314 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 314 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_315 (hp : Nat.Prime 315) (hm : 315 % 4 = 1) (h1 : ¬ (2 * 315 - 3).Prime) (h2 : ¬ (3 * 315 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 315 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_316 (hp : Nat.Prime 316) (hm : 316 % 4 = 1) (h1 : ¬ (2 * 316 - 3).Prime) (h2 : ¬ (3 * 316 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 316 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_317 (hp : Nat.Prime 317) (hm : 317 % 4 = 1) (h1 : ¬ (2 * 317 - 3).Prime) (h2 : ¬ (3 * 317 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 317 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_318 (hp : Nat.Prime 318) (hm : 318 % 4 = 1) (h1 : ¬ (2 * 318 - 3).Prime) (h2 : ¬ (3 * 318 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 318 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_319 (hp : Nat.Prime 319) (hm : 319 % 4 = 1) (h1 : ¬ (2 * 319 - 3).Prime) (h2 : ¬ (3 * 319 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 319 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_320 (hp : Nat.Prime 320) (hm : 320 % 4 = 1) (h1 : ¬ (2 * 320 - 3).Prime) (h2 : ¬ (3 * 320 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 320 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_321 (hp : Nat.Prime 321) (hm : 321 % 4 = 1) (h1 : ¬ (2 * 321 - 3).Prime) (h2 : ¬ (3 * 321 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 321 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (hm : 322 % 4 = 1) (h1 : ¬ (2 * 322 - 3).Prime) (h2 : ¬ (3 * 322 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 322 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_323 (hp : Nat.Prime 323) (hm : 323 % 4 = 1) (h1 : ¬ (2 * 323 - 3).Prime) (h2 : ¬ (3 * 323 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 323 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_324 (hp : Nat.Prime 324) (hm : 324 % 4 = 1) (h1 : ¬ (2 * 324 - 3).Prime) (h2 : ¬ (3 * 324 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 324 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_325 (hp : Nat.Prime 325) (hm : 325 % 4 = 1) (h1 : ¬ (2 * 325 - 3).Prime) (h2 : ¬ (3 * 325 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 325 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (hm : 326 % 4 = 1) (h1 : ¬ (2 * 326 - 3).Prime) (h2 : ¬ (3 * 326 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 326 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_327 (hp : Nat.Prime 327) (hm : 327 % 4 = 1) (h1 : ¬ (2 * 327 - 3).Prime) (h2 : ¬ (3 * 327 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 327 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_328 (hp : Nat.Prime 328) (hm : 328 % 4 = 1) (h1 : ¬ (2 * 328 - 3).Prime) (h2 : ¬ (3 * 328 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 328 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_329 (hp : Nat.Prime 329) (hm : 329 % 4 = 1) (h1 : ¬ (2 * 329 - 3).Prime) (h2 : ¬ (3 * 329 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 329 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (hm : 330 % 4 = 1) (h1 : ¬ (2 * 330 - 3).Prime) (h2 : ¬ (3 * 330 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 330 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_331 (hp : Nat.Prime 331) (hm : 331 % 4 = 1) (h1 : ¬ (2 * 331 - 3).Prime) (h2 : ¬ (3 * 331 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 331 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_332 (hp : Nat.Prime 332) (hm : 332 % 4 = 1) (h1 : ¬ (2 * 332 - 3).Prime) (h2 : ¬ (3 * 332 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 332 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_333 (hp : Nat.Prime 333) (hm : 333 % 4 = 1) (h1 : ¬ (2 * 333 - 3).Prime) (h2 : ¬ (3 * 333 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 333 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (hm : 334 % 4 = 1) (h1 : ¬ (2 * 334 - 3).Prime) (h2 : ¬ (3 * 334 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 334 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_335 (hp : Nat.Prime 335) (hm : 335 % 4 = 1) (h1 : ¬ (2 * 335 - 3).Prime) (h2 : ¬ (3 * 335 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 335 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_336 (hp : Nat.Prime 336) (hm : 336 % 4 = 1) (h1 : ¬ (2 * 336 - 3).Prime) (h2 : ¬ (3 * 336 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 336 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_337 (hp : Nat.Prime 337) (hm : 337 % 4 = 1) (h1 : ¬ (2 * 337 - 3).Prime) (h2 : ¬ (3 * 337 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 337 = c + b * d ∧ (d + b * c).Prime :=
  ⟨19, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) (hm : 338 % 4 = 1) (h1 : ¬ (2 * 338 - 3).Prime) (h2 : ¬ (3 * 338 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 338 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_339 (hp : Nat.Prime 339) (hm : 339 % 4 = 1) (h1 : ¬ (2 * 339 - 3).Prime) (h2 : ¬ (3 * 339 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 339 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_340 (hp : Nat.Prime 340) (hm : 340 % 4 = 1) (h1 : ¬ (2 * 340 - 3).Prime) (h2 : ¬ (3 * 340 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 340 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_341 (hp : Nat.Prime 341) (hm : 341 % 4 = 1) (h1 : ¬ (2 * 341 - 3).Prime) (h2 : ¬ (3 * 341 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 341 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (hm : 342 % 4 = 1) (h1 : ¬ (2 * 342 - 3).Prime) (h2 : ¬ (3 * 342 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 342 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_343 (hp : Nat.Prime 343) (hm : 343 % 4 = 1) (h1 : ¬ (2 * 343 - 3).Prime) (h2 : ¬ (3 * 343 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 343 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_344 (hp : Nat.Prime 344) (hm : 344 % 4 = 1) (h1 : ¬ (2 * 344 - 3).Prime) (h2 : ¬ (3 * 344 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 344 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_345 (hp : Nat.Prime 345) (hm : 345 % 4 = 1) (h1 : ¬ (2 * 345 - 3).Prime) (h2 : ¬ (3 * 345 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 345 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (hm : 346 % 4 = 1) (h1 : ¬ (2 * 346 - 3).Prime) (h2 : ¬ (3 * 346 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 346 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_347 (hp : Nat.Prime 347) (hm : 347 % 4 = 1) (h1 : ¬ (2 * 347 - 3).Prime) (h2 : ¬ (3 * 347 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 347 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_348 (hp : Nat.Prime 348) (hm : 348 % 4 = 1) (h1 : ¬ (2 * 348 - 3).Prime) (h2 : ¬ (3 * 348 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 348 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_349 (hp : Nat.Prime 349) (hm : 349 % 4 = 1) (h1 : ¬ (2 * 349 - 3).Prime) (h2 : ¬ (3 * 349 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 349 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h2
private theorem exists_350 (hp : Nat.Prime 350) (hm : 350 % 4 = 1) (h1 : ¬ (2 * 350 - 3).Prime) (h2 : ¬ (3 * 350 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 350 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_351 (hp : Nat.Prime 351) (hm : 351 % 4 = 1) (h1 : ¬ (2 * 351 - 3).Prime) (h2 : ¬ (3 * 351 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 351 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_352 (hp : Nat.Prime 352) (hm : 352 % 4 = 1) (h1 : ¬ (2 * 352 - 3).Prime) (h2 : ¬ (3 * 352 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 352 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_353 (hp : Nat.Prime 353) (hm : 353 % 4 = 1) (h1 : ¬ (2 * 353 - 3).Prime) (h2 : ¬ (3 * 353 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 353 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h2
private theorem exists_354 (hp : Nat.Prime 354) (hm : 354 % 4 = 1) (h1 : ¬ (2 * 354 - 3).Prime) (h2 : ¬ (3 * 354 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 354 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_355 (hp : Nat.Prime 355) (hm : 355 % 4 = 1) (h1 : ¬ (2 * 355 - 3).Prime) (h2 : ¬ (3 * 355 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 355 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_356 (hp : Nat.Prime 356) (hm : 356 % 4 = 1) (h1 : ¬ (2 * 356 - 3).Prime) (h2 : ¬ (3 * 356 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 356 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_357 (hp : Nat.Prime 357) (hm : 357 % 4 = 1) (h1 : ¬ (2 * 357 - 3).Prime) (h2 : ¬ (3 * 357 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 357 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (hm : 358 % 4 = 1) (h1 : ¬ (2 * 358 - 3).Prime) (h2 : ¬ (3 * 358 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 358 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_359 (hp : Nat.Prime 359) (hm : 359 % 4 = 1) (h1 : ¬ (2 * 359 - 3).Prime) (h2 : ¬ (3 * 359 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 359 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_360 (hp : Nat.Prime 360) (hm : 360 % 4 = 1) (h1 : ¬ (2 * 360 - 3).Prime) (h2 : ¬ (3 * 360 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 360 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_361 (hp : Nat.Prime 361) (hm : 361 % 4 = 1) (h1 : ¬ (2 * 361 - 3).Prime) (h2 : ¬ (3 * 361 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 361 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (hm : 362 % 4 = 1) (h1 : ¬ (2 * 362 - 3).Prime) (h2 : ¬ (3 * 362 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 362 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_363 (hp : Nat.Prime 363) (hm : 363 % 4 = 1) (h1 : ¬ (2 * 363 - 3).Prime) (h2 : ¬ (3 * 363 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 363 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_364 (hp : Nat.Prime 364) (hm : 364 % 4 = 1) (h1 : ¬ (2 * 364 - 3).Prime) (h2 : ¬ (3 * 364 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 364 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_365 (hp : Nat.Prime 365) (hm : 365 % 4 = 1) (h1 : ¬ (2 * 365 - 3).Prime) (h2 : ¬ (3 * 365 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 365 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (hm : 366 % 4 = 1) (h1 : ¬ (2 * 366 - 3).Prime) (h2 : ¬ (3 * 366 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 366 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_367 (hp : Nat.Prime 367) (hm : 367 % 4 = 1) (h1 : ¬ (2 * 367 - 3).Prime) (h2 : ¬ (3 * 367 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 367 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_368 (hp : Nat.Prime 368) (hm : 368 % 4 = 1) (h1 : ¬ (2 * 368 - 3).Prime) (h2 : ¬ (3 * 368 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 368 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_369 (hp : Nat.Prime 369) (hm : 369 % 4 = 1) (h1 : ¬ (2 * 369 - 3).Prime) (h2 : ¬ (3 * 369 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 369 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (hm : 370 % 4 = 1) (h1 : ¬ (2 * 370 - 3).Prime) (h2 : ¬ (3 * 370 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 370 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_371 (hp : Nat.Prime 371) (hm : 371 % 4 = 1) (h1 : ¬ (2 * 371 - 3).Prime) (h2 : ¬ (3 * 371 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 371 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_372 (hp : Nat.Prime 372) (hm : 372 % 4 = 1) (h1 : ¬ (2 * 372 - 3).Prime) (h2 : ¬ (3 * 372 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 372 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_373 (hp : Nat.Prime 373) (hm : 373 % 4 = 1) (h1 : ¬ (2 * 373 - 3).Prime) (h2 : ¬ (3 * 373 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 373 = c + b * d ∧ (d + b * c).Prime :=
  absurd (by norm_num) h1
private theorem exists_374 (hp : Nat.Prime 374) (hm : 374 % 4 = 1) (h1 : ¬ (2 * 374 - 3).Prime) (h2 : ¬ (3 * 374 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 374 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_375 (hp : Nat.Prime 375) (hm : 375 % 4 = 1) (h1 : ¬ (2 * 375 - 3).Prime) (h2 : ¬ (3 * 375 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 375 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_376 (hp : Nat.Prime 376) (hm : 376 % 4 = 1) (h1 : ¬ (2 * 376 - 3).Prime) (h2 : ¬ (3 * 376 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 376 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_377 (hp : Nat.Prime 377) (hm : 377 % 4 = 1) (h1 : ¬ (2 * 377 - 3).Prime) (h2 : ¬ (3 * 377 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 377 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (hm : 378 % 4 = 1) (h1 : ¬ (2 * 378 - 3).Prime) (h2 : ¬ (3 * 378 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 378 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_379 (hp : Nat.Prime 379) (hm : 379 % 4 = 1) (h1 : ¬ (2 * 379 - 3).Prime) (h2 : ¬ (3 * 379 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 379 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_380 (hp : Nat.Prime 380) (hm : 380 % 4 = 1) (h1 : ¬ (2 * 380 - 3).Prime) (h2 : ¬ (3 * 380 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 380 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_381 (hp : Nat.Prime 381) (hm : 381 % 4 = 1) (h1 : ¬ (2 * 381 - 3).Prime) (h2 : ¬ (3 * 381 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 381 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (hm : 382 % 4 = 1) (h1 : ¬ (2 * 382 - 3).Prime) (h2 : ¬ (3 * 382 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 382 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_383 (hp : Nat.Prime 383) (hm : 383 % 4 = 1) (h1 : ¬ (2 * 383 - 3).Prime) (h2 : ¬ (3 * 383 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 383 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_384 (hp : Nat.Prime 384) (hm : 384 % 4 = 1) (h1 : ¬ (2 * 384 - 3).Prime) (h2 : ¬ (3 * 384 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 384 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_385 (hp : Nat.Prime 385) (hm : 385 % 4 = 1) (h1 : ¬ (2 * 385 - 3).Prime) (h2 : ¬ (3 * 385 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 385 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (hm : 386 % 4 = 1) (h1 : ¬ (2 * 386 - 3).Prime) (h2 : ¬ (3 * 386 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 386 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_387 (hp : Nat.Prime 387) (hm : 387 % 4 = 1) (h1 : ¬ (2 * 387 - 3).Prime) (h2 : ¬ (3 * 387 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 387 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_388 (hp : Nat.Prime 388) (hm : 388 % 4 = 1) (h1 : ¬ (2 * 388 - 3).Prime) (h2 : ¬ (3 * 388 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 388 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_389 (hp : Nat.Prime 389) (hm : 389 % 4 = 1) (h1 : ¬ (2 * 389 - 3).Prime) (h2 : ¬ (3 * 389 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 389 = c + b * d ∧ (d + b * c).Prime :=
  ⟨20, 9, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) (hm : 390 % 4 = 1) (h1 : ¬ (2 * 390 - 3).Prime) (h2 : ¬ (3 * 390 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 390 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_391 (hp : Nat.Prime 391) (hm : 391 % 4 = 1) (h1 : ¬ (2 * 391 - 3).Prime) (h2 : ¬ (3 * 391 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 391 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_392 (hp : Nat.Prime 392) (hm : 392 % 4 = 1) (h1 : ¬ (2 * 392 - 3).Prime) (h2 : ¬ (3 * 392 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 392 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_393 (hp : Nat.Prime 393) (hm : 393 % 4 = 1) (h1 : ¬ (2 * 393 - 3).Prime) (h2 : ¬ (3 * 393 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 393 = c + b * d ∧ (d + b * c).Prime :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (hm : 394 % 4 = 1) (h1 : ¬ (2 * 394 - 3).Prime) (h2 : ¬ (3 * 394 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 394 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_395 (hp : Nat.Prime 395) (hm : 395 % 4 = 1) (h1 : ¬ (2 * 395 - 3).Prime) (h2 : ¬ (3 * 395 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 395 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_396 (hp : Nat.Prime 396) (hm : 396 % 4 = 1) (h1 : ¬ (2 * 396 - 3).Prime) (h2 : ¬ (3 * 396 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 396 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_397 (hp : Nat.Prime 397) (hm : 397 % 4 = 1) (h1 : ¬ (2 * 397 - 3).Prime) (h2 : ¬ (3 * 397 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 397 = c + b * d ∧ (d + b * c).Prime :=
  ⟨20, 17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) (hm : 398 % 4 = 1) (h1 : ¬ (2 * 398 - 3).Prime) (h2 : ¬ (3 * 398 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 398 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_399 (hp : Nat.Prime 399) (hm : 399 % 4 = 1) (h1 : ¬ (2 * 399 - 3).Prime) (h2 : ¬ (3 * 399 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 399 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_400 (hp : Nat.Prime 400) (hm : 400 % 4 = 1) (h1 : ¬ (2 * 400 - 3).Prime) (h2 : ¬ (3 * 400 - 8).Prime) : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ 400 = c + b * d ∧ (d + b * c).Prime :=
  by omega
private theorem exists_block_7_26 (p : ℕ) (hlo : 7 ≤ p) (hhi : p ≤ 26) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_7 hp hm h1 h2
  · exact exists_8 hp hm h1 h2
  · exact exists_9 hp hm h1 h2
  · exact exists_10 hp hm h1 h2
  · exact exists_11 hp hm h1 h2
  · exact exists_12 hp hm h1 h2
  · exact exists_13 hp hm h1 h2
  · exact exists_14 hp hm h1 h2
  · exact exists_15 hp hm h1 h2
  · exact exists_16 hp hm h1 h2
  · exact exists_17 hp hm h1 h2
  · exact exists_18 hp hm h1 h2
  · exact exists_19 hp hm h1 h2
  · exact exists_20 hp hm h1 h2
  · exact exists_21 hp hm h1 h2
  · exact exists_22 hp hm h1 h2
  · exact exists_23 hp hm h1 h2
  · exact exists_24 hp hm h1 h2
  · exact exists_25 hp hm h1 h2
  · exact exists_26 hp hm h1 h2
private theorem exists_block_27_46 (p : ℕ) (hlo : 27 ≤ p) (hhi : p ≤ 46) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_27 hp hm h1 h2
  · exact exists_28 hp hm h1 h2
  · exact exists_29 hp hm h1 h2
  · exact exists_30 hp hm h1 h2
  · exact exists_31 hp hm h1 h2
  · exact exists_32 hp hm h1 h2
  · exact exists_33 hp hm h1 h2
  · exact exists_34 hp hm h1 h2
  · exact exists_35 hp hm h1 h2
  · exact exists_36 hp hm h1 h2
  · exact exists_37 hp hm h1 h2
  · exact exists_38 hp hm h1 h2
  · exact exists_39 hp hm h1 h2
  · exact exists_40 hp hm h1 h2
  · exact exists_41 hp hm h1 h2
  · exact exists_42 hp hm h1 h2
  · exact exists_43 hp hm h1 h2
  · exact exists_44 hp hm h1 h2
  · exact exists_45 hp hm h1 h2
  · exact exists_46 hp hm h1 h2
private theorem exists_block_47_66 (p : ℕ) (hlo : 47 ≤ p) (hhi : p ≤ 66) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_47 hp hm h1 h2
  · exact exists_48 hp hm h1 h2
  · exact exists_49 hp hm h1 h2
  · exact exists_50 hp hm h1 h2
  · exact exists_51 hp hm h1 h2
  · exact exists_52 hp hm h1 h2
  · exact exists_53 hp hm h1 h2
  · exact exists_54 hp hm h1 h2
  · exact exists_55 hp hm h1 h2
  · exact exists_56 hp hm h1 h2
  · exact exists_57 hp hm h1 h2
  · exact exists_58 hp hm h1 h2
  · exact exists_59 hp hm h1 h2
  · exact exists_60 hp hm h1 h2
  · exact exists_61 hp hm h1 h2
  · exact exists_62 hp hm h1 h2
  · exact exists_63 hp hm h1 h2
  · exact exists_64 hp hm h1 h2
  · exact exists_65 hp hm h1 h2
  · exact exists_66 hp hm h1 h2
private theorem exists_block_67_86 (p : ℕ) (hlo : 67 ≤ p) (hhi : p ≤ 86) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_67 hp hm h1 h2
  · exact exists_68 hp hm h1 h2
  · exact exists_69 hp hm h1 h2
  · exact exists_70 hp hm h1 h2
  · exact exists_71 hp hm h1 h2
  · exact exists_72 hp hm h1 h2
  · exact exists_73 hp hm h1 h2
  · exact exists_74 hp hm h1 h2
  · exact exists_75 hp hm h1 h2
  · exact exists_76 hp hm h1 h2
  · exact exists_77 hp hm h1 h2
  · exact exists_78 hp hm h1 h2
  · exact exists_79 hp hm h1 h2
  · exact exists_80 hp hm h1 h2
  · exact exists_81 hp hm h1 h2
  · exact exists_82 hp hm h1 h2
  · exact exists_83 hp hm h1 h2
  · exact exists_84 hp hm h1 h2
  · exact exists_85 hp hm h1 h2
  · exact exists_86 hp hm h1 h2
private theorem exists_block_87_106 (p : ℕ) (hlo : 87 ≤ p) (hhi : p ≤ 106) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_87 hp hm h1 h2
  · exact exists_88 hp hm h1 h2
  · exact exists_89 hp hm h1 h2
  · exact exists_90 hp hm h1 h2
  · exact exists_91 hp hm h1 h2
  · exact exists_92 hp hm h1 h2
  · exact exists_93 hp hm h1 h2
  · exact exists_94 hp hm h1 h2
  · exact exists_95 hp hm h1 h2
  · exact exists_96 hp hm h1 h2
  · exact exists_97 hp hm h1 h2
  · exact exists_98 hp hm h1 h2
  · exact exists_99 hp hm h1 h2
  · exact exists_100 hp hm h1 h2
  · exact exists_101 hp hm h1 h2
  · exact exists_102 hp hm h1 h2
  · exact exists_103 hp hm h1 h2
  · exact exists_104 hp hm h1 h2
  · exact exists_105 hp hm h1 h2
  · exact exists_106 hp hm h1 h2
private theorem exists_block_107_126 (p : ℕ) (hlo : 107 ≤ p) (hhi : p ≤ 126) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_107 hp hm h1 h2
  · exact exists_108 hp hm h1 h2
  · exact exists_109 hp hm h1 h2
  · exact exists_110 hp hm h1 h2
  · exact exists_111 hp hm h1 h2
  · exact exists_112 hp hm h1 h2
  · exact exists_113 hp hm h1 h2
  · exact exists_114 hp hm h1 h2
  · exact exists_115 hp hm h1 h2
  · exact exists_116 hp hm h1 h2
  · exact exists_117 hp hm h1 h2
  · exact exists_118 hp hm h1 h2
  · exact exists_119 hp hm h1 h2
  · exact exists_120 hp hm h1 h2
  · exact exists_121 hp hm h1 h2
  · exact exists_122 hp hm h1 h2
  · exact exists_123 hp hm h1 h2
  · exact exists_124 hp hm h1 h2
  · exact exists_125 hp hm h1 h2
  · exact exists_126 hp hm h1 h2
private theorem exists_block_127_146 (p : ℕ) (hlo : 127 ≤ p) (hhi : p ≤ 146) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_127 hp hm h1 h2
  · exact exists_128 hp hm h1 h2
  · exact exists_129 hp hm h1 h2
  · exact exists_130 hp hm h1 h2
  · exact exists_131 hp hm h1 h2
  · exact exists_132 hp hm h1 h2
  · exact exists_133 hp hm h1 h2
  · exact exists_134 hp hm h1 h2
  · exact exists_135 hp hm h1 h2
  · exact exists_136 hp hm h1 h2
  · exact exists_137 hp hm h1 h2
  · exact exists_138 hp hm h1 h2
  · exact exists_139 hp hm h1 h2
  · exact exists_140 hp hm h1 h2
  · exact exists_141 hp hm h1 h2
  · exact exists_142 hp hm h1 h2
  · exact exists_143 hp hm h1 h2
  · exact exists_144 hp hm h1 h2
  · exact exists_145 hp hm h1 h2
  · exact exists_146 hp hm h1 h2
private theorem exists_block_147_166 (p : ℕ) (hlo : 147 ≤ p) (hhi : p ≤ 166) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_147 hp hm h1 h2
  · exact exists_148 hp hm h1 h2
  · exact exists_149 hp hm h1 h2
  · exact exists_150 hp hm h1 h2
  · exact exists_151 hp hm h1 h2
  · exact exists_152 hp hm h1 h2
  · exact exists_153 hp hm h1 h2
  · exact exists_154 hp hm h1 h2
  · exact exists_155 hp hm h1 h2
  · exact exists_156 hp hm h1 h2
  · exact exists_157 hp hm h1 h2
  · exact exists_158 hp hm h1 h2
  · exact exists_159 hp hm h1 h2
  · exact exists_160 hp hm h1 h2
  · exact exists_161 hp hm h1 h2
  · exact exists_162 hp hm h1 h2
  · exact exists_163 hp hm h1 h2
  · exact exists_164 hp hm h1 h2
  · exact exists_165 hp hm h1 h2
  · exact exists_166 hp hm h1 h2
private theorem exists_block_167_186 (p : ℕ) (hlo : 167 ≤ p) (hhi : p ≤ 186) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_167 hp hm h1 h2
  · exact exists_168 hp hm h1 h2
  · exact exists_169 hp hm h1 h2
  · exact exists_170 hp hm h1 h2
  · exact exists_171 hp hm h1 h2
  · exact exists_172 hp hm h1 h2
  · exact exists_173 hp hm h1 h2
  · exact exists_174 hp hm h1 h2
  · exact exists_175 hp hm h1 h2
  · exact exists_176 hp hm h1 h2
  · exact exists_177 hp hm h1 h2
  · exact exists_178 hp hm h1 h2
  · exact exists_179 hp hm h1 h2
  · exact exists_180 hp hm h1 h2
  · exact exists_181 hp hm h1 h2
  · exact exists_182 hp hm h1 h2
  · exact exists_183 hp hm h1 h2
  · exact exists_184 hp hm h1 h2
  · exact exists_185 hp hm h1 h2
  · exact exists_186 hp hm h1 h2
private theorem exists_block_187_206 (p : ℕ) (hlo : 187 ≤ p) (hhi : p ≤ 206) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_187 hp hm h1 h2
  · exact exists_188 hp hm h1 h2
  · exact exists_189 hp hm h1 h2
  · exact exists_190 hp hm h1 h2
  · exact exists_191 hp hm h1 h2
  · exact exists_192 hp hm h1 h2
  · exact exists_193 hp hm h1 h2
  · exact exists_194 hp hm h1 h2
  · exact exists_195 hp hm h1 h2
  · exact exists_196 hp hm h1 h2
  · exact exists_197 hp hm h1 h2
  · exact exists_198 hp hm h1 h2
  · exact exists_199 hp hm h1 h2
  · exact exists_200 hp hm h1 h2
  · exact exists_201 hp hm h1 h2
  · exact exists_202 hp hm h1 h2
  · exact exists_203 hp hm h1 h2
  · exact exists_204 hp hm h1 h2
  · exact exists_205 hp hm h1 h2
  · exact exists_206 hp hm h1 h2
private theorem exists_block_207_226 (p : ℕ) (hlo : 207 ≤ p) (hhi : p ≤ 226) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_207 hp hm h1 h2
  · exact exists_208 hp hm h1 h2
  · exact exists_209 hp hm h1 h2
  · exact exists_210 hp hm h1 h2
  · exact exists_211 hp hm h1 h2
  · exact exists_212 hp hm h1 h2
  · exact exists_213 hp hm h1 h2
  · exact exists_214 hp hm h1 h2
  · exact exists_215 hp hm h1 h2
  · exact exists_216 hp hm h1 h2
  · exact exists_217 hp hm h1 h2
  · exact exists_218 hp hm h1 h2
  · exact exists_219 hp hm h1 h2
  · exact exists_220 hp hm h1 h2
  · exact exists_221 hp hm h1 h2
  · exact exists_222 hp hm h1 h2
  · exact exists_223 hp hm h1 h2
  · exact exists_224 hp hm h1 h2
  · exact exists_225 hp hm h1 h2
  · exact exists_226 hp hm h1 h2
private theorem exists_block_227_246 (p : ℕ) (hlo : 227 ≤ p) (hhi : p ≤ 246) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_227 hp hm h1 h2
  · exact exists_228 hp hm h1 h2
  · exact exists_229 hp hm h1 h2
  · exact exists_230 hp hm h1 h2
  · exact exists_231 hp hm h1 h2
  · exact exists_232 hp hm h1 h2
  · exact exists_233 hp hm h1 h2
  · exact exists_234 hp hm h1 h2
  · exact exists_235 hp hm h1 h2
  · exact exists_236 hp hm h1 h2
  · exact exists_237 hp hm h1 h2
  · exact exists_238 hp hm h1 h2
  · exact exists_239 hp hm h1 h2
  · exact exists_240 hp hm h1 h2
  · exact exists_241 hp hm h1 h2
  · exact exists_242 hp hm h1 h2
  · exact exists_243 hp hm h1 h2
  · exact exists_244 hp hm h1 h2
  · exact exists_245 hp hm h1 h2
  · exact exists_246 hp hm h1 h2
private theorem exists_block_247_266 (p : ℕ) (hlo : 247 ≤ p) (hhi : p ≤ 266) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_247 hp hm h1 h2
  · exact exists_248 hp hm h1 h2
  · exact exists_249 hp hm h1 h2
  · exact exists_250 hp hm h1 h2
  · exact exists_251 hp hm h1 h2
  · exact exists_252 hp hm h1 h2
  · exact exists_253 hp hm h1 h2
  · exact exists_254 hp hm h1 h2
  · exact exists_255 hp hm h1 h2
  · exact exists_256 hp hm h1 h2
  · exact exists_257 hp hm h1 h2
  · exact exists_258 hp hm h1 h2
  · exact exists_259 hp hm h1 h2
  · exact exists_260 hp hm h1 h2
  · exact exists_261 hp hm h1 h2
  · exact exists_262 hp hm h1 h2
  · exact exists_263 hp hm h1 h2
  · exact exists_264 hp hm h1 h2
  · exact exists_265 hp hm h1 h2
  · exact exists_266 hp hm h1 h2
private theorem exists_block_267_286 (p : ℕ) (hlo : 267 ≤ p) (hhi : p ≤ 286) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_267 hp hm h1 h2
  · exact exists_268 hp hm h1 h2
  · exact exists_269 hp hm h1 h2
  · exact exists_270 hp hm h1 h2
  · exact exists_271 hp hm h1 h2
  · exact exists_272 hp hm h1 h2
  · exact exists_273 hp hm h1 h2
  · exact exists_274 hp hm h1 h2
  · exact exists_275 hp hm h1 h2
  · exact exists_276 hp hm h1 h2
  · exact exists_277 hp hm h1 h2
  · exact exists_278 hp hm h1 h2
  · exact exists_279 hp hm h1 h2
  · exact exists_280 hp hm h1 h2
  · exact exists_281 hp hm h1 h2
  · exact exists_282 hp hm h1 h2
  · exact exists_283 hp hm h1 h2
  · exact exists_284 hp hm h1 h2
  · exact exists_285 hp hm h1 h2
  · exact exists_286 hp hm h1 h2
private theorem exists_block_287_306 (p : ℕ) (hlo : 287 ≤ p) (hhi : p ≤ 306) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_287 hp hm h1 h2
  · exact exists_288 hp hm h1 h2
  · exact exists_289 hp hm h1 h2
  · exact exists_290 hp hm h1 h2
  · exact exists_291 hp hm h1 h2
  · exact exists_292 hp hm h1 h2
  · exact exists_293 hp hm h1 h2
  · exact exists_294 hp hm h1 h2
  · exact exists_295 hp hm h1 h2
  · exact exists_296 hp hm h1 h2
  · exact exists_297 hp hm h1 h2
  · exact exists_298 hp hm h1 h2
  · exact exists_299 hp hm h1 h2
  · exact exists_300 hp hm h1 h2
  · exact exists_301 hp hm h1 h2
  · exact exists_302 hp hm h1 h2
  · exact exists_303 hp hm h1 h2
  · exact exists_304 hp hm h1 h2
  · exact exists_305 hp hm h1 h2
  · exact exists_306 hp hm h1 h2
private theorem exists_block_307_326 (p : ℕ) (hlo : 307 ≤ p) (hhi : p ≤ 326) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_307 hp hm h1 h2
  · exact exists_308 hp hm h1 h2
  · exact exists_309 hp hm h1 h2
  · exact exists_310 hp hm h1 h2
  · exact exists_311 hp hm h1 h2
  · exact exists_312 hp hm h1 h2
  · exact exists_313 hp hm h1 h2
  · exact exists_314 hp hm h1 h2
  · exact exists_315 hp hm h1 h2
  · exact exists_316 hp hm h1 h2
  · exact exists_317 hp hm h1 h2
  · exact exists_318 hp hm h1 h2
  · exact exists_319 hp hm h1 h2
  · exact exists_320 hp hm h1 h2
  · exact exists_321 hp hm h1 h2
  · exact exists_322 hp hm h1 h2
  · exact exists_323 hp hm h1 h2
  · exact exists_324 hp hm h1 h2
  · exact exists_325 hp hm h1 h2
  · exact exists_326 hp hm h1 h2
private theorem exists_block_327_346 (p : ℕ) (hlo : 327 ≤ p) (hhi : p ≤ 346) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_327 hp hm h1 h2
  · exact exists_328 hp hm h1 h2
  · exact exists_329 hp hm h1 h2
  · exact exists_330 hp hm h1 h2
  · exact exists_331 hp hm h1 h2
  · exact exists_332 hp hm h1 h2
  · exact exists_333 hp hm h1 h2
  · exact exists_334 hp hm h1 h2
  · exact exists_335 hp hm h1 h2
  · exact exists_336 hp hm h1 h2
  · exact exists_337 hp hm h1 h2
  · exact exists_338 hp hm h1 h2
  · exact exists_339 hp hm h1 h2
  · exact exists_340 hp hm h1 h2
  · exact exists_341 hp hm h1 h2
  · exact exists_342 hp hm h1 h2
  · exact exists_343 hp hm h1 h2
  · exact exists_344 hp hm h1 h2
  · exact exists_345 hp hm h1 h2
  · exact exists_346 hp hm h1 h2
private theorem exists_block_347_366 (p : ℕ) (hlo : 347 ≤ p) (hhi : p ≤ 366) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_347 hp hm h1 h2
  · exact exists_348 hp hm h1 h2
  · exact exists_349 hp hm h1 h2
  · exact exists_350 hp hm h1 h2
  · exact exists_351 hp hm h1 h2
  · exact exists_352 hp hm h1 h2
  · exact exists_353 hp hm h1 h2
  · exact exists_354 hp hm h1 h2
  · exact exists_355 hp hm h1 h2
  · exact exists_356 hp hm h1 h2
  · exact exists_357 hp hm h1 h2
  · exact exists_358 hp hm h1 h2
  · exact exists_359 hp hm h1 h2
  · exact exists_360 hp hm h1 h2
  · exact exists_361 hp hm h1 h2
  · exact exists_362 hp hm h1 h2
  · exact exists_363 hp hm h1 h2
  · exact exists_364 hp hm h1 h2
  · exact exists_365 hp hm h1 h2
  · exact exists_366 hp hm h1 h2
private theorem exists_block_367_386 (p : ℕ) (hlo : 367 ≤ p) (hhi : p ≤ 386) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_367 hp hm h1 h2
  · exact exists_368 hp hm h1 h2
  · exact exists_369 hp hm h1 h2
  · exact exists_370 hp hm h1 h2
  · exact exists_371 hp hm h1 h2
  · exact exists_372 hp hm h1 h2
  · exact exists_373 hp hm h1 h2
  · exact exists_374 hp hm h1 h2
  · exact exists_375 hp hm h1 h2
  · exact exists_376 hp hm h1 h2
  · exact exists_377 hp hm h1 h2
  · exact exists_378 hp hm h1 h2
  · exact exists_379 hp hm h1 h2
  · exact exists_380 hp hm h1 h2
  · exact exists_381 hp hm h1 h2
  · exact exists_382 hp hm h1 h2
  · exact exists_383 hp hm h1 h2
  · exact exists_384 hp hm h1 h2
  · exact exists_385 hp hm h1 h2
  · exact exists_386 hp hm h1 h2
private theorem exists_block_387_400 (p : ℕ) (hlo : 387 ≤ p) (hhi : p ≤ 400) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  interval_cases p
  · exact exists_387 hp hm h1 h2
  · exact exists_388 hp hm h1 h2
  · exact exists_389 hp hm h1 h2
  · exact exists_390 hp hm h1 h2
  · exact exists_391 hp hm h1 h2
  · exact exists_392 hp hm h1 h2
  · exact exists_393 hp hm h1 h2
  · exact exists_394 hp hm h1 h2
  · exact exists_395 hp hm h1 h2
  · exact exists_396 hp hm h1 h2
  · exact exists_397 hp hm h1 h2
  · exact exists_398 hp hm h1 h2
  · exact exists_399 hp hm h1 h2
  · exact exists_400 hp hm h1 h2

private theorem exists_of_range (p : ℕ) (hlo : 7 ≤ p) (hN : p ≤ 400) (hp : Nat.Prime p) (hm : p % 4 = 1) (h1 : ¬ (2 * p - 3).Prime) (h2 : ¬ (3 * p - 8).Prime) :
    ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime := by
  rcases Nat.lt_or_ge p 27 with h27 | h27
  · exact exists_block_7_26 p hlo (Nat.lt_succ_iff.mp h27) hp hm h1 h2
  rcases Nat.lt_or_ge p 47 with h47 | h47
  · exact exists_block_27_46 p h27 (Nat.lt_succ_iff.mp h47) hp hm h1 h2
  rcases Nat.lt_or_ge p 67 with h67 | h67
  · exact exists_block_47_66 p h47 (Nat.lt_succ_iff.mp h67) hp hm h1 h2
  rcases Nat.lt_or_ge p 87 with h87 | h87
  · exact exists_block_67_86 p h67 (Nat.lt_succ_iff.mp h87) hp hm h1 h2
  rcases Nat.lt_or_ge p 107 with h107 | h107
  · exact exists_block_87_106 p h87 (Nat.lt_succ_iff.mp h107) hp hm h1 h2
  rcases Nat.lt_or_ge p 127 with h127 | h127
  · exact exists_block_107_126 p h107 (Nat.lt_succ_iff.mp h127) hp hm h1 h2
  rcases Nat.lt_or_ge p 147 with h147 | h147
  · exact exists_block_127_146 p h127 (Nat.lt_succ_iff.mp h147) hp hm h1 h2
  rcases Nat.lt_or_ge p 167 with h167 | h167
  · exact exists_block_147_166 p h147 (Nat.lt_succ_iff.mp h167) hp hm h1 h2
  rcases Nat.lt_or_ge p 187 with h187 | h187
  · exact exists_block_167_186 p h167 (Nat.lt_succ_iff.mp h187) hp hm h1 h2
  rcases Nat.lt_or_ge p 207 with h207 | h207
  · exact exists_block_187_206 p h187 (Nat.lt_succ_iff.mp h207) hp hm h1 h2
  rcases Nat.lt_or_ge p 227 with h227 | h227
  · exact exists_block_207_226 p h207 (Nat.lt_succ_iff.mp h227) hp hm h1 h2
  rcases Nat.lt_or_ge p 247 with h247 | h247
  · exact exists_block_227_246 p h227 (Nat.lt_succ_iff.mp h247) hp hm h1 h2
  rcases Nat.lt_or_ge p 267 with h267 | h267
  · exact exists_block_247_266 p h247 (Nat.lt_succ_iff.mp h267) hp hm h1 h2
  rcases Nat.lt_or_ge p 287 with h287 | h287
  · exact exists_block_267_286 p h267 (Nat.lt_succ_iff.mp h287) hp hm h1 h2
  rcases Nat.lt_or_ge p 307 with h307 | h307
  · exact exists_block_287_306 p h287 (Nat.lt_succ_iff.mp h307) hp hm h1 h2
  rcases Nat.lt_or_ge p 327 with h327 | h327
  · exact exists_block_307_326 p h307 (Nat.lt_succ_iff.mp h327) hp hm h1 h2
  rcases Nat.lt_or_ge p 347 with h347 | h347
  · exact exists_block_327_346 p h327 (Nat.lt_succ_iff.mp h347) hp hm h1 h2
  rcases Nat.lt_or_ge p 367 with h367 | h367
  · exact exists_block_347_366 p h347 (Nat.lt_succ_iff.mp h367) hp hm h1 h2
  rcases Nat.lt_or_ge p 387 with h387 | h387
  · exact exists_block_367_386 p h367 (Nat.lt_succ_iff.mp h387) hp hm h1 h2
  exact exists_block_387_400 p h387 hN hp hm h1 h2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 400 → p % 4 = 1 → ¬ (2 * p - 3).Prime → ¬ (3 * p - 8).Prime → ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 4 = 1 → ¬ (2 * p - 3).Prime → ¬ (3 * p - 8).Prime → ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧ p = c + b * d ∧ (d + b * c).Prime

theorem H1_holds : H1 := by
  intro p hp hlo hhi hm h1 h2
  exact exists_of_range p hlo hhi hp hm h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a258802_R1.H1 := by
  intro ha hb p hp hlo hm h1 h2
  rcases Nat.lt_or_ge 400 p with h | h
  · exact hb p hp h hm h1 h2
  · exact ha p hp hlo h hm h1 h2

end OMA.R_oeis_a258802_R1_H1_R1
