import OMAReductions.R_oeis_a387947_R3
import Mathlib

/-
  Explicit witnesses for odd m with 27 ≤ m ≤ 350 of H1 of oeis-a387947.R3.
  The leftover is the same statement for odd m > 350.
-/

namespace OMA.R_oeis_a387947_R3_H1_R1

private theorem exists_27 (ho : Odd 27) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 27 ∧ 27 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 27 ∧ 27 ∣ a * (2 * b + a) :=
  ⟨3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 28 ∧ 28 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 28 ∧ 28 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_29 (ho : Odd 29) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 29 ∧ 29 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 29 ∧ 29 ∣ a * (2 * b + a) :=
  absurd ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_30 (ho : Odd 30) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 30 ∧ 30 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 30 ∧ 30 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_31 (ho : Odd 31) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 31 ∧ 31 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 31 ∧ 31 ∣ a * (2 * b + a) :=
  absurd ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_32 (ho : Odd 32) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 32 ∧ 32 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 32 ∧ 32 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_33 (ho : Odd 33) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 33 ∧ 33 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 33 ∧ 33 ∣ a * (2 * b + a) :=
  absurd ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_34 (ho : Odd 34) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 34 ∧ 34 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 34 ∧ 34 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_35 (ho : Odd 35) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 35 ∧ 35 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 35 ∧ 35 ∣ a * (2 * b + a) :=
  absurd ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_36 (ho : Odd 36) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 36 ∧ 36 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 36 ∧ 36 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_37 (ho : Odd 37) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 37 ∧ 37 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 37 ∧ 37 ∣ a * (2 * b + a) :=
  absurd ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_38 (ho : Odd 38) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 38 ∧ 38 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 38 ∧ 38 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_39 (ho : Odd 39) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 39 ∧ 39 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 39 ∧ 39 ∣ a * (2 * b + a) :=
  ⟨13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 40 ∧ 40 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 40 ∧ 40 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_41 (ho : Odd 41) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 41 ∧ 41 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 41 ∧ 41 ∣ a * (2 * b + a) :=
  absurd ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_42 (ho : Odd 42) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 42 ∧ 42 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 42 ∧ 42 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_43 (ho : Odd 43) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 43 ∧ 43 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 43 ∧ 43 ∣ a * (2 * b + a) :=
  absurd ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_44 (ho : Odd 44) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 44 ∧ 44 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 44 ∧ 44 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_45 (ho : Odd 45) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 45 ∧ 45 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 45 ∧ 45 ∣ a * (2 * b + a) :=
  ⟨15, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 46 ∧ 46 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 46 ∧ 46 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_47 (ho : Odd 47) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 47 ∧ 47 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 47 ∧ 47 ∣ a * (2 * b + a) :=
  absurd ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_48 (ho : Odd 48) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 48 ∧ 48 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 48 ∧ 48 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_49 (ho : Odd 49) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 49 ∧ 49 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 49 ∧ 49 ∣ a * (2 * b + a) :=
  ⟨7, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 50 ∧ 50 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 50 ∧ 50 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_51 (ho : Odd 51) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 51 ∧ 51 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 51 ∧ 51 ∣ a * (2 * b + a) :=
  absurd ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_52 (ho : Odd 52) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 52 ∧ 52 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 52 ∧ 52 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_53 (ho : Odd 53) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 53 ∧ 53 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 53 ∧ 53 ∣ a * (2 * b + a) :=
  absurd ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_54 (ho : Odd 54) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 54 ∧ 54 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 54 ∧ 54 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_55 (ho : Odd 55) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 55 ∧ 55 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 55 ∧ 55 ∣ a * (2 * b + a) :=
  ⟨20, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 56 ∧ 56 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 56 ∧ 56 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_57 (ho : Odd 57) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 57 ∧ 57 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 57 ∧ 57 ∣ a * (2 * b + a) :=
  ⟨19, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 58 ∧ 58 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 58 ∧ 58 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_59 (ho : Odd 59) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 59 ∧ 59 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 59 ∧ 59 ∣ a * (2 * b + a) :=
  absurd ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_60 (ho : Odd 60) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 60 ∧ 60 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 60 ∧ 60 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_61 (ho : Odd 61) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 61 ∧ 61 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 61 ∧ 61 ∣ a * (2 * b + a) :=
  absurd ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_62 (ho : Odd 62) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 62 ∧ 62 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 62 ∧ 62 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_63 (ho : Odd 63) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 63 ∧ 63 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 63 ∧ 63 ∣ a * (2 * b + a) :=
  ⟨7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 64 ∧ 64 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 64 ∧ 64 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_65 (ho : Odd 65) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 65 ∧ 65 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 65 ∧ 65 ∣ a * (2 * b + a) :=
  ⟨13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 66 ∧ 66 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 66 ∧ 66 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_67 (ho : Odd 67) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 67 ∧ 67 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 67 ∧ 67 ∣ a * (2 * b + a) :=
  absurd ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_68 (ho : Odd 68) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 68 ∧ 68 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 68 ∧ 68 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_69 (ho : Odd 69) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 69 ∧ 69 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 69 ∧ 69 ∣ a * (2 * b + a) :=
  absurd ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_70 (ho : Odd 70) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 70 ∧ 70 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 70 ∧ 70 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_71 (ho : Odd 71) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 71 ∧ 71 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 71 ∧ 71 ∣ a * (2 * b + a) :=
  absurd ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_72 (ho : Odd 72) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 72 ∧ 72 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 72 ∧ 72 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_73 (ho : Odd 73) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 73 ∧ 73 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 73 ∧ 73 ∣ a * (2 * b + a) :=
  absurd ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_74 (ho : Odd 74) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 74 ∧ 74 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 74 ∧ 74 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_75 (ho : Odd 75) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 75 ∧ 75 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 75 ∧ 75 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 76 ∧ 76 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 76 ∧ 76 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_77 (ho : Odd 77) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 77 ∧ 77 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 77 ∧ 77 ∣ a * (2 * b + a) :=
  ⟨7, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 78 ∧ 78 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 78 ∧ 78 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_79 (ho : Odd 79) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 79 ∧ 79 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 79 ∧ 79 ∣ a * (2 * b + a) :=
  absurd ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_80 (ho : Odd 80) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 80 ∧ 80 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 80 ∧ 80 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_81 (ho : Odd 81) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 81 ∧ 81 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 81 ∧ 81 ∣ a * (2 * b + a) :=
  ⟨27, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 82 ∧ 82 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 82 ∧ 82 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_83 (ho : Odd 83) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 83 ∧ 83 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 83 ∧ 83 ∣ a * (2 * b + a) :=
  absurd ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_84 (ho : Odd 84) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 84 ∧ 84 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 84 ∧ 84 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_85 (ho : Odd 85) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 85 ∧ 85 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 85 ∧ 85 ∣ a * (2 * b + a) :=
  absurd ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_86 (ho : Odd 86) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 86 ∧ 86 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 86 ∧ 86 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_87 (ho : Odd 87) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 87 ∧ 87 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 87 ∧ 87 ∣ a * (2 * b + a) :=
  absurd ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_88 (ho : Odd 88) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 88 ∧ 88 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 88 ∧ 88 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_89 (ho : Odd 89) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 89 ∧ 89 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 89 ∧ 89 ∣ a * (2 * b + a) :=
  absurd ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_90 (ho : Odd 90) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 90 ∧ 90 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 90 ∧ 90 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_91 (ho : Odd 91) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 91 ∧ 91 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 91 ∧ 91 ∣ a * (2 * b + a) :=
  ⟨39, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 92 ∧ 92 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 92 ∧ 92 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_93 (ho : Odd 93) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 93 ∧ 93 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 93 ∧ 93 ∣ a * (2 * b + a) :=
  ⟨27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 94 ∧ 94 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 94 ∧ 94 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_95 (ho : Odd 95) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 95 ∧ 95 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 95 ∧ 95 ∣ a * (2 * b + a) :=
  ⟨38, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 96 ∧ 96 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 96 ∧ 96 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_97 (ho : Odd 97) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 97 ∧ 97 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 97 ∧ 97 ∣ a * (2 * b + a) :=
  absurd ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_98 (ho : Odd 98) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 98 ∧ 98 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 98 ∧ 98 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_99 (ho : Odd 99) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 99 ∧ 99 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 99 ∧ 99 ∣ a * (2 * b + a) :=
  absurd ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_100 (ho : Odd 100) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 100 ∧ 100 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 100 ∧ 100 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_101 (ho : Odd 101) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 101 ∧ 101 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 101 ∧ 101 ∣ a * (2 * b + a) :=
  absurd ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_102 (ho : Odd 102) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 102 ∧ 102 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 102 ∧ 102 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_103 (ho : Odd 103) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 103 ∧ 103 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 103 ∧ 103 ∣ a * (2 * b + a) :=
  absurd ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_104 (ho : Odd 104) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 104 ∧ 104 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 104 ∧ 104 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_105 (ho : Odd 105) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 105 ∧ 105 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 105 ∧ 105 ∣ a * (2 * b + a) :=
  ⟨28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 106 ∧ 106 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 106 ∧ 106 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_107 (ho : Odd 107) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 107 ∧ 107 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 107 ∧ 107 ∣ a * (2 * b + a) :=
  absurd ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_108 (ho : Odd 108) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 108 ∧ 108 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 108 ∧ 108 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_109 (ho : Odd 109) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 109 ∧ 109 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 109 ∧ 109 ∣ a * (2 * b + a) :=
  absurd ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_110 (ho : Odd 110) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 110 ∧ 110 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 110 ∧ 110 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_111 (ho : Odd 111) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 111 ∧ 111 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 111 ∧ 111 ∣ a * (2 * b + a) :=
  ⟨33, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 112 ∧ 112 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 112 ∧ 112 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_113 (ho : Odd 113) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 113 ∧ 113 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 113 ∧ 113 ∣ a * (2 * b + a) :=
  absurd ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_114 (ho : Odd 114) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 114 ∧ 114 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 114 ∧ 114 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_115 (ho : Odd 115) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 115 ∧ 115 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 115 ∧ 115 ∣ a * (2 * b + a) :=
  ⟨46, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 116 ∧ 116 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 116 ∧ 116 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_117 (ho : Odd 117) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 117 ∧ 117 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 117 ∧ 117 ∣ a * (2 * b + a) :=
  ⟨52, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 118 ∧ 118 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 118 ∧ 118 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_119 (ho : Odd 119) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 119 ∧ 119 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 119 ∧ 119 ∣ a * (2 * b + a) :=
  ⟨49, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 120 ∧ 120 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 120 ∧ 120 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_121 (ho : Odd 121) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 121 ∧ 121 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 121 ∧ 121 ∣ a * (2 * b + a) :=
  ⟨22, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 122 ∧ 122 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 122 ∧ 122 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_123 (ho : Odd 123) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 123 ∧ 123 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 123 ∧ 123 ∣ a * (2 * b + a) :=
  absurd ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_124 (ho : Odd 124) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 124 ∧ 124 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 124 ∧ 124 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_125 (ho : Odd 125) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 125 ∧ 125 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 125 ∧ 125 ∣ a * (2 * b + a) :=
  ⟨15, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 126 ∧ 126 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 126 ∧ 126 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_127 (ho : Odd 127) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 127 ∧ 127 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 127 ∧ 127 ∣ a * (2 * b + a) :=
  absurd ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_128 (ho : Odd 128) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 128 ∧ 128 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 128 ∧ 128 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_129 (ho : Odd 129) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 129 ∧ 129 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 129 ∧ 129 ∣ a * (2 * b + a) :=
  ⟨43, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 130 ∧ 130 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 130 ∧ 130 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_131 (ho : Odd 131) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ 131 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 131 ∧ 131 ∣ a * (2 * b + a) :=
  absurd ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_132 (ho : Odd 132) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 132 ∧ 132 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 132 ∧ 132 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_133 (ho : Odd 133) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 133 ∧ 133 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 133 ∧ 133 ∣ a * (2 * b + a) :=
  ⟨19, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 134 ∧ 134 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 134 ∧ 134 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_135 (ho : Odd 135) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 135 ∧ 135 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 135 ∧ 135 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 136 ∧ 136 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 136 ∧ 136 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_137 (ho : Odd 137) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 137 ∧ 137 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 137 ∧ 137 ∣ a * (2 * b + a) :=
  absurd ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_138 (ho : Odd 138) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 138 ∧ 138 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 138 ∧ 138 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_139 (ho : Odd 139) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 139 ∧ 139 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 139 ∧ 139 ∣ a * (2 * b + a) :=
  absurd ⟨139, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_140 (ho : Odd 140) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 140 ∧ 140 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 140 ∧ 140 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_141 (ho : Odd 141) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 141 ∧ 141 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 141 ∧ 141 ∣ a * (2 * b + a) :=
  absurd ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_142 (ho : Odd 142) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 142 ∧ 142 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 142 ∧ 142 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_143 (ho : Odd 143) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 143 ∧ 143 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 143 ∧ 143 ∣ a * (2 * b + a) :=
  absurd ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_144 (ho : Odd 144) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 144 ∧ 144 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 144 ∧ 144 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_145 (ho : Odd 145) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 145 ∧ 145 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 145 ∧ 145 ∣ a * (2 * b + a) :=
  ⟨58, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 146 ∧ 146 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 146 ∧ 146 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_147 (ho : Odd 147) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 147 ∧ 147 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 147 ∧ 147 ∣ a * (2 * b + a) :=
  ⟨49, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 148 ∧ 148 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 148 ∧ 148 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_149 (ho : Odd 149) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 149 ∧ 149 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 149 ∧ 149 ∣ a * (2 * b + a) :=
  absurd ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_150 (ho : Odd 150) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 150 ∧ 150 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 150 ∧ 150 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_151 (ho : Odd 151) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 151 ∧ 151 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 151 ∧ 151 ∣ a * (2 * b + a) :=
  absurd ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_152 (ho : Odd 152) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 152 ∧ 152 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 152 ∧ 152 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_153 (ho : Odd 153) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 153 ∧ 153 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 153 ∧ 153 ∣ a * (2 * b + a) :=
  ⟨34, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 154 ∧ 154 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 154 ∧ 154 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_155 (ho : Odd 155) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 155 ∧ 155 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 155 ∧ 155 ∣ a * (2 * b + a) :=
  ⟨31, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 156 ∧ 156 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 156 ∧ 156 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_157 (ho : Odd 157) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 157 ∧ 157 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 157 ∧ 157 ∣ a * (2 * b + a) :=
  absurd ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_158 (ho : Odd 158) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 158 ∧ 158 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 158 ∧ 158 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_159 (ho : Odd 159) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 159 ∧ 159 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 159 ∧ 159 ∣ a * (2 * b + a) :=
  absurd ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_160 (ho : Odd 160) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 160 ∧ 160 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 160 ∧ 160 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_161 (ho : Odd 161) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 161 ∧ 161 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 161 ∧ 161 ∣ a * (2 * b + a) :=
  absurd ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_162 (ho : Odd 162) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 162 ∧ 162 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 162 ∧ 162 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_163 (ho : Odd 163) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 163 ∧ 163 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 163 ∧ 163 ∣ a * (2 * b + a) :=
  absurd ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_164 (ho : Odd 164) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 164 ∧ 164 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 164 ∧ 164 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_165 (ho : Odd 165) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 165 ∧ 165 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 165 ∧ 165 ∣ a * (2 * b + a) :=
  ⟨55, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (ho : Odd 166) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 166 ∧ 166 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 166 ∧ 166 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_167 (ho : Odd 167) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 167 ∧ 167 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 167 ∧ 167 ∣ a * (2 * b + a) :=
  absurd ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_168 (ho : Odd 168) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 168 ∧ 168 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 168 ∧ 168 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_169 (ho : Odd 169) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 169 ∧ 169 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 169 ∧ 169 ∣ a * (2 * b + a) :=
  ⟨13, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (ho : Odd 170) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 170 ∧ 170 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 170 ∧ 170 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_171 (ho : Odd 171) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 171 ∧ 171 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 171 ∧ 171 ∣ a * (2 * b + a) :=
  ⟨72, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (ho : Odd 172) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 172 ∧ 172 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 172 ∧ 172 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_173 (ho : Odd 173) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 173 ∧ 173 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 173 ∧ 173 ∣ a * (2 * b + a) :=
  absurd ⟨173, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_174 (ho : Odd 174) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 174 ∧ 174 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 174 ∧ 174 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_175 (ho : Odd 175) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 175 ∧ 175 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 175 ∧ 175 ∣ a * (2 * b + a) :=
  ⟨21, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (ho : Odd 176) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 176 ∧ 176 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 176 ∧ 176 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_177 (ho : Odd 177) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 177 ∧ 177 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 177 ∧ 177 ∣ a * (2 * b + a) :=
  absurd ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_178 (ho : Odd 178) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 178 ∧ 178 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 178 ∧ 178 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_179 (ho : Odd 179) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 179 ∧ 179 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 179 ∧ 179 ∣ a * (2 * b + a) :=
  absurd ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_180 (ho : Odd 180) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 180 ∧ 180 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 180 ∧ 180 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_181 (ho : Odd 181) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 181 ∧ 181 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 181 ∧ 181 ∣ a * (2 * b + a) :=
  absurd ⟨181, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_182 (ho : Odd 182) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 182 ∧ 182 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 182 ∧ 182 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_183 (ho : Odd 183) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 183 ∧ 183 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 183 ∧ 183 ∣ a * (2 * b + a) :=
  ⟨51, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (ho : Odd 184) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 184 ∧ 184 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 184 ∧ 184 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_185 (ho : Odd 185) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 185 ∧ 185 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 185 ∧ 185 ∣ a * (2 * b + a) :=
  absurd ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_186 (ho : Odd 186) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 186 ∧ 186 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 186 ∧ 186 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_187 (ho : Odd 187) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 187 ∧ 187 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 187 ∧ 187 ∣ a * (2 * b + a) :=
  ⟨51, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (ho : Odd 188) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 188 ∧ 188 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 188 ∧ 188 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_189 (ho : Odd 189) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 189 ∧ 189 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 189 ∧ 189 ∣ a * (2 * b + a) :=
  ⟨36, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (ho : Odd 190) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 190 ∧ 190 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 190 ∧ 190 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_191 (ho : Odd 191) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 191 ∧ 191 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 191 ∧ 191 ∣ a * (2 * b + a) :=
  absurd ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_192 (ho : Odd 192) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 192 ∧ 192 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 192 ∧ 192 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_193 (ho : Odd 193) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 193 ∧ 193 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 193 ∧ 193 ∣ a * (2 * b + a) :=
  absurd ⟨193, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_194 (ho : Odd 194) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 194 ∧ 194 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 194 ∧ 194 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_195 (ho : Odd 195) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 195 ∧ 195 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 195 ∧ 195 ∣ a * (2 * b + a) :=
  ⟨13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (ho : Odd 196) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 196 ∧ 196 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 196 ∧ 196 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_197 (ho : Odd 197) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 197 ∧ 197 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 197 ∧ 197 ∣ a * (2 * b + a) :=
  absurd ⟨197, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_198 (ho : Odd 198) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 198 ∧ 198 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 198 ∧ 198 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_199 (ho : Odd 199) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 199 ∧ 199 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 199 ∧ 199 ∣ a * (2 * b + a) :=
  absurd ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_200 (ho : Odd 200) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 200 ∧ 200 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 200 ∧ 200 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_201 (ho : Odd 201) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 201 ∧ 201 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 201 ∧ 201 ∣ a * (2 * b + a) :=
  ⟨67, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 202 ∧ 202 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 202 ∧ 202 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_203 (ho : Odd 203) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 203 ∧ 203 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 203 ∧ 203 ∣ a * (2 * b + a) :=
  ⟨87, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 204 ∧ 204 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 204 ∧ 204 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_205 (ho : Odd 205) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 205 ∧ 205 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 205 ∧ 205 ∣ a * (2 * b + a) :=
  ⟨80, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 206 ∧ 206 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 206 ∧ 206 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_207 (ho : Odd 207) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 207 ∧ 207 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 207 ∧ 207 ∣ a * (2 * b + a) :=
  ⟨36, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 208 ∧ 208 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 208 ∧ 208 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_209 (ho : Odd 209) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 209 ∧ 209 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 209 ∧ 209 ∣ a * (2 * b + a) :=
  ⟨55, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 210 ∧ 210 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 210 ∧ 210 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_211 (ho : Odd 211) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 211 ∧ 211 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 211 ∧ 211 ∣ a * (2 * b + a) :=
  absurd ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_212 (ho : Odd 212) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 212 ∧ 212 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 212 ∧ 212 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_213 (ho : Odd 213) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 213 ∧ 213 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 213 ∧ 213 ∣ a * (2 * b + a) :=
  absurd ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_214 (ho : Odd 214) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 214 ∧ 214 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 214 ∧ 214 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_215 (ho : Odd 215) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 215 ∧ 215 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 215 ∧ 215 ∣ a * (2 * b + a) :=
  ⟨43, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 216 ∧ 216 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 216 ∧ 216 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_217 (ho : Odd 217) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 217 ∧ 217 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 217 ∧ 217 ∣ a * (2 * b + a) :=
  ⟨31, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 218 ∧ 218 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 218 ∧ 218 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_219 (ho : Odd 219) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 219 ∧ 219 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 219 ∧ 219 ∣ a * (2 * b + a) :=
  ⟨73, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 220 ∧ 220 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 220 ∧ 220 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_221 (ho : Odd 221) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 221 ∧ 221 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 221 ∧ 221 ∣ a * (2 * b + a) :=
  ⟨13, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 222 ∧ 222 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 222 ∧ 222 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_223 (ho : Odd 223) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 223 ∧ 223 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 223 ∧ 223 ∣ a * (2 * b + a) :=
  absurd ⟨223, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_224 (ho : Odd 224) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 224 ∧ 224 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 224 ∧ 224 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_225 (ho : Odd 225) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 225 ∧ 225 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 225 ∧ 225 ∣ a * (2 * b + a) :=
  ⟨25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 226 ∧ 226 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 226 ∧ 226 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_227 (ho : Odd 227) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 227 ∧ 227 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 227 ∧ 227 ∣ a * (2 * b + a) :=
  absurd ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_228 (ho : Odd 228) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 228 ∧ 228 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 228 ∧ 228 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_229 (ho : Odd 229) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 229 ∧ 229 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 229 ∧ 229 ∣ a * (2 * b + a) :=
  absurd ⟨229, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_230 (ho : Odd 230) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 230 ∧ 230 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 230 ∧ 230 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_231 (ho : Odd 231) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 231 ∧ 231 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 231 ∧ 231 ∣ a * (2 * b + a) :=
  ⟨66, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 232 ∧ 232 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 232 ∧ 232 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_233 (ho : Odd 233) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 233 ∧ 233 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 233 ∧ 233 ∣ a * (2 * b + a) :=
  absurd ⟨233, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_234 (ho : Odd 234) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 234 ∧ 234 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 234 ∧ 234 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_235 (ho : Odd 235) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 235 ∧ 235 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 235 ∧ 235 ∣ a * (2 * b + a) :=
  absurd ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_236 (ho : Odd 236) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 236 ∧ 236 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 236 ∧ 236 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_237 (ho : Odd 237) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 237 ∧ 237 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 237 ∧ 237 ∣ a * (2 * b + a) :=
  ⟨69, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 238 ∧ 238 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 238 ∧ 238 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_239 (ho : Odd 239) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 239 ∧ 239 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 239 ∧ 239 ∣ a * (2 * b + a) :=
  absurd ⟨239, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_240 (ho : Odd 240) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 240 ∧ 240 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 240 ∧ 240 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_241 (ho : Odd 241) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 241 ∧ 241 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 241 ∧ 241 ∣ a * (2 * b + a) :=
  absurd ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_242 (ho : Odd 242) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 242 ∧ 242 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 242 ∧ 242 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_243 (ho : Odd 243) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 243 ∧ 243 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 243 ∧ 243 ∣ a * (2 * b + a) :=
  ⟨75, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 244 ∧ 244 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 244 ∧ 244 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_245 (ho : Odd 245) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 245 ∧ 245 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 245 ∧ 245 ∣ a * (2 * b + a) :=
  ⟨98, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 246 ∧ 246 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 246 ∧ 246 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_247 (ho : Odd 247) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 247 ∧ 247 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 247 ∧ 247 ∣ a * (2 * b + a) :=
  ⟨39, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 248 ∧ 248 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 248 ∧ 248 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_249 (ho : Odd 249) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 249 ∧ 249 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 249 ∧ 249 ∣ a * (2 * b + a) :=
  absurd ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_250 (ho : Odd 250) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 250 ∧ 250 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 250 ∧ 250 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_251 (ho : Odd 251) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 251 ∧ 251 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 251 ∧ 251 ∣ a * (2 * b + a) :=
  absurd ⟨251, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_252 (ho : Odd 252) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 252 ∧ 252 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 252 ∧ 252 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_253 (ho : Odd 253) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 253 ∧ 253 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 253 ∧ 253 ∣ a * (2 * b + a) :=
  ⟨88, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 254 ∧ 254 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 254 ∧ 254 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_255 (ho : Odd 255) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 255 ∧ 255 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 255 ∧ 255 ∣ a * (2 * b + a) :=
  absurd ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_256 (ho : Odd 256) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 256 ∧ 256 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 256 ∧ 256 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_257 (ho : Odd 257) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 257 ∧ 257 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 257 ∧ 257 ∣ a * (2 * b + a) :=
  absurd ⟨257, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_258 (ho : Odd 258) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 258 ∧ 258 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 258 ∧ 258 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_259 (ho : Odd 259) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 259 ∧ 259 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 259 ∧ 259 ∣ a * (2 * b + a) :=
  absurd ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_260 (ho : Odd 260) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 260 ∧ 260 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 260 ∧ 260 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_261 (ho : Odd 261) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 261 ∧ 261 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 261 ∧ 261 ∣ a * (2 * b + a) :=
  absurd ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_262 (ho : Odd 262) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 262 ∧ 262 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 262 ∧ 262 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_263 (ho : Odd 263) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 263 ∧ 263 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 263 ∧ 263 ∣ a * (2 * b + a) :=
  absurd ⟨263, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_264 (ho : Odd 264) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 264 ∧ 264 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 264 ∧ 264 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_265 (ho : Odd 265) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 265 ∧ 265 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 265 ∧ 265 ∣ a * (2 * b + a) :=
  ⟨53, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 266 ∧ 266 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 266 ∧ 266 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_267 (ho : Odd 267) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 267 ∧ 267 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 267 ∧ 267 ∣ a * (2 * b + a) :=
  absurd ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_268 (ho : Odd 268) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 268 ∧ 268 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 268 ∧ 268 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_269 (ho : Odd 269) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 269 ∧ 269 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 269 ∧ 269 ∣ a * (2 * b + a) :=
  absurd ⟨269, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_270 (ho : Odd 270) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 270 ∧ 270 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 270 ∧ 270 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_271 (ho : Odd 271) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 271 ∧ 271 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 271 ∧ 271 ∣ a * (2 * b + a) :=
  absurd ⟨271, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_272 (ho : Odd 272) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 272 ∧ 272 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 272 ∧ 272 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_273 (ho : Odd 273) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 273 ∧ 273 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 273 ∧ 273 ∣ a * (2 * b + a) :=
  ⟨87, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 274 ∧ 274 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 274 ∧ 274 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_275 (ho : Odd 275) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 275 ∧ 275 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 275 ∧ 275 ∣ a * (2 * b + a) :=
  ⟨45, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 276 ∧ 276 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 276 ∧ 276 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_277 (ho : Odd 277) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 277 ∧ 277 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 277 ∧ 277 ∣ a * (2 * b + a) :=
  absurd ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_278 (ho : Odd 278) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 278 ∧ 278 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 278 ∧ 278 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_279 (ho : Odd 279) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 279 ∧ 279 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 279 ∧ 279 ∣ a * (2 * b + a) :=
  ⟨124, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 280 ∧ 280 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 280 ∧ 280 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_281 (ho : Odd 281) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 281 ∧ 281 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 281 ∧ 281 ∣ a * (2 * b + a) :=
  absurd ⟨281, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_282 (ho : Odd 282) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 282 ∧ 282 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 282 ∧ 282 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_283 (ho : Odd 283) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 283 ∧ 283 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 283 ∧ 283 ∣ a * (2 * b + a) :=
  absurd ⟨283, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_284 (ho : Odd 284) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 284 ∧ 284 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 284 ∧ 284 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_285 (ho : Odd 285) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 285 ∧ 285 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 285 ∧ 285 ∣ a * (2 * b + a) :=
  ⟨55, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 286 ∧ 286 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 286 ∧ 286 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_287 (ho : Odd 287) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 287 ∧ 287 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 287 ∧ 287 ∣ a * (2 * b + a) :=
  ⟨82, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 288 ∧ 288 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 288 ∧ 288 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_289 (ho : Odd 289) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 289 ∧ 289 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 289 ∧ 289 ∣ a * (2 * b + a) :=
  ⟨17, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 290 ∧ 290 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 290 ∧ 290 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_291 (ho : Odd 291) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 291 ∧ 291 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 291 ∧ 291 ∣ a * (2 * b + a) :=
  ⟨97, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 292 ∧ 292 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 292 ∧ 292 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_293 (ho : Odd 293) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 293 ∧ 293 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 293 ∧ 293 ∣ a * (2 * b + a) :=
  absurd ⟨293, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_294 (ho : Odd 294) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 294 ∧ 294 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 294 ∧ 294 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_295 (ho : Odd 295) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 295 ∧ 295 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 295 ∧ 295 ∣ a * (2 * b + a) :=
  ⟨118, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 296 ∧ 296 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 296 ∧ 296 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_297 (ho : Odd 297) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 297 ∧ 297 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 297 ∧ 297 ∣ a * (2 * b + a) :=
  ⟨27, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 298 ∧ 298 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 298 ∧ 298 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_299 (ho : Odd 299) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 299 ∧ 299 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 299 ∧ 299 ∣ a * (2 * b + a) :=
  ⟨115, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 300 ∧ 300 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 300 ∧ 300 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_301 (ho : Odd 301) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 301 ∧ 301 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 301 ∧ 301 ∣ a * (2 * b + a) :=
  ⟨129, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 302 ∧ 302 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 302 ∧ 302 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_303 (ho : Odd 303) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 303 ∧ 303 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 303 ∧ 303 ∣ a * (2 * b + a) :=
  absurd ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_304 (ho : Odd 304) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 304 ∧ 304 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 304 ∧ 304 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_305 (ho : Odd 305) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 305 ∧ 305 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 305 ∧ 305 ∣ a * (2 * b + a) :=
  ⟨61, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 306 ∧ 306 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 306 ∧ 306 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_307 (ho : Odd 307) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 307 ∧ 307 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 307 ∧ 307 ∣ a * (2 * b + a) :=
  absurd ⟨307, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_308 (ho : Odd 308) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 308 ∧ 308 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 308 ∧ 308 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_309 (ho : Odd 309) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 309 ∧ 309 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 309 ∧ 309 ∣ a * (2 * b + a) :=
  ⟨93, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 310 ∧ 310 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 310 ∧ 310 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_311 (ho : Odd 311) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 311 ∧ 311 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 311 ∧ 311 ∣ a * (2 * b + a) :=
  absurd ⟨311, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_312 (ho : Odd 312) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 312 ∧ 312 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 312 ∧ 312 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_313 (ho : Odd 313) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 313 ∧ 313 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 313 ∧ 313 ∣ a * (2 * b + a) :=
  absurd ⟨313, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_314 (ho : Odd 314) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 314 ∧ 314 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 314 ∧ 314 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_315 (ho : Odd 315) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 315 ∧ 315 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 315 ∧ 315 ∣ a * (2 * b + a) :=
  ⟨133, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 316 ∧ 316 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 316 ∧ 316 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_317 (ho : Odd 317) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 317 ∧ 317 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 317 ∧ 317 ∣ a * (2 * b + a) :=
  absurd ⟨317, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_318 (ho : Odd 318) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 318 ∧ 318 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 318 ∧ 318 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_319 (ho : Odd 319) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 319 ∧ 319 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 319 ∧ 319 ∣ a * (2 * b + a) :=
  ⟨110, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 320 ∧ 320 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 320 ∧ 320 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_321 (ho : Odd 321) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 321 ∧ 321 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 321 ∧ 321 ∣ a * (2 * b + a) :=
  absurd ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_322 (ho : Odd 322) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 322 ∧ 322 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 322 ∧ 322 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_323 (ho : Odd 323) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 323 ∧ 323 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 323 ∧ 323 ∣ a * (2 * b + a) :=
  absurd ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_324 (ho : Odd 324) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 324 ∧ 324 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 324 ∧ 324 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_325 (ho : Odd 325) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 325 ∧ 325 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 325 ∧ 325 ∣ a * (2 * b + a) :=
  ⟨50, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 326 ∧ 326 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 326 ∧ 326 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_327 (ho : Odd 327) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 327 ∧ 327 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 327 ∧ 327 ∣ a * (2 * b + a) :=
  ⟨87, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 328 ∧ 328 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 328 ∧ 328 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_329 (ho : Odd 329) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 329 ∧ 329 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 329 ∧ 329 ∣ a * (2 * b + a) :=
  ⟨47, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 330 ∧ 330 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 330 ∧ 330 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_331 (ho : Odd 331) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 331 ∧ 331 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 331 ∧ 331 ∣ a * (2 * b + a) :=
  absurd ⟨331, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_332 (ho : Odd 332) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 332 ∧ 332 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 332 ∧ 332 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_333 (ho : Odd 333) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 333 ∧ 333 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 333 ∧ 333 ∣ a * (2 * b + a) :=
  ⟨144, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 334 ∧ 334 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 334 ∧ 334 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_335 (ho : Odd 335) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 335 ∧ 335 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 335 ∧ 335 ∣ a * (2 * b + a) :=
  absurd ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_336 (ho : Odd 336) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 336 ∧ 336 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 336 ∧ 336 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_337 (ho : Odd 337) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 337 ∧ 337 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 337 ∧ 337 ∣ a * (2 * b + a) :=
  absurd ⟨337, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_338 (ho : Odd 338) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 338 ∧ 338 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 338 ∧ 338 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_339 (ho : Odd 339) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 339 ∧ 339 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 339 ∧ 339 ∣ a * (2 * b + a) :=
  absurd ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_340 (ho : Odd 340) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 340 ∧ 340 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 340 ∧ 340 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_341 (ho : Odd 341) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 341 ∧ 341 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 341 ∧ 341 ∣ a * (2 * b + a) :=
  ⟨93, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 342 ∧ 342 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 342 ∧ 342 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_343 (ho : Odd 343) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 343 ∧ 343 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 343 ∧ 343 ∣ a * (2 * b + a) :=
  ⟨21, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 344 ∧ 344 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 344 ∧ 344 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_345 (ho : Odd 345) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 345 ∧ 345 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 345 ∧ 345 ∣ a * (2 * b + a) :=
  ⟨115, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 346 ∧ 346 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 346 ∧ 346 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_347 (ho : Odd 347) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 347 ∧ 347 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 347 ∧ 347 ∣ a * (2 * b + a) :=
  absurd ⟨347, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_348 (ho : Odd 348) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 348 ∧ 348 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 348 ∧ 348 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_349 (ho : Odd 349) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 349 ∧ 349 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 349 ∧ 349 ∣ a * (2 * b + a) :=
  absurd ⟨349, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_350 (ho : Odd 350) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 350 ∧ 350 ∣ p * (p - 2)) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 350 ∧ 350 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_block_27_46 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 46) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_27 ho hnp
  · exact exists_28 ho hnp
  · exact exists_29 ho hnp
  · exact exists_30 ho hnp
  · exact exists_31 ho hnp
  · exact exists_32 ho hnp
  · exact exists_33 ho hnp
  · exact exists_34 ho hnp
  · exact exists_35 ho hnp
  · exact exists_36 ho hnp
  · exact exists_37 ho hnp
  · exact exists_38 ho hnp
  · exact exists_39 ho hnp
  · exact exists_40 ho hnp
  · exact exists_41 ho hnp
  · exact exists_42 ho hnp
  · exact exists_43 ho hnp
  · exact exists_44 ho hnp
  · exact exists_45 ho hnp
  · exact exists_46 ho hnp
private theorem exists_block_47_66 (m : ℕ) (hlo : 47 ≤ m) (hhi : m ≤ 66) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_47 ho hnp
  · exact exists_48 ho hnp
  · exact exists_49 ho hnp
  · exact exists_50 ho hnp
  · exact exists_51 ho hnp
  · exact exists_52 ho hnp
  · exact exists_53 ho hnp
  · exact exists_54 ho hnp
  · exact exists_55 ho hnp
  · exact exists_56 ho hnp
  · exact exists_57 ho hnp
  · exact exists_58 ho hnp
  · exact exists_59 ho hnp
  · exact exists_60 ho hnp
  · exact exists_61 ho hnp
  · exact exists_62 ho hnp
  · exact exists_63 ho hnp
  · exact exists_64 ho hnp
  · exact exists_65 ho hnp
  · exact exists_66 ho hnp
private theorem exists_block_67_86 (m : ℕ) (hlo : 67 ≤ m) (hhi : m ≤ 86) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_67 ho hnp
  · exact exists_68 ho hnp
  · exact exists_69 ho hnp
  · exact exists_70 ho hnp
  · exact exists_71 ho hnp
  · exact exists_72 ho hnp
  · exact exists_73 ho hnp
  · exact exists_74 ho hnp
  · exact exists_75 ho hnp
  · exact exists_76 ho hnp
  · exact exists_77 ho hnp
  · exact exists_78 ho hnp
  · exact exists_79 ho hnp
  · exact exists_80 ho hnp
  · exact exists_81 ho hnp
  · exact exists_82 ho hnp
  · exact exists_83 ho hnp
  · exact exists_84 ho hnp
  · exact exists_85 ho hnp
  · exact exists_86 ho hnp
private theorem exists_block_87_106 (m : ℕ) (hlo : 87 ≤ m) (hhi : m ≤ 106) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_87 ho hnp
  · exact exists_88 ho hnp
  · exact exists_89 ho hnp
  · exact exists_90 ho hnp
  · exact exists_91 ho hnp
  · exact exists_92 ho hnp
  · exact exists_93 ho hnp
  · exact exists_94 ho hnp
  · exact exists_95 ho hnp
  · exact exists_96 ho hnp
  · exact exists_97 ho hnp
  · exact exists_98 ho hnp
  · exact exists_99 ho hnp
  · exact exists_100 ho hnp
  · exact exists_101 ho hnp
  · exact exists_102 ho hnp
  · exact exists_103 ho hnp
  · exact exists_104 ho hnp
  · exact exists_105 ho hnp
  · exact exists_106 ho hnp
private theorem exists_block_107_126 (m : ℕ) (hlo : 107 ≤ m) (hhi : m ≤ 126) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_107 ho hnp
  · exact exists_108 ho hnp
  · exact exists_109 ho hnp
  · exact exists_110 ho hnp
  · exact exists_111 ho hnp
  · exact exists_112 ho hnp
  · exact exists_113 ho hnp
  · exact exists_114 ho hnp
  · exact exists_115 ho hnp
  · exact exists_116 ho hnp
  · exact exists_117 ho hnp
  · exact exists_118 ho hnp
  · exact exists_119 ho hnp
  · exact exists_120 ho hnp
  · exact exists_121 ho hnp
  · exact exists_122 ho hnp
  · exact exists_123 ho hnp
  · exact exists_124 ho hnp
  · exact exists_125 ho hnp
  · exact exists_126 ho hnp
private theorem exists_block_127_146 (m : ℕ) (hlo : 127 ≤ m) (hhi : m ≤ 146) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_127 ho hnp
  · exact exists_128 ho hnp
  · exact exists_129 ho hnp
  · exact exists_130 ho hnp
  · exact exists_131 ho hnp
  · exact exists_132 ho hnp
  · exact exists_133 ho hnp
  · exact exists_134 ho hnp
  · exact exists_135 ho hnp
  · exact exists_136 ho hnp
  · exact exists_137 ho hnp
  · exact exists_138 ho hnp
  · exact exists_139 ho hnp
  · exact exists_140 ho hnp
  · exact exists_141 ho hnp
  · exact exists_142 ho hnp
  · exact exists_143 ho hnp
  · exact exists_144 ho hnp
  · exact exists_145 ho hnp
  · exact exists_146 ho hnp
private theorem exists_block_147_166 (m : ℕ) (hlo : 147 ≤ m) (hhi : m ≤ 166) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_147 ho hnp
  · exact exists_148 ho hnp
  · exact exists_149 ho hnp
  · exact exists_150 ho hnp
  · exact exists_151 ho hnp
  · exact exists_152 ho hnp
  · exact exists_153 ho hnp
  · exact exists_154 ho hnp
  · exact exists_155 ho hnp
  · exact exists_156 ho hnp
  · exact exists_157 ho hnp
  · exact exists_158 ho hnp
  · exact exists_159 ho hnp
  · exact exists_160 ho hnp
  · exact exists_161 ho hnp
  · exact exists_162 ho hnp
  · exact exists_163 ho hnp
  · exact exists_164 ho hnp
  · exact exists_165 ho hnp
  · exact exists_166 ho hnp
private theorem exists_block_167_186 (m : ℕ) (hlo : 167 ≤ m) (hhi : m ≤ 186) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_167 ho hnp
  · exact exists_168 ho hnp
  · exact exists_169 ho hnp
  · exact exists_170 ho hnp
  · exact exists_171 ho hnp
  · exact exists_172 ho hnp
  · exact exists_173 ho hnp
  · exact exists_174 ho hnp
  · exact exists_175 ho hnp
  · exact exists_176 ho hnp
  · exact exists_177 ho hnp
  · exact exists_178 ho hnp
  · exact exists_179 ho hnp
  · exact exists_180 ho hnp
  · exact exists_181 ho hnp
  · exact exists_182 ho hnp
  · exact exists_183 ho hnp
  · exact exists_184 ho hnp
  · exact exists_185 ho hnp
  · exact exists_186 ho hnp
private theorem exists_block_187_206 (m : ℕ) (hlo : 187 ≤ m) (hhi : m ≤ 206) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_187 ho hnp
  · exact exists_188 ho hnp
  · exact exists_189 ho hnp
  · exact exists_190 ho hnp
  · exact exists_191 ho hnp
  · exact exists_192 ho hnp
  · exact exists_193 ho hnp
  · exact exists_194 ho hnp
  · exact exists_195 ho hnp
  · exact exists_196 ho hnp
  · exact exists_197 ho hnp
  · exact exists_198 ho hnp
  · exact exists_199 ho hnp
  · exact exists_200 ho hnp
  · exact exists_201 ho hnp
  · exact exists_202 ho hnp
  · exact exists_203 ho hnp
  · exact exists_204 ho hnp
  · exact exists_205 ho hnp
  · exact exists_206 ho hnp
private theorem exists_block_207_226 (m : ℕ) (hlo : 207 ≤ m) (hhi : m ≤ 226) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_207 ho hnp
  · exact exists_208 ho hnp
  · exact exists_209 ho hnp
  · exact exists_210 ho hnp
  · exact exists_211 ho hnp
  · exact exists_212 ho hnp
  · exact exists_213 ho hnp
  · exact exists_214 ho hnp
  · exact exists_215 ho hnp
  · exact exists_216 ho hnp
  · exact exists_217 ho hnp
  · exact exists_218 ho hnp
  · exact exists_219 ho hnp
  · exact exists_220 ho hnp
  · exact exists_221 ho hnp
  · exact exists_222 ho hnp
  · exact exists_223 ho hnp
  · exact exists_224 ho hnp
  · exact exists_225 ho hnp
  · exact exists_226 ho hnp
private theorem exists_block_227_246 (m : ℕ) (hlo : 227 ≤ m) (hhi : m ≤ 246) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_227 ho hnp
  · exact exists_228 ho hnp
  · exact exists_229 ho hnp
  · exact exists_230 ho hnp
  · exact exists_231 ho hnp
  · exact exists_232 ho hnp
  · exact exists_233 ho hnp
  · exact exists_234 ho hnp
  · exact exists_235 ho hnp
  · exact exists_236 ho hnp
  · exact exists_237 ho hnp
  · exact exists_238 ho hnp
  · exact exists_239 ho hnp
  · exact exists_240 ho hnp
  · exact exists_241 ho hnp
  · exact exists_242 ho hnp
  · exact exists_243 ho hnp
  · exact exists_244 ho hnp
  · exact exists_245 ho hnp
  · exact exists_246 ho hnp
private theorem exists_block_247_266 (m : ℕ) (hlo : 247 ≤ m) (hhi : m ≤ 266) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_247 ho hnp
  · exact exists_248 ho hnp
  · exact exists_249 ho hnp
  · exact exists_250 ho hnp
  · exact exists_251 ho hnp
  · exact exists_252 ho hnp
  · exact exists_253 ho hnp
  · exact exists_254 ho hnp
  · exact exists_255 ho hnp
  · exact exists_256 ho hnp
  · exact exists_257 ho hnp
  · exact exists_258 ho hnp
  · exact exists_259 ho hnp
  · exact exists_260 ho hnp
  · exact exists_261 ho hnp
  · exact exists_262 ho hnp
  · exact exists_263 ho hnp
  · exact exists_264 ho hnp
  · exact exists_265 ho hnp
  · exact exists_266 ho hnp
private theorem exists_block_267_286 (m : ℕ) (hlo : 267 ≤ m) (hhi : m ≤ 286) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_267 ho hnp
  · exact exists_268 ho hnp
  · exact exists_269 ho hnp
  · exact exists_270 ho hnp
  · exact exists_271 ho hnp
  · exact exists_272 ho hnp
  · exact exists_273 ho hnp
  · exact exists_274 ho hnp
  · exact exists_275 ho hnp
  · exact exists_276 ho hnp
  · exact exists_277 ho hnp
  · exact exists_278 ho hnp
  · exact exists_279 ho hnp
  · exact exists_280 ho hnp
  · exact exists_281 ho hnp
  · exact exists_282 ho hnp
  · exact exists_283 ho hnp
  · exact exists_284 ho hnp
  · exact exists_285 ho hnp
  · exact exists_286 ho hnp
private theorem exists_block_287_306 (m : ℕ) (hlo : 287 ≤ m) (hhi : m ≤ 306) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_287 ho hnp
  · exact exists_288 ho hnp
  · exact exists_289 ho hnp
  · exact exists_290 ho hnp
  · exact exists_291 ho hnp
  · exact exists_292 ho hnp
  · exact exists_293 ho hnp
  · exact exists_294 ho hnp
  · exact exists_295 ho hnp
  · exact exists_296 ho hnp
  · exact exists_297 ho hnp
  · exact exists_298 ho hnp
  · exact exists_299 ho hnp
  · exact exists_300 ho hnp
  · exact exists_301 ho hnp
  · exact exists_302 ho hnp
  · exact exists_303 ho hnp
  · exact exists_304 ho hnp
  · exact exists_305 ho hnp
  · exact exists_306 ho hnp
private theorem exists_block_307_326 (m : ℕ) (hlo : 307 ≤ m) (hhi : m ≤ 326) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_307 ho hnp
  · exact exists_308 ho hnp
  · exact exists_309 ho hnp
  · exact exists_310 ho hnp
  · exact exists_311 ho hnp
  · exact exists_312 ho hnp
  · exact exists_313 ho hnp
  · exact exists_314 ho hnp
  · exact exists_315 ho hnp
  · exact exists_316 ho hnp
  · exact exists_317 ho hnp
  · exact exists_318 ho hnp
  · exact exists_319 ho hnp
  · exact exists_320 ho hnp
  · exact exists_321 ho hnp
  · exact exists_322 ho hnp
  · exact exists_323 ho hnp
  · exact exists_324 ho hnp
  · exact exists_325 ho hnp
  · exact exists_326 ho hnp
private theorem exists_block_327_346 (m : ℕ) (hlo : 327 ≤ m) (hhi : m ≤ 346) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_327 ho hnp
  · exact exists_328 ho hnp
  · exact exists_329 ho hnp
  · exact exists_330 ho hnp
  · exact exists_331 ho hnp
  · exact exists_332 ho hnp
  · exact exists_333 ho hnp
  · exact exists_334 ho hnp
  · exact exists_335 ho hnp
  · exact exists_336 ho hnp
  · exact exists_337 ho hnp
  · exact exists_338 ho hnp
  · exact exists_339 ho hnp
  · exact exists_340 ho hnp
  · exact exists_341 ho hnp
  · exact exists_342 ho hnp
  · exact exists_343 ho hnp
  · exact exists_344 ho hnp
  · exact exists_345 ho hnp
  · exact exists_346 ho hnp
private theorem exists_block_347_350 (m : ℕ) (hlo : 347 ≤ m) (hhi : m ≤ 350) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_347 ho hnp
  · exact exists_348 ho hnp
  · exact exists_349 ho hnp
  · exact exists_350 ho hnp

private theorem exists_of_range (m : ℕ) (hlo : 27 ≤ m) (hN : m ≤ 350) (ho : Odd m) (hnp : ¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  rcases Nat.lt_or_ge m 47 with h47 | h47
  · exact exists_block_27_46 m hlo (Nat.lt_succ_iff.mp h47) ho hnp
  rcases Nat.lt_or_ge m 67 with h67 | h67
  · exact exists_block_47_66 m h47 (Nat.lt_succ_iff.mp h67) ho hnp
  rcases Nat.lt_or_ge m 87 with h87 | h87
  · exact exists_block_67_86 m h67 (Nat.lt_succ_iff.mp h87) ho hnp
  rcases Nat.lt_or_ge m 107 with h107 | h107
  · exact exists_block_87_106 m h87 (Nat.lt_succ_iff.mp h107) ho hnp
  rcases Nat.lt_or_ge m 127 with h127 | h127
  · exact exists_block_107_126 m h107 (Nat.lt_succ_iff.mp h127) ho hnp
  rcases Nat.lt_or_ge m 147 with h147 | h147
  · exact exists_block_127_146 m h127 (Nat.lt_succ_iff.mp h147) ho hnp
  rcases Nat.lt_or_ge m 167 with h167 | h167
  · exact exists_block_147_166 m h147 (Nat.lt_succ_iff.mp h167) ho hnp
  rcases Nat.lt_or_ge m 187 with h187 | h187
  · exact exists_block_167_186 m h167 (Nat.lt_succ_iff.mp h187) ho hnp
  rcases Nat.lt_or_ge m 207 with h207 | h207
  · exact exists_block_187_206 m h187 (Nat.lt_succ_iff.mp h207) ho hnp
  rcases Nat.lt_or_ge m 227 with h227 | h227
  · exact exists_block_207_226 m h207 (Nat.lt_succ_iff.mp h227) ho hnp
  rcases Nat.lt_or_ge m 247 with h247 | h247
  · exact exists_block_227_246 m h227 (Nat.lt_succ_iff.mp h247) ho hnp
  rcases Nat.lt_or_ge m 267 with h267 | h267
  · exact exists_block_247_266 m h247 (Nat.lt_succ_iff.mp h267) ho hnp
  rcases Nat.lt_or_ge m 287 with h287 | h287
  · exact exists_block_267_286 m h267 (Nat.lt_succ_iff.mp h287) ho hnp
  rcases Nat.lt_or_ge m 307 with h307 | h307
  · exact exists_block_287_306 m h287 (Nat.lt_succ_iff.mp h307) ho hnp
  rcases Nat.lt_or_ge m 327 with h327 | h327
  · exact exists_block_307_326 m h307 (Nat.lt_succ_iff.mp h327) ho hnp
  rcases Nat.lt_or_ge m 347 with h347 | h347
  · exact exists_block_327_346 m h327 (Nat.lt_succ_iff.mp h347) ho hnp
  exact exists_block_347_350 m h347 hN ho hnp

def H1 : Prop :=
  ∀ m : ℕ, 25 < m → m ≤ 350 → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

def H2 : Prop :=
  ∀ m : ℕ, 350 < m → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi ho hnp
  exact exists_of_range m (by rcases ho with ⟨k, hk⟩; omega) hhi ho hnp

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3.H1 := by
  intro h1 h2 m hlo ho hnp
  rcases Nat.lt_or_ge 350 m with h | h
  · exact h2 m h ho hnp
  · exact h1 m hlo h ho hnp

end OMA.R_oeis_a387947_R3_H1_R1
