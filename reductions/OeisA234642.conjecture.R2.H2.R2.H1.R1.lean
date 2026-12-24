import OMAReductions.R_OeisA234642_conjecture_R2_H2_R2
import Mathlib

/-
  Every prime t with 11 ≤ t ≤ 500 and 2*t - 3 composite has primes 3 ≤ p < q with p + q = 2*t.
  The leftover is every prime t > 500.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H2_R2_H1_R1

private theorem exists_11 (_ : Nat.Prime 11) (hnp : ¬ (2 * 11 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 11 :=
  absurd (by norm_num) hnp
private theorem exists_12 (hp : Nat.Prime 12) (_ : ¬ (2 * 12 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 12 :=
  absurd hp (by norm_num)
private theorem exists_13 (_ : Nat.Prime 13) (hnp : ¬ (2 * 13 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 13 :=
  absurd (by norm_num) hnp
private theorem exists_14 (hp : Nat.Prime 14) (_ : ¬ (2 * 14 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 14 :=
  absurd hp (by norm_num)
private theorem exists_15 (hp : Nat.Prime 15) (_ : ¬ (2 * 15 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 15 :=
  absurd hp (by norm_num)
private theorem exists_16 (hp : Nat.Prime 16) (_ : ¬ (2 * 16 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 16 :=
  absurd hp (by norm_num)
private theorem exists_17 (_ : Nat.Prime 17) (hnp : ¬ (2 * 17 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 17 :=
  absurd (by norm_num) hnp
private theorem exists_18 (hp : Nat.Prime 18) (_ : ¬ (2 * 18 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 18 :=
  absurd hp (by norm_num)
private theorem exists_19 (_ : Nat.Prime 19) (_ : ¬ (2 * 19 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 19 :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hp : Nat.Prime 20) (_ : ¬ (2 * 20 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 20 :=
  absurd hp (by norm_num)
private theorem exists_21 (hp : Nat.Prime 21) (_ : ¬ (2 * 21 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 21 :=
  absurd hp (by norm_num)
private theorem exists_22 (hp : Nat.Prime 22) (_ : ¬ (2 * 22 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 22 :=
  absurd hp (by norm_num)
private theorem exists_23 (_ : Nat.Prime 23) (hnp : ¬ (2 * 23 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 23 :=
  absurd (by norm_num) hnp
private theorem exists_24 (hp : Nat.Prime 24) (_ : ¬ (2 * 24 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 24 :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) (_ : ¬ (2 * 25 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 25 :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) (_ : ¬ (2 * 26 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 26 :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) (_ : ¬ (2 * 27 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 27 :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) (_ : ¬ (2 * 28 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 28 :=
  absurd hp (by norm_num)
private theorem exists_29 (_ : Nat.Prime 29) (_ : ¬ (2 * 29 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 29 :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) (_ : ¬ (2 * 30 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 30 :=
  absurd hp (by norm_num)
private theorem exists_31 (_ : Nat.Prime 31) (hnp : ¬ (2 * 31 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 31 :=
  absurd (by norm_num) hnp
private theorem exists_32 (hp : Nat.Prime 32) (_ : ¬ (2 * 32 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 32 :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) (_ : ¬ (2 * 33 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 33 :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) (_ : ¬ (2 * 34 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 34 :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) (_ : ¬ (2 * 35 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 35 :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) (_ : ¬ (2 * 36 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 36 :=
  absurd hp (by norm_num)
private theorem exists_37 (_ : Nat.Prime 37) (hnp : ¬ (2 * 37 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 37 :=
  absurd (by norm_num) hnp
private theorem exists_38 (hp : Nat.Prime 38) (_ : ¬ (2 * 38 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 38 :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) (_ : ¬ (2 * 39 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 39 :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) (_ : ¬ (2 * 40 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 40 :=
  absurd hp (by norm_num)
private theorem exists_41 (_ : Nat.Prime 41) (hnp : ¬ (2 * 41 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 41 :=
  absurd (by norm_num) hnp
private theorem exists_42 (hp : Nat.Prime 42) (_ : ¬ (2 * 42 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 42 :=
  absurd hp (by norm_num)
private theorem exists_43 (_ : Nat.Prime 43) (hnp : ¬ (2 * 43 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 43 :=
  absurd (by norm_num) hnp
private theorem exists_44 (hp : Nat.Prime 44) (_ : ¬ (2 * 44 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 44 :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) (_ : ¬ (2 * 45 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 45 :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) (_ : ¬ (2 * 46 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 46 :=
  absurd hp (by norm_num)
private theorem exists_47 (_ : Nat.Prime 47) (_ : ¬ (2 * 47 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 47 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) (_ : ¬ (2 * 48 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 48 :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) (_ : ¬ (2 * 49 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 49 :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) (_ : ¬ (2 * 50 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 50 :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) (_ : ¬ (2 * 51 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 51 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) (_ : ¬ (2 * 52 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 52 :=
  absurd hp (by norm_num)
private theorem exists_53 (_ : Nat.Prime 53) (hnp : ¬ (2 * 53 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 53 :=
  absurd (by norm_num) hnp
private theorem exists_54 (hp : Nat.Prime 54) (_ : ¬ (2 * 54 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 54 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) (_ : ¬ (2 * 55 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 55 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) (_ : ¬ (2 * 56 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 56 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) (_ : ¬ (2 * 57 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 57 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) (_ : ¬ (2 * 58 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 58 :=
  absurd hp (by norm_num)
private theorem exists_59 (_ : Nat.Prime 59) (_ : ¬ (2 * 59 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 59 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) (_ : ¬ (2 * 60 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 60 :=
  absurd hp (by norm_num)
private theorem exists_61 (_ : Nat.Prime 61) (_ : ¬ (2 * 61 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 61 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) (_ : ¬ (2 * 62 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 62 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) (_ : ¬ (2 * 63 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 63 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) (_ : ¬ (2 * 64 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 64 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) (_ : ¬ (2 * 65 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 65 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) (_ : ¬ (2 * 66 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 66 :=
  absurd hp (by norm_num)
private theorem exists_67 (_ : Nat.Prime 67) (hnp : ¬ (2 * 67 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 67 :=
  absurd (by norm_num) hnp
private theorem exists_68 (hp : Nat.Prime 68) (_ : ¬ (2 * 68 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 68 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) (_ : ¬ (2 * 69 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 69 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) (_ : ¬ (2 * 70 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 70 :=
  absurd hp (by norm_num)
private theorem exists_71 (_ : Nat.Prime 71) (hnp : ¬ (2 * 71 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 71 :=
  absurd (by norm_num) hnp
private theorem exists_72 (hp : Nat.Prime 72) (_ : ¬ (2 * 72 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 72 :=
  absurd hp (by norm_num)
private theorem exists_73 (_ : Nat.Prime 73) (_ : ¬ (2 * 73 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 73 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) (_ : ¬ (2 * 74 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 74 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) (_ : ¬ (2 * 75 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 75 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) (_ : ¬ (2 * 76 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 76 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) (_ : ¬ (2 * 77 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 77 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) (_ : ¬ (2 * 78 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 78 :=
  absurd hp (by norm_num)
private theorem exists_79 (_ : Nat.Prime 79) (_ : ¬ (2 * 79 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 79 :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) (_ : ¬ (2 * 80 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 80 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) (_ : ¬ (2 * 81 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 81 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) (_ : ¬ (2 * 82 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 82 :=
  absurd hp (by norm_num)
private theorem exists_83 (_ : Nat.Prime 83) (hnp : ¬ (2 * 83 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 83 :=
  absurd (by norm_num) hnp
private theorem exists_84 (hp : Nat.Prime 84) (_ : ¬ (2 * 84 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 84 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) (_ : ¬ (2 * 85 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 85 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) (_ : ¬ (2 * 86 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 86 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) (_ : ¬ (2 * 87 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 87 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) (_ : ¬ (2 * 88 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 88 :=
  absurd hp (by norm_num)
private theorem exists_89 (_ : Nat.Prime 89) (_ : ¬ (2 * 89 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 89 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) (_ : ¬ (2 * 90 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 90 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) (_ : ¬ (2 * 91 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 91 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) (_ : ¬ (2 * 92 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 92 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) (_ : ¬ (2 * 93 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 93 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) (_ : ¬ (2 * 94 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 94 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) (_ : ¬ (2 * 95 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 95 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) (_ : ¬ (2 * 96 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 96 :=
  absurd hp (by norm_num)
private theorem exists_97 (_ : Nat.Prime 97) (hnp : ¬ (2 * 97 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 97 :=
  absurd (by norm_num) hnp
private theorem exists_98 (hp : Nat.Prime 98) (_ : ¬ (2 * 98 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 98 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) (_ : ¬ (2 * 99 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 99 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) (_ : ¬ (2 * 100 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 100 :=
  absurd hp (by norm_num)
private theorem exists_101 (_ : Nat.Prime 101) (hnp : ¬ (2 * 101 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 101 :=
  absurd (by norm_num) hnp
private theorem exists_102 (hp : Nat.Prime 102) (_ : ¬ (2 * 102 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (_ : Nat.Prime 103) (_ : ¬ (2 * 103 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 103 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) (_ : ¬ (2 * 104 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) (_ : ¬ (2 * 105 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) (_ : ¬ (2 * 106 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (_ : Nat.Prime 107) (hnp : ¬ (2 * 107 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 107 :=
  absurd (by norm_num) hnp
private theorem exists_108 (hp : Nat.Prime 108) (_ : ¬ (2 * 108 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (_ : Nat.Prime 109) (_ : ¬ (2 * 109 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 109 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) (_ : ¬ (2 * 110 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) (_ : ¬ (2 * 111 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) (_ : ¬ (2 * 112 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (_ : Nat.Prime 113) (hnp : ¬ (2 * 113 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 113 :=
  absurd (by norm_num) hnp
private theorem exists_114 (hp : Nat.Prime 114) (_ : ¬ (2 * 114 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) (_ : ¬ (2 * 115 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) (_ : ¬ (2 * 116 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) (_ : ¬ (2 * 117 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) (_ : ¬ (2 * 118 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) (_ : ¬ (2 * 119 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) (_ : ¬ (2 * 120 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) (_ : ¬ (2 * 121 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) (_ : ¬ (2 * 122 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) (_ : ¬ (2 * 123 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) (_ : ¬ (2 * 124 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) (_ : ¬ (2 * 125 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) (_ : ¬ (2 * 126 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (_ : Nat.Prime 127) (hnp : ¬ (2 * 127 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 127 :=
  absurd (by norm_num) hnp
private theorem exists_128 (hp : Nat.Prime 128) (_ : ¬ (2 * 128 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) (_ : ¬ (2 * 129 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) (_ : ¬ (2 * 130 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (_ : Nat.Prime 131) (_ : ¬ (2 * 131 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) (_ : ¬ (2 * 132 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) (_ : ¬ (2 * 133 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) (_ : ¬ (2 * 134 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) (_ : ¬ (2 * 135 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) (_ : ¬ (2 * 136 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (_ : Nat.Prime 137) (hnp : ¬ (2 * 137 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 137 :=
  absurd (by norm_num) hnp
private theorem exists_138 (hp : Nat.Prime 138) (_ : ¬ (2 * 138 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (_ : Nat.Prime 139) (_ : ¬ (2 * 139 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 139 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) (_ : ¬ (2 * 140 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) (_ : ¬ (2 * 141 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) (_ : ¬ (2 * 142 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) (_ : ¬ (2 * 143 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) (_ : ¬ (2 * 144 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) (_ : ¬ (2 * 145 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) (_ : ¬ (2 * 146 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) (_ : ¬ (2 * 147 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) (_ : ¬ (2 * 148 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (_ : Nat.Prime 149) (_ : ¬ (2 * 149 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) (_ : ¬ (2 * 150 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (_ : Nat.Prime 151) (_ : ¬ (2 * 151 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 151 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) (_ : ¬ (2 * 152 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) (_ : ¬ (2 * 153 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) (_ : ¬ (2 * 154 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 154 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) (_ : ¬ (2 * 155 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 155 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) (_ : ¬ (2 * 156 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 156 :=
  absurd hp (by norm_num)
private theorem exists_157 (_ : Nat.Prime 157) (hnp : ¬ (2 * 157 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 157 :=
  absurd (by norm_num) hnp
private theorem exists_158 (hp : Nat.Prime 158) (_ : ¬ (2 * 158 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 158 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) (_ : ¬ (2 * 159 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 159 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) (_ : ¬ (2 * 160 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 160 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) (_ : ¬ (2 * 161 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 161 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) (_ : ¬ (2 * 162 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 162 :=
  absurd hp (by norm_num)
private theorem exists_163 (_ : Nat.Prime 163) (_ : ¬ (2 * 163 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 163 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) (_ : ¬ (2 * 164 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 164 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) (_ : ¬ (2 * 165 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 165 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) (_ : ¬ (2 * 166 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 166 :=
  absurd hp (by norm_num)
private theorem exists_167 (_ : Nat.Prime 167) (hnp : ¬ (2 * 167 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 167 :=
  absurd (by norm_num) hnp
private theorem exists_168 (hp : Nat.Prime 168) (_ : ¬ (2 * 168 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 168 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) (_ : ¬ (2 * 169 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 169 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) (_ : ¬ (2 * 170 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 170 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) (_ : ¬ (2 * 171 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 171 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) (_ : ¬ (2 * 172 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 172 :=
  absurd hp (by norm_num)
private theorem exists_173 (_ : Nat.Prime 173) (_ : ¬ (2 * 173 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 173 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) (_ : ¬ (2 * 174 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 174 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) (_ : ¬ (2 * 175 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 175 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) (_ : ¬ (2 * 176 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 176 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) (_ : ¬ (2 * 177 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 177 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) (_ : ¬ (2 * 178 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 178 :=
  absurd hp (by norm_num)
private theorem exists_179 (_ : Nat.Prime 179) (_ : ¬ (2 * 179 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 179 :=
  ⟨5, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) (_ : ¬ (2 * 180 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 180 :=
  absurd hp (by norm_num)
private theorem exists_181 (_ : Nat.Prime 181) (hnp : ¬ (2 * 181 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 181 :=
  absurd (by norm_num) hnp
private theorem exists_182 (hp : Nat.Prime 182) (_ : ¬ (2 * 182 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 182 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) (_ : ¬ (2 * 183 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 183 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) (_ : ¬ (2 * 184 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 184 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) (_ : ¬ (2 * 185 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 185 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) (_ : ¬ (2 * 186 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 186 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) (_ : ¬ (2 * 187 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 187 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) (_ : ¬ (2 * 188 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 188 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) (_ : ¬ (2 * 189 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 189 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) (_ : ¬ (2 * 190 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 190 :=
  absurd hp (by norm_num)
private theorem exists_191 (_ : Nat.Prime 191) (hnp : ¬ (2 * 191 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 191 :=
  absurd (by norm_num) hnp
private theorem exists_192 (hp : Nat.Prime 192) (_ : ¬ (2 * 192 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 192 :=
  absurd hp (by norm_num)
private theorem exists_193 (_ : Nat.Prime 193) (hnp : ¬ (2 * 193 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 193 :=
  absurd (by norm_num) hnp
private theorem exists_194 (hp : Nat.Prime 194) (_ : ¬ (2 * 194 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 194 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) (_ : ¬ (2 * 195 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 195 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) (_ : ¬ (2 * 196 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 196 :=
  absurd hp (by norm_num)
private theorem exists_197 (_ : Nat.Prime 197) (_ : ¬ (2 * 197 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 197 :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) (_ : ¬ (2 * 198 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 198 :=
  absurd hp (by norm_num)
private theorem exists_199 (_ : Nat.Prime 199) (_ : ¬ (2 * 199 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 199 :=
  ⟨19, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) (_ : ¬ (2 * 200 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 200 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) (_ : ¬ (2 * 201 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 201 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) (_ : ¬ (2 * 202 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 202 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) (_ : ¬ (2 * 203 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 203 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) (_ : ¬ (2 * 204 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 204 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) (_ : ¬ (2 * 205 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 205 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) (_ : ¬ (2 * 206 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 206 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) (_ : ¬ (2 * 207 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 207 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) (_ : ¬ (2 * 208 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 208 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) (_ : ¬ (2 * 209 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 209 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) (_ : ¬ (2 * 210 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 210 :=
  absurd hp (by norm_num)
private theorem exists_211 (_ : Nat.Prime 211) (hnp : ¬ (2 * 211 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 211 :=
  absurd (by norm_num) hnp
private theorem exists_212 (hp : Nat.Prime 212) (_ : ¬ (2 * 212 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 212 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) (_ : ¬ (2 * 213 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 213 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) (_ : ¬ (2 * 214 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 214 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) (_ : ¬ (2 * 215 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 215 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) (_ : ¬ (2 * 216 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 216 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) (_ : ¬ (2 * 217 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 217 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) (_ : ¬ (2 * 218 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 218 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) (_ : ¬ (2 * 219 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 219 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) (_ : ¬ (2 * 220 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 220 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) (_ : ¬ (2 * 221 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 221 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) (_ : ¬ (2 * 222 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 222 :=
  absurd hp (by norm_num)
private theorem exists_223 (_ : Nat.Prime 223) (hnp : ¬ (2 * 223 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 223 :=
  absurd (by norm_num) hnp
private theorem exists_224 (hp : Nat.Prime 224) (_ : ¬ (2 * 224 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 224 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) (_ : ¬ (2 * 225 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 225 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) (_ : ¬ (2 * 226 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 226 :=
  absurd hp (by norm_num)
private theorem exists_227 (_ : Nat.Prime 227) (_ : ¬ (2 * 227 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 227 :=
  ⟨5, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) (_ : ¬ (2 * 228 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 228 :=
  absurd hp (by norm_num)
private theorem exists_229 (_ : Nat.Prime 229) (_ : ¬ (2 * 229 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 229 :=
  ⟨19, 439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) (_ : ¬ (2 * 230 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 230 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) (_ : ¬ (2 * 231 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 231 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) (_ : ¬ (2 * 232 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 232 :=
  absurd hp (by norm_num)
private theorem exists_233 (_ : Nat.Prime 233) (hnp : ¬ (2 * 233 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 233 :=
  absurd (by norm_num) hnp
private theorem exists_234 (hp : Nat.Prime 234) (_ : ¬ (2 * 234 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 234 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) (_ : ¬ (2 * 235 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 235 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) (_ : ¬ (2 * 236 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 236 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) (_ : ¬ (2 * 237 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 237 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) (_ : ¬ (2 * 238 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 238 :=
  absurd hp (by norm_num)
private theorem exists_239 (_ : Nat.Prime 239) (_ : ¬ (2 * 239 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 239 :=
  ⟨11, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) (_ : ¬ (2 * 240 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 240 :=
  absurd hp (by norm_num)
private theorem exists_241 (_ : Nat.Prime 241) (hnp : ¬ (2 * 241 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 241 :=
  absurd (by norm_num) hnp
private theorem exists_242 (hp : Nat.Prime 242) (_ : ¬ (2 * 242 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 242 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) (_ : ¬ (2 * 243 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 243 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) (_ : ¬ (2 * 244 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 244 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) (_ : ¬ (2 * 245 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 245 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) (_ : ¬ (2 * 246 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 246 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) (_ : ¬ (2 * 247 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 247 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) (_ : ¬ (2 * 248 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 248 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) (_ : ¬ (2 * 249 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 249 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) (_ : ¬ (2 * 250 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 250 :=
  absurd hp (by norm_num)
private theorem exists_251 (_ : Nat.Prime 251) (hnp : ¬ (2 * 251 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 251 :=
  absurd (by norm_num) hnp
private theorem exists_252 (hp : Nat.Prime 252) (_ : ¬ (2 * 252 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 252 :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) (_ : ¬ (2 * 253 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 253 :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) (_ : ¬ (2 * 254 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 254 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) (_ : ¬ (2 * 255 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 255 :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) (_ : ¬ (2 * 256 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 256 :=
  absurd hp (by norm_num)
private theorem exists_257 (_ : Nat.Prime 257) (_ : ¬ (2 * 257 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 257 :=
  ⟨5, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) (_ : ¬ (2 * 258 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 258 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) (_ : ¬ (2 * 259 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 259 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) (_ : ¬ (2 * 260 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 260 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) (_ : ¬ (2 * 261 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 261 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) (_ : ¬ (2 * 262 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 262 :=
  absurd hp (by norm_num)
private theorem exists_263 (_ : Nat.Prime 263) (hnp : ¬ (2 * 263 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 263 :=
  absurd (by norm_num) hnp
private theorem exists_264 (hp : Nat.Prime 264) (_ : ¬ (2 * 264 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 264 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) (_ : ¬ (2 * 265 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 265 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) (_ : ¬ (2 * 266 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 266 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) (_ : ¬ (2 * 267 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 267 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) (_ : ¬ (2 * 268 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 268 :=
  absurd hp (by norm_num)
private theorem exists_269 (_ : Nat.Prime 269) (_ : ¬ (2 * 269 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 269 :=
  ⟨17, 521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) (_ : ¬ (2 * 270 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 270 :=
  absurd hp (by norm_num)
private theorem exists_271 (_ : Nat.Prime 271) (_ : ¬ (2 * 271 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 271 :=
  ⟨19, 523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hp : Nat.Prime 272) (_ : ¬ (2 * 272 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 272 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) (_ : ¬ (2 * 273 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 273 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) (_ : ¬ (2 * 274 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 274 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) (_ : ¬ (2 * 275 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 275 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) (_ : ¬ (2 * 276 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 276 :=
  absurd hp (by norm_num)
private theorem exists_277 (_ : Nat.Prime 277) (_ : ¬ (2 * 277 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 277 :=
  ⟨7, 547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) (_ : ¬ (2 * 278 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 278 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) (_ : ¬ (2 * 279 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 279 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) (_ : ¬ (2 * 280 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 280 :=
  absurd hp (by norm_num)
private theorem exists_281 (_ : Nat.Prime 281) (_ : ¬ (2 * 281 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 281 :=
  ⟨5, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) (_ : ¬ (2 * 282 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 282 :=
  absurd hp (by norm_num)
private theorem exists_283 (_ : Nat.Prime 283) (hnp : ¬ (2 * 283 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 283 :=
  absurd (by norm_num) hnp
private theorem exists_284 (hp : Nat.Prime 284) (_ : ¬ (2 * 284 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 284 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) (_ : ¬ (2 * 285 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 285 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) (_ : ¬ (2 * 286 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 286 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) (_ : ¬ (2 * 287 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 287 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) (_ : ¬ (2 * 288 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 288 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) (_ : ¬ (2 * 289 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 289 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) (_ : ¬ (2 * 290 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 290 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) (_ : ¬ (2 * 291 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 291 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) (_ : ¬ (2 * 292 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 292 :=
  absurd hp (by norm_num)
private theorem exists_293 (_ : Nat.Prime 293) (_ : ¬ (2 * 293 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 293 :=
  ⟨17, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) (_ : ¬ (2 * 294 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 294 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) (_ : ¬ (2 * 295 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 295 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) (_ : ¬ (2 * 296 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 296 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) (_ : ¬ (2 * 297 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 297 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) (_ : ¬ (2 * 298 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 298 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) (_ : ¬ (2 * 299 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 299 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) (_ : ¬ (2 * 300 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 300 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) (_ : ¬ (2 * 301 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 301 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) (_ : ¬ (2 * 302 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 302 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) (_ : ¬ (2 * 303 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 303 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) (_ : ¬ (2 * 304 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 304 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) (_ : ¬ (2 * 305 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 305 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) (_ : ¬ (2 * 306 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 306 :=
  absurd hp (by norm_num)
private theorem exists_307 (_ : Nat.Prime 307) (_ : ¬ (2 * 307 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 307 :=
  ⟨7, 607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) (_ : ¬ (2 * 308 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 308 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) (_ : ¬ (2 * 309 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 309 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) (_ : ¬ (2 * 310 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 310 :=
  absurd hp (by norm_num)
private theorem exists_311 (_ : Nat.Prime 311) (hnp : ¬ (2 * 311 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 311 :=
  absurd (by norm_num) hnp
private theorem exists_312 (hp : Nat.Prime 312) (_ : ¬ (2 * 312 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 312 :=
  absurd hp (by norm_num)
private theorem exists_313 (_ : Nat.Prime 313) (_ : ¬ (2 * 313 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 313 :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) (_ : ¬ (2 * 314 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 314 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) (_ : ¬ (2 * 315 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 315 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) (_ : ¬ (2 * 316 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 316 :=
  absurd hp (by norm_num)
private theorem exists_317 (_ : Nat.Prime 317) (hnp : ¬ (2 * 317 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 317 :=
  absurd (by norm_num) hnp
private theorem exists_318 (hp : Nat.Prime 318) (_ : ¬ (2 * 318 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 318 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) (_ : ¬ (2 * 319 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 319 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) (_ : ¬ (2 * 320 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 320 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) (_ : ¬ (2 * 321 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 321 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) (_ : ¬ (2 * 322 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 322 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) (_ : ¬ (2 * 323 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 323 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) (_ : ¬ (2 * 324 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 324 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) (_ : ¬ (2 * 325 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 325 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) (_ : ¬ (2 * 326 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 326 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) (_ : ¬ (2 * 327 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 327 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) (_ : ¬ (2 * 328 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 328 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) (_ : ¬ (2 * 329 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 329 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) (_ : ¬ (2 * 330 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 330 :=
  absurd hp (by norm_num)
private theorem exists_331 (_ : Nat.Prime 331) (hnp : ¬ (2 * 331 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 331 :=
  absurd (by norm_num) hnp
private theorem exists_332 (hp : Nat.Prime 332) (_ : ¬ (2 * 332 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 332 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) (_ : ¬ (2 * 333 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 333 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) (_ : ¬ (2 * 334 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 334 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) (_ : ¬ (2 * 335 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 335 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) (_ : ¬ (2 * 336 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 336 :=
  absurd hp (by norm_num)
private theorem exists_337 (_ : Nat.Prime 337) (_ : ¬ (2 * 337 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 337 :=
  ⟨13, 661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) (_ : ¬ (2 * 338 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 338 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) (_ : ¬ (2 * 339 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 339 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) (_ : ¬ (2 * 340 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 340 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) (_ : ¬ (2 * 341 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 341 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) (_ : ¬ (2 * 342 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 342 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) (_ : ¬ (2 * 343 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 343 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) (_ : ¬ (2 * 344 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 344 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) (_ : ¬ (2 * 345 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 345 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) (_ : ¬ (2 * 346 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 346 :=
  absurd hp (by norm_num)
private theorem exists_347 (_ : Nat.Prime 347) (hnp : ¬ (2 * 347 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 347 :=
  absurd (by norm_num) hnp
private theorem exists_348 (hp : Nat.Prime 348) (_ : ¬ (2 * 348 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 348 :=
  absurd hp (by norm_num)
private theorem exists_349 (_ : Nat.Prime 349) (_ : ¬ (2 * 349 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 349 :=
  ⟨7, 691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) (_ : ¬ (2 * 350 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 350 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) (_ : ¬ (2 * 351 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 351 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) (_ : ¬ (2 * 352 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 352 :=
  absurd hp (by norm_num)
private theorem exists_353 (_ : Nat.Prime 353) (_ : ¬ (2 * 353 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 353 :=
  ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) (_ : ¬ (2 * 354 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 354 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) (_ : ¬ (2 * 355 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 355 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) (_ : ¬ (2 * 356 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 356 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) (_ : ¬ (2 * 357 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 357 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) (_ : ¬ (2 * 358 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 358 :=
  absurd hp (by norm_num)
private theorem exists_359 (_ : Nat.Prime 359) (_ : ¬ (2 * 359 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 359 :=
  ⟨17, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) (_ : ¬ (2 * 360 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 360 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) (_ : ¬ (2 * 361 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 361 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) (_ : ¬ (2 * 362 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 362 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) (_ : ¬ (2 * 363 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 363 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) (_ : ¬ (2 * 364 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 364 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) (_ : ¬ (2 * 365 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 365 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) (_ : ¬ (2 * 366 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 366 :=
  absurd hp (by norm_num)
private theorem exists_367 (_ : Nat.Prime 367) (_ : ¬ (2 * 367 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 367 :=
  ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) (_ : ¬ (2 * 368 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 368 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) (_ : ¬ (2 * 369 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 369 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) (_ : ¬ (2 * 370 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 370 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) (_ : ¬ (2 * 371 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 371 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) (_ : ¬ (2 * 372 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 372 :=
  absurd hp (by norm_num)
private theorem exists_373 (_ : Nat.Prime 373) (hnp : ¬ (2 * 373 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 373 :=
  absurd (by norm_num) hnp
private theorem exists_374 (hp : Nat.Prime 374) (_ : ¬ (2 * 374 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 374 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) (_ : ¬ (2 * 375 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 375 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) (_ : ¬ (2 * 376 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 376 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) (_ : ¬ (2 * 377 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 377 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) (_ : ¬ (2 * 378 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 378 :=
  absurd hp (by norm_num)
private theorem exists_379 (_ : Nat.Prime 379) (_ : ¬ (2 * 379 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 379 :=
  ⟨7, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) (_ : ¬ (2 * 380 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 380 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) (_ : ¬ (2 * 381 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 381 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) (_ : ¬ (2 * 382 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 382 :=
  absurd hp (by norm_num)
private theorem exists_383 (_ : Nat.Prime 383) (_ : ¬ (2 * 383 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 383 :=
  ⟨5, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) (_ : ¬ (2 * 384 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 384 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) (_ : ¬ (2 * 385 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 385 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) (_ : ¬ (2 * 386 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 386 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) (_ : ¬ (2 * 387 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 387 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) (_ : ¬ (2 * 388 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 388 :=
  absurd hp (by norm_num)
private theorem exists_389 (_ : Nat.Prime 389) (_ : ¬ (2 * 389 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 389 :=
  ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) (_ : ¬ (2 * 390 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 390 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) (_ : ¬ (2 * 391 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 391 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) (_ : ¬ (2 * 392 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 392 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) (_ : ¬ (2 * 393 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 393 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) (_ : ¬ (2 * 394 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 394 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) (_ : ¬ (2 * 395 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 395 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) (_ : ¬ (2 * 396 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 396 :=
  absurd hp (by norm_num)
private theorem exists_397 (_ : Nat.Prime 397) (_ : ¬ (2 * 397 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 397 :=
  ⟨7, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) (_ : ¬ (2 * 398 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 398 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) (_ : ¬ (2 * 399 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 399 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) (_ : ¬ (2 * 400 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 400 :=
  absurd hp (by norm_num)
private theorem exists_401 (_ : Nat.Prime 401) (_ : ¬ (2 * 401 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 401 :=
  ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) (_ : ¬ (2 * 402 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 402 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) (_ : ¬ (2 * 403 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 403 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) (_ : ¬ (2 * 404 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 404 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) (_ : ¬ (2 * 405 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 405 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) (_ : ¬ (2 * 406 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 406 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) (_ : ¬ (2 * 407 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 407 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) (_ : ¬ (2 * 408 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 408 :=
  absurd hp (by norm_num)
private theorem exists_409 (_ : Nat.Prime 409) (_ : ¬ (2 * 409 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 409 :=
  ⟨7, 811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) (_ : ¬ (2 * 410 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 410 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) (_ : ¬ (2 * 411 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 411 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) (_ : ¬ (2 * 412 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 412 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) (_ : ¬ (2 * 413 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 413 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) (_ : ¬ (2 * 414 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 414 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) (_ : ¬ (2 * 415 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 415 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) (_ : ¬ (2 * 416 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 416 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) (_ : ¬ (2 * 417 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 417 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) (_ : ¬ (2 * 418 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 418 :=
  absurd hp (by norm_num)
private theorem exists_419 (_ : Nat.Prime 419) (_ : ¬ (2 * 419 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 419 :=
  ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) (_ : ¬ (2 * 420 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 420 :=
  absurd hp (by norm_num)
private theorem exists_421 (_ : Nat.Prime 421) (hnp : ¬ (2 * 421 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 421 :=
  absurd (by norm_num) hnp
private theorem exists_422 (hp : Nat.Prime 422) (_ : ¬ (2 * 422 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 422 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) (_ : ¬ (2 * 423 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 423 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) (_ : ¬ (2 * 424 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 424 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) (_ : ¬ (2 * 425 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 425 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) (_ : ¬ (2 * 426 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 426 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) (_ : ¬ (2 * 427 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 427 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) (_ : ¬ (2 * 428 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 428 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) (_ : ¬ (2 * 429 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 429 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) (_ : ¬ (2 * 430 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 430 :=
  absurd hp (by norm_num)
private theorem exists_431 (_ : Nat.Prime 431) (hnp : ¬ (2 * 431 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 431 :=
  absurd (by norm_num) hnp
private theorem exists_432 (hp : Nat.Prime 432) (_ : ¬ (2 * 432 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 432 :=
  absurd hp (by norm_num)
private theorem exists_433 (_ : Nat.Prime 433) (hnp : ¬ (2 * 433 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 433 :=
  absurd (by norm_num) hnp
private theorem exists_434 (hp : Nat.Prime 434) (_ : ¬ (2 * 434 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 434 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) (_ : ¬ (2 * 435 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 435 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) (_ : ¬ (2 * 436 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 436 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) (_ : ¬ (2 * 437 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 437 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) (_ : ¬ (2 * 438 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 438 :=
  absurd hp (by norm_num)
private theorem exists_439 (_ : Nat.Prime 439) (_ : ¬ (2 * 439 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 439 :=
  ⟨19, 859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) (_ : ¬ (2 * 440 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 440 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) (_ : ¬ (2 * 441 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 441 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) (_ : ¬ (2 * 442 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 442 :=
  absurd hp (by norm_num)
private theorem exists_443 (_ : Nat.Prime 443) (hnp : ¬ (2 * 443 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 443 :=
  absurd (by norm_num) hnp
private theorem exists_444 (hp : Nat.Prime 444) (_ : ¬ (2 * 444 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 444 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) (_ : ¬ (2 * 445 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 445 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) (_ : ¬ (2 * 446 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 446 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) (_ : ¬ (2 * 447 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 447 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) (_ : ¬ (2 * 448 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 448 :=
  absurd hp (by norm_num)
private theorem exists_449 (_ : Nat.Prime 449) (_ : ¬ (2 * 449 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 449 :=
  ⟨11, 887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) (_ : ¬ (2 * 450 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 450 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) (_ : ¬ (2 * 451 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 451 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) (_ : ¬ (2 * 452 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 452 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) (_ : ¬ (2 * 453 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 453 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) (_ : ¬ (2 * 454 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 454 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) (_ : ¬ (2 * 455 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 455 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) (_ : ¬ (2 * 456 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 456 :=
  absurd hp (by norm_num)
private theorem exists_457 (_ : Nat.Prime 457) (hnp : ¬ (2 * 457 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 457 :=
  absurd (by norm_num) hnp
private theorem exists_458 (hp : Nat.Prime 458) (_ : ¬ (2 * 458 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 458 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) (_ : ¬ (2 * 459 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 459 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) (_ : ¬ (2 * 460 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 460 :=
  absurd hp (by norm_num)
private theorem exists_461 (_ : Nat.Prime 461) (hnp : ¬ (2 * 461 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 461 :=
  absurd (by norm_num) hnp
private theorem exists_462 (hp : Nat.Prime 462) (_ : ¬ (2 * 462 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 462 :=
  absurd hp (by norm_num)
private theorem exists_463 (_ : Nat.Prime 463) (_ : ¬ (2 * 463 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 463 :=
  ⟨7, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) (_ : ¬ (2 * 464 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 464 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) (_ : ¬ (2 * 465 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 465 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) (_ : ¬ (2 * 466 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 466 :=
  absurd hp (by norm_num)
private theorem exists_467 (_ : Nat.Prime 467) (_ : ¬ (2 * 467 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 467 :=
  ⟨5, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) (_ : ¬ (2 * 468 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 468 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) (_ : ¬ (2 * 469 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 469 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) (_ : ¬ (2 * 470 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 470 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) (_ : ¬ (2 * 471 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 471 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) (_ : ¬ (2 * 472 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 472 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) (_ : ¬ (2 * 473 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 473 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) (_ : ¬ (2 * 474 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 474 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) (_ : ¬ (2 * 475 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 475 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) (_ : ¬ (2 * 476 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 476 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) (_ : ¬ (2 * 477 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 477 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) (_ : ¬ (2 * 478 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 478 :=
  absurd hp (by norm_num)
private theorem exists_479 (_ : Nat.Prime 479) (_ : ¬ (2 * 479 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 479 :=
  ⟨5, 953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) (_ : ¬ (2 * 480 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 480 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) (_ : ¬ (2 * 481 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 481 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) (_ : ¬ (2 * 482 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 482 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) (_ : ¬ (2 * 483 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 483 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) (_ : ¬ (2 * 484 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 484 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) (_ : ¬ (2 * 485 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 485 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) (_ : ¬ (2 * 486 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 486 :=
  absurd hp (by norm_num)
private theorem exists_487 (_ : Nat.Prime 487) (hnp : ¬ (2 * 487 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 487 :=
  absurd (by norm_num) hnp
private theorem exists_488 (hp : Nat.Prime 488) (_ : ¬ (2 * 488 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 488 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) (_ : ¬ (2 * 489 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 489 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) (_ : ¬ (2 * 490 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 490 :=
  absurd hp (by norm_num)
private theorem exists_491 (_ : Nat.Prime 491) (_ : ¬ (2 * 491 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 491 :=
  ⟨5, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) (_ : ¬ (2 * 492 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 492 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) (_ : ¬ (2 * 493 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 493 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) (_ : ¬ (2 * 494 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 494 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) (_ : ¬ (2 * 495 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 495 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) (_ : ¬ (2 * 496 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 496 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) (_ : ¬ (2 * 497 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 497 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) (_ : ¬ (2 * 498 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 498 :=
  absurd hp (by norm_num)
private theorem exists_499 (_ : Nat.Prime 499) (_ : ¬ (2 * 499 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 499 :=
  ⟨7, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) (_ : ¬ (2 * 500 - 3).Prime) : ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * 500 :=
  absurd hp (by norm_num)
private theorem exists_block_11_30 (t : ℕ) (hlo : 11 ≤ t) (hhi : t ≤ 30) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_11 hp hnp
  · exact exists_12 hp hnp
  · exact exists_13 hp hnp
  · exact exists_14 hp hnp
  · exact exists_15 hp hnp
  · exact exists_16 hp hnp
  · exact exists_17 hp hnp
  · exact exists_18 hp hnp
  · exact exists_19 hp hnp
  · exact exists_20 hp hnp
  · exact exists_21 hp hnp
  · exact exists_22 hp hnp
  · exact exists_23 hp hnp
  · exact exists_24 hp hnp
  · exact exists_25 hp hnp
  · exact exists_26 hp hnp
  · exact exists_27 hp hnp
  · exact exists_28 hp hnp
  · exact exists_29 hp hnp
  · exact exists_30 hp hnp
private theorem exists_block_31_50 (t : ℕ) (hlo : 31 ≤ t) (hhi : t ≤ 50) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_31 hp hnp
  · exact exists_32 hp hnp
  · exact exists_33 hp hnp
  · exact exists_34 hp hnp
  · exact exists_35 hp hnp
  · exact exists_36 hp hnp
  · exact exists_37 hp hnp
  · exact exists_38 hp hnp
  · exact exists_39 hp hnp
  · exact exists_40 hp hnp
  · exact exists_41 hp hnp
  · exact exists_42 hp hnp
  · exact exists_43 hp hnp
  · exact exists_44 hp hnp
  · exact exists_45 hp hnp
  · exact exists_46 hp hnp
  · exact exists_47 hp hnp
  · exact exists_48 hp hnp
  · exact exists_49 hp hnp
  · exact exists_50 hp hnp
private theorem exists_block_51_70 (t : ℕ) (hlo : 51 ≤ t) (hhi : t ≤ 70) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_51 hp hnp
  · exact exists_52 hp hnp
  · exact exists_53 hp hnp
  · exact exists_54 hp hnp
  · exact exists_55 hp hnp
  · exact exists_56 hp hnp
  · exact exists_57 hp hnp
  · exact exists_58 hp hnp
  · exact exists_59 hp hnp
  · exact exists_60 hp hnp
  · exact exists_61 hp hnp
  · exact exists_62 hp hnp
  · exact exists_63 hp hnp
  · exact exists_64 hp hnp
  · exact exists_65 hp hnp
  · exact exists_66 hp hnp
  · exact exists_67 hp hnp
  · exact exists_68 hp hnp
  · exact exists_69 hp hnp
  · exact exists_70 hp hnp
private theorem exists_block_71_90 (t : ℕ) (hlo : 71 ≤ t) (hhi : t ≤ 90) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_71 hp hnp
  · exact exists_72 hp hnp
  · exact exists_73 hp hnp
  · exact exists_74 hp hnp
  · exact exists_75 hp hnp
  · exact exists_76 hp hnp
  · exact exists_77 hp hnp
  · exact exists_78 hp hnp
  · exact exists_79 hp hnp
  · exact exists_80 hp hnp
  · exact exists_81 hp hnp
  · exact exists_82 hp hnp
  · exact exists_83 hp hnp
  · exact exists_84 hp hnp
  · exact exists_85 hp hnp
  · exact exists_86 hp hnp
  · exact exists_87 hp hnp
  · exact exists_88 hp hnp
  · exact exists_89 hp hnp
  · exact exists_90 hp hnp
private theorem exists_block_91_110 (t : ℕ) (hlo : 91 ≤ t) (hhi : t ≤ 110) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_91 hp hnp
  · exact exists_92 hp hnp
  · exact exists_93 hp hnp
  · exact exists_94 hp hnp
  · exact exists_95 hp hnp
  · exact exists_96 hp hnp
  · exact exists_97 hp hnp
  · exact exists_98 hp hnp
  · exact exists_99 hp hnp
  · exact exists_100 hp hnp
  · exact exists_101 hp hnp
  · exact exists_102 hp hnp
  · exact exists_103 hp hnp
  · exact exists_104 hp hnp
  · exact exists_105 hp hnp
  · exact exists_106 hp hnp
  · exact exists_107 hp hnp
  · exact exists_108 hp hnp
  · exact exists_109 hp hnp
  · exact exists_110 hp hnp
private theorem exists_block_111_130 (t : ℕ) (hlo : 111 ≤ t) (hhi : t ≤ 130) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_111 hp hnp
  · exact exists_112 hp hnp
  · exact exists_113 hp hnp
  · exact exists_114 hp hnp
  · exact exists_115 hp hnp
  · exact exists_116 hp hnp
  · exact exists_117 hp hnp
  · exact exists_118 hp hnp
  · exact exists_119 hp hnp
  · exact exists_120 hp hnp
  · exact exists_121 hp hnp
  · exact exists_122 hp hnp
  · exact exists_123 hp hnp
  · exact exists_124 hp hnp
  · exact exists_125 hp hnp
  · exact exists_126 hp hnp
  · exact exists_127 hp hnp
  · exact exists_128 hp hnp
  · exact exists_129 hp hnp
  · exact exists_130 hp hnp
private theorem exists_block_131_150 (t : ℕ) (hlo : 131 ≤ t) (hhi : t ≤ 150) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_131 hp hnp
  · exact exists_132 hp hnp
  · exact exists_133 hp hnp
  · exact exists_134 hp hnp
  · exact exists_135 hp hnp
  · exact exists_136 hp hnp
  · exact exists_137 hp hnp
  · exact exists_138 hp hnp
  · exact exists_139 hp hnp
  · exact exists_140 hp hnp
  · exact exists_141 hp hnp
  · exact exists_142 hp hnp
  · exact exists_143 hp hnp
  · exact exists_144 hp hnp
  · exact exists_145 hp hnp
  · exact exists_146 hp hnp
  · exact exists_147 hp hnp
  · exact exists_148 hp hnp
  · exact exists_149 hp hnp
  · exact exists_150 hp hnp
private theorem exists_block_151_170 (t : ℕ) (hlo : 151 ≤ t) (hhi : t ≤ 170) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_151 hp hnp
  · exact exists_152 hp hnp
  · exact exists_153 hp hnp
  · exact exists_154 hp hnp
  · exact exists_155 hp hnp
  · exact exists_156 hp hnp
  · exact exists_157 hp hnp
  · exact exists_158 hp hnp
  · exact exists_159 hp hnp
  · exact exists_160 hp hnp
  · exact exists_161 hp hnp
  · exact exists_162 hp hnp
  · exact exists_163 hp hnp
  · exact exists_164 hp hnp
  · exact exists_165 hp hnp
  · exact exists_166 hp hnp
  · exact exists_167 hp hnp
  · exact exists_168 hp hnp
  · exact exists_169 hp hnp
  · exact exists_170 hp hnp
private theorem exists_block_171_190 (t : ℕ) (hlo : 171 ≤ t) (hhi : t ≤ 190) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_171 hp hnp
  · exact exists_172 hp hnp
  · exact exists_173 hp hnp
  · exact exists_174 hp hnp
  · exact exists_175 hp hnp
  · exact exists_176 hp hnp
  · exact exists_177 hp hnp
  · exact exists_178 hp hnp
  · exact exists_179 hp hnp
  · exact exists_180 hp hnp
  · exact exists_181 hp hnp
  · exact exists_182 hp hnp
  · exact exists_183 hp hnp
  · exact exists_184 hp hnp
  · exact exists_185 hp hnp
  · exact exists_186 hp hnp
  · exact exists_187 hp hnp
  · exact exists_188 hp hnp
  · exact exists_189 hp hnp
  · exact exists_190 hp hnp
private theorem exists_block_191_210 (t : ℕ) (hlo : 191 ≤ t) (hhi : t ≤ 210) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_191 hp hnp
  · exact exists_192 hp hnp
  · exact exists_193 hp hnp
  · exact exists_194 hp hnp
  · exact exists_195 hp hnp
  · exact exists_196 hp hnp
  · exact exists_197 hp hnp
  · exact exists_198 hp hnp
  · exact exists_199 hp hnp
  · exact exists_200 hp hnp
  · exact exists_201 hp hnp
  · exact exists_202 hp hnp
  · exact exists_203 hp hnp
  · exact exists_204 hp hnp
  · exact exists_205 hp hnp
  · exact exists_206 hp hnp
  · exact exists_207 hp hnp
  · exact exists_208 hp hnp
  · exact exists_209 hp hnp
  · exact exists_210 hp hnp
private theorem exists_block_211_230 (t : ℕ) (hlo : 211 ≤ t) (hhi : t ≤ 230) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_211 hp hnp
  · exact exists_212 hp hnp
  · exact exists_213 hp hnp
  · exact exists_214 hp hnp
  · exact exists_215 hp hnp
  · exact exists_216 hp hnp
  · exact exists_217 hp hnp
  · exact exists_218 hp hnp
  · exact exists_219 hp hnp
  · exact exists_220 hp hnp
  · exact exists_221 hp hnp
  · exact exists_222 hp hnp
  · exact exists_223 hp hnp
  · exact exists_224 hp hnp
  · exact exists_225 hp hnp
  · exact exists_226 hp hnp
  · exact exists_227 hp hnp
  · exact exists_228 hp hnp
  · exact exists_229 hp hnp
  · exact exists_230 hp hnp
private theorem exists_block_231_250 (t : ℕ) (hlo : 231 ≤ t) (hhi : t ≤ 250) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_231 hp hnp
  · exact exists_232 hp hnp
  · exact exists_233 hp hnp
  · exact exists_234 hp hnp
  · exact exists_235 hp hnp
  · exact exists_236 hp hnp
  · exact exists_237 hp hnp
  · exact exists_238 hp hnp
  · exact exists_239 hp hnp
  · exact exists_240 hp hnp
  · exact exists_241 hp hnp
  · exact exists_242 hp hnp
  · exact exists_243 hp hnp
  · exact exists_244 hp hnp
  · exact exists_245 hp hnp
  · exact exists_246 hp hnp
  · exact exists_247 hp hnp
  · exact exists_248 hp hnp
  · exact exists_249 hp hnp
  · exact exists_250 hp hnp
private theorem exists_block_251_270 (t : ℕ) (hlo : 251 ≤ t) (hhi : t ≤ 270) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_251 hp hnp
  · exact exists_252 hp hnp
  · exact exists_253 hp hnp
  · exact exists_254 hp hnp
  · exact exists_255 hp hnp
  · exact exists_256 hp hnp
  · exact exists_257 hp hnp
  · exact exists_258 hp hnp
  · exact exists_259 hp hnp
  · exact exists_260 hp hnp
  · exact exists_261 hp hnp
  · exact exists_262 hp hnp
  · exact exists_263 hp hnp
  · exact exists_264 hp hnp
  · exact exists_265 hp hnp
  · exact exists_266 hp hnp
  · exact exists_267 hp hnp
  · exact exists_268 hp hnp
  · exact exists_269 hp hnp
  · exact exists_270 hp hnp
private theorem exists_block_271_290 (t : ℕ) (hlo : 271 ≤ t) (hhi : t ≤ 290) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_271 hp hnp
  · exact exists_272 hp hnp
  · exact exists_273 hp hnp
  · exact exists_274 hp hnp
  · exact exists_275 hp hnp
  · exact exists_276 hp hnp
  · exact exists_277 hp hnp
  · exact exists_278 hp hnp
  · exact exists_279 hp hnp
  · exact exists_280 hp hnp
  · exact exists_281 hp hnp
  · exact exists_282 hp hnp
  · exact exists_283 hp hnp
  · exact exists_284 hp hnp
  · exact exists_285 hp hnp
  · exact exists_286 hp hnp
  · exact exists_287 hp hnp
  · exact exists_288 hp hnp
  · exact exists_289 hp hnp
  · exact exists_290 hp hnp
private theorem exists_block_291_310 (t : ℕ) (hlo : 291 ≤ t) (hhi : t ≤ 310) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_291 hp hnp
  · exact exists_292 hp hnp
  · exact exists_293 hp hnp
  · exact exists_294 hp hnp
  · exact exists_295 hp hnp
  · exact exists_296 hp hnp
  · exact exists_297 hp hnp
  · exact exists_298 hp hnp
  · exact exists_299 hp hnp
  · exact exists_300 hp hnp
  · exact exists_301 hp hnp
  · exact exists_302 hp hnp
  · exact exists_303 hp hnp
  · exact exists_304 hp hnp
  · exact exists_305 hp hnp
  · exact exists_306 hp hnp
  · exact exists_307 hp hnp
  · exact exists_308 hp hnp
  · exact exists_309 hp hnp
  · exact exists_310 hp hnp
private theorem exists_block_311_330 (t : ℕ) (hlo : 311 ≤ t) (hhi : t ≤ 330) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_311 hp hnp
  · exact exists_312 hp hnp
  · exact exists_313 hp hnp
  · exact exists_314 hp hnp
  · exact exists_315 hp hnp
  · exact exists_316 hp hnp
  · exact exists_317 hp hnp
  · exact exists_318 hp hnp
  · exact exists_319 hp hnp
  · exact exists_320 hp hnp
  · exact exists_321 hp hnp
  · exact exists_322 hp hnp
  · exact exists_323 hp hnp
  · exact exists_324 hp hnp
  · exact exists_325 hp hnp
  · exact exists_326 hp hnp
  · exact exists_327 hp hnp
  · exact exists_328 hp hnp
  · exact exists_329 hp hnp
  · exact exists_330 hp hnp
private theorem exists_block_331_350 (t : ℕ) (hlo : 331 ≤ t) (hhi : t ≤ 350) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_331 hp hnp
  · exact exists_332 hp hnp
  · exact exists_333 hp hnp
  · exact exists_334 hp hnp
  · exact exists_335 hp hnp
  · exact exists_336 hp hnp
  · exact exists_337 hp hnp
  · exact exists_338 hp hnp
  · exact exists_339 hp hnp
  · exact exists_340 hp hnp
  · exact exists_341 hp hnp
  · exact exists_342 hp hnp
  · exact exists_343 hp hnp
  · exact exists_344 hp hnp
  · exact exists_345 hp hnp
  · exact exists_346 hp hnp
  · exact exists_347 hp hnp
  · exact exists_348 hp hnp
  · exact exists_349 hp hnp
  · exact exists_350 hp hnp
private theorem exists_block_351_370 (t : ℕ) (hlo : 351 ≤ t) (hhi : t ≤ 370) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_351 hp hnp
  · exact exists_352 hp hnp
  · exact exists_353 hp hnp
  · exact exists_354 hp hnp
  · exact exists_355 hp hnp
  · exact exists_356 hp hnp
  · exact exists_357 hp hnp
  · exact exists_358 hp hnp
  · exact exists_359 hp hnp
  · exact exists_360 hp hnp
  · exact exists_361 hp hnp
  · exact exists_362 hp hnp
  · exact exists_363 hp hnp
  · exact exists_364 hp hnp
  · exact exists_365 hp hnp
  · exact exists_366 hp hnp
  · exact exists_367 hp hnp
  · exact exists_368 hp hnp
  · exact exists_369 hp hnp
  · exact exists_370 hp hnp
private theorem exists_block_371_390 (t : ℕ) (hlo : 371 ≤ t) (hhi : t ≤ 390) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_371 hp hnp
  · exact exists_372 hp hnp
  · exact exists_373 hp hnp
  · exact exists_374 hp hnp
  · exact exists_375 hp hnp
  · exact exists_376 hp hnp
  · exact exists_377 hp hnp
  · exact exists_378 hp hnp
  · exact exists_379 hp hnp
  · exact exists_380 hp hnp
  · exact exists_381 hp hnp
  · exact exists_382 hp hnp
  · exact exists_383 hp hnp
  · exact exists_384 hp hnp
  · exact exists_385 hp hnp
  · exact exists_386 hp hnp
  · exact exists_387 hp hnp
  · exact exists_388 hp hnp
  · exact exists_389 hp hnp
  · exact exists_390 hp hnp
private theorem exists_block_391_410 (t : ℕ) (hlo : 391 ≤ t) (hhi : t ≤ 410) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_391 hp hnp
  · exact exists_392 hp hnp
  · exact exists_393 hp hnp
  · exact exists_394 hp hnp
  · exact exists_395 hp hnp
  · exact exists_396 hp hnp
  · exact exists_397 hp hnp
  · exact exists_398 hp hnp
  · exact exists_399 hp hnp
  · exact exists_400 hp hnp
  · exact exists_401 hp hnp
  · exact exists_402 hp hnp
  · exact exists_403 hp hnp
  · exact exists_404 hp hnp
  · exact exists_405 hp hnp
  · exact exists_406 hp hnp
  · exact exists_407 hp hnp
  · exact exists_408 hp hnp
  · exact exists_409 hp hnp
  · exact exists_410 hp hnp
private theorem exists_block_411_430 (t : ℕ) (hlo : 411 ≤ t) (hhi : t ≤ 430) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_411 hp hnp
  · exact exists_412 hp hnp
  · exact exists_413 hp hnp
  · exact exists_414 hp hnp
  · exact exists_415 hp hnp
  · exact exists_416 hp hnp
  · exact exists_417 hp hnp
  · exact exists_418 hp hnp
  · exact exists_419 hp hnp
  · exact exists_420 hp hnp
  · exact exists_421 hp hnp
  · exact exists_422 hp hnp
  · exact exists_423 hp hnp
  · exact exists_424 hp hnp
  · exact exists_425 hp hnp
  · exact exists_426 hp hnp
  · exact exists_427 hp hnp
  · exact exists_428 hp hnp
  · exact exists_429 hp hnp
  · exact exists_430 hp hnp
private theorem exists_block_431_450 (t : ℕ) (hlo : 431 ≤ t) (hhi : t ≤ 450) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_431 hp hnp
  · exact exists_432 hp hnp
  · exact exists_433 hp hnp
  · exact exists_434 hp hnp
  · exact exists_435 hp hnp
  · exact exists_436 hp hnp
  · exact exists_437 hp hnp
  · exact exists_438 hp hnp
  · exact exists_439 hp hnp
  · exact exists_440 hp hnp
  · exact exists_441 hp hnp
  · exact exists_442 hp hnp
  · exact exists_443 hp hnp
  · exact exists_444 hp hnp
  · exact exists_445 hp hnp
  · exact exists_446 hp hnp
  · exact exists_447 hp hnp
  · exact exists_448 hp hnp
  · exact exists_449 hp hnp
  · exact exists_450 hp hnp
private theorem exists_block_451_470 (t : ℕ) (hlo : 451 ≤ t) (hhi : t ≤ 470) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_451 hp hnp
  · exact exists_452 hp hnp
  · exact exists_453 hp hnp
  · exact exists_454 hp hnp
  · exact exists_455 hp hnp
  · exact exists_456 hp hnp
  · exact exists_457 hp hnp
  · exact exists_458 hp hnp
  · exact exists_459 hp hnp
  · exact exists_460 hp hnp
  · exact exists_461 hp hnp
  · exact exists_462 hp hnp
  · exact exists_463 hp hnp
  · exact exists_464 hp hnp
  · exact exists_465 hp hnp
  · exact exists_466 hp hnp
  · exact exists_467 hp hnp
  · exact exists_468 hp hnp
  · exact exists_469 hp hnp
  · exact exists_470 hp hnp
private theorem exists_block_471_490 (t : ℕ) (hlo : 471 ≤ t) (hhi : t ≤ 490) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_471 hp hnp
  · exact exists_472 hp hnp
  · exact exists_473 hp hnp
  · exact exists_474 hp hnp
  · exact exists_475 hp hnp
  · exact exists_476 hp hnp
  · exact exists_477 hp hnp
  · exact exists_478 hp hnp
  · exact exists_479 hp hnp
  · exact exists_480 hp hnp
  · exact exists_481 hp hnp
  · exact exists_482 hp hnp
  · exact exists_483 hp hnp
  · exact exists_484 hp hnp
  · exact exists_485 hp hnp
  · exact exists_486 hp hnp
  · exact exists_487 hp hnp
  · exact exists_488 hp hnp
  · exact exists_489 hp hnp
  · exact exists_490 hp hnp
private theorem exists_block_491_500 (t : ℕ) (hlo : 491 ≤ t) (hhi : t ≤ 500) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  interval_cases t
  · exact exists_491 hp hnp
  · exact exists_492 hp hnp
  · exact exists_493 hp hnp
  · exact exists_494 hp hnp
  · exact exists_495 hp hnp
  · exact exists_496 hp hnp
  · exact exists_497 hp hnp
  · exact exists_498 hp hnp
  · exact exists_499 hp hnp
  · exact exists_500 hp hnp

private theorem exists_of_range (t : ℕ) (hn : 10 < t) (hN : t ≤ 500) (hp : t.Prime) (hnp : ¬ (2 * t - 3).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  rcases Nat.lt_or_ge t 31 with h31 | h31
  · exact exists_block_11_30 t (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h31) hp hnp
  rcases Nat.lt_or_ge t 51 with h51 | h51
  · exact exists_block_31_50 t h31 (Nat.lt_succ_iff.mp h51) hp hnp
  rcases Nat.lt_or_ge t 71 with h71 | h71
  · exact exists_block_51_70 t h51 (Nat.lt_succ_iff.mp h71) hp hnp
  rcases Nat.lt_or_ge t 91 with h91 | h91
  · exact exists_block_71_90 t h71 (Nat.lt_succ_iff.mp h91) hp hnp
  rcases Nat.lt_or_ge t 111 with h111 | h111
  · exact exists_block_91_110 t h91 (Nat.lt_succ_iff.mp h111) hp hnp
  rcases Nat.lt_or_ge t 131 with h131 | h131
  · exact exists_block_111_130 t h111 (Nat.lt_succ_iff.mp h131) hp hnp
  rcases Nat.lt_or_ge t 151 with h151 | h151
  · exact exists_block_131_150 t h131 (Nat.lt_succ_iff.mp h151) hp hnp
  rcases Nat.lt_or_ge t 171 with h171 | h171
  · exact exists_block_151_170 t h151 (Nat.lt_succ_iff.mp h171) hp hnp
  rcases Nat.lt_or_ge t 191 with h191 | h191
  · exact exists_block_171_190 t h171 (Nat.lt_succ_iff.mp h191) hp hnp
  rcases Nat.lt_or_ge t 211 with h211 | h211
  · exact exists_block_191_210 t h191 (Nat.lt_succ_iff.mp h211) hp hnp
  rcases Nat.lt_or_ge t 231 with h231 | h231
  · exact exists_block_211_230 t h211 (Nat.lt_succ_iff.mp h231) hp hnp
  rcases Nat.lt_or_ge t 251 with h251 | h251
  · exact exists_block_231_250 t h231 (Nat.lt_succ_iff.mp h251) hp hnp
  rcases Nat.lt_or_ge t 271 with h271 | h271
  · exact exists_block_251_270 t h251 (Nat.lt_succ_iff.mp h271) hp hnp
  rcases Nat.lt_or_ge t 291 with h291 | h291
  · exact exists_block_271_290 t h271 (Nat.lt_succ_iff.mp h291) hp hnp
  rcases Nat.lt_or_ge t 311 with h311 | h311
  · exact exists_block_291_310 t h291 (Nat.lt_succ_iff.mp h311) hp hnp
  rcases Nat.lt_or_ge t 331 with h331 | h331
  · exact exists_block_311_330 t h311 (Nat.lt_succ_iff.mp h331) hp hnp
  rcases Nat.lt_or_ge t 351 with h351 | h351
  · exact exists_block_331_350 t h331 (Nat.lt_succ_iff.mp h351) hp hnp
  rcases Nat.lt_or_ge t 371 with h371 | h371
  · exact exists_block_351_370 t h351 (Nat.lt_succ_iff.mp h371) hp hnp
  rcases Nat.lt_or_ge t 391 with h391 | h391
  · exact exists_block_371_390 t h371 (Nat.lt_succ_iff.mp h391) hp hnp
  rcases Nat.lt_or_ge t 411 with h411 | h411
  · exact exists_block_391_410 t h391 (Nat.lt_succ_iff.mp h411) hp hnp
  rcases Nat.lt_or_ge t 431 with h431 | h431
  · exact exists_block_411_430 t h411 (Nat.lt_succ_iff.mp h431) hp hnp
  rcases Nat.lt_or_ge t 451 with h451 | h451
  · exact exists_block_431_450 t h431 (Nat.lt_succ_iff.mp h451) hp hnp
  rcases Nat.lt_or_ge t 471 with h471 | h471
  · exact exists_block_451_470 t h451 (Nat.lt_succ_iff.mp h471) hp hnp
  rcases Nat.lt_or_ge t 491 with h491 | h491
  · exact exists_block_471_490 t h471 (Nat.lt_succ_iff.mp h491) hp hnp
  exact exists_block_491_500 t h491 hN hp hnp

def H1 : Prop :=
  ∀ t : ℕ, 10 < t → t ≤ 500 → t.Prime → ¬ (2 * t - 3).Prime → ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

def H2 : Prop :=
  ∀ t : ℕ, 500 < t → t.Prime → ¬ (2 * t - 3).Prime → ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

theorem H1_holds : H1 := by
  intro t ht hN hp hnp
  exact exists_of_range t ht hN hp hnp

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H2_R2.H1 := by
  intro h1 h2 t ht hp hnp
  rcases Nat.lt_or_ge 500 t with h | h
  · exact h2 t h hp hnp
  · exact h1 t (by omega) h hp hnp

end OMA.R_OeisA234642_conjecture_R2_H2_R2_H1_R1
