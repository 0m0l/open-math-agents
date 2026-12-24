import OMAReductions.R_oeis_a387947_R2_H2_R3
import Mathlib

/-
  Every odd composite m with 51 ≤ m ≤ 250 satisfies A387947 H3.
  The leftover is every odd composite m > 250.
-/

namespace OMA.R_oeis_a387947_R2_H2_R3_H3_R1

private theorem exists_51 (_ : Odd 51) (_ : ¬ Nat.Prime 51) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 51 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 51 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 17, 97, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨30, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_52 (ho : Odd 52) (_ : ¬ Nat.Prime 52) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 52 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 52 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_53 (_ : Odd 53) (hnp : ¬ Nat.Prime 53) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 53 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 53 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_54 (ho : Odd 54) (_ : ¬ Nat.Prime 54) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 54 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 54 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_55 (_ : Odd 55) (_ : ¬ Nat.Prime 55) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 55 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 55 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 11, 43, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_56 (ho : Odd 56) (_ : ¬ Nat.Prime 56) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 56 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 56 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_57 (_ : Odd 57) (_ : ¬ Nat.Prime 57) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 57 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 57 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 19, 109, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨34, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_58 (ho : Odd 58) (_ : ¬ Nat.Prime 58) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 58 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 58 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_59 (_ : Odd 59) (hnp : ¬ Nat.Prime 59) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 59 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 59 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_60 (ho : Odd 60) (_ : ¬ Nat.Prime 60) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 60 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 60 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_61 (_ : Odd 61) (hnp : ¬ Nat.Prime 61) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 61 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 61 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_62 (ho : Odd 62) (_ : ¬ Nat.Prime 62) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 62 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 62 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_63 (_ : Odd 63) (_ : ¬ Nat.Prime 63) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 63 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 63 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 21, 37, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_64 (ho : Odd 64) (_ : ¬ Nat.Prime 64) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 64 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 64 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_65 (_ : Odd 65) (_ : ¬ Nat.Prime 65) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 65 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 65 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 13, 103, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_66 (ho : Odd 66) (_ : ¬ Nat.Prime 66) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 66 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 66 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_67 (_ : Odd 67) (hnp : ¬ Nat.Prime 67) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 67 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 67 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_68 (ho : Odd 68) (_ : ¬ Nat.Prime 68) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 68 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 68 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_69 (_ : Odd 69) (_ : ¬ Nat.Prime 69) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 69 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 69 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 23, 89, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨28, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_70 (ho : Odd 70) (_ : ¬ Nat.Prime 70) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 70 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 70 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_71 (_ : Odd 71) (hnp : ¬ Nat.Prime 71) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 71 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 71 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_72 (ho : Odd 72) (_ : ¬ Nat.Prime 72) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 72 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 72 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_73 (_ : Odd 73) (hnp : ¬ Nat.Prime 73) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 73 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 73 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_74 (ho : Odd 74) (_ : ¬ Nat.Prime 74) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 74 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 74 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_75 (_ : Odd 75) (_ : ¬ Nat.Prime 75) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 75 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 75 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 25, 47, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_76 (ho : Odd 76) (_ : ¬ Nat.Prime 76) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 76 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 76 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_77 (_ : Odd 77) (_ : ¬ Nat.Prime 77) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 77 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 77 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 11, 19, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_78 (ho : Odd 78) (_ : ¬ Nat.Prime 78) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 78 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 78 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_79 (_ : Odd 79) (hnp : ¬ Nat.Prime 79) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 79 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 79 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_80 (ho : Odd 80) (_ : ¬ Nat.Prime 80) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 80 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 80 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_81 (_ : Odd 81) (_ : ¬ Nat.Prime 81) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 81 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 81 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 27, 103, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨32, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_82 (ho : Odd 82) (_ : ¬ Nat.Prime 82) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 82 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 82 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_83 (_ : Odd 83) (hnp : ¬ Nat.Prime 83) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 83 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 83 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_84 (ho : Odd 84) (_ : ¬ Nat.Prime 84) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 84 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 84 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_85 (_ : Odd 85) (_ : ¬ Nat.Prime 85) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 85 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 85 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 17, 97, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_86 (ho : Odd 86) (_ : ¬ Nat.Prime 86) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 86 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 86 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_87 (_ : Odd 87) (_ : ¬ Nat.Prime 87) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 87 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 87 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 29, 113, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨36, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_88 (ho : Odd 88) (_ : ¬ Nat.Prime 88) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 88 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 88 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_89 (_ : Odd 89) (hnp : ¬ Nat.Prime 89) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 89 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 89 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_90 (ho : Odd 90) (_ : ¬ Nat.Prime 90) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 90 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 90 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_91 (_ : Odd 91) (_ : ¬ Nat.Prime 91) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 91 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 91 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 13, 41, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_92 (ho : Odd 92) (_ : ¬ Nat.Prime 92) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 92 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 92 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_93 (_ : Odd 93) (_ : ¬ Nat.Prime 93) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 93 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 93 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 31, 59, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_94 (ho : Odd 94) (_ : ¬ Nat.Prime 94) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 94 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 94 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_95 (_ : Odd 95) (_ : ¬ Nat.Prime 95) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 95 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 95 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 19, 113, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_96 (ho : Odd 96) (_ : ¬ Nat.Prime 96) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 96 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 96 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_97 (_ : Odd 97) (hnp : ¬ Nat.Prime 97) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 97 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 97 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_98 (ho : Odd 98) (_ : ¬ Nat.Prime 98) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 98 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 98 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_99 (_ : Odd 99) (_ : ¬ Nat.Prime 99) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 99 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 99 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 33, 61, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_100 (ho : Odd 100) (_ : ¬ Nat.Prime 100) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 100 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 100 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_101 (_ : Odd 101) (hnp : ¬ Nat.Prime 101) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 101 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 101 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_102 (ho : Odd 102) (_ : ¬ Nat.Prime 102) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 102 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 102 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_103 (_ : Odd 103) (hnp : ¬ Nat.Prime 103) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 103 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 103 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_104 (ho : Odd 104) (_ : ¬ Nat.Prime 104) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 104 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 104 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_105 (_ : Odd 105) (_ : ¬ Nat.Prime 105) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 105 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 105 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 35, 137, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨44, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_106 (ho : Odd 106) (_ : ¬ Nat.Prime 106) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 106 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 106 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_107 (_ : Odd 107) (hnp : ¬ Nat.Prime 107) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 107 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 107 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_108 (ho : Odd 108) (_ : ¬ Nat.Prime 108) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 108 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 108 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_109 (_ : Odd 109) (hnp : ¬ Nat.Prime 109) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 109 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 109 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_110 (ho : Odd 110) (_ : ¬ Nat.Prime 110) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 110 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 110 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_111 (_ : Odd 111) (_ : ¬ Nat.Prime 111) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 111 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 111 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 37, 71, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_112 (ho : Odd 112) (_ : ¬ Nat.Prime 112) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 112 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 112 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_113 (_ : Odd 113) (hnp : ¬ Nat.Prime 113) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 113 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 113 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_114 (ho : Odd 114) (_ : ¬ Nat.Prime 114) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 114 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 114 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_115 (_ : Odd 115) (_ : ¬ Nat.Prime 115) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 115 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 115 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 23, 173, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨32, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_116 (ho : Odd 116) (_ : ¬ Nat.Prime 116) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 116 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 116 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_117 (_ : Odd 117) (_ : ¬ Nat.Prime 117) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 117 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 117 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 39, 73, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_118 (ho : Odd 118) (_ : ¬ Nat.Prime 118) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 118 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 118 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_119 (_ : Odd 119) (_ : ¬ Nat.Prime 119) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 119 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 119 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 17, 101, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_120 (ho : Odd 120) (_ : ¬ Nat.Prime 120) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 120 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 120 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_121 (_ : Odd 121) (_ : ¬ Nat.Prime 121) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 121 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 121 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 11, 67, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_122 (ho : Odd 122) (_ : ¬ Nat.Prime 122) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 122 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 122 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_123 (_ : Odd 123) (_ : ¬ Nat.Prime 123) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 123 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 123 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 41, 241, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨78, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_124 (ho : Odd 124) (_ : ¬ Nat.Prime 124) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 124 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 124 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_125 (_ : Odd 125) (_ : ¬ Nat.Prime 125) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 125 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 125 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 25, 41, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_126 (ho : Odd 126) (_ : ¬ Nat.Prime 126) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 126 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 126 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_127 (_ : Odd 127) (hnp : ¬ Nat.Prime 127) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 127 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 127 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_128 (ho : Odd 128) (_ : ¬ Nat.Prime 128) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 128 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 128 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_129 (_ : Odd 129) (_ : ¬ Nat.Prime 129) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 129 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 129 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 43, 83, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_130 (ho : Odd 130) (_ : ¬ Nat.Prime 130) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 130 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 130 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_131 (_ : Odd 131) (hnp : ¬ Nat.Prime 131) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 131 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 131 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_132 (ho : Odd 132) (_ : ¬ Nat.Prime 132) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 132 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 132 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_133 (_ : Odd 133) (_ : ¬ Nat.Prime 133) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 133 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 133 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 19, 227, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨32, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_134 (ho : Odd 134) (_ : ¬ Nat.Prime 134) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 134 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 134 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_135 (_ : Odd 135) (_ : ¬ Nat.Prime 135) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 135 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 135 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 45, 79, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨22, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_136 (ho : Odd 136) (_ : ¬ Nat.Prime 136) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 136 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 136 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_137 (_ : Odd 137) (hnp : ¬ Nat.Prime 137) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 137 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 137 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_138 (ho : Odd 138) (_ : ¬ Nat.Prime 138) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 138 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 138 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_139 (_ : Odd 139) (hnp : ¬ Nat.Prime 139) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 139 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 139 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_140 (ho : Odd 140) (_ : ¬ Nat.Prime 140) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 140 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 140 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_141 (_ : Odd 141) (_ : ¬ Nat.Prime 141) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 141 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 141 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 47, 277, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨90, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_142 (ho : Odd 142) (_ : ¬ Nat.Prime 142) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 142 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 142 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_143 (_ : Odd 143) (_ : ¬ Nat.Prime 143) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 143 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 143 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 13, 73, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_144 (ho : Odd 144) (_ : ¬ Nat.Prime 144) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 144 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 144 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_145 (_ : Odd 145) (_ : ¬ Nat.Prime 145) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 145 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 145 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 29, 173, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨34, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_146 (ho : Odd 146) (_ : ¬ Nat.Prime 146) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 146 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 146 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_147 (_ : Odd 147) (_ : ¬ Nat.Prime 147) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 147 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 147 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 49, 89, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨26, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_148 (ho : Odd 148) (_ : ¬ Nat.Prime 148) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 148 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 148 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_149 (_ : Odd 149) (hnp : ¬ Nat.Prime 149) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 149 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 149 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_150 (ho : Odd 150) (_ : ¬ Nat.Prime 150) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 150 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 150 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_151 (_ : Odd 151) (hnp : ¬ Nat.Prime 151) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 151 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 151 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_152 (ho : Odd 152) (_ : ¬ Nat.Prime 152) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 152 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 152 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_153 (_ : Odd 153) (_ : ¬ Nat.Prime 153) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 153 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 153 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 51, 97, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨30, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_154 (ho : Odd 154) (_ : ¬ Nat.Prime 154) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 154 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 154 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_155 (_ : Odd 155) (_ : ¬ Nat.Prime 155) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 155 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 155 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 31, 113, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_156 (ho : Odd 156) (_ : ¬ Nat.Prime 156) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 156 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 156 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_157 (_ : Odd 157) (hnp : ¬ Nat.Prime 157) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 157 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 157 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_158 (ho : Odd 158) (_ : ¬ Nat.Prime 158) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 158 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 158 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_159 (_ : Odd 159) (_ : ¬ Nat.Prime 159) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 159 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 159 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 53, 313, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨102, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_160 (ho : Odd 160) (_ : ¬ Nat.Prime 160) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 160 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 160 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_161 (_ : Odd 161) (_ : ¬ Nat.Prime 161) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 161 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 161 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 23, 89, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_162 (ho : Odd 162) (_ : ¬ Nat.Prime 162) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 162 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 162 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_163 (_ : Odd 163) (hnp : ¬ Nat.Prime 163) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 163 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 163 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_164 (ho : Odd 164) (_ : ¬ Nat.Prime 164) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 164 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 164 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_165 (_ : Odd 165) (_ : ¬ Nat.Prime 165) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 165 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 165 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 55, 107, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨34, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_166 (ho : Odd 166) (_ : ¬ Nat.Prime 166) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 166 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 166 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_167 (_ : Odd 167) (hnp : ¬ Nat.Prime 167) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 167 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 167 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_168 (ho : Odd 168) (_ : ¬ Nat.Prime 168) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 168 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 168 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_169 (_ : Odd 169) (_ : ¬ Nat.Prime 169) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 169 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 169 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨13, 13, 79, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨10, by norm_num⟩⟩
private theorem exists_170 (ho : Odd 170) (_ : ¬ Nat.Prime 170) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 170 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 170 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_171 (_ : Odd 171) (_ : ¬ Nat.Prime 171) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 171 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 171 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 57, 109, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨34, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_172 (ho : Odd 172) (_ : ¬ Nat.Prime 172) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 172 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 172 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_173 (_ : Odd 173) (hnp : ¬ Nat.Prime 173) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 173 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 173 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_174 (ho : Odd 174) (_ : ¬ Nat.Prime 174) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 174 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 174 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_175 (_ : Odd 175) (_ : ¬ Nat.Prime 175) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 175 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 175 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 35, 61, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_176 (ho : Odd 176) (_ : ¬ Nat.Prime 176) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 176 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 176 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_177 (_ : Odd 177) (_ : ¬ Nat.Prime 177) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 177 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 177 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 59, 233, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨76, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_178 (ho : Odd 178) (_ : ¬ Nat.Prime 178) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 178 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 178 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_179 (_ : Odd 179) (hnp : ¬ Nat.Prime 179) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 179 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 179 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_180 (ho : Odd 180) (_ : ¬ Nat.Prime 180) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 180 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 180 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_181 (_ : Odd 181) (hnp : ¬ Nat.Prime 181) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 181 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 181 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_182 (ho : Odd 182) (_ : ¬ Nat.Prime 182) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 182 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 182 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_183 (_ : Odd 183) (_ : ¬ Nat.Prime 183) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 183 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 183 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 61, 113, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨34, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_184 (ho : Odd 184) (_ : ¬ Nat.Prime 184) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 184 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 184 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_185 (_ : Odd 185) (_ : ¬ Nat.Prime 185) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 185 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 185 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 37, 73, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_186 (ho : Odd 186) (_ : ¬ Nat.Prime 186) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 186 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 186 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_187 (_ : Odd 187) (_ : ¬ Nat.Prime 187) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 187 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 187 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 17, 269, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨24, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_188 (ho : Odd 188) (_ : ¬ Nat.Prime 188) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 188 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 188 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_189 (_ : Odd 189) (_ : ¬ Nat.Prime 189) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 189 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 189 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 63, 373, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨122, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_190 (ho : Odd 190) (_ : ¬ Nat.Prime 190) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 190 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 190 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_191 (_ : Odd 191) (hnp : ¬ Nat.Prime 191) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 191 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 191 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_192 (ho : Odd 192) (_ : ¬ Nat.Prime 192) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 192 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 192 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_193 (_ : Odd 193) (hnp : ¬ Nat.Prime 193) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 193 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 193 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_194 (ho : Odd 194) (_ : ¬ Nat.Prime 194) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 194 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 194 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_195 (_ : Odd 195) (_ : ¬ Nat.Prime 195) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 195 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 195 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 65, 257, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨84, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_196 (ho : Odd 196) (_ : ¬ Nat.Prime 196) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 196 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 196 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_197 (_ : Odd 197) (hnp : ¬ Nat.Prime 197) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 197 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 197 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_198 (ho : Odd 198) (_ : ¬ Nat.Prime 198) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 198 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 198 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_199 (_ : Odd 199) (hnp : ¬ Nat.Prime 199) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 199 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 199 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_200 (ho : Odd 200) (_ : ¬ Nat.Prime 200) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 200 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 200 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_201 (_ : Odd 201) (_ : ¬ Nat.Prime 201) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 201 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 201 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 67, 131, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨42, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_202 (ho : Odd 202) (_ : ¬ Nat.Prime 202) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 202 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 202 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_203 (_ : Odd 203) (_ : ¬ Nat.Prime 203) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 203 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 203 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 29, 229, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨32, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_204 (ho : Odd 204) (_ : ¬ Nat.Prime 204) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 204 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 204 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_205 (_ : Odd 205) (_ : ¬ Nat.Prime 205) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 205 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 205 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 41, 163, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨32, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_206 (ho : Odd 206) (_ : ¬ Nat.Prime 206) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 206 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 206 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_207 (_ : Odd 207) (_ : ¬ Nat.Prime 207) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 207 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 207 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 69, 271, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨88, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_208 (ho : Odd 208) (_ : ¬ Nat.Prime 208) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 208 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 208 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_209 (_ : Odd 209) (_ : ¬ Nat.Prime 209) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 209 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 209 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 19, 113, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_210 (ho : Odd 210) (_ : ¬ Nat.Prime 210) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 210 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 210 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_211 (_ : Odd 211) (hnp : ¬ Nat.Prime 211) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 211 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 211 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_212 (ho : Odd 212) (_ : ¬ Nat.Prime 212) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 212 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 212 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_213 (_ : Odd 213) (_ : ¬ Nat.Prime 213) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 213 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 213 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 71, 281, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨92, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_214 (ho : Odd 214) (_ : ¬ Nat.Prime 214) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 214 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 214 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_215 (_ : Odd 215) (_ : ¬ Nat.Prime 215) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 215 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 215 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 43, 167, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨32, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_216 (ho : Odd 216) (_ : ¬ Nat.Prime 216) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 216 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 216 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_217 (_ : Odd 217) (_ : ¬ Nat.Prime 217) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 217 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 217 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 31, 53, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_218 (ho : Odd 218) (_ : ¬ Nat.Prime 218) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 218 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 218 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_219 (_ : Odd 219) (_ : ¬ Nat.Prime 219) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 219 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 219 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 73, 433, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨142, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_220 (ho : Odd 220) (_ : ¬ Nat.Prime 220) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 220 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 220 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_221 (_ : Odd 221) (_ : ¬ Nat.Prime 221) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 221 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 221 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨13, 17, 31, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_222 (ho : Odd 222) (_ : ¬ Nat.Prime 222) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 222 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 222 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_223 (_ : Odd 223) (hnp : ¬ Nat.Prime 223) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 223 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 223 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_224 (ho : Odd 224) (_ : ¬ Nat.Prime 224) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 224 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 224 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_225 (_ : Odd 225) (_ : ¬ Nat.Prime 225) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 225 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 225 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 75, 139, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨42, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_226 (ho : Odd 226) (_ : ¬ Nat.Prime 226) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 226 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 226 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_227 (_ : Odd 227) (hnp : ¬ Nat.Prime 227) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 227 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 227 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_228 (ho : Odd 228) (_ : ¬ Nat.Prime 228) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 228 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 228 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_229 (_ : Odd 229) (hnp : ¬ Nat.Prime 229) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 229 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 229 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_230 (ho : Odd 230) (_ : ¬ Nat.Prime 230) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 230 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 230 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_231 (_ : Odd 231) (_ : ¬ Nat.Prime 231) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 231 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 231 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 77, 457, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨150, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_232 (ho : Odd 232) (_ : ¬ Nat.Prime 232) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 232 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 232 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_233 (_ : Odd 233) (hnp : ¬ Nat.Prime 233) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 233 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 233 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_234 (ho : Odd 234) (_ : ¬ Nat.Prime 234) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 234 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 234 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_235 (_ : Odd 235) (_ : ¬ Nat.Prime 235) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 235 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 235 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 47, 277, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨54, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_236 (ho : Odd 236) (_ : ¬ Nat.Prime 236) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 236 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 236 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_237 (_ : Odd 237) (_ : ¬ Nat.Prime 237) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 237 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 237 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 79, 149, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨46, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_238 (ho : Odd 238) (_ : ¬ Nat.Prime 238) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 238 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 238 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_239 (_ : Odd 239) (hnp : ¬ Nat.Prime 239) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 239 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 239 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_240 (ho : Odd 240) (_ : ¬ Nat.Prime 240) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 240 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 240 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_241 (_ : Odd 241) (hnp : ¬ Nat.Prime 241) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 241 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 241 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_242 (ho : Odd 242) (_ : ¬ Nat.Prime 242) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 242 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 242 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_243 (_ : Odd 243) (_ : ¬ Nat.Prime 243) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 243 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 243 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 81, 157, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨50, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_244 (ho : Odd 244) (_ : ¬ Nat.Prime 244) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 244 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 244 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_245 (_ : Odd 245) (_ : ¬ Nat.Prime 245) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 245 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 245 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 49, 293, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨58, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_246 (ho : Odd 246) (_ : ¬ Nat.Prime 246) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 246 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 246 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_247 (_ : Odd 247) (_ : ¬ Nat.Prime 247) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 247 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 247 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨13, 19, 251, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, ⟨14, by norm_num⟩⟩
private theorem exists_248 (ho : Odd 248) (_ : ¬ Nat.Prime 248) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 248 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 248 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_249 (_ : Odd 249) (_ : ¬ Nat.Prime 249) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 249 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 249 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 83, 487, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨158, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_250 (ho : Odd 250) (_ : ¬ Nat.Prime 250) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 250 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 250 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_block_51_70 (m : ℕ) (hlo : 51 ≤ m) (hhi : m ≤ 70) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_67 ho hnp
  · exact exists_68 ho hnp
  · exact exists_69 ho hnp
  · exact exists_70 ho hnp
private theorem exists_block_71_90 (m : ℕ) (hlo : 71 ≤ m) (hhi : m ≤ 90) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_87 ho hnp
  · exact exists_88 ho hnp
  · exact exists_89 ho hnp
  · exact exists_90 ho hnp
private theorem exists_block_91_110 (m : ℕ) (hlo : 91 ≤ m) (hhi : m ≤ 110) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_107 ho hnp
  · exact exists_108 ho hnp
  · exact exists_109 ho hnp
  · exact exists_110 ho hnp
private theorem exists_block_111_130 (m : ℕ) (hlo : 111 ≤ m) (hhi : m ≤ 130) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_127 ho hnp
  · exact exists_128 ho hnp
  · exact exists_129 ho hnp
  · exact exists_130 ho hnp
private theorem exists_block_131_150 (m : ℕ) (hlo : 131 ≤ m) (hhi : m ≤ 150) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_147 ho hnp
  · exact exists_148 ho hnp
  · exact exists_149 ho hnp
  · exact exists_150 ho hnp
private theorem exists_block_151_170 (m : ℕ) (hlo : 151 ≤ m) (hhi : m ≤ 170) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_167 ho hnp
  · exact exists_168 ho hnp
  · exact exists_169 ho hnp
  · exact exists_170 ho hnp
private theorem exists_block_171_190 (m : ℕ) (hlo : 171 ≤ m) (hhi : m ≤ 190) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_187 ho hnp
  · exact exists_188 ho hnp
  · exact exists_189 ho hnp
  · exact exists_190 ho hnp
private theorem exists_block_191_210 (m : ℕ) (hlo : 191 ≤ m) (hhi : m ≤ 210) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_207 ho hnp
  · exact exists_208 ho hnp
  · exact exists_209 ho hnp
  · exact exists_210 ho hnp
private theorem exists_block_211_230 (m : ℕ) (hlo : 211 ≤ m) (hhi : m ≤ 230) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_227 ho hnp
  · exact exists_228 ho hnp
  · exact exists_229 ho hnp
  · exact exists_230 ho hnp
private theorem exists_block_231_250 (m : ℕ) (hlo : 231 ≤ m) (hhi : m ≤ 250) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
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
  · exact exists_247 ho hnp
  · exact exists_248 ho hnp
  · exact exists_249 ho hnp
  · exact exists_250 ho hnp

private theorem exists_of_range (m : ℕ) (hn : 50 < m) (hN : m ≤ 250) (ho : Odd m) (hnp : ¬ m.Prime) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  rcases Nat.lt_or_ge m 71 with h71 | h71
  · exact exists_block_51_70 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h71) ho hnp
  rcases Nat.lt_or_ge m 91 with h91 | h91
  · exact exists_block_71_90 m h71 (Nat.lt_succ_iff.mp h91) ho hnp
  rcases Nat.lt_or_ge m 111 with h111 | h111
  · exact exists_block_91_110 m h91 (Nat.lt_succ_iff.mp h111) ho hnp
  rcases Nat.lt_or_ge m 131 with h131 | h131
  · exact exists_block_111_130 m h111 (Nat.lt_succ_iff.mp h131) ho hnp
  rcases Nat.lt_or_ge m 151 with h151 | h151
  · exact exists_block_131_150 m h131 (Nat.lt_succ_iff.mp h151) ho hnp
  rcases Nat.lt_or_ge m 171 with h171 | h171
  · exact exists_block_151_170 m h151 (Nat.lt_succ_iff.mp h171) ho hnp
  rcases Nat.lt_or_ge m 191 with h191 | h191
  · exact exists_block_171_190 m h171 (Nat.lt_succ_iff.mp h191) ho hnp
  rcases Nat.lt_or_ge m 211 with h211 | h211
  · exact exists_block_191_210 m h191 (Nat.lt_succ_iff.mp h211) ho hnp
  rcases Nat.lt_or_ge m 231 with h231 | h231
  · exact exists_block_211_230 m h211 (Nat.lt_succ_iff.mp h231) ho hnp
  exact exists_block_231_250 m h231 hN ho hnp

def H1 : Prop :=
  ∀ m : ℕ, 50 < m → m ≤ 250 → Odd m → ¬ m.Prime → ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2

def H2 : Prop :=
  ∀ m : ℕ, 250 < m → Odd m → ¬ m.Prime → ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2

theorem H1_holds : H1 := by
  intro m hm hN ho hnp
  exact exists_of_range m hm hN ho hnp

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R3.H3 := by
  intro h1 h2 m hm ho hnp
  rcases Nat.lt_or_ge 250 m with h | h
  · exact h2 m h ho hnp
  · exact h1 m hm h ho hnp

end OMA.R_oeis_a387947_R2_H2_R3_H3_R1
