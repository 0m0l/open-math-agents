import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1
import Mathlib

/-
  Every N with 343867 < N ≤ 344017 is a sum of four tetrahedral numbers, written as a ≤ b ≤ c ≤ d with Σ a(a+1)(a+2) = 6N.
  The leftover is every N > 344017.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1_H2_R1

private theorem exists_343868 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343868 :=
  ⟨31, 58, 96, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343869 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343869 :=
  ⟨2, 12, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343870 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343870 :=
  ⟨14, 30, 99, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343871 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343871 :=
  ⟨7, 11, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343872 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343872 :=
  ⟨16, 55, 96, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343873 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343873 :=
  ⟨35, 37, 92, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343874 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343874 :=
  ⟨5, 5, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343875 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343875 :=
  ⟨4, 13, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343876 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343876 :=
  ⟨9, 18, 93, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343877 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343877 :=
  ⟨25, 52, 92, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343878 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343878 :=
  ⟨22, 27, 92, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343879 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343879 :=
  ⟨29, 32, 98, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343880 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343880 :=
  ⟨4, 6, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343881 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343881 :=
  ⟨0, 74, 89, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343882 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343882 :=
  ⟨23, 66, 91, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343883 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343883 :=
  ⟨34, 42, 97, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343884 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343884 :=
  ⟨8, 12, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343885 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343885 :=
  ⟨4, 12, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343886 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343886 :=
  ⟨9, 10, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343887 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343887 :=
  ⟨23, 46, 95, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343888 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343888 :=
  ⟨0, 7, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343889 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343889 :=
  ⟨1, 7, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343890 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343890 :=
  ⟨5, 13, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343891 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343891 :=
  ⟨0, 48, 95, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343892 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343892 :=
  ⟨2, 7, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343893 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343893 :=
  ⟨44, 60, 92, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343894 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343894 :=
  ⟨12, 44, 98, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343895 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343895 :=
  ⟨5, 6, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343896 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343896 :=
  ⟨14, 36, 95, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343897 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343897 :=
  ⟨44, 50, 91, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343898 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343898 :=
  ⟨3, 7, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343899 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343899 :=
  ⟨27, 33, 97, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343900 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343900 :=
  ⟨5, 12, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343901 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343901 :=
  ⟨3, 48, 95, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343902 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343902 :=
  ⟨22, 25, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343903 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343903 :=
  ⟨13, 29, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343904 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343904 :=
  ⟨1, 61, 96, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343905 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343905 :=
  ⟨28, 33, 99, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343906 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343906 :=
  ⟨10, 11, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343907 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343907 :=
  ⟨8, 11, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343908 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343908 :=
  ⟨4, 7, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343909 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343909 :=
  ⟨22, 41, 95, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343910 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343910 :=
  ⟨14, 55, 95, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343911 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343911 :=
  ⟨6, 13, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343912 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343912 :=
  ⟨4, 4, 86, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343913 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343913 :=
  ⟨0, 30, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343914 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343914 :=
  ⟨1, 30, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343915 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343915 :=
  ⟨16, 48, 97, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343916 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343916 :=
  ⟨6, 6, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343917 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343917 :=
  ⟨2, 30, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343918 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343918 :=
  ⟨17, 27, 88, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343919 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343919 :=
  ⟨29, 38, 95, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343920 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343920 :=
  ⟨28, 30, 95, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343921 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343921 :=
  ⟨6, 12, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343922 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343922 :=
  ⟨11, 26, 95, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343923 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343923 :=
  ⟨5, 7, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343924 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343924 :=
  ⟨0, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343925 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343925 :=
  ⟨1, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343926 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343926 :=
  ⟨8, 31, 99, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343927 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343927 :=
  ⟨17, 55, 97, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343928 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343928 :=
  ⟨2, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343929 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343929 :=
  ⟨9, 12, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343930 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343930 :=
  ⟨45, 51, 95, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343931 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343931 :=
  ⟨10, 18, 93, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343932 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343932 :=
  ⟨28, 71, 90, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343933 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343933 :=
  ⟨4, 30, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343934 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343934 :=
  ⟨3, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343935 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343935 :=
  ⟨29, 61, 94, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343936 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343936 :=
  ⟨30, 44, 96, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343937 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343937 :=
  ⟨19, 27, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343938 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343938 :=
  ⟨5, 61, 96, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343939 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343939 :=
  ⟨7, 13, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343940 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343940 :=
  ⟨38, 39, 98, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343941 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343941 :=
  ⟨10, 10, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343942 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343942 :=
  ⟨11, 31, 92, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343943 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343943 :=
  ⟨21, 51, 96, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343944 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343944 :=
  ⟨4, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343945 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343945 :=
  ⟨1, 52, 95, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343946 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343946 :=
  ⟨1, 51, 93, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343947 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343947 :=
  ⟨22, 47, 97, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343948 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343948 :=
  ⟨5, 30, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343949 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343949 :=
  ⟨7, 12, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343950 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343950 :=
  ⟨20, 28, 99, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343951 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343951 :=
  ⟨11, 23, 94, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343952 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343952 :=
  ⟨9, 11, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343953 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343953 :=
  ⟨16, 43, 96, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343954 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343954 :=
  ⟨10, 43, 95, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343955 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343955 :=
  ⟨18, 40, 93, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343956 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343956 :=
  ⟨0, 13, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343957 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343957 :=
  ⟨1, 13, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343958 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343958 :=
  ⟨31, 52, 97, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343959 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343959 :=
  ⟨5, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343960 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343960 :=
  ⟨0, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343961 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343961 :=
  ⟨1, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343962 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343962 :=
  ⟨21, 42, 96, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343963 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343963 :=
  ⟨13, 22, 87, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343964 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343964 :=
  ⟨2, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343965 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343965 :=
  ⟨15, 25, 95, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343966 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343966 :=
  ⟨3, 13, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343967 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343967 :=
  ⟨26, 41, 98, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343968 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343968 :=
  ⟨14, 47, 94, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343969 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343969 :=
  ⟨0, 9, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343970 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343970 :=
  ⟨3, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343971 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343971 :=
  ⟨9, 31, 99, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343972 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343972 :=
  ⟨11, 11, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343973 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343973 :=
  ⟨2, 9, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343974 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343974 :=
  ⟨29, 37, 94, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343975 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343975 :=
  ⟨8, 13, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343976 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343976 :=
  ⟨4, 13, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343977 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343977 :=
  ⟨30, 69, 91, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343978 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343978 :=
  ⟨0, 0, 92, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343979 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343979 :=
  ⟨20, 37, 99, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343980 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343980 :=
  ⟨4, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343981 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343981 :=
  ⟨16, 58, 96, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343982 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343982 :=
  ⟨17, 28, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343983 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343983 :=
  ⟨1, 2, 92, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343984 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343984 :=
  ⟨10, 12, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343985 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343985 :=
  ⟨8, 12, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343986 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343986 :=
  ⟨30, 71, 93, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343987 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343987 :=
  ⟨7, 61, 96, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343988 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343988 :=
  ⟨45, 57, 93, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343989 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343989 :=
  ⟨4, 9, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343990 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343990 :=
  ⟨15, 30, 99, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343991 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343991 :=
  ⟨5, 13, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343992 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343992 :=
  ⟨2, 3, 92, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343993 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343993 :=
  ⟨28, 53, 97, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343994 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343994 :=
  ⟨22, 35, 96, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343995 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343995 :=
  ⟨5, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343996 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343996 :=
  ⟨16, 38, 99, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343997 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343997 :=
  ⟨7, 30, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343998 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343998 :=
  ⟨0, 4, 92, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343999 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 343999 :=
  ⟨22, 51, 97, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344000 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344000 :=
  ⟨21, 26, 97, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344001 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344001 :=
  ⟨1, 61, 95, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344002 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344002 :=
  ⟨2, 4, 92, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344003 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344003 :=
  ⟨37, 38, 94, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344004 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344004 :=
  ⟨5, 9, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344005 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344005 :=
  ⟨28, 33, 98, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344006 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344006 :=
  ⟨39, 39, 91, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344007 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344007 :=
  ⟨10, 11, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344008 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344008 :=
  ⟨7, 8, 98, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344009 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344009 :=
  ⟨0, 40, 92, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344010 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344010 :=
  ⟨27, 31, 95, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344011 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344011 :=
  ⟨2, 31, 98, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344012 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344012 :=
  ⟨6, 13, 99, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344013 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344013 :=
  ⟨0, 5, 92, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344014 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344014 :=
  ⟨0, 27, 95, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344015 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344015 :=
  ⟨17, 29, 98, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344016 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344016 :=
  ⟨6, 14, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344017 : ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * 344017 :=
  ⟨3, 31, 98, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_343868_343887 (N : ℕ) (hlo : 343868 ≤ N) (hhi : N ≤ 343887) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343868
  · exact exists_343869
  · exact exists_343870
  · exact exists_343871
  · exact exists_343872
  · exact exists_343873
  · exact exists_343874
  · exact exists_343875
  · exact exists_343876
  · exact exists_343877
  · exact exists_343878
  · exact exists_343879
  · exact exists_343880
  · exact exists_343881
  · exact exists_343882
  · exact exists_343883
  · exact exists_343884
  · exact exists_343885
  · exact exists_343886
  · exact exists_343887
private theorem exists_block_343888_343907 (N : ℕ) (hlo : 343888 ≤ N) (hhi : N ≤ 343907) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343888
  · exact exists_343889
  · exact exists_343890
  · exact exists_343891
  · exact exists_343892
  · exact exists_343893
  · exact exists_343894
  · exact exists_343895
  · exact exists_343896
  · exact exists_343897
  · exact exists_343898
  · exact exists_343899
  · exact exists_343900
  · exact exists_343901
  · exact exists_343902
  · exact exists_343903
  · exact exists_343904
  · exact exists_343905
  · exact exists_343906
  · exact exists_343907
private theorem exists_block_343908_343927 (N : ℕ) (hlo : 343908 ≤ N) (hhi : N ≤ 343927) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343908
  · exact exists_343909
  · exact exists_343910
  · exact exists_343911
  · exact exists_343912
  · exact exists_343913
  · exact exists_343914
  · exact exists_343915
  · exact exists_343916
  · exact exists_343917
  · exact exists_343918
  · exact exists_343919
  · exact exists_343920
  · exact exists_343921
  · exact exists_343922
  · exact exists_343923
  · exact exists_343924
  · exact exists_343925
  · exact exists_343926
  · exact exists_343927
private theorem exists_block_343928_343947 (N : ℕ) (hlo : 343928 ≤ N) (hhi : N ≤ 343947) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343928
  · exact exists_343929
  · exact exists_343930
  · exact exists_343931
  · exact exists_343932
  · exact exists_343933
  · exact exists_343934
  · exact exists_343935
  · exact exists_343936
  · exact exists_343937
  · exact exists_343938
  · exact exists_343939
  · exact exists_343940
  · exact exists_343941
  · exact exists_343942
  · exact exists_343943
  · exact exists_343944
  · exact exists_343945
  · exact exists_343946
  · exact exists_343947
private theorem exists_block_343948_343967 (N : ℕ) (hlo : 343948 ≤ N) (hhi : N ≤ 343967) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343948
  · exact exists_343949
  · exact exists_343950
  · exact exists_343951
  · exact exists_343952
  · exact exists_343953
  · exact exists_343954
  · exact exists_343955
  · exact exists_343956
  · exact exists_343957
  · exact exists_343958
  · exact exists_343959
  · exact exists_343960
  · exact exists_343961
  · exact exists_343962
  · exact exists_343963
  · exact exists_343964
  · exact exists_343965
  · exact exists_343966
  · exact exists_343967
private theorem exists_block_343968_343987 (N : ℕ) (hlo : 343968 ≤ N) (hhi : N ≤ 343987) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343968
  · exact exists_343969
  · exact exists_343970
  · exact exists_343971
  · exact exists_343972
  · exact exists_343973
  · exact exists_343974
  · exact exists_343975
  · exact exists_343976
  · exact exists_343977
  · exact exists_343978
  · exact exists_343979
  · exact exists_343980
  · exact exists_343981
  · exact exists_343982
  · exact exists_343983
  · exact exists_343984
  · exact exists_343985
  · exact exists_343986
  · exact exists_343987
private theorem exists_block_343988_344007 (N : ℕ) (hlo : 343988 ≤ N) (hhi : N ≤ 344007) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_343988
  · exact exists_343989
  · exact exists_343990
  · exact exists_343991
  · exact exists_343992
  · exact exists_343993
  · exact exists_343994
  · exact exists_343995
  · exact exists_343996
  · exact exists_343997
  · exact exists_343998
  · exact exists_343999
  · exact exists_344000
  · exact exists_344001
  · exact exists_344002
  · exact exists_344003
  · exact exists_344004
  · exact exists_344005
  · exact exists_344006
  · exact exists_344007
private theorem exists_block_344008_344017 (N : ℕ) (hlo : 344008 ≤ N) (hhi : N ≤ 344017) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  interval_cases N
  · exact exists_344008
  · exact exists_344009
  · exact exists_344010
  · exact exists_344011
  · exact exists_344012
  · exact exists_344013
  · exact exists_344014
  · exact exists_344015
  · exact exists_344016
  · exact exists_344017

private theorem exists_of_range (N : ℕ) (hn : 343867 < N) (hN : N ≤ 344017) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N := by
  rcases Nat.lt_or_ge N 343888 with h343888 | h343888
  · exact exists_block_343868_343887 N (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h343888)
  rcases Nat.lt_or_ge N 343908 with h343908 | h343908
  · exact exists_block_343888_343907 N h343888 (Nat.lt_succ_iff.mp h343908)
  rcases Nat.lt_or_ge N 343928 with h343928 | h343928
  · exact exists_block_343908_343927 N h343908 (Nat.lt_succ_iff.mp h343928)
  rcases Nat.lt_or_ge N 343948 with h343948 | h343948
  · exact exists_block_343928_343947 N h343928 (Nat.lt_succ_iff.mp h343948)
  rcases Nat.lt_or_ge N 343968 with h343968 | h343968
  · exact exists_block_343948_343967 N h343948 (Nat.lt_succ_iff.mp h343968)
  rcases Nat.lt_or_ge N 343988 with h343988 | h343988
  · exact exists_block_343968_343987 N h343968 (Nat.lt_succ_iff.mp h343988)
  rcases Nat.lt_or_ge N 344008 with h344008 | h344008
  · exact exists_block_343988_344007 N h343988 (Nat.lt_succ_iff.mp h344008)
  exact exists_block_344008_344017 N h344008 hN

def H1 : Prop :=
  ∀ N : ℕ, 343867 < N → N ≤ 344017 → ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N

def H2 : Prop :=
  ∀ N : ℕ, 344017 < N → ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + c * (c + 1) * (c + 2) + d * (d + 1) * (d + 2) = 6 * N

theorem H1_holds : H1 := by
  intro N hn hN
  exact exists_of_range N hn hN

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1.H2 := by
  intro h1 h2 N hl
  rcases Nat.lt_or_ge 344017 N with h | h
  · exact h2 N h
  · exact h1 N hl h

end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1_H2_R1
