import OMAReductions.R_oeis_a282542_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 1024 ≤ k ≤ 1173 of H2 of oeis-a282542.R1.H2.R1; k = 1093 gives 16k + 8 = 17496 = 216 * 3^4, excluded by primitivity.
  The leftover is the same statement for k > 1173.
-/

namespace OMA.R_oeis_a282542_R1_H2_R1_H2_R1

private theorem exists_1024 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1024 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1024 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 55, 7, 32, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1025 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1025 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1025 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 39, 9, 50, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1026 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1026 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1026 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 57, 23, 18, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1027 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1027 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1027 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 13, 32, 54, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨27, by norm_num⟩⟩
private theorem exists_1028 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1028 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1028 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 3, 64, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨32, by norm_num⟩⟩
private theorem exists_1029 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1029 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1029 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 63, 2, 12, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨6, by norm_num⟩⟩
private theorem exists_1030 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1030 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1030 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨5, 1, 0, 64, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨32, by norm_num⟩⟩
private theorem exists_1031 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1031 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1031 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 5, 64, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨32, by norm_num⟩⟩
private theorem exists_1032 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1032 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1032 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 5, 0, 64, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨32, by norm_num⟩⟩
private theorem exists_1033 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1033 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1033 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 5, 64, 2, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1034 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1034 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1034 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 18, 21, 58, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩, ⟨29, by norm_num⟩⟩
private theorem exists_1035 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1035 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1035 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 54, 35, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1036 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1036 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1036 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 54, 35, 2, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1037 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1037 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1037 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 47, 44, by norm_num, ⟨11, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨22, by norm_num⟩⟩
private theorem exists_1038 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1038 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1038 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 10, 61, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1039 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1039 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1039 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 57, 30, by norm_num, ⟨12, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_1040 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1040 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1040 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 61, 21, 0, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1041 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1041 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1041 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 11, 61, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1042 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1042 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1042 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 3, 8, 64, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨32, by norm_num⟩⟩
private theorem exists_1043 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1043 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1043 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨4, 37, 17, 50, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1044 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1044 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1044 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨7, 27, 50, 30, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inl ⟨5, by norm_num⟩), ⟨15, by norm_num⟩⟩
private theorem exists_1045 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1045 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1045 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 41, 1, 50, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1046 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1046 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1046 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 8, 5, 64, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ⟨32, by norm_num⟩⟩
private theorem exists_1047 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1047 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1047 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 55, 34, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1048 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1048 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1048 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 5, 64, 8, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1049 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1049 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1049 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨7, 25, 32, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1050 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1050 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1050 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 18, 37, 50, by norm_num, ⟨11, by norm_num⟩, Or.inl ⟨3, by norm_num⟩, ⟨25, by norm_num⟩⟩
private theorem exists_1051 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1051 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1051 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 8, 35, 54, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ⟨27, by norm_num⟩⟩
private theorem exists_1052 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1052 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1052 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 22, 35, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1053 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1053 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1053 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 19, 62, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨31, by norm_num⟩⟩
private theorem exists_1054 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1054 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1054 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 25, 33, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1055 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1055 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1055 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨11, 49, 26, 32, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1056 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1056 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1056 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 61, 21, 8, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1057 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1057 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1057 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 19, 37, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1058 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1058 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1058 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 17, 38, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1059 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1059 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1059 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨11, 33, 18, 52, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩), ⟨26, by norm_num⟩⟩
private theorem exists_1060 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1060 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1060 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 4, 65, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1061 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1061 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1061 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 4, 65, 2, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1062 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1062 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1062 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 9, 62, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1063 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1063 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1063 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 27, 32, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1064 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1064 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1064 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨7, 61, 2, 22, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨11, by norm_num⟩⟩
private theorem exists_1065 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1065 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1065 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 50, 27, 32, by norm_num, ⟨12, by norm_num⟩, Or.inl ⟨5, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_1066 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1066 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1066 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨5, 9, 8, 64, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨32, by norm_num⟩⟩
private theorem exists_1067 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1067 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1067 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 13, 64, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨32, by norm_num⟩⟩
private theorem exists_1068 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1068 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1068 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 1, 57, 32, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1069 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1069 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1069 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 55, 15, 32, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1070 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1070 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1070 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 57, 32, by norm_num, ⟨12, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_1071 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1071 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1071 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 39, 16, 50, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1072 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1072 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1072 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 65, 1, 8, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1073 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1073 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1073 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 51, 37, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1074 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1074 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1074 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 63, 2, 18, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1075 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1075 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1075 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 29, 31, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1076 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1076 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1076 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 4, 65, 8, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1077 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1077 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1077 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 65, 9, 0, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1078 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1078 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1078 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 42, 7, 50, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1079 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1079 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1079 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 53, 8, 38, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨19, by norm_num⟩⟩
private theorem exists_1080 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1080 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1080 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨7, 57, 32, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1081 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1081 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1081 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 12, 41, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1082 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1082 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1082 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 31, 58, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨29, by norm_num⟩⟩
private theorem exists_1083 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1083 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1083 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 30, 49, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1084 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1084 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1084 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨4, 33, 47, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1085 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1085 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1085 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 57, 33, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1086 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1086 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1086 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 7, 63, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1087 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1087 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1087 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨4, 63, 19, 2, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1088 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1088 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1088 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 51, 27, 32, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1089 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1089 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1089 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 27, 51, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1090 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1090 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1090 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 25, 52, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1091 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1091 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1091 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 29, 50, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inl ⟨5, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1092 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1092 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1092 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨5, 9, 42, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1093 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1093 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1093 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  absurd ⟨3, by norm_num, by decide⟩ hp
private theorem exists_1094 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1094 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1094 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨4, 23, 53, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1095 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1095 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1095 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 23, 0, 62, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨31, by norm_num⟩⟩
private theorem exists_1096 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1096 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1096 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 31, 49, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1097 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1097 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1097 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 34, 47, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1098 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1098 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1098 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 43, 6, 50, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1099 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1099 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1099 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨9, 38, 43, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1100 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1100 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1100 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 8, 27, 60, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ⟨30, by norm_num⟩⟩
private theorem exists_1101 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1101 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1101 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 57, 33, 8, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1102 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1102 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1102 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 7, 2, 66, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨33, by norm_num⟩⟩
private theorem exists_1103 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1103 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1103 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 58, 5, 32, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1104 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1104 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1104 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 53, 0, 40, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨20, by norm_num⟩⟩
private theorem exists_1105 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1105 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1105 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 37, 45, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1106 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1106 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1106 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 8, 35, 56, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ⟨28, by norm_num⟩⟩
private theorem exists_1107 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1107 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1107 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 9, 43, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1108 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1108 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1108 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨5, 34, 57, 2, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1109 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1109 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1109 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 18, 3, 64, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩, ⟨32, by norm_num⟩⟩
private theorem exists_1110 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1110 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1110 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 39, 2, 54, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨27, by norm_num⟩⟩
private theorem exists_1111 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1111 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1111 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 8, 5, 66, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ⟨33, by norm_num⟩⟩
private theorem exists_1112 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1112 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1112 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨7, 35, 26, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1113 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1113 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1113 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 5, 64, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1114 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1114 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1114 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 27, 32, 52, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨26, by norm_num⟩⟩
private theorem exists_1115 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1115 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1115 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 64, 19, 2, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1116 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1116 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1116 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 54, 35, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1117 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1117 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1117 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 57, 14, 32, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1118 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1118 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1118 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 53, 8, 40, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨20, by norm_num⟩⟩
private theorem exists_1119 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1119 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1119 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 35, 57, 0, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1120 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1120 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1120 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 39, 44, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1121 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1121 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1121 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 61, 21, 18, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1122 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1122 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1122 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 1, 67, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1123 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1123 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1123 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 1, 67, 2, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1124 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1124 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1124 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 29, 50, 34, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inl ⟨5, by norm_num⟩), ⟨17, by norm_num⟩⟩
private theorem exists_1125 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1125 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1125 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 67, 2, by norm_num, ⟨13, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
private theorem exists_1126 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1126 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1126 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 29, 8, 60, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨30, by norm_num⟩⟩
private theorem exists_1127 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1127 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1127 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 32, 59, 2, by norm_num, ⟨14, by norm_num⟩, Or.inl ⟨4, by norm_num⟩, ⟨1, by norm_num⟩⟩
private theorem exists_1128 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1128 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1128 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 67, 4, by norm_num, ⟨13, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_1129 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1129 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1129 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 47, 48, by norm_num, ⟨11, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨24, by norm_num⟩⟩
private theorem exists_1130 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1130 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1130 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 19, 8, 64, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨32, by norm_num⟩⟩
private theorem exists_1131 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1131 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1131 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 33, 58, 8, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1132 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1132 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1132 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 13, 66, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨33, by norm_num⟩⟩
private theorem exists_1133 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1133 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1133 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 0, 67, 6, by norm_num, ⟨13, by norm_num⟩, Or.inl ⟨0, by norm_num⟩, ⟨3, by norm_num⟩⟩
private theorem exists_1134 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1134 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1134 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨11, 18, 27, 58, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨3, by norm_num⟩, ⟨29, by norm_num⟩⟩
private theorem exists_1135 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1135 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1135 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 32, 59, 6, by norm_num, ⟨14, by norm_num⟩, Or.inl ⟨4, by norm_num⟩, ⟨3, by norm_num⟩⟩
private theorem exists_1136 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1136 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1136 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 39, 55, 0, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1137 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1137 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1137 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 39, 55, 2, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1138 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1138 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1138 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 1, 67, 8, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1139 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1139 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1139 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 13, 32, 58, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨29, by norm_num⟩⟩
private theorem exists_1140 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1140 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1140 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 29, 61, 0, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1141 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1141 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1141 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 29, 61, 2, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1142 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1142 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1142 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 32, 29, 52, by norm_num, ⟨11, by norm_num⟩, Or.inl ⟨4, by norm_num⟩, ⟨26, by norm_num⟩⟩
private theorem exists_1143 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1143 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1143 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 27, 62, 0, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1144 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1144 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1144 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 27, 62, 2, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1145 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1145 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1145 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 53, 0, 42, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨21, by norm_num⟩⟩
private theorem exists_1146 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1146 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1146 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨5, 31, 0, 60, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨30, by norm_num⟩⟩
private theorem exists_1147 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1147 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1147 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 67, 8, 6, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨3, by norm_num⟩⟩
private theorem exists_1148 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1148 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1148 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 65, 18, 6, by norm_num, ⟨12, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩), ⟨3, by norm_num⟩⟩
private theorem exists_1149 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1149 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1149 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 25, 63, 0, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1150 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1150 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1150 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 25, 63, 2, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1151 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1151 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1151 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 32, 59, 10, by norm_num, ⟨14, by norm_num⟩, Or.inl ⟨4, by norm_num⟩, ⟨5, by norm_num⟩⟩
private theorem exists_1152 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1152 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1152 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 39, 55, 8, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1153 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1153 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1153 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 44, 13, 50, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1154 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1154 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1154 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 67, 8, 8, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1155 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1155 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1155 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 15, 58, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1156 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1156 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1156 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 29, 61, 8, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1157 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1157 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1157 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 45, 51, 0, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1158 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1158 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1158 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 45, 51, 2, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1159 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1159 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1159 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 27, 62, 8, by norm_num, ⟨14, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩), ⟨4, by norm_num⟩⟩
private theorem exists_1160 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1160 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1160 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 44, 41, 32, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1161 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1161 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1161 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 39, 25, 50, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_1162 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1162 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1162 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 32, 59, 12, by norm_num, ⟨14, by norm_num⟩, Or.inl ⟨4, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_1163 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1163 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1163 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 2, 5, 68, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, ⟨34, by norm_num⟩⟩
private theorem exists_1164 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1164 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1164 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨3, 5, 0, 68, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩), ⟨34, by norm_num⟩⟩
private theorem exists_1165 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1165 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1165 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 39, 2, 56, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨28, by norm_num⟩⟩
private theorem exists_1166 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1166 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1166 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨2, 57, 33, 18, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩), ⟨9, by norm_num⟩⟩
private theorem exists_1167 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1167 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1167 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 27, 32, 54, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩), ⟨27, by norm_num⟩⟩
private theorem exists_1168 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1168 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1168 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 59, 13, 32, by norm_num, ⟨11, by norm_num⟩, Or.inr (Or.inr ⟨4, by norm_num⟩), ⟨16, by norm_num⟩⟩
private theorem exists_1169 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1169 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1169 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 7, 2, 68, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨34, by norm_num⟩⟩
private theorem exists_1170 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1170 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1170 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 61, 31, 0, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩), ⟨0, by norm_num⟩⟩
private theorem exists_1171 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1171 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1171 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 61, 31, 2, by norm_num, ⟨13, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩), ⟨1, by norm_num⟩⟩
private theorem exists_1172 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1172 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1172 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨1, 29, 2, 62, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩), ⟨31, by norm_num⟩⟩
private theorem exists_1173 (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * 1173 + 8) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * 1173 + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d :=
  ⟨0, 45, 13, 50, by norm_num, ⟨10, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num⟩), ⟨25, by norm_num⟩⟩
private theorem exists_block_1024_1043 (k : ℕ) (hlo : 1024 ≤ k) (hhi : k ≤ 1043) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1024 hp
  · exact exists_1025 hp
  · exact exists_1026 hp
  · exact exists_1027 hp
  · exact exists_1028 hp
  · exact exists_1029 hp
  · exact exists_1030 hp
  · exact exists_1031 hp
  · exact exists_1032 hp
  · exact exists_1033 hp
  · exact exists_1034 hp
  · exact exists_1035 hp
  · exact exists_1036 hp
  · exact exists_1037 hp
  · exact exists_1038 hp
  · exact exists_1039 hp
  · exact exists_1040 hp
  · exact exists_1041 hp
  · exact exists_1042 hp
  · exact exists_1043 hp
private theorem exists_block_1044_1063 (k : ℕ) (hlo : 1044 ≤ k) (hhi : k ≤ 1063) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1044 hp
  · exact exists_1045 hp
  · exact exists_1046 hp
  · exact exists_1047 hp
  · exact exists_1048 hp
  · exact exists_1049 hp
  · exact exists_1050 hp
  · exact exists_1051 hp
  · exact exists_1052 hp
  · exact exists_1053 hp
  · exact exists_1054 hp
  · exact exists_1055 hp
  · exact exists_1056 hp
  · exact exists_1057 hp
  · exact exists_1058 hp
  · exact exists_1059 hp
  · exact exists_1060 hp
  · exact exists_1061 hp
  · exact exists_1062 hp
  · exact exists_1063 hp
private theorem exists_block_1064_1083 (k : ℕ) (hlo : 1064 ≤ k) (hhi : k ≤ 1083) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1064 hp
  · exact exists_1065 hp
  · exact exists_1066 hp
  · exact exists_1067 hp
  · exact exists_1068 hp
  · exact exists_1069 hp
  · exact exists_1070 hp
  · exact exists_1071 hp
  · exact exists_1072 hp
  · exact exists_1073 hp
  · exact exists_1074 hp
  · exact exists_1075 hp
  · exact exists_1076 hp
  · exact exists_1077 hp
  · exact exists_1078 hp
  · exact exists_1079 hp
  · exact exists_1080 hp
  · exact exists_1081 hp
  · exact exists_1082 hp
  · exact exists_1083 hp
private theorem exists_block_1084_1103 (k : ℕ) (hlo : 1084 ≤ k) (hhi : k ≤ 1103) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1084 hp
  · exact exists_1085 hp
  · exact exists_1086 hp
  · exact exists_1087 hp
  · exact exists_1088 hp
  · exact exists_1089 hp
  · exact exists_1090 hp
  · exact exists_1091 hp
  · exact exists_1092 hp
  · exact exists_1093 hp
  · exact exists_1094 hp
  · exact exists_1095 hp
  · exact exists_1096 hp
  · exact exists_1097 hp
  · exact exists_1098 hp
  · exact exists_1099 hp
  · exact exists_1100 hp
  · exact exists_1101 hp
  · exact exists_1102 hp
  · exact exists_1103 hp
private theorem exists_block_1104_1123 (k : ℕ) (hlo : 1104 ≤ k) (hhi : k ≤ 1123) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1104 hp
  · exact exists_1105 hp
  · exact exists_1106 hp
  · exact exists_1107 hp
  · exact exists_1108 hp
  · exact exists_1109 hp
  · exact exists_1110 hp
  · exact exists_1111 hp
  · exact exists_1112 hp
  · exact exists_1113 hp
  · exact exists_1114 hp
  · exact exists_1115 hp
  · exact exists_1116 hp
  · exact exists_1117 hp
  · exact exists_1118 hp
  · exact exists_1119 hp
  · exact exists_1120 hp
  · exact exists_1121 hp
  · exact exists_1122 hp
  · exact exists_1123 hp
private theorem exists_block_1124_1143 (k : ℕ) (hlo : 1124 ≤ k) (hhi : k ≤ 1143) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1124 hp
  · exact exists_1125 hp
  · exact exists_1126 hp
  · exact exists_1127 hp
  · exact exists_1128 hp
  · exact exists_1129 hp
  · exact exists_1130 hp
  · exact exists_1131 hp
  · exact exists_1132 hp
  · exact exists_1133 hp
  · exact exists_1134 hp
  · exact exists_1135 hp
  · exact exists_1136 hp
  · exact exists_1137 hp
  · exact exists_1138 hp
  · exact exists_1139 hp
  · exact exists_1140 hp
  · exact exists_1141 hp
  · exact exists_1142 hp
  · exact exists_1143 hp
private theorem exists_block_1144_1163 (k : ℕ) (hlo : 1144 ≤ k) (hhi : k ≤ 1163) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1144 hp
  · exact exists_1145 hp
  · exact exists_1146 hp
  · exact exists_1147 hp
  · exact exists_1148 hp
  · exact exists_1149 hp
  · exact exists_1150 hp
  · exact exists_1151 hp
  · exact exists_1152 hp
  · exact exists_1153 hp
  · exact exists_1154 hp
  · exact exists_1155 hp
  · exact exists_1156 hp
  · exact exists_1157 hp
  · exact exists_1158 hp
  · exact exists_1159 hp
  · exact exists_1160 hp
  · exact exists_1161 hp
  · exact exists_1162 hp
  · exact exists_1163 hp
private theorem exists_block_1164_1173 (k : ℕ) (hlo : 1164 ≤ k) (hhi : k ≤ 1173) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  interval_cases k
  · exact exists_1164 hp
  · exact exists_1165 hp
  · exact exists_1166 hp
  · exact exists_1167 hp
  · exact exists_1168 hp
  · exact exists_1169 hp
  · exact exists_1170 hp
  · exact exists_1171 hp
  · exact exists_1172 hp
  · exact exists_1173 hp

private theorem exists_of_range (k : ℕ) (hlo : 1024 ≤ k) (hN : k ≤ 1173) (hp : ¬ ∃ d : ℕ, 1 < d ∧ d ^ 4 ∣ 16 * k + 8) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d := by
  rcases Nat.lt_or_ge k 1044 with h1044 | h1044
  · exact exists_block_1024_1043 k hlo (Nat.lt_succ_iff.mp h1044) hp
  rcases Nat.lt_or_ge k 1064 with h1064 | h1064
  · exact exists_block_1044_1063 k h1044 (Nat.lt_succ_iff.mp h1064) hp
  rcases Nat.lt_or_ge k 1084 with h1084 | h1084
  · exact exists_block_1064_1083 k h1064 (Nat.lt_succ_iff.mp h1084) hp
  rcases Nat.lt_or_ge k 1104 with h1104 | h1104
  · exact exists_block_1084_1103 k h1084 (Nat.lt_succ_iff.mp h1104) hp
  rcases Nat.lt_or_ge k 1124 with h1124 | h1124
  · exact exists_block_1104_1123 k h1104 (Nat.lt_succ_iff.mp h1124) hp
  rcases Nat.lt_or_ge k 1144 with h1144 | h1144
  · exact exists_block_1124_1143 k h1124 (Nat.lt_succ_iff.mp h1144) hp
  rcases Nat.lt_or_ge k 1164 with h1164 | h1164
  · exact exists_block_1144_1163 k h1144 (Nat.lt_succ_iff.mp h1164) hp
  exact exists_block_1164_1173 k h1164 hN hp

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 1173 → 16384 < 16 * k + 8 → (∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ 16 * k + 8) → ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d

def H2 : Prop :=
  ∀ k : ℕ, 1173 < k → 16384 < 16 * k + 8 → (∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ 16 * k + 8) → ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * k + 2 ∧ (∃ s : ℕ, a + 3 * b + 5 * c = 2 * s ^ 2) ∧ ((∃ s : ℕ, b = 2 * s ^ 2) ∨ (∃ s : ℕ, c = 2 * s ^ 2) ∨ (∃ s : ℕ, d = 2 * s ^ 2)) ∧ 2 ∣ d

theorem H1_holds : H1 := by
  intro k hN hlo hp
  refine exists_of_range k (by omega) hN ?_
  rintro ⟨d, hd, hdv⟩
  exact hp d hd hdv

theorem main : H1 → H2 → OMA.R_oeis_a282542_R1_H2_R1.H2 := by
  intro h1 h2 k hlo hp
  rcases Nat.lt_or_ge 1173 k with h | h
  · exact h2 k h hlo hp
  · exact h1 k h hlo hp

end OMA.R_oeis_a282542_R1_H2_R1_H2_R1
