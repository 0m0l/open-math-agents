import OMAReductions.R_oeis_a308621_R1_H2_R1
import Mathlib

/-
Every n with 1150 < n <= 1170 is a sum of two triangular numbers and 2^c * 5^(3d).
The leftover is every n > 1170.
-/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1

private theorem exists_1151 :
    ∃ a b c d : ℕ, 1151 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 47, 1, 0, by norm_num⟩
private theorem exists_1152 :
    ∃ a b c d : ℕ, 1152 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 46, 4, 0, by norm_num⟩
private theorem exists_1153 :
    ∃ a b c d : ℕ, 1153 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 47, 2, 0, by norm_num⟩
private theorem exists_1154 :
    ∃ a b c d : ℕ, 1154 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 47, 4, 0, by norm_num⟩
private theorem exists_1155 :
    ∃ a b c d : ℕ, 1155 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 46, 3, 0, by norm_num⟩
private theorem exists_1156 :
    ∃ a b c d : ℕ, 1156 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 45, 0, 0, by norm_num⟩
private theorem exists_1157 :
    ∃ a b c d : ℕ, 1157 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 47, 0, 0, by norm_num⟩
private theorem exists_1158 :
    ∃ a b c d : ℕ, 1158 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 47, 1, 0, by norm_num⟩
private theorem exists_1159 :
    ∃ a b c d : ℕ, 1159 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 39, 0, 0, by norm_num⟩
private theorem exists_1160 :
    ∃ a b c d : ℕ, 1160 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 46, 0, 0, by norm_num⟩
private theorem exists_1161 :
    ∃ a b c d : ℕ, 1161 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 46, 1, 0, by norm_num⟩
private theorem exists_1162 :
    ∃ a b c d : ℕ, 1162 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 44, 0, 0, by norm_num⟩
private theorem exists_1163 :
    ∃ a b c d : ℕ, 1163 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 36, 0, 0, by norm_num⟩
private theorem exists_1164 :
    ∃ a b c d : ℕ, 1164 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 36, 1, 0, by norm_num⟩
private theorem exists_1165 :
    ∃ a b c d : ℕ, 1165 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 47, 0, 0, by norm_num⟩
private theorem exists_1166 :
    ∃ a b c d : ℕ, 1166 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 47, 1, 0, by norm_num⟩
private theorem exists_1167 :
    ∃ a b c d : ℕ, 1167 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 46, 3, 0, by norm_num⟩
private theorem exists_1168 :
    ∃ a b c d : ℕ, 1168 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 47, 2, 0, by norm_num⟩
private theorem exists_1169 :
    ∃ a b c d : ℕ, 1169 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 37, 0, 0, by norm_num⟩
private theorem exists_1170 :
    ∃ a b c d : ℕ, 1170 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 37, 1, 0, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1170) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  have h0 : 1151 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1170 →
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop :=
  ∀ n : ℕ, 1170 < n →
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 1170
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1
