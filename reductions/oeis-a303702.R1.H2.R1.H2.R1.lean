import OMAReductions.R_oeis_a303702_R1_H2_R1
import Mathlib

/-
Every n with 1151 < n <= 1171 has 2*n = p + 2^k + 3^m with p prime.
The leftover is every n > 1171.
-/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1

private theorem exists_1152 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1152 :=
  ⟨2287, 4, 0, by norm_num, by norm_num⟩
private theorem exists_1153 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1153 :=
  ⟨2297, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1154 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1154 :=
  ⟨2243, 6, 0, by norm_num, by norm_num⟩
private theorem exists_1155 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1155 :=
  ⟨2293, 4, 0, by norm_num, by norm_num⟩
private theorem exists_1156 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1156 :=
  ⟨2309, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1157 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1157 :=
  ⟨2311, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1158 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1158 :=
  ⟨2311, 2, 0, by norm_num, by norm_num⟩
private theorem exists_1159 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1159 :=
  ⟨2309, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1160 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1160 :=
  ⟨2311, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1161 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1161 :=
  ⟨1297, 10, 0, by norm_num, by norm_num⟩
private theorem exists_1162 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1162 :=
  ⟨1811, 9, 0, by norm_num, by norm_num⟩
private theorem exists_1163 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1163 :=
  ⟨2309, 4, 0, by norm_num, by norm_num⟩
private theorem exists_1164 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1164 :=
  ⟨2311, 4, 0, by norm_num, by norm_num⟩
private theorem exists_1165 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1165 :=
  ⟨2297, 5, 0, by norm_num, by norm_num⟩
private theorem exists_1166 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1166 :=
  ⟨2267, 6, 0, by norm_num, by norm_num⟩
private theorem exists_1167 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1167 :=
  ⟨2269, 6, 0, by norm_num, by norm_num⟩
private theorem exists_1168 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1168 :=
  ⟨2333, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1169 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1169 :=
  ⟨2333, 2, 0, by norm_num, by norm_num⟩
private theorem exists_1170 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1170 :=
  ⟨2083, 8, 0, by norm_num, by norm_num⟩
private theorem exists_1171 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1171 :=
  ⟨2339, 1, 0, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1151 < n) (hN : n ≤ 1171) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  have h0 : 1152 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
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
  · exact exists_1171

def H1 : Prop :=
  ∀ n : ℕ, 1151 < n → n ≤ 1171 → 1 < n →
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1171 < n → 1 < n →
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h1n
  by_cases hle : n ≤ 1171
  · exact h1 n hgt hle h1n
  · exact h2 n (Nat.lt_of_not_ge hle) h1n

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1
