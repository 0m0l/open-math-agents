import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 1170 < n <= 1186 has s with s - 1, s + 1, n*s - 1 and n*s + 1 all prime.
The leftover is every n > 1186.
-/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1171 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1171 * s - 1).Prime ∧ (1171 * s + 1).Prime :=
  ⟨1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1172 * s - 1).Prime ∧ (1172 * s + 1).Prime :=
  ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1173 * s - 1).Prime ∧ (1173 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1174 * s - 1).Prime ∧ (1174 * s + 1).Prime :=
  ⟨882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1175 * s - 1).Prime ∧ (1175 * s + 1).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1176 * s - 1).Prime ∧ (1176 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1177 * s - 1).Prime ∧ (1177 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1178 * s - 1).Prime ∧ (1178 * s + 1).Prime :=
  ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1179 * s - 1).Prime ∧ (1179 * s + 1).Prime :=
  ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1180 * s - 1).Prime ∧ (1180 * s + 1).Prime :=
  ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1181 * s - 1).Prime ∧ (1181 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1182 * s - 1).Prime ∧ (1182 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1183 * s - 1).Prime ∧ (1183 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1184 * s - 1).Prime ∧ (1184 * s + 1).Prime :=
  ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1185 * s - 1).Prime ∧ (1185 * s + 1).Prime :=
  ⟨1062, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1186 * s - 1).Prime ∧ (1186 * s + 1).Prime :=
  ⟨882, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1170 < n) (hN : n ≤ 1186) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  have h0 : 1171 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186

def H1 : Prop :=
  ∀ n : ℕ, 1170 < n → n ≤ 1186 → 1 ≤ n →
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1186 < n → 1 ≤ n →
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN _hpos
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 1186
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1
