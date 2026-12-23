import OMAReductions.R_oeis_a219842_R1_H1_R1
import Mathlib

/-
Every n with 151 < n <= 171 is x + y with 0 < x <= y and 2*x*y + 1 prime.
The leftover is every n with 171 < n <= 10^8.
-/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1

private theorem exists_152 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 152 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 153 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 154 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 155 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 156 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 157 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 158 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 159 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 160 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 161 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 162 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 163 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 164 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 165 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 166 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 167 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 168 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 169 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 170 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 171 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 151 < n) (hN : n ≤ 171) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  have h0 : 152 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171

def H1 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 171 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 171 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1.H2 := by
  intro h1 h2 n hgt hN
  by_cases hle : n ≤ 171
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle) hN

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1
