import OMAReductions.R_oeis_a284919_R1
import Mathlib

/-
Every k with 150 < k <= 162 has a prime p < 6*k such that both 6*k - p and 6*k + p are prime.
The leftover is every k > 162.
-/

namespace OMA.R_oeis_a284919_R1_H2_R1

private theorem at_151 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 151 ∧ (6 * 151 - p).Prime ∧ (6 * 151 + p).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_152 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 152 ∧ (6 * 152 - p).Prime ∧ (6 * 152 + p).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_153 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 153 ∧ (6 * 153 - p).Prime ∧ (6 * 153 + p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_154 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 154 ∧ (6 * 154 - p).Prime ∧ (6 * 154 + p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_155 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 155 ∧ (6 * 155 - p).Prime ∧ (6 * 155 + p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_156 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 156 ∧ (6 * 156 - p).Prime ∧ (6 * 156 + p).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_157 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 157 ∧ (6 * 157 - p).Prime ∧ (6 * 157 + p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_158 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 158 ∧ (6 * 158 - p).Prime ∧ (6 * 158 + p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_159 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 159 ∧ (6 * 159 - p).Prime ∧ (6 * 159 + p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_160 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 160 ∧ (6 * 160 - p).Prime ∧ (6 * 160 + p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_161 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 161 ∧ (6 * 161 - p).Prime ∧ (6 * 161 + p).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_162 :
    ∃ p : ℕ, p.Prime ∧ p < 6 * 162 ∧ (6 * 162 - p).Prime ∧ (6 * 162 + p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem band (k : ℕ) (hgt : 150 < k) (hle : k ≤ 162) :
    ∃ p : ℕ, p.Prime ∧ p < 6 * k ∧ (6 * k - p).Prime ∧ (6 * k + p).Prime := by
  have h0 : 151 ≤ k := Nat.succ_le_of_lt hgt
  interval_cases k
  · exact at_151
  · exact at_152
  · exact at_153
  · exact at_154
  · exact at_155
  · exact at_156
  · exact at_157
  · exact at_158
  · exact at_159
  · exact at_160
  · exact at_161
  · exact at_162

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 162 → ∃ p : ℕ, p.Prime ∧ p < 6 * k ∧ (6 * k - p).Prime ∧ (6 * k + p).Prime

def H2 : Prop :=
  ∀ k : ℕ, 162 < k → ∃ p : ℕ, p.Prime ∧ p < 6 * k ∧ (6 * k - p).Prime ∧ (6 * k + p).Prime

theorem H1_holds : H1 := by
  intro k hgt hle
  exact band k hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a284919_R1.H2 := by
  intro h1 h2 k hgt
  by_cases hle : k ≤ 162
  · exact h1 k hgt hle
  · exact h2 k (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a284919_R1_H2_R1
