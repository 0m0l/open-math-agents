import OMAReductions.R_oeis_a071636_R1_H2_R1_H1_R1
import Mathlib

/-
Every k with 162 < k <= 174 has an a <= k such that 24 * a + 1 and
24 * (k - a) + 5 are both prime. The leftover is every k > 174.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1

private theorem exists_163 :
    ∃ a : ℕ, (a ≤ 163 ∧ (24 * a + 1).Prime ∧ (24 * (163 - a) + 5).Prime) ∨
      (a < 163 ∧ (24 * a + 17).Prime ∧ (24 * (163 - a - 1) + 13).Prime) := by
  refine ⟨4, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_164 :
    ∃ a : ℕ, (a ≤ 164 ∧ (24 * a + 1).Prime ∧ (24 * (164 - a) + 5).Prime) ∨
      (a < 164 ∧ (24 * a + 17).Prime ∧ (24 * (164 - a - 1) + 13).Prime) := by
  refine ⟨10, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_165 :
    ∃ a : ℕ, (a ≤ 165 ∧ (24 * a + 1).Prime ∧ (24 * (165 - a) + 5).Prime) ∨
      (a < 165 ∧ (24 * a + 17).Prime ∧ (24 * (165 - a - 1) + 13).Prime) := by
  refine ⟨17, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_166 :
    ∃ a : ℕ, (a ≤ 166 ∧ (24 * a + 1).Prime ∧ (24 * (166 - a) + 5).Prime) ∨
      (a < 166 ∧ (24 * a + 17).Prime ∧ (24 * (166 - a - 1) + 13).Prime) := by
  refine ⟨3, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_167 :
    ∃ a : ℕ, (a ≤ 167 ∧ (24 * a + 1).Prime ∧ (24 * (167 - a) + 5).Prime) ∨
      (a < 167 ∧ (24 * a + 17).Prime ∧ (24 * (167 - a - 1) + 13).Prime) := by
  refine ⟨4, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_168 :
    ∃ a : ℕ, (a ≤ 168 ∧ (24 * a + 1).Prime ∧ (24 * (168 - a) + 5).Prime) ∨
      (a < 168 ∧ (24 * a + 17).Prime ∧ (24 * (168 - a - 1) + 13).Prime) := by
  refine ⟨10, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_169 :
    ∃ a : ℕ, (a ≤ 169 ∧ (24 * a + 1).Prime ∧ (24 * (169 - a) + 5).Prime) ∨
      (a < 169 ∧ (24 * a + 17).Prime ∧ (24 * (169 - a - 1) + 13).Prime) := by
  refine ⟨3, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_170 :
    ∃ a : ℕ, (a ≤ 170 ∧ (24 * a + 1).Prime ∧ (24 * (170 - a) + 5).Prime) ∨
      (a < 170 ∧ (24 * a + 17).Prime ∧ (24 * (170 - a - 1) + 13).Prime) := by
  refine ⟨3, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_171 :
    ∃ a : ℕ, (a ≤ 171 ∧ (24 * a + 1).Prime ∧ (24 * (171 - a) + 5).Prime) ∨
      (a < 171 ∧ (24 * a + 17).Prime ∧ (24 * (171 - a - 1) + 13).Prime) := by
  refine ⟨4, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_172 :
    ∃ a : ℕ, (a ≤ 172 ∧ (24 * a + 1).Prime ∧ (24 * (172 - a) + 5).Prime) ∨
      (a < 172 ∧ (24 * a + 17).Prime ∧ (24 * (172 - a - 1) + 13).Prime) := by
  refine ⟨13, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_173 :
    ∃ a : ℕ, (a ≤ 173 ∧ (24 * a + 1).Prime ∧ (24 * (173 - a) + 5).Prime) ∨
      (a < 173 ∧ (24 * a + 17).Prime ∧ (24 * (173 - a - 1) + 13).Prime) := by
  refine ⟨10, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩
private theorem exists_174 :
    ∃ a : ℕ, (a ≤ 174 ∧ (24 * a + 1).Prime ∧ (24 * (174 - a) + 5).Prime) ∨
      (a < 174 ∧ (24 * a + 17).Prime ∧ (24 * (174 - a - 1) + 13).Prime) := by
  refine ⟨8, Or.inl ⟨by omega, by norm_num, by norm_num⟩⟩

private theorem exists_of_range (k : ℕ) (hk : 162 < k) (hN : k ≤ 174) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨
      (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  have h0 : 163 ≤ k := Nat.succ_le_of_lt hk
  interval_cases k
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174

def H1 : Prop :=
  ∀ k : ℕ, 162 < k → k ≤ 174 →
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨
      (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 174 < k →
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨
      (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

theorem H1_holds : H1 := by
  intro k hk hN
  exact exists_of_range k hk hN

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hgt
  by_cases hle : k ≤ 174
  · exact h1 k hgt hle
  · exact h2 k (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1
