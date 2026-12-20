import OMAReductions.R_oeis_a064915_R1_H2_R1_H3_R1
import Mathlib

/-
Every m with 192 < m <= 212 and 7 not dividing m has a prime q
such that 30 * m - 49 * q is prime. The leftover is every such m > 212.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1

private theorem exists_193 (hd : (¬ 7 ∣ 193)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 193 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_194 (hd : (¬ 7 ∣ 194)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 194 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_195 (hd : (¬ 7 ∣ 195)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 195 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_196 (hd : (¬ 7 ∣ 196)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 196 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_197 (hd : (¬ 7 ∣ 197)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 197 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_198 (hd : (¬ 7 ∣ 198)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 198 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_199 (hd : (¬ 7 ∣ 199)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 199 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_200 (hd : (¬ 7 ∣ 200)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 200 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_201 (hd : (¬ 7 ∣ 201)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 201 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_202 (hd : (¬ 7 ∣ 202)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 202 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_203 (hd : (¬ 7 ∣ 203)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 203 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_204 (hd : (¬ 7 ∣ 204)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 204 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_205 (hd : (¬ 7 ∣ 205)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 205 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_206 (hd : (¬ 7 ∣ 206)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 206 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_207 (hd : (¬ 7 ∣ 207)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 207 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_208 (hd : (¬ 7 ∣ 208)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 208 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_209 (hd : (¬ 7 ∣ 209)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 209 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_210 (hd : (¬ 7 ∣ 210)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 210 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_211 (hd : (¬ 7 ∣ 211)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 211 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_212 (hd : (¬ 7 ∣ 212)) :
    ∃ q : ℕ, q.Prime ∧ (30 * 212 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩

private theorem exists_of_range (m : ℕ) (hn : 192 < m) (hN : m ≤ 212) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  have h0 : 193 ≤ m := Nat.succ_le_of_lt hn
  interval_cases m
  · exact exists_193 hd
  · exact exists_194 hd
  · exact exists_195 hd
  · exact exists_196 hd
  · exact exists_197 hd
  · exact exists_198 hd
  · exact exists_199 hd
  · exact exists_200 hd
  · exact exists_201 hd
  · exact exists_202 hd
  · exact exists_203 hd
  · exact exists_204 hd
  · exact exists_205 hd
  · exact exists_206 hd
  · exact exists_207 hd
  · exact exists_208 hd
  · exact exists_209 hd
  · exact exists_210 hd
  · exact exists_211 hd
  · exact exists_212 hd

def H1 : Prop :=
  ∀ m : ℕ, 192 < m → m ≤ 212 → (¬ 7 ∣ m) → ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

def H2 : Prop :=
  ∀ m : ℕ, 212 < m → (¬ 7 ∣ m) → ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m hgt hd
  by_cases hle : m ≤ 212
  · exact h1 m hgt hle hd
  · exact h2 m (Nat.lt_of_not_ge hle) hd

end OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1
