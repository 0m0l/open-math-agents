import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Every m with 210 < m <= 230 has a prime strictly between (m-1)*m and m*m.
The leftover is every m > 230.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1

private theorem exists_211 :
    ∃ p : ℕ, p.Prime ∧ (211 - 1) * 211 < p ∧ p < 211 * 211 :=
  ⟨44351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 :
    ∃ p : ℕ, p.Prime ∧ (212 - 1) * 212 < p ∧ p < 212 * 212 :=
  ⟨44741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 :
    ∃ p : ℕ, p.Prime ∧ (213 - 1) * 213 < p ∧ p < 213 * 213 :=
  ⟨45161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 :
    ∃ p : ℕ, p.Prime ∧ (214 - 1) * 214 < p ∧ p < 214 * 214 :=
  ⟨45587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 :
    ∃ p : ℕ, p.Prime ∧ (215 - 1) * 215 < p ∧ p < 215 * 215 :=
  ⟨46021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 :
    ∃ p : ℕ, p.Prime ∧ (216 - 1) * 216 < p ∧ p < 216 * 216 :=
  ⟨46441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 :
    ∃ p : ℕ, p.Prime ∧ (217 - 1) * 217 < p ∧ p < 217 * 217 :=
  ⟨46877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 :
    ∃ p : ℕ, p.Prime ∧ (218 - 1) * 218 < p ∧ p < 218 * 218 :=
  ⟨47309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 :
    ∃ p : ℕ, p.Prime ∧ (219 - 1) * 219 < p ∧ p < 219 * 219 :=
  ⟨47743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 :
    ∃ p : ℕ, p.Prime ∧ (220 - 1) * 220 < p ∧ p < 220 * 220 :=
  ⟨48187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 :
    ∃ p : ℕ, p.Prime ∧ (221 - 1) * 221 < p ∧ p < 221 * 221 :=
  ⟨48623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 :
    ∃ p : ℕ, p.Prime ∧ (222 - 1) * 222 < p ∧ p < 222 * 222 :=
  ⟨49069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 :
    ∃ p : ℕ, p.Prime ∧ (223 - 1) * 223 < p ∧ p < 223 * 223 :=
  ⟨49523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 :
    ∃ p : ℕ, p.Prime ∧ (224 - 1) * 224 < p ∧ p < 224 * 224 :=
  ⟨49957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 :
    ∃ p : ℕ, p.Prime ∧ (225 - 1) * 225 < p ∧ p < 225 * 225 :=
  ⟨50411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 :
    ∃ p : ℕ, p.Prime ∧ (226 - 1) * 226 < p ∧ p < 226 * 226 :=
  ⟨50857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 :
    ∃ p : ℕ, p.Prime ∧ (227 - 1) * 227 < p ∧ p < 227 * 227 :=
  ⟨51307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 :
    ∃ p : ℕ, p.Prime ∧ (228 - 1) * 228 < p ∧ p < 228 * 228 :=
  ⟨51767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 :
    ∃ p : ℕ, p.Prime ∧ (229 - 1) * 229 < p ∧ p < 229 * 229 :=
  ⟨52223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 :
    ∃ p : ℕ, p.Prime ∧ (230 - 1) * 230 < p ∧ p < 230 * 230 :=
  ⟨52673, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (m : ℕ) (hn : 210 < m) (hN : m ≤ 230) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  have h0 : 211 ≤ m := Nat.succ_le_of_lt hn
  interval_cases m
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230

def H1 : Prop :=
  ∀ m : ℕ, 210 < m → m ≤ 230 → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

def H2 : Prop :=
  ∀ m : ℕ, 230 < m → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hgt
  by_cases hle : m ≤ 230
  · exact h1 m hgt hle
  · exact h2 m (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1
