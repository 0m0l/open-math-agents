import OMAReductions.R_oeis_a323016_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is a sum of four squares of primes ≥ 5, after
  the change of scale 24n + 4. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a323016_R1_H2_R1

private theorem exists_201 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 201 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 17, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_202 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 202 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 17, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_203 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 203 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 31, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_204 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 204 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_205 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 205 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_206 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 206 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 19, 29, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_207 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 207 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 17, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_208 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 208 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_209 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 209 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 11, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_210 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 210 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_211 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 211 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 23, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_212 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 212 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 23, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_213 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 213 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 5, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_214 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 214 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 7, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_215 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 215 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 7, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_216 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 216 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 29, 29, 59, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_217 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 217 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 11, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_218 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 218 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 11, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_219 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 219 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 13, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_220 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 220 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 13, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_221 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 221 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 11, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_222 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 222 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 17, 23, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_223 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 223 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 13, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_224 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 224 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 17, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_225 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 225 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_226 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 226 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 7, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_227 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 227 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 19, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_228 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 228 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 19, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_229 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 229 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 11, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_230 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 230 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 11, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_231 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 231 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 13, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_232 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 232 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 13, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_233 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 233 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 11, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_234 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 234 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 23, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_235 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 235 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 23, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_236 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 236 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 17, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_237 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 237 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 17, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_238 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 238 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 23, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_239 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 239 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 19, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_240 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 240 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 19, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_241 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 241 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 19, 19, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_242 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 242 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 17, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_243 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 243 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 19, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_244 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 244 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 11, 19, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_245 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 245 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 19, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_246 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 246 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 23, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_247 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 247 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 29, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_248 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 248 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 29, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_249 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 249 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 47, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_250 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 250 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 47, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_251 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 251 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 29, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_252 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 252 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 31, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_253 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 253 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 31, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_254 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 254 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 31, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_255 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 255 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 47, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_256 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 256 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 31, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_257 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 257 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 17, 23, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_258 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 258 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 31, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_259 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 259 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 29, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_260 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 260 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 29, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_261 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 261 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 19, 29, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_262 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 262 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 43, 47, 47, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_263 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 263 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_264 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 264 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 7, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_265 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 265 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 7, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_266 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 266 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 43, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_267 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 267 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 11, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_268 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 268 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 11, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_269 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 269 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 13, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_270 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 270 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 13, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_271 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 271 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 11, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_272 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 272 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 43, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_273 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 273 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 13, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_274 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 274 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 17, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_275 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 275 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 17, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_276 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 276 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 17, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_277 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 277 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_278 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 278 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_279 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 279 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_280 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 280 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 17, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_281 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 281 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 37, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_282 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 282 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 41, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_283 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 283 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 41, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_284 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 284 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 23, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_285 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 285 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 23, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_286 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 286 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 41, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_287 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 287 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 37, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_288 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 288 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 23, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_289 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 289 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 43, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_290 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 290 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_291 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 291 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 7, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_292 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 292 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 59, 59, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_293 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 293 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 59, 59, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_294 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 294 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 11, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_295 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 295 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 11, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_296 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 296 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 13, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_297 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 297 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 29, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_298 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 298 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 29, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_299 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 299 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 29, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_300 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 300 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 13, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_301 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 301 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 17, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 302 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 31, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 303 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 31, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 304 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 19, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 305 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 19, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 306 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 53, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 307 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 53, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 308 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 19, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 309 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 11, 19, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 310 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 53, 67, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 311 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 23, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 312 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 61, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 313 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 61, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 314 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 61, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 315 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 23, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 316 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 47, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 317 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 47, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 318 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 61, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 319 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 37, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 320 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 37, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 321 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 31, 41, 71, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 322 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 13, 47, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 323 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 37, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 324 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 29, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 325 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 29, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 326 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 19, 61, 61, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 327 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 17, 47, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 328 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 29, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 329 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 31, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 330 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 31, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 331 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 29, 29, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 332 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 41, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 333 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 334 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 335 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 336 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 41, 79, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 337 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 11, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 338 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 11, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 339 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 13, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 340 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 13, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 341 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 53, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 342 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 53, 73, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 343 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 13, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 344 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 17, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 345 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 17, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 346 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 37, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 347 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 5, 19, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 348 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 7, 19, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 349 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨7, 7, 19, 89, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 350 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  refine ⟨5, 11, 37, 83, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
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
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h4 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) h4
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h4
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) h4
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) h4
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) h4
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) h4
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h4
  exact exists_block_341_350 n hcut341 hhi h4

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 4 ≤ n →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 4 ≤ n →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem H1_holds : H1 := by
  intro n hn hN h4
  exact exists_of_range n hn hN h4

theorem main : H1 → H2 → OMA.R_oeis_a323016_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a323016_R1_H2_R1
