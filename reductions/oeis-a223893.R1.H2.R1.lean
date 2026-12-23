import OMAReductions.R_oeis_a223893_R1
import Mathlib

/-
  Every n with 200 < n ≤ 400 is an explicit sum of at most three distinct primes.
  The leftover is the same existence claim for every n > 400.
-/

namespace OMA.R_oeis_a223893_R1_H2_R1

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num

private theorem exists_201 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 201 := by
  refine ⟨({2, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_199
private theorem exists_202 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 202 := by
  refine ⟨({3, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_199
private theorem exists_203 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 203 := by
  refine ⟨({3, 7, 193} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_193
private theorem exists_204 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 204 := by
  refine ⟨({5, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_199
private theorem exists_205 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 205 := by
  refine ⟨({3, 5, 197} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_197
private theorem exists_206 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 206 := by
  refine ⟨({7, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_199
private theorem exists_207 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 207 := by
  refine ⟨({3, 5, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_199
private theorem exists_208 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 208 := by
  refine ⟨({11, 197} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_197
private theorem exists_209 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 209 := by
  refine ⟨({3, 7, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_199
private theorem exists_210 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 210 := by
  refine ⟨({11, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_199
private theorem exists_211 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 211 := by
  refine ⟨({211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_211
private theorem exists_212 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 212 := by
  refine ⟨({13, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_13
  · exact prime_199
private theorem exists_213 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 213 := by
  refine ⟨({2, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_211
private theorem exists_214 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 214 := by
  refine ⟨({3, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_211
private theorem exists_215 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 215 := by
  refine ⟨({3, 13, 199} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_13
  · exact prime_199
private theorem exists_216 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 216 := by
  refine ⟨({5, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_211
private theorem exists_217 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 217 := by
  refine ⟨({3, 17, 197} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_17
  · exact prime_197
private theorem exists_218 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 218 := by
  refine ⟨({7, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_211
private theorem exists_219 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 219 := by
  refine ⟨({3, 5, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_211
private theorem exists_220 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 220 := by
  refine ⟨({23, 197} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_23
  · exact prime_197
private theorem exists_221 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 221 := by
  refine ⟨({3, 7, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_211
private theorem exists_222 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 222 := by
  refine ⟨({11, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_211
private theorem exists_223 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 223 := by
  refine ⟨({223} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_223
private theorem exists_224 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 224 := by
  refine ⟨({13, 211} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_13
  · exact prime_211
private theorem exists_225 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 225 := by
  refine ⟨({2, 223} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_223
private theorem exists_226 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 226 := by
  refine ⟨({3, 223} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_223
private theorem exists_227 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 227 := by
  refine ⟨({227} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_227
private theorem exists_228 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 228 := by
  refine ⟨({5, 223} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_223
private theorem exists_229 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 229 := by
  refine ⟨({229} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_229
private theorem exists_230 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 230 := by
  refine ⟨({3, 227} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_227
private theorem exists_231 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 231 := by
  refine ⟨({2, 229} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_229
private theorem exists_232 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 232 := by
  refine ⟨({3, 229} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_229
private theorem exists_233 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 233 := by
  refine ⟨({233} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_233
private theorem exists_234 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 234 := by
  refine ⟨({5, 229} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_229
private theorem exists_235 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 235 := by
  refine ⟨({2, 233} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_233
private theorem exists_236 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 236 := by
  refine ⟨({3, 233} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_233
private theorem exists_237 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 237 := by
  refine ⟨({3, 5, 229} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_229
private theorem exists_238 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 238 := by
  refine ⟨({5, 233} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_233
private theorem exists_239 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 239 := by
  refine ⟨({239} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_239
private theorem exists_240 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 240 := by
  refine ⟨({7, 233} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_233
private theorem exists_241 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 241 := by
  refine ⟨({241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_241
private theorem exists_242 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 242 := by
  refine ⟨({3, 239} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_239
private theorem exists_243 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 243 := by
  refine ⟨({2, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_241
private theorem exists_244 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 244 := by
  refine ⟨({3, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_241
private theorem exists_245 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 245 := by
  refine ⟨({3, 13, 229} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_13
  · exact prime_229
private theorem exists_246 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 246 := by
  refine ⟨({5, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_241
private theorem exists_247 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 247 := by
  refine ⟨({3, 5, 239} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_239
private theorem exists_248 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 248 := by
  refine ⟨({7, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_241
private theorem exists_249 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 249 := by
  refine ⟨({3, 5, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_241
private theorem exists_250 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 250 := by
  refine ⟨({11, 239} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_239
private theorem exists_251 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 251 := by
  refine ⟨({251} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_251
private theorem exists_252 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 252 := by
  refine ⟨({11, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_241
private theorem exists_253 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 253 := by
  refine ⟨({2, 251} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_251
private theorem exists_254 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 254 := by
  refine ⟨({3, 251} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_251
private theorem exists_255 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 255 := by
  refine ⟨({3, 11, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_11
  · exact prime_241
private theorem exists_256 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 256 := by
  refine ⟨({5, 251} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_251
private theorem exists_257 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 257 := by
  refine ⟨({257} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_257
private theorem exists_258 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 258 := by
  refine ⟨({7, 251} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_251
private theorem exists_259 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 259 := by
  refine ⟨({2, 257} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_257
private theorem exists_260 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 260 := by
  refine ⟨({3, 257} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_257
private theorem exists_261 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 261 := by
  refine ⟨({3, 7, 251} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_251
private theorem exists_262 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 262 := by
  refine ⟨({5, 257} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_257
private theorem exists_263 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 263 := by
  refine ⟨({263} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_263
private theorem exists_264 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 264 := by
  refine ⟨({7, 257} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_257
private theorem exists_265 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 265 := by
  refine ⟨({2, 263} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_263
private theorem exists_266 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 266 := by
  refine ⟨({3, 263} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_263
private theorem exists_267 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 267 := by
  refine ⟨({3, 7, 257} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_257
private theorem exists_268 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 268 := by
  refine ⟨({5, 263} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_263
private theorem exists_269 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 269 := by
  refine ⟨({269} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_269
private theorem exists_270 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 270 := by
  refine ⟨({7, 263} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_263
private theorem exists_271 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 271 := by
  refine ⟨({271} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_271
private theorem exists_272 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 272 := by
  refine ⟨({3, 269} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_269
private theorem exists_273 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 273 := by
  refine ⟨({2, 271} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_271
private theorem exists_274 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 274 := by
  refine ⟨({3, 271} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_271
private theorem exists_275 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 275 := by
  refine ⟨({3, 31, 241} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_31
  · exact prime_241
private theorem exists_276 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 276 := by
  refine ⟨({5, 271} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_271
private theorem exists_277 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 277 := by
  refine ⟨({277} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_277
private theorem exists_278 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 278 := by
  refine ⟨({7, 271} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_271
private theorem exists_279 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 279 := by
  refine ⟨({2, 277} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_277
private theorem exists_280 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 280 := by
  refine ⟨({3, 277} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_277
private theorem exists_281 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 281 := by
  refine ⟨({281} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_281
private theorem exists_282 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 282 := by
  refine ⟨({5, 277} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_277
private theorem exists_283 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 283 := by
  refine ⟨({283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_283
private theorem exists_284 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 284 := by
  refine ⟨({3, 281} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_281
private theorem exists_285 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 285 := by
  refine ⟨({2, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_283
private theorem exists_286 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 286 := by
  refine ⟨({3, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_283
private theorem exists_287 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 287 := by
  refine ⟨({3, 7, 277} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_277
private theorem exists_288 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 288 := by
  refine ⟨({5, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_283
private theorem exists_289 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 289 := by
  refine ⟨({3, 5, 281} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_281
private theorem exists_290 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 290 := by
  refine ⟨({7, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_283
private theorem exists_291 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 291 := by
  refine ⟨({3, 5, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_283
private theorem exists_292 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 292 := by
  refine ⟨({11, 281} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_281
private theorem exists_293 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 293 := by
  refine ⟨({293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_293
private theorem exists_294 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 294 := by
  refine ⟨({11, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_283
private theorem exists_295 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 295 := by
  refine ⟨({2, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_293
private theorem exists_296 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 296 := by
  refine ⟨({3, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_293
private theorem exists_297 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 297 := by
  refine ⟨({3, 11, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_11
  · exact prime_283
private theorem exists_298 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 298 := by
  refine ⟨({5, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_293
private theorem exists_299 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 299 := by
  refine ⟨({3, 13, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_13
  · exact prime_283
private theorem exists_300 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 300 := by
  refine ⟨({7, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_293
private theorem exists_301 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 301 := by
  refine ⟨({3, 5, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_293
private theorem exists_302 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 302 := by
  refine ⟨({19, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_19
  · exact prime_283
private theorem exists_303 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 303 := by
  refine ⟨({3, 7, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_293
private theorem exists_304 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 304 := by
  refine ⟨({11, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_293
private theorem exists_305 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 305 := by
  refine ⟨({3, 19, 283} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_19
  · exact prime_283
private theorem exists_306 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 306 := by
  refine ⟨({13, 293} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_13
  · exact prime_293
private theorem exists_307 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 307 := by
  refine ⟨({307} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_307
private theorem exists_308 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 308 := by
  refine ⟨({31, 277} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_31
  · exact prime_277
private theorem exists_309 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 309 := by
  refine ⟨({2, 307} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_307
private theorem exists_310 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 310 := by
  refine ⟨({3, 307} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_307
private theorem exists_311 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 311 := by
  refine ⟨({311} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_311
private theorem exists_312 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 312 := by
  refine ⟨({5, 307} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_307
private theorem exists_313 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 313 := by
  refine ⟨({313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_313
private theorem exists_314 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 314 := by
  refine ⟨({3, 311} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_311
private theorem exists_315 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 315 := by
  refine ⟨({2, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_313
private theorem exists_316 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 316 := by
  refine ⟨({3, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_313
private theorem exists_317 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 317 := by
  refine ⟨({317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_317
private theorem exists_318 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 318 := by
  refine ⟨({5, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_313
private theorem exists_319 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 319 := by
  refine ⟨({2, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_317
private theorem exists_320 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 320 := by
  refine ⟨({3, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_317
private theorem exists_321 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 321 := by
  refine ⟨({3, 5, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_313
private theorem exists_322 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 322 := by
  refine ⟨({5, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_317
private theorem exists_323 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 323 := by
  refine ⟨({3, 7, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_313
private theorem exists_324 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 324 := by
  refine ⟨({7, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_317
private theorem exists_325 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 325 := by
  refine ⟨({3, 5, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_317
private theorem exists_326 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 326 := by
  refine ⟨({13, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_13
  · exact prime_313
private theorem exists_327 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 327 := by
  refine ⟨({3, 7, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_317
private theorem exists_328 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 328 := by
  refine ⟨({11, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_317
private theorem exists_329 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 329 := by
  refine ⟨({3, 13, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_13
  · exact prime_313
private theorem exists_330 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 330 := by
  refine ⟨({13, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_13
  · exact prime_317
private theorem exists_331 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 331 := by
  refine ⟨({331} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_331
private theorem exists_332 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 332 := by
  refine ⟨({19, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_19
  · exact prime_313
private theorem exists_333 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 333 := by
  refine ⟨({2, 331} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_331
private theorem exists_334 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 334 := by
  refine ⟨({3, 331} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_331
private theorem exists_335 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 335 := by
  refine ⟨({3, 19, 313} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_19
  · exact prime_313
private theorem exists_336 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 336 := by
  refine ⟨({5, 331} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_331
private theorem exists_337 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 337 := by
  refine ⟨({337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_337
private theorem exists_338 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 338 := by
  refine ⟨({7, 331} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_331
private theorem exists_339 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 339 := by
  refine ⟨({2, 337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_337
private theorem exists_340 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 340 := by
  refine ⟨({3, 337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_337
private theorem exists_341 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 341 := by
  refine ⟨({3, 7, 331} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_331
private theorem exists_342 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 342 := by
  refine ⟨({5, 337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_337
private theorem exists_343 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 343 := by
  refine ⟨({3, 23, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_23
  · exact prime_317
private theorem exists_344 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 344 := by
  refine ⟨({7, 337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_337
private theorem exists_345 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 345 := by
  refine ⟨({3, 5, 337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_337
private theorem exists_346 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 346 := by
  refine ⟨({29, 317} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_29
  · exact prime_317
private theorem exists_347 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 347 := by
  refine ⟨({347} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_347
private theorem exists_348 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 348 := by
  refine ⟨({11, 337} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_11
  · exact prime_337
private theorem exists_349 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 349 := by
  refine ⟨({349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_349
private theorem exists_350 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 350 := by
  refine ⟨({3, 347} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_347
private theorem exists_351 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 351 := by
  refine ⟨({2, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_349
private theorem exists_352 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 352 := by
  refine ⟨({3, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_349
private theorem exists_353 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 353 := by
  refine ⟨({353} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_353
private theorem exists_354 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 354 := by
  refine ⟨({5, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_349
private theorem exists_355 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 355 := by
  refine ⟨({2, 353} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_353
private theorem exists_356 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 356 := by
  refine ⟨({3, 353} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_353
private theorem exists_357 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 357 := by
  refine ⟨({3, 5, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_349
private theorem exists_358 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 358 := by
  refine ⟨({5, 353} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_353
private theorem exists_359 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 359 := by
  refine ⟨({359} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_359
private theorem exists_360 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 360 := by
  refine ⟨({7, 353} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_353
private theorem exists_361 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 361 := by
  refine ⟨({2, 359} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_359
private theorem exists_362 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 362 := by
  refine ⟨({3, 359} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_359
private theorem exists_363 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 363 := by
  refine ⟨({3, 7, 353} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_353
private theorem exists_364 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 364 := by
  refine ⟨({5, 359} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_359
private theorem exists_365 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 365 := by
  refine ⟨({3, 13, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_13
  · exact prime_349
private theorem exists_366 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 366 := by
  refine ⟨({7, 359} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_359
private theorem exists_367 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 367 := by
  refine ⟨({367} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_367
private theorem exists_368 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 368 := by
  refine ⟨({19, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_19
  · exact prime_349
private theorem exists_369 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 369 := by
  refine ⟨({2, 367} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_367
private theorem exists_370 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 370 := by
  refine ⟨({3, 367} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_367
private theorem exists_371 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 371 := by
  refine ⟨({3, 19, 349} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_19
  · exact prime_349
private theorem exists_372 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 372 := by
  refine ⟨({5, 367} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_367
private theorem exists_373 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 373 := by
  refine ⟨({373} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_373
private theorem exists_374 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 374 := by
  refine ⟨({7, 367} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_367
private theorem exists_375 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 375 := by
  refine ⟨({2, 373} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_373
private theorem exists_376 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 376 := by
  refine ⟨({3, 373} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_373
private theorem exists_377 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 377 := by
  refine ⟨({3, 7, 367} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_367
private theorem exists_378 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 378 := by
  refine ⟨({5, 373} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_373
private theorem exists_379 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 379 := by
  refine ⟨({379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_379
private theorem exists_380 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 380 := by
  refine ⟨({7, 373} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_373
private theorem exists_381 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 381 := by
  refine ⟨({2, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_379
private theorem exists_382 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 382 := by
  refine ⟨({3, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_379
private theorem exists_383 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 383 := by
  refine ⟨({383} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_383
private theorem exists_384 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 384 := by
  refine ⟨({5, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_379
private theorem exists_385 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 385 := by
  refine ⟨({2, 383} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_383
private theorem exists_386 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 386 := by
  refine ⟨({3, 383} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_383
private theorem exists_387 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 387 := by
  refine ⟨({3, 5, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_5
  · exact prime_379
private theorem exists_388 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 388 := by
  refine ⟨({5, 383} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_383
private theorem exists_389 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 389 := by
  refine ⟨({389} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_389
private theorem exists_390 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 390 := by
  refine ⟨({7, 383} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_383
private theorem exists_391 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 391 := by
  refine ⟨({2, 389} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_389
private theorem exists_392 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 392 := by
  refine ⟨({3, 389} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_389
private theorem exists_393 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 393 := by
  refine ⟨({3, 7, 383} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_7
  · exact prime_383
private theorem exists_394 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 394 := by
  refine ⟨({5, 389} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_5
  · exact prime_389
private theorem exists_395 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 395 := by
  refine ⟨({3, 13, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact prime_3
  · exact prime_13
  · exact prime_379
private theorem exists_396 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 396 := by
  refine ⟨({7, 389} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_7
  · exact prime_389
private theorem exists_397 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 397 := by
  refine ⟨({397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact prime_397
private theorem exists_398 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 398 := by
  refine ⟨({19, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_19
  · exact prime_379
private theorem exists_399 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 399 := by
  refine ⟨({2, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_2
  · exact prime_397
private theorem exists_400 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 400 := by
  refine ⟨({3, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp
  · exact prime_3
  · exact prime_397
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 400) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221)
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241)
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261)
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281)
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301)
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  exact exists_block_381_400 n hcut381 hhi

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 400 → 6 < n →
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 6 < n →
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n

theorem H1_holds : H1 := by
  intro n hn hN _h6
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a223893_R1.H2 := by
  intro h1 h2 n hn hn6
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hn6
  · exact h1 n hn h hn6

end OMA.R_oeis_a223893_R1_H2_R1
