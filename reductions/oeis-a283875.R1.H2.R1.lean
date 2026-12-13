import OMAReductions.R_oeis_a283875_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is an explicit sum of at most four twin primes
  (repetitions allowed). The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a283875_R1_H2_R1

open OMA.S_oeis_a283875

private theorem twin_3 : IsTwinPrime 3 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_5 : IsTwinPrime 5 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_7 : IsTwinPrime 7 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_11 : IsTwinPrime 11 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_13 : IsTwinPrime 13 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_17 : IsTwinPrime 17 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_19 : IsTwinPrime 19 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_29 : IsTwinPrime 29 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_31 : IsTwinPrime 31 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_41 : IsTwinPrime 41 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_43 : IsTwinPrime 43 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_59 : IsTwinPrime 59 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_61 : IsTwinPrime 61 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_71 : IsTwinPrime 71 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_73 : IsTwinPrime 73 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_101 : IsTwinPrime 101 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_103 : IsTwinPrime 103 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_107 : IsTwinPrime 107 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_109 : IsTwinPrime 109 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_197 : IsTwinPrime 197 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_199 : IsTwinPrime 199 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_227 : IsTwinPrime 227 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_229 : IsTwinPrime 229 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_239 : IsTwinPrime 239 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_241 : IsTwinPrime 241 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_281 : IsTwinPrime 281 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_283 : IsTwinPrime 283 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_311 : IsTwinPrime 311 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_313 : IsTwinPrime 313 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_347 : IsTwinPrime 347 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_349 : IsTwinPrime 349 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_419 : IsTwinPrime 419 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_421 : IsTwinPrime 421 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩
private theorem twin_431 : IsTwinPrime 431 :=
  ⟨by norm_num, Or.inr (by norm_num)⟩
private theorem twin_433 : IsTwinPrime 433 :=
  ⟨by norm_num, Or.inl (by norm_num)⟩

private theorem exists_301 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 301 := by
  refine ⟨[3, 17, 281], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_17
  · exact twin_281
private theorem exists_302 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 302 := by
  refine ⟨[19, 283], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_19
  · exact twin_283
private theorem exists_303 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 303 := by
  refine ⟨[3, 17, 283], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_17
  · exact twin_283
private theorem exists_304 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 304 := by
  refine ⟨[107, 197], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_107
  · exact twin_197
private theorem exists_305 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 305 := by
  refine ⟨[3, 19, 283], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_19
  · exact twin_283
private theorem exists_306 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 306 := by
  refine ⟨[107, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_107
  · exact twin_199
private theorem exists_307 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 307 := by
  refine ⟨[3, 107, 197], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_107
  · exact twin_197
private theorem exists_308 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 308 := by
  refine ⟨[109, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_109
  · exact twin_199
private theorem exists_309 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 309 := by
  refine ⟨[3, 107, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_107
  · exact twin_199
private theorem exists_310 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 310 := by
  refine ⟨[29, 281], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_29
  · exact twin_281
private theorem exists_311 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 311 := by
  refine ⟨[311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_311
private theorem exists_312 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 312 := by
  refine ⟨[29, 283], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_29
  · exact twin_283
private theorem exists_313 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 313 := by
  refine ⟨[313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_313
private theorem exists_314 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 314 := by
  refine ⟨[3, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_311
private theorem exists_315 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 315 := by
  refine ⟨[3, 29, 283], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_29
  · exact twin_283
private theorem exists_316 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 316 := by
  refine ⟨[3, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_313
private theorem exists_317 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 317 := by
  refine ⟨[3, 3, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_311
private theorem exists_318 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 318 := by
  refine ⟨[5, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_5
  · exact twin_313
private theorem exists_319 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 319 := by
  refine ⟨[3, 3, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_313
private theorem exists_320 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 320 := by
  refine ⟨[7, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_7
  · exact twin_313
private theorem exists_321 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 321 := by
  refine ⟨[3, 5, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_5
  · exact twin_313
private theorem exists_322 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 322 := by
  refine ⟨[11, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_311
private theorem exists_323 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 323 := by
  refine ⟨[3, 7, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_7
  · exact twin_313
private theorem exists_324 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 324 := by
  refine ⟨[11, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_313
private theorem exists_325 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 325 := by
  refine ⟨[3, 11, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_311
private theorem exists_326 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 326 := by
  refine ⟨[13, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_13
  · exact twin_313
private theorem exists_327 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 327 := by
  refine ⟨[3, 11, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_313
private theorem exists_328 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 328 := by
  refine ⟨[17, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_17
  · exact twin_311
private theorem exists_329 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 329 := by
  refine ⟨[3, 13, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_13
  · exact twin_313
private theorem exists_330 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 330 := by
  refine ⟨[17, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_17
  · exact twin_313
private theorem exists_331 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 331 := by
  refine ⟨[3, 17, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_17
  · exact twin_311
private theorem exists_332 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 332 := by
  refine ⟨[19, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_19
  · exact twin_313
private theorem exists_333 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 333 := by
  refine ⟨[3, 17, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_17
  · exact twin_313
private theorem exists_334 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 334 := by
  refine ⟨[107, 227], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_107
  · exact twin_227
private theorem exists_335 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 335 := by
  refine ⟨[3, 19, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_19
  · exact twin_313
private theorem exists_336 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 336 := by
  refine ⟨[107, 229], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_107
  · exact twin_229
private theorem exists_337 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 337 := by
  refine ⟨[3, 107, 227], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_107
  · exact twin_227
private theorem exists_338 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 338 := by
  refine ⟨[109, 229], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_109
  · exact twin_229
private theorem exists_339 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 339 := by
  refine ⟨[3, 107, 229], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_107
  · exact twin_229
private theorem exists_340 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 340 := by
  refine ⟨[29, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_29
  · exact twin_311
private theorem exists_341 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 341 := by
  refine ⟨[3, 109, 229], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_109
  · exact twin_229
private theorem exists_342 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 342 := by
  refine ⟨[29, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_29
  · exact twin_313
private theorem exists_343 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 343 := by
  refine ⟨[3, 29, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_29
  · exact twin_311
private theorem exists_344 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 344 := by
  refine ⟨[31, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_31
  · exact twin_313
private theorem exists_345 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 345 := by
  refine ⟨[3, 29, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_29
  · exact twin_313
private theorem exists_346 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 346 := by
  refine ⟨[107, 239], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_107
  · exact twin_239
private theorem exists_347 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 347 := by
  refine ⟨[347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_347
private theorem exists_348 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 348 := by
  refine ⟨[107, 241], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_107
  · exact twin_241
private theorem exists_349 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 349 := by
  refine ⟨[349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_349
private theorem exists_350 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 350 := by
  refine ⟨[3, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_347
private theorem exists_351 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 351 := by
  refine ⟨[3, 107, 241], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_107
  · exact twin_241
private theorem exists_352 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 352 := by
  refine ⟨[3, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_349
private theorem exists_353 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 353 := by
  refine ⟨[3, 3, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_347
private theorem exists_354 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 354 := by
  refine ⟨[5, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_5
  · exact twin_349
private theorem exists_355 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 355 := by
  refine ⟨[3, 3, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_349
private theorem exists_356 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 356 := by
  refine ⟨[7, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_7
  · exact twin_349
private theorem exists_357 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 357 := by
  refine ⟨[3, 5, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_5
  · exact twin_349
private theorem exists_358 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 358 := by
  refine ⟨[11, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_347
private theorem exists_359 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 359 := by
  refine ⟨[3, 7, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_7
  · exact twin_349
private theorem exists_360 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 360 := by
  refine ⟨[11, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_349
private theorem exists_361 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 361 := by
  refine ⟨[3, 11, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_347
private theorem exists_362 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 362 := by
  refine ⟨[13, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_13
  · exact twin_349
private theorem exists_363 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 363 := by
  refine ⟨[3, 11, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_349
private theorem exists_364 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 364 := by
  refine ⟨[17, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_17
  · exact twin_347
private theorem exists_365 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 365 := by
  refine ⟨[3, 13, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_13
  · exact twin_349
private theorem exists_366 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 366 := by
  refine ⟨[17, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_17
  · exact twin_349
private theorem exists_367 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 367 := by
  refine ⟨[3, 17, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_17
  · exact twin_347
private theorem exists_368 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 368 := by
  refine ⟨[19, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_19
  · exact twin_349
private theorem exists_369 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 369 := by
  refine ⟨[3, 17, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_17
  · exact twin_349
private theorem exists_370 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 370 := by
  refine ⟨[59, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_59
  · exact twin_311
private theorem exists_371 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 371 := by
  refine ⟨[3, 19, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_19
  · exact twin_349
private theorem exists_372 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 372 := by
  refine ⟨[59, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_59
  · exact twin_313
private theorem exists_373 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 373 := by
  refine ⟨[3, 59, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_59
  · exact twin_311
private theorem exists_374 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 374 := by
  refine ⟨[61, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_61
  · exact twin_313
private theorem exists_375 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 375 := by
  refine ⟨[3, 59, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_59
  · exact twin_313
private theorem exists_376 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 376 := by
  refine ⟨[29, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_29
  · exact twin_347
private theorem exists_377 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 377 := by
  refine ⟨[3, 61, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_61
  · exact twin_313
private theorem exists_378 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 378 := by
  refine ⟨[29, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_29
  · exact twin_349
private theorem exists_379 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 379 := by
  refine ⟨[3, 29, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_29
  · exact twin_347
private theorem exists_380 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 380 := by
  refine ⟨[31, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_31
  · exact twin_349
private theorem exists_381 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 381 := by
  refine ⟨[3, 29, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_29
  · exact twin_349
private theorem exists_382 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 382 := by
  refine ⟨[71, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_71
  · exact twin_311
private theorem exists_383 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 383 := by
  refine ⟨[3, 31, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_31
  · exact twin_349
private theorem exists_384 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 384 := by
  refine ⟨[71, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_71
  · exact twin_313
private theorem exists_385 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 385 := by
  refine ⟨[3, 71, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_71
  · exact twin_311
private theorem exists_386 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 386 := by
  refine ⟨[73, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_73
  · exact twin_313
private theorem exists_387 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 387 := by
  refine ⟨[3, 71, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_71
  · exact twin_313
private theorem exists_388 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 388 := by
  refine ⟨[41, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_41
  · exact twin_347
private theorem exists_389 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 389 := by
  refine ⟨[3, 73, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_73
  · exact twin_313
private theorem exists_390 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 390 := by
  refine ⟨[41, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_41
  · exact twin_349
private theorem exists_391 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 391 := by
  refine ⟨[3, 41, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_41
  · exact twin_347
private theorem exists_392 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 392 := by
  refine ⟨[43, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_43
  · exact twin_349
private theorem exists_393 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 393 := by
  refine ⟨[3, 41, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_41
  · exact twin_349
private theorem exists_394 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 394 := by
  refine ⟨[197, 197], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_197
  · exact twin_197
private theorem exists_395 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 395 := by
  refine ⟨[3, 43, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_43
  · exact twin_349
private theorem exists_396 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 396 := by
  refine ⟨[197, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_197
  · exact twin_199
private theorem exists_397 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 397 := by
  refine ⟨[3, 197, 197], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_197
  · exact twin_197
private theorem exists_398 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 398 := by
  refine ⟨[199, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_199
  · exact twin_199
private theorem exists_399 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 399 := by
  refine ⟨[3, 197, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_197
  · exact twin_199
private theorem exists_400 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 400 := by
  refine ⟨[3, 3, 197, 197], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_197
  · exact twin_197
private theorem exists_401 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 401 := by
  refine ⟨[3, 199, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_199
  · exact twin_199
private theorem exists_402 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 402 := by
  refine ⟨[3, 3, 197, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_197
  · exact twin_199
private theorem exists_403 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 403 := by
  refine ⟨[5, 199, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_5
  · exact twin_199
  · exact twin_199
private theorem exists_404 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 404 := by
  refine ⟨[3, 3, 199, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_199
  · exact twin_199
private theorem exists_405 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 405 := by
  refine ⟨[7, 199, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_7
  · exact twin_199
  · exact twin_199
private theorem exists_406 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 406 := by
  refine ⟨[59, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_59
  · exact twin_347
private theorem exists_407 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 407 := by
  refine ⟨[11, 197, 199], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_11
  · exact twin_197
  · exact twin_199
private theorem exists_408 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 408 := by
  refine ⟨[59, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_59
  · exact twin_349
private theorem exists_409 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 409 := by
  refine ⟨[3, 59, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_59
  · exact twin_347
private theorem exists_410 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 410 := by
  refine ⟨[61, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_61
  · exact twin_349
private theorem exists_411 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 411 := by
  refine ⟨[3, 59, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_59
  · exact twin_349
private theorem exists_412 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 412 := by
  refine ⟨[101, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_101
  · exact twin_311
private theorem exists_413 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 413 := by
  refine ⟨[3, 61, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_61
  · exact twin_349
private theorem exists_414 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 414 := by
  refine ⟨[101, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_101
  · exact twin_313
private theorem exists_415 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 415 := by
  refine ⟨[3, 101, 311], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_101
  · exact twin_311
private theorem exists_416 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 416 := by
  refine ⟨[103, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_103
  · exact twin_313
private theorem exists_417 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 417 := by
  refine ⟨[3, 101, 313], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_101
  · exact twin_313
private theorem exists_418 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 418 := by
  refine ⟨[71, 347], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_71
  · exact twin_347
private theorem exists_419 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 419 := by
  refine ⟨[419], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_419
private theorem exists_420 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 420 := by
  refine ⟨[71, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_71
  · exact twin_349
private theorem exists_421 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 421 := by
  refine ⟨[421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_421
private theorem exists_422 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 422 := by
  refine ⟨[3, 419], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_419
private theorem exists_423 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 423 := by
  refine ⟨[3, 71, 349], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_71
  · exact twin_349
private theorem exists_424 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 424 := by
  refine ⟨[3, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_421
private theorem exists_425 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 425 := by
  refine ⟨[3, 3, 419], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_419
private theorem exists_426 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 426 := by
  refine ⟨[5, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_5
  · exact twin_421
private theorem exists_427 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 427 := by
  refine ⟨[3, 3, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_421
private theorem exists_428 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 428 := by
  refine ⟨[7, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_7
  · exact twin_421
private theorem exists_429 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 429 := by
  refine ⟨[3, 5, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_5
  · exact twin_421
private theorem exists_430 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 430 := by
  refine ⟨[11, 419], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_419
private theorem exists_431 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 431 := by
  refine ⟨[431], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_431
private theorem exists_432 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 432 := by
  refine ⟨[11, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_421
private theorem exists_433 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 433 := by
  refine ⟨[433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact twin_433
private theorem exists_434 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 434 := by
  refine ⟨[3, 431], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_431
private theorem exists_435 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 435 := by
  refine ⟨[3, 11, 421], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_421
private theorem exists_436 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 436 := by
  refine ⟨[3, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_3
  · exact twin_433
private theorem exists_437 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 437 := by
  refine ⟨[3, 3, 431], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_431
private theorem exists_438 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 438 := by
  refine ⟨[5, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_5
  · exact twin_433
private theorem exists_439 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 439 := by
  refine ⟨[3, 3, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_3
  · exact twin_433
private theorem exists_440 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 440 := by
  refine ⟨[7, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_7
  · exact twin_433
private theorem exists_441 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 441 := by
  refine ⟨[3, 5, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_5
  · exact twin_433
private theorem exists_442 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 442 := by
  refine ⟨[11, 431], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_431
private theorem exists_443 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 443 := by
  refine ⟨[3, 7, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_7
  · exact twin_433
private theorem exists_444 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 444 := by
  refine ⟨[11, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_11
  · exact twin_433
private theorem exists_445 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 445 := by
  refine ⟨[3, 11, 431], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_431
private theorem exists_446 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 446 := by
  refine ⟨[13, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_13
  · exact twin_433
private theorem exists_447 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 447 := by
  refine ⟨[3, 11, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_11
  · exact twin_433
private theorem exists_448 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 448 := by
  refine ⟨[17, 431], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_17
  · exact twin_431
private theorem exists_449 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 449 := by
  refine ⟨[3, 13, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact twin_3
  · exact twin_13
  · exact twin_433
private theorem exists_450 :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = 450 := by
  refine ⟨[17, 433], by decide, ?_, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp <;> subst hp
  · exact twin_17
  · exact twin_433

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 7 < n →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 7 < n →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

theorem H1_holds : H1 := by
  intro n hn hN _h7
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a283875_R1.H2 := by
  intro h1 h2 n hn hn7
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hn7
  · exact h1 n hn h hn7

end OMA.R_oeis_a283875_R1_H2_R1
