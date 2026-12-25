import OMAReductions.R_oeis_a232443_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a232443.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a232443_R1_H2_R1

private theorem exists_301 (_h3 : 3 < 301) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 301 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 31 = 11 := by decide
  refine ⟨281, 31, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_302 (_h3 : 3 < 302) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 302 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 29 = 10 := by decide
  refine ⟨283, 29, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_303 (_h3 : 3 < 303) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 303 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨293, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_304 (_h3 : 3 < 304) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 304 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨293, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_305 (_h3 : 3 < 305) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 305 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 41 = 13 := by decide
  refine ⟨277, 41, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_306 (_h3 : 3 < 306) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 306 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 37 = 12 := by decide
  refine ⟨281, 37, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_307 (_h3 : 3 < 307) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 307 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨293, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_308 (_h3 : 3 < 308) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 308 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨307, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_309 (_h3 : 3 < 309) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 309 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨307, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_310 (_h3 : 3 < 310) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 310 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨307, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_311 (_h3 : 3 < 311) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 311 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 41 = 13 := by decide
  refine ⟨283, 41, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_312 (_h3 : 3 < 312) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 312 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨311, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_313 (_h3 : 3 < 313) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 313 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨311, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_314 (_h3 : 3 < 314) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 314 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨313, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_315 (_h3 : 3 < 315) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 315 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨313, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_316 (_h3 : 3 < 316) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 316 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨313, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_317 (_h3 : 3 < 317) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 317 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨311, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_318 (_h3 : 3 < 318) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 318 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨317, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_319 (_h3 : 3 < 319) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 319 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨317, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_320 (_h3 : 3 < 320) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 320 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨317, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_321 (_h3 : 3 < 321) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 321 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨311, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_322 (_h3 : 3 < 322) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 322 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨311, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_323 (_h3 : 3 < 323) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 323 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨317, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_324 (_h3 : 3 < 324) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 324 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨317, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_325 (_h3 : 3 < 325) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 325 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨311, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_326 (_h3 : 3 < 326) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 326 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 29 = 10 := by decide
  refine ⟨307, 29, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_327 (_h3 : 3 < 327) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 327 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨317, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_328 (_h3 : 3 < 328) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 328 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨317, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_329 (_h3 : 3 < 329) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 329 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 67 = 19 := by decide
  refine ⟨281, 67, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_330 (_h3 : 3 < 330) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 330 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 29 = 10 := by decide
  refine ⟨311, 29, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_331 (_h3 : 3 < 331) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 331 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨317, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_332 (_h3 : 3 < 332) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 332 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨331, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_333 (_h3 : 3 < 333) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 333 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨331, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_334 (_h3 : 3 < 334) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 334 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨331, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_335 (_h3 : 3 < 335) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 335 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 41 = 13 := by decide
  refine ⟨307, 41, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_336 (_h3 : 3 < 336) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 336 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 29 = 10 := by decide
  refine ⟨317, 29, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_337 (_h3 : 3 < 337) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 337 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨331, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_338 (_h3 : 3 < 338) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 338 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨337, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_339 (_h3 : 3 < 339) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 339 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨337, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_340 (_h3 : 3 < 340) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 340 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨337, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_341 (_h3 : 3 < 341) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 341 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨331, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_342 (_h3 : 3 < 342) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 342 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨331, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_343 (_h3 : 3 < 343) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 343 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨337, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_344 (_h3 : 3 < 344) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 344 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨337, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_345 (_h3 : 3 < 345) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 345 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨331, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_346 (_h3 : 3 < 346) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 346 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 43 = 14 := by decide
  refine ⟨317, 43, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_347 (_h3 : 3 < 347) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 347 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨337, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_348 (_h3 : 3 < 348) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 348 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨347, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_349 (_h3 : 3 < 349) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 349 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨347, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_350 (_h3 : 3 < 350) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 350 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨349, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_351 (_h3 : 3 < 351) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 351 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨349, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_352 (_h3 : 3 < 352) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 352 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨349, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_353 (_h3 : 3 < 353) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 353 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨347, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_354 (_h3 : 3 < 354) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 354 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨353, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_355 (_h3 : 3 < 355) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 355 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨353, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_356 (_h3 : 3 < 356) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 356 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨353, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_357 (_h3 : 3 < 357) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 357 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨347, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_358 (_h3 : 3 < 358) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 358 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨347, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_359 (_h3 : 3 < 359) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 359 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨353, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_360 (_h3 : 3 < 360) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 360 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨359, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_361 (_h3 : 3 < 361) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 361 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨359, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_362 (_h3 : 3 < 362) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 362 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨359, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_363 (_h3 : 3 < 363) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 363 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨353, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_364 (_h3 : 3 < 364) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 364 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨353, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_365 (_h3 : 3 < 365) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 365 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨359, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_366 (_h3 : 3 < 366) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 366 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨359, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_367 (_h3 : 3 < 367) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 367 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨353, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_368 (_h3 : 3 < 368) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 368 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨367, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_369 (_h3 : 3 < 369) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 369 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨367, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_370 (_h3 : 3 < 370) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 370 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨367, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_371 (_h3 : 3 < 371) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 371 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 83 = 23 := by decide
  refine ⟨311, 83, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_372 (_h3 : 3 < 372) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 372 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 29 = 10 := by decide
  refine ⟨353, 29, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_373 (_h3 : 3 < 373) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 373 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨367, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_374 (_h3 : 3 < 374) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 374 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨373, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_375 (_h3 : 3 < 375) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 375 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨373, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_376 (_h3 : 3 < 376) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 376 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨373, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_377 (_h3 : 3 < 377) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 377 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨367, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_378 (_h3 : 3 < 378) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 378 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨367, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_379 (_h3 : 3 < 379) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 379 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨373, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_380 (_h3 : 3 < 380) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 380 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨379, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_381 (_h3 : 3 < 381) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 381 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨379, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_382 (_h3 : 3 < 382) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 382 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨379, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_383 (_h3 : 3 < 383) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 383 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨373, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_384 (_h3 : 3 < 384) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 384 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨383, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_385 (_h3 : 3 < 385) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 385 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨383, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_386 (_h3 : 3 < 386) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 386 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨383, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_387 (_h3 : 3 < 387) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 387 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨373, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_388 (_h3 : 3 < 388) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 388 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 43 = 14 := by decide
  refine ⟨359, 43, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_389 (_h3 : 3 < 389) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 389 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨383, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_390 (_h3 : 3 < 390) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 390 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨389, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_391 (_h3 : 3 < 391) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 391 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨389, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_392 (_h3 : 3 < 392) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 392 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨389, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_393 (_h3 : 3 < 393) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 393 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨383, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_394 (_h3 : 3 < 394) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 394 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨383, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_395 (_h3 : 3 < 395) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 395 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨389, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_396 (_h3 : 3 < 396) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 396 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨389, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_397 (_h3 : 3 < 397) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 397 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨383, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_398 (_h3 : 3 < 398) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 398 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨397, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_399 (_h3 : 3 < 399) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 399 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨397, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_400 (_h3 : 3 < 400) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 400 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨397, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_401 (_h3 : 3 < 401) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 401 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 41 = 13 := by decide
  refine ⟨373, 41, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_402 (_h3 : 3 < 402) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 402 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨401, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_403 (_h3 : 3 < 403) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 403 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨401, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_404 (_h3 : 3 < 404) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 404 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨401, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_405 (_h3 : 3 < 405) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 405 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 47 = 15 := by decide
  refine ⟨373, 47, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_406 (_h3 : 3 < 406) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 406 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 79 = 22 := by decide
  refine ⟨349, 79, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_407 (_h3 : 3 < 407) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 407 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨401, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_408 (_h3 : 3 < 408) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 408 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨401, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_409 (_h3 : 3 < 409) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 409 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 31 = 11 := by decide
  refine ⟨389, 31, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_410 (_h3 : 3 < 410) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 410 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨409, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_411 (_h3 : 3 < 411) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 411 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨409, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_412 (_h3 : 3 < 412) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 412 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨409, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_413 (_h3 : 3 < 413) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 413 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 83 = 23 := by decide
  refine ⟨353, 83, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_414 (_h3 : 3 < 414) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 414 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 37 = 12 := by decide
  refine ⟨389, 37, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_415 (_h3 : 3 < 415) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 415 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨409, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_416 (_h3 : 3 < 416) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 416 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨409, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_417 (_h3 : 3 < 417) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 417 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 31 = 11 := by decide
  refine ⟨397, 31, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_418 (_h3 : 3 < 418) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 418 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 43 = 14 := by decide
  refine ⟨389, 43, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_419 (_h3 : 3 < 419) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 419 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨409, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_420 (_h3 : 3 < 420) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 420 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨419, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_421 (_h3 : 3 < 421) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 421 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨419, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_422 (_h3 : 3 < 422) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 422 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨421, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_423 (_h3 : 3 < 423) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 423 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨421, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_424 (_h3 : 3 < 424) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 424 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨421, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_425 (_h3 : 3 < 425) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 425 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨419, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_426 (_h3 : 3 < 426) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 426 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨419, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_427 (_h3 : 3 < 427) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 427 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨421, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_428 (_h3 : 3 < 428) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 428 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨421, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_429 (_h3 : 3 < 429) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 429 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨419, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_430 (_h3 : 3 < 430) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 430 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 19 = 8 := by decide
  refine ⟨419, 19, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_431 (_h3 : 3 < 431) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 431 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨421, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_432 (_h3 : 3 < 432) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 432 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨431, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_433 (_h3 : 3 < 433) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 433 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨431, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_434 (_h3 : 3 < 434) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 434 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨433, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_435 (_h3 : 3 < 435) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 435 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨433, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_436 (_h3 : 3 < 436) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 436 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨433, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_437 (_h3 : 3 < 437) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 437 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨431, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_438 (_h3 : 3 < 438) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 438 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 13 = 6 := by decide
  refine ⟨431, 13, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_439 (_h3 : 3 < 439) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 439 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨433, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_440 (_h3 : 3 < 440) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 440 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨439, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_441 (_h3 : 3 < 441) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 441 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨439, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_442 (_h3 : 3 < 442) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 442 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨439, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_443 (_h3 : 3 < 443) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 443 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 17 = 7 := by decide
  refine ⟨433, 17, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_444 (_h3 : 3 < 444) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 444 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨443, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_445 (_h3 : 3 < 445) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 445 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 5 = 3 := by decide
  refine ⟨443, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_446 (_h3 : 3 < 446) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 446 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 7 = 4 := by decide
  refine ⟨443, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_447 (_h3 : 3 < 447) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 447 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 23 = 9 := by decide
  refine ⟨433, 23, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_448 (_h3 : 3 < 448) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 448 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 43 = 14 := by decide
  refine ⟨419, 43, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_449 (_h3 : 3 < 449) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 449 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 11 = 5 := by decide
  refine ⟨443, 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_450 (_h3 : 3 < 450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ 450 = p + (q - Nat.primeCounting q) := by
  have hpi : Nat.primeCounting 3 = 2 := by decide
  refine ⟨449, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hpi]
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_301 _h3
  · exact exists_302 _h3
  · exact exists_303 _h3
  · exact exists_304 _h3
  · exact exists_305 _h3
  · exact exists_306 _h3
  · exact exists_307 _h3
  · exact exists_308 _h3
  · exact exists_309 _h3
  · exact exists_310 _h3
  · exact exists_311 _h3
  · exact exists_312 _h3
  · exact exists_313 _h3
  · exact exists_314 _h3
  · exact exists_315 _h3
  · exact exists_316 _h3
  · exact exists_317 _h3
  · exact exists_318 _h3
  · exact exists_319 _h3
  · exact exists_320 _h3
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_321 _h3
  · exact exists_322 _h3
  · exact exists_323 _h3
  · exact exists_324 _h3
  · exact exists_325 _h3
  · exact exists_326 _h3
  · exact exists_327 _h3
  · exact exists_328 _h3
  · exact exists_329 _h3
  · exact exists_330 _h3
  · exact exists_331 _h3
  · exact exists_332 _h3
  · exact exists_333 _h3
  · exact exists_334 _h3
  · exact exists_335 _h3
  · exact exists_336 _h3
  · exact exists_337 _h3
  · exact exists_338 _h3
  · exact exists_339 _h3
  · exact exists_340 _h3
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_341 _h3
  · exact exists_342 _h3
  · exact exists_343 _h3
  · exact exists_344 _h3
  · exact exists_345 _h3
  · exact exists_346 _h3
  · exact exists_347 _h3
  · exact exists_348 _h3
  · exact exists_349 _h3
  · exact exists_350 _h3
  · exact exists_351 _h3
  · exact exists_352 _h3
  · exact exists_353 _h3
  · exact exists_354 _h3
  · exact exists_355 _h3
  · exact exists_356 _h3
  · exact exists_357 _h3
  · exact exists_358 _h3
  · exact exists_359 _h3
  · exact exists_360 _h3
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_361 _h3
  · exact exists_362 _h3
  · exact exists_363 _h3
  · exact exists_364 _h3
  · exact exists_365 _h3
  · exact exists_366 _h3
  · exact exists_367 _h3
  · exact exists_368 _h3
  · exact exists_369 _h3
  · exact exists_370 _h3
  · exact exists_371 _h3
  · exact exists_372 _h3
  · exact exists_373 _h3
  · exact exists_374 _h3
  · exact exists_375 _h3
  · exact exists_376 _h3
  · exact exists_377 _h3
  · exact exists_378 _h3
  · exact exists_379 _h3
  · exact exists_380 _h3
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_381 _h3
  · exact exists_382 _h3
  · exact exists_383 _h3
  · exact exists_384 _h3
  · exact exists_385 _h3
  · exact exists_386 _h3
  · exact exists_387 _h3
  · exact exists_388 _h3
  · exact exists_389 _h3
  · exact exists_390 _h3
  · exact exists_391 _h3
  · exact exists_392 _h3
  · exact exists_393 _h3
  · exact exists_394 _h3
  · exact exists_395 _h3
  · exact exists_396 _h3
  · exact exists_397 _h3
  · exact exists_398 _h3
  · exact exists_399 _h3
  · exact exists_400 _h3
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_401 _h3
  · exact exists_402 _h3
  · exact exists_403 _h3
  · exact exists_404 _h3
  · exact exists_405 _h3
  · exact exists_406 _h3
  · exact exists_407 _h3
  · exact exists_408 _h3
  · exact exists_409 _h3
  · exact exists_410 _h3
  · exact exists_411 _h3
  · exact exists_412 _h3
  · exact exists_413 _h3
  · exact exists_414 _h3
  · exact exists_415 _h3
  · exact exists_416 _h3
  · exact exists_417 _h3
  · exact exists_418 _h3
  · exact exists_419 _h3
  · exact exists_420 _h3
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_421 _h3
  · exact exists_422 _h3
  · exact exists_423 _h3
  · exact exists_424 _h3
  · exact exists_425 _h3
  · exact exists_426 _h3
  · exact exists_427 _h3
  · exact exists_428 _h3
  · exact exists_429 _h3
  · exact exists_430 _h3
  · exact exists_431 _h3
  · exact exists_432 _h3
  · exact exists_433 _h3
  · exact exists_434 _h3
  · exact exists_435 _h3
  · exact exists_436 _h3
  · exact exists_437 _h3
  · exact exists_438 _h3
  · exact exists_439 _h3
  · exact exists_440 _h3
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  interval_cases n
  · exact exists_441 _h3
  · exact exists_442 _h3
  · exact exists_443 _h3
  · exact exists_444 _h3
  · exact exists_445 _h3
  · exact exists_446 _h3
  · exact exists_447 _h3
  · exact exists_448 _h3
  · exact exists_449 _h3
  · exact exists_450 _h3

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (_h3 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) _h3
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) _h3
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) _h3
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) _h3
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) _h3
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) _h3
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) _h3
  exact exists_block_441_450 n h441 hN _h3

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 3 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 3 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q)

theorem H1_holds : H1 := by
  intro n hn hN _h3
  exact exists_of_range n hn hN _h3

theorem main : H1 → H2 → OMA.R_oeis_a232443_R1.H2 := by
  intro h1 h2 n hn _h3
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h _h3
  · exact h1 n hn h _h3

end OMA.R_oeis_a232443_R1_H2_R1
