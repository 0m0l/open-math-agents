import OMAReductions.R_oeis_a154257_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is an odd prime plus two Fibonacci numbers,
  at least one of those Fibonacci numbers being odd. The leftover is the
  same claim for every n > 450.
-/

namespace OMA.R_oeis_a154257_R1_H2_R1

private theorem exists_301 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 301 := by
  refine ⟨211, 2, 11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 302 := by
  refine ⟨293, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 303 := by
  refine ⟨281, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 304 := by
  refine ⟨269, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 305 := by
  refine ⟨283, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 306 := by
  refine ⟨271, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 307 := by
  refine ⟨293, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 308 := by
  refine ⟨163, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 309 := by
  refine ⟨307, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 310 := by
  refine ⟨307, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 311 := by
  refine ⟨307, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 312 := by
  refine ⟨277, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 313 := by
  refine ⟨311, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 314 := by
  refine ⟨311, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 315 := by
  refine ⟨313, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 316 := by
  refine ⟨313, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 317 := by
  refine ⟨313, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 318 := by
  refine ⟨283, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 319 := by
  refine ⟨317, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 320 := by
  refine ⟨317, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 321 := by
  refine ⟨317, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 322 := by
  refine ⟨313, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 323 := by
  refine ⟨317, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 324 := by
  refine ⟨179, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 325 := by
  refine ⟨311, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 326 := by
  refine ⟨317, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 327 := by
  refine ⟨313, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 328 := by
  refine ⟨293, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 329 := by
  refine ⟨307, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 330 := by
  refine ⟨307, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 331 := by
  refine ⟨317, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 332 := by
  refine ⟨317, 3, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 333 := by
  refine ⟨331, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 334 := by
  refine ⟨331, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 335 := by
  refine ⟨331, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 336 := by
  refine ⟨191, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 337 := by
  refine ⟨331, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 338 := by
  refine ⟨193, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 339 := by
  refine ⟨337, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 340 := by
  refine ⟨337, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 341 := by
  refine ⟨337, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 342 := by
  refine ⟨307, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 343 := by
  refine ⟨337, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 344 := by
  refine ⟨199, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 345 := by
  refine ⟨331, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 346 := by
  refine ⟨337, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 347 := by
  refine ⟨257, 2, 11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 348 := by
  refine ⟨313, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 349 := by
  refine ⟨347, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 350 := by
  refine ⟨347, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_351 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 351 := by
  refine ⟨349, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_352 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 352 := by
  refine ⟨349, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 353 := by
  refine ⟨349, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_354 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 354 := by
  refine ⟨349, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 355 := by
  refine ⟨353, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_356 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 356 := by
  refine ⟨353, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 357 := by
  refine ⟨353, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_358 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 358 := by
  refine ⟨349, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 359 := by
  refine ⟨353, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_360 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 360 := by
  refine ⟨353, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 361 := by
  refine ⟨359, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_362 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 362 := by
  refine ⟨359, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 363 := by
  refine ⟨359, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_364 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 364 := by
  refine ⟨359, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 365 := by
  refine ⟨359, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_366 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 366 := by
  refine ⟨331, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 367 := by
  refine ⟨353, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_368 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 368 := by
  refine ⟨359, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 369 := by
  refine ⟨367, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_370 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 370 := by
  refine ⟨367, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_371 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 371 := by
  refine ⟨367, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_372 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 372 := by
  refine ⟨337, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_373 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 373 := by
  refine ⟨367, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_374 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 374 := by
  refine ⟨229, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_375 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 375 := by
  refine ⟨373, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_376 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 376 := by
  refine ⟨373, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_377 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 377 := by
  refine ⟨373, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_378 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 378 := by
  refine ⟨233, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_379 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 379 := by
  refine ⟨373, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_380 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 380 := by
  refine ⟨373, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_381 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 381 := by
  refine ⟨379, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_382 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 382 := by
  refine ⟨379, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_383 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 383 := by
  refine ⟨379, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_384 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 384 := by
  refine ⟨349, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_385 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 385 := by
  refine ⟨383, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_386 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 386 := by
  refine ⟨383, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_387 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 387 := by
  refine ⟨383, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_388 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 388 := by
  refine ⟨379, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_389 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 389 := by
  refine ⟨383, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_390 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 390 := by
  refine ⟨383, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_391 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 391 := by
  refine ⟨389, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_392 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 392 := by
  refine ⟨389, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_393 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 393 := by
  refine ⟨389, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_394 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 394 := by
  refine ⟨359, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_395 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 395 := by
  refine ⟨389, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_396 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 396 := by
  refine ⟨251, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_397 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 397 := by
  refine ⟨383, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_398 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 398 := by
  refine ⟨389, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_399 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 399 := by
  refine ⟨397, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_400 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 400 := by
  refine ⟨397, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_401 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 401 := by
  refine ⟨397, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_402 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 402 := by
  refine ⟨367, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_403 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 403 := by
  refine ⟨401, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_404 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 404 := by
  refine ⟨401, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_405 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 405 := by
  refine ⟨401, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_406 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 406 := by
  refine ⟨397, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_407 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 407 := by
  refine ⟨401, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_408 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 408 := by
  refine ⟨373, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_409 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 409 := by
  refine ⟨353, 2, 10, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_410 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 410 := by
  refine ⟨401, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_411 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 411 := by
  refine ⟨409, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_412 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 412 := by
  refine ⟨409, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_413 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 413 := by
  refine ⟨409, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_414 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 414 := by
  refine ⟨379, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_415 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 415 := by
  refine ⟨409, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_416 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 416 := by
  refine ⟨271, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_417 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 417 := by
  refine ⟨409, 4, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_418 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 418 := by
  refine ⟨409, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_419 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 419 := by
  refine ⟨397, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_420 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 420 := by
  refine ⟨397, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_421 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 421 := by
  refine ⟨419, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_422 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 422 := by
  refine ⟨419, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_423 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 423 := by
  refine ⟨421, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_424 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 424 := by
  refine ⟨421, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_425 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 425 := by
  refine ⟨421, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_426 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 426 := by
  refine ⟨281, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_427 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 427 := by
  refine ⟨421, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_428 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 428 := by
  refine ⟨419, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_429 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 429 := by
  refine ⟨373, 2, 10, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_430 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 430 := by
  refine ⟨421, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_431 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 431 := by
  refine ⟨409, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_432 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 432 := by
  refine ⟨397, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_433 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 433 := by
  refine ⟨431, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_434 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 434 := by
  refine ⟨431, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_435 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 435 := by
  refine ⟨433, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_436 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 436 := by
  refine ⟨433, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_437 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 437 := by
  refine ⟨433, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_438 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 438 := by
  refine ⟨293, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_439 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 439 := by
  refine ⟨433, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_440 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 440 := by
  refine ⟨431, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_441 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 441 := by
  refine ⟨439, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_442 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 442 := by
  refine ⟨439, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_443 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 443 := by
  refine ⟨439, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_444 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 444 := by
  refine ⟨409, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_445 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 445 := by
  refine ⟨443, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_446 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 446 := by
  refine ⟨443, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_447 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 447 := by
  refine ⟨443, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_448 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 448 := by
  refine ⟨439, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_449 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 449 := by
  refine ⟨443, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_450 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 450 := by
  refine ⟨443, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h5
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h5
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h5
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h5
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h5
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h5
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h5
  exact exists_block_441_450 n hcut441 hhi h5

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n)

theorem H1_holds : H1 := by
  intro n hn hN h5
  exact exists_of_range n hn hN h5

theorem main : H1 → H2 → OMA.R_oeis_a154257_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a154257_R1_H2_R1
