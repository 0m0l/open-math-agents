import OMAReductions.R_oeis_a154940_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a154940.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a154940_R1_H2_R1

open OMA.S_oeis_a154940
private theorem exists_301 (_h5 : 5 ≤ 301) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 301 := by
  refine ⟨257, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_302 (_h5 : 5 ≤ 302) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 302 := by
  refine ⟨257, 2, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_303 (_h5 : 5 ≤ 303) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 303 := by
  refine ⟨257, 3, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_304 (_h5 : 5 ≤ 304) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 304 := by
  refine ⟨283, 4, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_305 (_h5 : 5 ≤ 305) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 305 := by
  refine ⟨293, 4, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_306 (_h5 : 5 ≤ 306) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 306 := by
  refine ⟨263, 1, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_307 (_h5 : 5 ≤ 307) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 307 := by
  refine ⟨263, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_308 (_h5 : 5 ≤ 308) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 308 := by
  refine ⟨293, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_309 (_h5 : 5 ≤ 309) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 309 := by
  refine ⟨293, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_310 (_h5 : 5 ≤ 310) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 310 := by
  refine ⟨307, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_311 (_h5 : 5 ≤ 311) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 311 := by
  refine ⟨307, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_312 (_h5 : 5 ≤ 312) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 312 := by
  refine ⟨269, 1, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_313 (_h5 : 5 ≤ 313) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 313 := by
  refine ⟨269, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_314 (_h5 : 5 ≤ 314) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 314 := by
  refine ⟨311, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_315 (_h5 : 5 ≤ 315) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 315 := by
  refine ⟨311, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_316 (_h5 : 5 ≤ 316) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 316 := by
  refine ⟨313, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_317 (_h5 : 5 ≤ 317) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 317 := by
  refine ⟨313, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_318 (_h5 : 5 ≤ 318) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 318 := by
  refine ⟨311, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_319 (_h5 : 5 ≤ 319) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 319 := by
  refine ⟨317, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_320 (_h5 : 5 ≤ 320) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 320 := by
  refine ⟨317, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_321 (_h5 : 5 ≤ 321) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 321 := by
  refine ⟨317, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_322 (_h5 : 5 ≤ 322) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 322 := by
  refine ⟨307, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_323 (_h5 : 5 ≤ 323) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 323 := by
  refine ⟨307, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_324 (_h5 : 5 ≤ 324) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 324 := by
  refine ⟨317, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_325 (_h5 : 5 ≤ 325) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 325 := by
  refine ⟨281, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_326 (_h5 : 5 ≤ 326) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 326 := by
  refine ⟨311, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_327 (_h5 : 5 ≤ 327) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 327 := by
  refine ⟨311, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_328 (_h5 : 5 ≤ 328) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 328 := by
  refine ⟨313, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_329 (_h5 : 5 ≤ 329) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 329 := by
  refine ⟨313, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_330 (_h5 : 5 ≤ 330) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 330 := by
  refine ⟨197, 1, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_331 (_h5 : 5 ≤ 331) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 331 := by
  refine ⟨197, 0, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_332 (_h5 : 5 ≤ 332) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 332 := by
  refine ⟨317, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_333 (_h5 : 5 ≤ 333) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 333 := by
  refine ⟨317, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_334 (_h5 : 5 ≤ 334) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 334 := by
  refine ⟨331, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_335 (_h5 : 5 ≤ 335) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 335 := by
  refine ⟨331, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_336 (_h5 : 5 ≤ 336) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 336 := by
  refine ⟨293, 1, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_337 (_h5 : 5 ≤ 337) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 337 := by
  refine ⟨293, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_338 (_h5 : 5 ≤ 338) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 338 := by
  refine ⟨331, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_339 (_h5 : 5 ≤ 339) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 339 := by
  refine ⟨337, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_340 (_h5 : 5 ≤ 340) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 340 := by
  refine ⟨337, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_341 (_h5 : 5 ≤ 341) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 341 := by
  refine ⟨337, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_342 (_h5 : 5 ≤ 342) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 342 := by
  refine ⟨337, 2, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_343 (_h5 : 5 ≤ 343) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 343 := by
  refine ⟨337, 1, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_344 (_h5 : 5 ≤ 344) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 344 := by
  refine ⟨337, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_345 (_h5 : 5 ≤ 345) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 345 := by
  refine ⟨211, 0, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_346 (_h5 : 5 ≤ 346) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 346 := by
  refine ⟨331, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_347 (_h5 : 5 ≤ 347) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 347 := by
  refine ⟨331, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_348 (_h5 : 5 ≤ 348) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 348 := by
  refine ⟨331, 2, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_349 (_h5 : 5 ≤ 349) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 349 := by
  refine ⟨347, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_350 (_h5 : 5 ≤ 350) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 350 := by
  refine ⟨347, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_351 (_h5 : 5 ≤ 351) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 351 := by
  refine ⟨347, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_352 (_h5 : 5 ≤ 352) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 352 := by
  refine ⟨349, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_353 (_h5 : 5 ≤ 353) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 353 := by
  refine ⟨349, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_354 (_h5 : 5 ≤ 354) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 354 := by
  refine ⟨347, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_355 (_h5 : 5 ≤ 355) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 355 := by
  refine ⟨311, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_356 (_h5 : 5 ≤ 356) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 356 := by
  refine ⟨353, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_357 (_h5 : 5 ≤ 357) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 357 := by
  refine ⟨353, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_358 (_h5 : 5 ≤ 358) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 358 := by
  refine ⟨353, 2, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_359 (_h5 : 5 ≤ 359) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 359 := by
  refine ⟨353, 1, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_360 (_h5 : 5 ≤ 360) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 360 := by
  refine ⟨353, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_361 (_h5 : 5 ≤ 361) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 361 := by
  refine ⟨317, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_362 (_h5 : 5 ≤ 362) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 362 := by
  refine ⟨359, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_363 (_h5 : 5 ≤ 363) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 363 := by
  refine ⟨359, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_364 (_h5 : 5 ≤ 364) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 364 := by
  refine ⟨349, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_365 (_h5 : 5 ≤ 365) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 365 := by
  refine ⟨349, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_366 (_h5 : 5 ≤ 366) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 366 := by
  refine ⟨359, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_367 (_h5 : 5 ≤ 367) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 367 := by
  refine ⟨233, 0, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_368 (_h5 : 5 ≤ 368) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 368 := by
  refine ⟨353, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_369 (_h5 : 5 ≤ 369) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 369 := by
  refine ⟨353, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_370 (_h5 : 5 ≤ 370) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 370 := by
  refine ⟨367, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_371 (_h5 : 5 ≤ 371) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 371 := by
  refine ⟨367, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_372 (_h5 : 5 ≤ 372) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 372 := by
  refine ⟨239, 1, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_373 (_h5 : 5 ≤ 373) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 373 := by
  refine ⟨239, 0, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_374 (_h5 : 5 ≤ 374) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 374 := by
  refine ⟨367, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_375 (_h5 : 5 ≤ 375) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 375 := by
  refine ⟨359, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_376 (_h5 : 5 ≤ 376) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 376 := by
  refine ⟨373, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_377 (_h5 : 5 ≤ 377) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 377 := by
  refine ⟨373, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_378 (_h5 : 5 ≤ 378) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 378 := by
  refine ⟨373, 2, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_379 (_h5 : 5 ≤ 379) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 379 := by
  refine ⟨373, 1, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_380 (_h5 : 5 ≤ 380) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 380 := by
  refine ⟨373, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_381 (_h5 : 5 ≤ 381) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 381 := by
  refine ⟨337, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_382 (_h5 : 5 ≤ 382) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 382 := by
  refine ⟨379, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_383 (_h5 : 5 ≤ 383) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 383 := by
  refine ⟨379, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_384 (_h5 : 5 ≤ 384) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 384 := by
  refine ⟨251, 1, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_385 (_h5 : 5 ≤ 385) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 385 := by
  refine ⟨251, 0, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_386 (_h5 : 5 ≤ 386) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 386 := by
  refine ⟨383, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_387 (_h5 : 5 ≤ 387) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 387 := by
  refine ⟨383, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_388 (_h5 : 5 ≤ 388) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 388 := by
  refine ⟨373, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_389 (_h5 : 5 ≤ 389) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 389 := by
  refine ⟨373, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_390 (_h5 : 5 ≤ 390) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 390 := by
  refine ⟨383, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_391 (_h5 : 5 ≤ 391) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 391 := by
  refine ⟨347, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_392 (_h5 : 5 ≤ 392) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 392 := by
  refine ⟨389, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_393 (_h5 : 5 ≤ 393) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 393 := by
  refine ⟨389, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_394 (_h5 : 5 ≤ 394) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 394 := by
  refine ⟨379, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_395 (_h5 : 5 ≤ 395) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 395 := by
  refine ⟨379, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_396 (_h5 : 5 ≤ 396) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 396 := by
  refine ⟨389, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_397 (_h5 : 5 ≤ 397) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 397 := by
  refine ⟨353, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_398 (_h5 : 5 ≤ 398) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 398 := by
  refine ⟨383, 1, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_399 (_h5 : 5 ≤ 399) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 399 := by
  refine ⟨383, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_400 (_h5 : 5 ≤ 400) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 400 := by
  refine ⟨397, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_401 (_h5 : 5 ≤ 401) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 401 := by
  refine ⟨397, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_402 (_h5 : 5 ≤ 402) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 402 := by
  refine ⟨359, 1, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_403 (_h5 : 5 ≤ 403) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 403 := by
  refine ⟨359, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_404 (_h5 : 5 ≤ 404) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 404 := by
  refine ⟨401, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_405 (_h5 : 5 ≤ 405) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 405 := by
  refine ⟨401, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_406 (_h5 : 5 ≤ 406) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 406 := by
  refine ⟨401, 2, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_407 (_h5 : 5 ≤ 407) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 407 := by
  refine ⟨401, 1, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_408 (_h5 : 5 ≤ 408) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 408 := by
  refine ⟨401, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_409 (_h5 : 5 ≤ 409) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 409 := by
  refine ⟨401, 2, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_410 (_h5 : 5 ≤ 410) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 410 := by
  refine ⟨367, 1, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_411 (_h5 : 5 ≤ 411) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 411 := by
  refine ⟨367, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_412 (_h5 : 5 ≤ 412) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 412 := by
  refine ⟨409, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_413 (_h5 : 5 ≤ 413) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 413 := by
  refine ⟨409, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_414 (_h5 : 5 ≤ 414) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 414 := by
  refine ⟨281, 1, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_415 (_h5 : 5 ≤ 415) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 415 := by
  refine ⟨281, 0, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_416 (_h5 : 5 ≤ 416) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 416 := by
  refine ⟨409, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_417 (_h5 : 5 ≤ 417) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 417 := by
  refine ⟨401, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_418 (_h5 : 5 ≤ 418) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 418 := by
  refine ⟨401, 2, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_419 (_h5 : 5 ≤ 419) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 419 := by
  refine ⟨401, 3, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_420 (_h5 : 5 ≤ 420) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 420 := by
  refine ⟨281, 4, 6, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 6 = 132 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_421 (_h5 : 5 ≤ 421) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 421 := by
  refine ⟨419, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_422 (_h5 : 5 ≤ 422) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 422 := by
  refine ⟨419, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_423 (_h5 : 5 ≤ 423) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 423 := by
  refine ⟨419, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_424 (_h5 : 5 ≤ 424) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 424 := by
  refine ⟨421, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_425 (_h5 : 5 ≤ 425) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 425 := by
  refine ⟨421, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_426 (_h5 : 5 ≤ 426) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 426 := by
  refine ⟨419, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_427 (_h5 : 5 ≤ 427) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 427 := by
  refine ⟨383, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_428 (_h5 : 5 ≤ 428) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 428 := by
  refine ⟨421, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_429 (_h5 : 5 ≤ 429) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 429 := by
  refine ⟨421, 2, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_430 (_h5 : 5 ≤ 430) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 430 := by
  refine ⟨421, 3, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_431 (_h5 : 5 ≤ 431) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 431 := by
  refine ⟨419, 4, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_432 (_h5 : 5 ≤ 432) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 432 := by
  refine ⟨389, 1, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_433 (_h5 : 5 ≤ 433) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 433 := by
  refine ⟨389, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_434 (_h5 : 5 ≤ 434) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 434 := by
  refine ⟨431, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_435 (_h5 : 5 ≤ 435) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 435 := by
  refine ⟨431, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_436 (_h5 : 5 ≤ 436) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 436 := by
  refine ⟨433, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_437 (_h5 : 5 ≤ 437) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 437 := by
  refine ⟨433, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_438 (_h5 : 5 ≤ 438) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 438 := by
  refine ⟨431, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_439 (_h5 : 5 ≤ 439) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 439 := by
  refine ⟨433, 1, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_440 (_h5 : 5 ≤ 440) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 440 := by
  refine ⟨433, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_441 (_h5 : 5 ≤ 441) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 441 := by
  refine ⟨397, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_442 (_h5 : 5 ≤ 442) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 442 := by
  refine ⟨439, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_443 (_h5 : 5 ≤ 443) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 443 := by
  refine ⟨439, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_444 (_h5 : 5 ≤ 444) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 444 := by
  refine ⟨13, 0, 7, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 7 = 429 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_445 (_h5 : 5 ≤ 445) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 445 := by
  refine ⟨401, 0, 5, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 5 = 42 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_446 (_h5 : 5 ≤ 446) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 446 := by
  refine ⟨443, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_447 (_h5 : 5 ≤ 447) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 447 := by
  refine ⟨443, 0, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_448 (_h5 : 5 ≤ 448) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 448 := by
  refine ⟨17, 0, 7, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 7 = 429 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_449 (_h5 : 5 ≤ 449) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 449 := by
  refine ⟨433, 0, 4, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 4 = 14 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_450 (_h5 : 5 ≤ 450) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 450 := by
  refine ⟨443, 0, 3, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 3 = 5 by rw [catalan_eq_centralBinom_div]; decide]
  try norm_num
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_301 _h5
  · exact exists_302 _h5
  · exact exists_303 _h5
  · exact exists_304 _h5
  · exact exists_305 _h5
  · exact exists_306 _h5
  · exact exists_307 _h5
  · exact exists_308 _h5
  · exact exists_309 _h5
  · exact exists_310 _h5
  · exact exists_311 _h5
  · exact exists_312 _h5
  · exact exists_313 _h5
  · exact exists_314 _h5
  · exact exists_315 _h5
  · exact exists_316 _h5
  · exact exists_317 _h5
  · exact exists_318 _h5
  · exact exists_319 _h5
  · exact exists_320 _h5
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_321 _h5
  · exact exists_322 _h5
  · exact exists_323 _h5
  · exact exists_324 _h5
  · exact exists_325 _h5
  · exact exists_326 _h5
  · exact exists_327 _h5
  · exact exists_328 _h5
  · exact exists_329 _h5
  · exact exists_330 _h5
  · exact exists_331 _h5
  · exact exists_332 _h5
  · exact exists_333 _h5
  · exact exists_334 _h5
  · exact exists_335 _h5
  · exact exists_336 _h5
  · exact exists_337 _h5
  · exact exists_338 _h5
  · exact exists_339 _h5
  · exact exists_340 _h5
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_341 _h5
  · exact exists_342 _h5
  · exact exists_343 _h5
  · exact exists_344 _h5
  · exact exists_345 _h5
  · exact exists_346 _h5
  · exact exists_347 _h5
  · exact exists_348 _h5
  · exact exists_349 _h5
  · exact exists_350 _h5
  · exact exists_351 _h5
  · exact exists_352 _h5
  · exact exists_353 _h5
  · exact exists_354 _h5
  · exact exists_355 _h5
  · exact exists_356 _h5
  · exact exists_357 _h5
  · exact exists_358 _h5
  · exact exists_359 _h5
  · exact exists_360 _h5
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_361 _h5
  · exact exists_362 _h5
  · exact exists_363 _h5
  · exact exists_364 _h5
  · exact exists_365 _h5
  · exact exists_366 _h5
  · exact exists_367 _h5
  · exact exists_368 _h5
  · exact exists_369 _h5
  · exact exists_370 _h5
  · exact exists_371 _h5
  · exact exists_372 _h5
  · exact exists_373 _h5
  · exact exists_374 _h5
  · exact exists_375 _h5
  · exact exists_376 _h5
  · exact exists_377 _h5
  · exact exists_378 _h5
  · exact exists_379 _h5
  · exact exists_380 _h5
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_381 _h5
  · exact exists_382 _h5
  · exact exists_383 _h5
  · exact exists_384 _h5
  · exact exists_385 _h5
  · exact exists_386 _h5
  · exact exists_387 _h5
  · exact exists_388 _h5
  · exact exists_389 _h5
  · exact exists_390 _h5
  · exact exists_391 _h5
  · exact exists_392 _h5
  · exact exists_393 _h5
  · exact exists_394 _h5
  · exact exists_395 _h5
  · exact exists_396 _h5
  · exact exists_397 _h5
  · exact exists_398 _h5
  · exact exists_399 _h5
  · exact exists_400 _h5
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_401 _h5
  · exact exists_402 _h5
  · exact exists_403 _h5
  · exact exists_404 _h5
  · exact exists_405 _h5
  · exact exists_406 _h5
  · exact exists_407 _h5
  · exact exists_408 _h5
  · exact exists_409 _h5
  · exact exists_410 _h5
  · exact exists_411 _h5
  · exact exists_412 _h5
  · exact exists_413 _h5
  · exact exists_414 _h5
  · exact exists_415 _h5
  · exact exists_416 _h5
  · exact exists_417 _h5
  · exact exists_418 _h5
  · exact exists_419 _h5
  · exact exists_420 _h5
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_421 _h5
  · exact exists_422 _h5
  · exact exists_423 _h5
  · exact exists_424 _h5
  · exact exists_425 _h5
  · exact exists_426 _h5
  · exact exists_427 _h5
  · exact exists_428 _h5
  · exact exists_429 _h5
  · exact exists_430 _h5
  · exact exists_431 _h5
  · exact exists_432 _h5
  · exact exists_433 _h5
  · exact exists_434 _h5
  · exact exists_435 _h5
  · exact exists_436 _h5
  · exact exists_437 _h5
  · exact exists_438 _h5
  · exact exists_439 _h5
  · exact exists_440 _h5
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_441 _h5
  · exact exists_442 _h5
  · exact exists_443 _h5
  · exact exists_444 _h5
  · exact exists_445 _h5
  · exact exists_446 _h5
  · exact exists_447 _h5
  · exact exists_448 _h5
  · exact exists_449 _h5
  · exact exists_450 _h5

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (_h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) _h5
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) _h5
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) _h5
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) _h5
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) _h5
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) _h5
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) _h5
  exact exists_block_441_450 n h441 hN _h5

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 5 ≤ n →
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 5 ≤ n →
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

theorem H1_holds : H1 := by
  intro n hn hN _h5
  exact exists_of_range n hn hN _h5

theorem main : H1 → H2 → OMA.R_oeis_a154940_R1.H2 := by
  intro h1 h2 n hn _h5
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h _h5
  · exact h1 n hn h _h5

end OMA.R_oeis_a154940_R1_H2_R1
