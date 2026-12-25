import OMAReductions.R_oeis_a271714_R1_H2_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H1 of oeis-a271714.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a271714_R1_H2_R1_H1_R1

private theorem exists_301 (hc : Odd 301) :
    ∃ w x y z : ℕ, 0 < w ∧ 301 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 14, 10, 2, by norm_num, by norm_num, ⟨208, by norm_num⟩⟩
private theorem exists_302 (hc : Odd 302) :
    ∃ w x y z : ℕ, 0 < w ∧ 302 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_303 (hc : Odd 303) :
    ∃ w x y z : ℕ, 0 < w ∧ 303 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 5, 9, 14, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_304 (hc : Odd 304) :
    ∃ w x y z : ℕ, 0 < w ∧ 304 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_305 (hc : Odd 305) :
    ∃ w x y z : ℕ, 0 < w ∧ 305 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 17, 0, 0, by norm_num, by norm_num, ⟨125, by norm_num⟩⟩
private theorem exists_306 (hc : Odd 306) :
    ∃ w x y z : ℕ, 0 < w ∧ 306 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_307 (hc : Odd 307) :
    ∃ w x y z : ℕ, 0 < w ∧ 307 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 11, 11, 8, by norm_num, by norm_num, ⟨425, by norm_num⟩⟩
private theorem exists_308 (hc : Odd 308) :
    ∃ w x y z : ℕ, 0 < w ∧ 308 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_309 (hc : Odd 309) :
    ∃ w x y z : ℕ, 0 < w ∧ 309 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 16, 6, 4, by norm_num, by norm_num, ⟨234, by norm_num⟩⟩
private theorem exists_310 (hc : Odd 310) :
    ∃ w x y z : ℕ, 0 < w ∧ 310 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_311 (hc : Odd 311) :
    ∃ w x y z : ℕ, 0 < w ∧ 311 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨9, 5, 14, 3, by norm_num, by norm_num, ⟨299, by norm_num⟩⟩
private theorem exists_312 (hc : Odd 312) :
    ∃ w x y z : ℕ, 0 < w ∧ 312 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_313 (hc : Odd 313) :
    ∃ w x y z : ℕ, 0 < w ∧ 313 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨6, 4, 15, 6, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_314 (hc : Odd 314) :
    ∃ w x y z : ℕ, 0 < w ∧ 314 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_315 (hc : Odd 315) :
    ∃ w x y z : ℕ, 0 < w ∧ 315 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 5, 0, 17, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_316 (hc : Odd 316) :
    ∃ w x y z : ℕ, 0 < w ∧ 316 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_317 (hc : Odd 317) :
    ∃ w x y z : ℕ, 0 < w ∧ 317 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 16, 4, 6, by norm_num, by norm_num, ⟨286, by norm_num⟩⟩
private theorem exists_318 (hc : Odd 318) :
    ∃ w x y z : ℕ, 0 < w ∧ 318 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_319 (hc : Odd 319) :
    ∃ w x y z : ℕ, 0 < w ∧ 319 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 17, 1, 2, by norm_num, by norm_num, ⟨159, by norm_num⟩⟩
private theorem exists_320 (hc : Odd 320) :
    ∃ w x y z : ℕ, 0 < w ∧ 320 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_321 (hc : Odd 321) :
    ∃ w x y z : ℕ, 0 < w ∧ 321 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 4, 10, 14, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_322 (hc : Odd 322) :
    ∃ w x y z : ℕ, 0 < w ∧ 322 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_323 (hc : Odd 323) :
    ∃ w x y z : ℕ, 0 < w ∧ 323 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 1, 12, 13, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_324 (hc : Odd 324) :
    ∃ w x y z : ℕ, 0 < w ∧ 324 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_325 (hc : Odd 325) :
    ∃ w x y z : ℕ, 0 < w ∧ 325 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 18, 0, 0, by norm_num, by norm_num, ⟨100, by norm_num⟩⟩
private theorem exists_326 (hc : Odd 326) :
    ∃ w x y z : ℕ, 0 < w ∧ 326 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_327 (hc : Odd 327) :
    ∃ w x y z : ℕ, 0 < w ∧ 327 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 17, 1, 6, by norm_num, by norm_num, ⟨247, by norm_num⟩⟩
private theorem exists_328 (hc : Odd 328) :
    ∃ w x y z : ℕ, 0 < w ∧ 328 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_329 (hc : Odd 329) :
    ∃ w x y z : ℕ, 0 < w ∧ 329 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 16, 8, 0, by norm_num, by norm_num, ⟨146, by norm_num⟩⟩
private theorem exists_330 (hc : Odd 330) :
    ∃ w x y z : ℕ, 0 < w ∧ 330 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_331 (hc : Odd 331) :
    ∃ w x y z : ℕ, 0 < w ∧ 331 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 17, 4, 5, by norm_num, by norm_num, ⟨247, by norm_num⟩⟩
private theorem exists_332 (hc : Odd 332) :
    ∃ w x y z : ℕ, 0 < w ∧ 332 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_333 (hc : Odd 333) :
    ∃ w x y z : ℕ, 0 < w ∧ 333 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 18, 0, 0, by norm_num, by norm_num, ⟨120, by norm_num⟩⟩
private theorem exists_334 (hc : Odd 334) :
    ∃ w x y z : ℕ, 0 < w ∧ 334 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_335 (hc : Odd 335) :
    ∃ w x y z : ℕ, 0 < w ∧ 335 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 14, 11, 3, by norm_num, by norm_num, ⟨260, by norm_num⟩⟩
private theorem exists_336 (hc : Odd 336) :
    ∃ w x y z : ℕ, 0 < w ∧ 336 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_337 (hc : Odd 337) :
    ∃ w x y z : ℕ, 0 < w ∧ 337 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 8, 4, 16, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_338 (hc : Odd 338) :
    ∃ w x y z : ℕ, 0 < w ∧ 338 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_339 (hc : Odd 339) :
    ∃ w x y z : ℕ, 0 < w ∧ 339 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 5, 12, 13, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_340 (hc : Odd 340) :
    ∃ w x y z : ℕ, 0 < w ∧ 340 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_341 (hc : Odd 341) :
    ∃ w x y z : ℕ, 0 < w ∧ 341 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 12, 14, 0, by norm_num, by norm_num, ⟨182, by norm_num⟩⟩
private theorem exists_342 (hc : Odd 342) :
    ∃ w x y z : ℕ, 0 < w ∧ 342 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_343 (hc : Odd 343) :
    ∃ w x y z : ℕ, 0 < w ∧ 343 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 17, 3, 6, by norm_num, by norm_num, ⟨277, by norm_num⟩⟩
private theorem exists_344 (hc : Odd 344) :
    ∃ w x y z : ℕ, 0 < w ∧ 344 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_345 (hc : Odd 345) :
    ∃ w x y z : ℕ, 0 < w ∧ 345 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 12, 14, 2, by norm_num, by norm_num, ⟨250, by norm_num⟩⟩
private theorem exists_346 (hc : Odd 346) :
    ∃ w x y z : ℕ, 0 < w ∧ 346 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_347 (hc : Odd 347) :
    ∃ w x y z : ℕ, 0 < w ∧ 347 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 9, 16, 3, by norm_num, by norm_num, ⟨305, by norm_num⟩⟩
private theorem exists_348 (hc : Odd 348) :
    ∃ w x y z : ℕ, 0 < w ∧ 348 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_349 (hc : Odd 349) :
    ∃ w x y z : ℕ, 0 < w ∧ 349 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 16, 2, 8, by norm_num, by norm_num, ⟨338, by norm_num⟩⟩
private theorem exists_350 (hc : Odd 350) :
    ∃ w x y z : ℕ, 0 < w ∧ 350 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_351 (hc : Odd 351) :
    ∃ w x y z : ℕ, 0 < w ∧ 351 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 15, 11, 2, by norm_num, by norm_num, ⟨221, by norm_num⟩⟩
private theorem exists_352 (hc : Odd 352) :
    ∃ w x y z : ℕ, 0 < w ∧ 352 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_353 (hc : Odd 353) :
    ∃ w x y z : ℕ, 0 < w ∧ 353 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨8, 17, 0, 0, by norm_num, by norm_num, ⟨165, by norm_num⟩⟩
private theorem exists_354 (hc : Odd 354) :
    ∃ w x y z : ℕ, 0 < w ∧ 354 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_355 (hc : Odd 355) :
    ∃ w x y z : ℕ, 0 < w ∧ 355 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 8, 1, 17, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_356 (hc : Odd 356) :
    ∃ w x y z : ℕ, 0 < w ∧ 356 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_357 (hc : Odd 357) :
    ∃ w x y z : ℕ, 0 < w ∧ 357 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 16, 10, 0, by norm_num, by norm_num, ⟨150, by norm_num⟩⟩
private theorem exists_358 (hc : Odd 358) :
    ∃ w x y z : ℕ, 0 < w ∧ 358 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_359 (hc : Odd 359) :
    ∃ w x y z : ℕ, 0 < w ∧ 359 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 17, 5, 6, by norm_num, by norm_num, ⟨299, by norm_num⟩⟩
private theorem exists_360 (hc : Odd 360) :
    ∃ w x y z : ℕ, 0 < w ∧ 360 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_361 (hc : Odd 361) :
    ∃ w x y z : ℕ, 0 < w ∧ 361 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 8, 10, 14, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_362 (hc : Odd 362) :
    ∃ w x y z : ℕ, 0 < w ∧ 362 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_363 (hc : Odd 363) :
    ∃ w x y z : ℕ, 0 < w ∧ 363 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 19, 0, 1, by norm_num, by norm_num, ⟨111, by norm_num⟩⟩
private theorem exists_364 (hc : Odd 364) :
    ∃ w x y z : ℕ, 0 < w ∧ 364 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_365 (hc : Odd 365) :
    ∃ w x y z : ℕ, 0 < w ∧ 365 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 18, 2, 6, by norm_num, by norm_num, ⟨260, by norm_num⟩⟩
private theorem exists_366 (hc : Odd 366) :
    ∃ w x y z : ℕ, 0 < w ∧ 366 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_367 (hc : Odd 367) :
    ∃ w x y z : ℕ, 0 < w ∧ 367 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 11, 14, 7, by norm_num, by norm_num, ⟨425, by norm_num⟩⟩
private theorem exists_368 (hc : Odd 368) :
    ∃ w x y z : ℕ, 0 < w ∧ 368 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_369 (hc : Odd 369) :
    ∃ w x y z : ℕ, 0 < w ∧ 369 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨8, 17, 0, 4, by norm_num, by norm_num, ⟨219, by norm_num⟩⟩
private theorem exists_370 (hc : Odd 370) :
    ∃ w x y z : ℕ, 0 < w ∧ 370 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_371 (hc : Odd 371) :
    ∃ w x y z : ℕ, 0 < w ∧ 371 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 19, 3, 0, by norm_num, by norm_num, ⟨111, by norm_num⟩⟩
private theorem exists_372 (hc : Odd 372) :
    ∃ w x y z : ℕ, 0 < w ∧ 372 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_373 (hc : Odd 373) :
    ∃ w x y z : ℕ, 0 < w ∧ 373 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨7, 8, 2, 16, by norm_num, by norm_num, ⟨610, by norm_num⟩⟩
private theorem exists_374 (hc : Odd 374) :
    ∃ w x y z : ℕ, 0 < w ∧ 374 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_375 (hc : Odd 375) :
    ∃ w x y z : ℕ, 0 < w ∧ 375 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 18, 5, 5, by norm_num, by norm_num, ⟨260, by norm_num⟩⟩
private theorem exists_376 (hc : Odd 376) :
    ∃ w x y z : ℕ, 0 < w ∧ 376 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_377 (hc : Odd 377) :
    ∃ w x y z : ℕ, 0 < w ∧ 377 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 19, 0, 0, by norm_num, by norm_num, ⟨135, by norm_num⟩⟩
private theorem exists_378 (hc : Odd 378) :
    ∃ w x y z : ℕ, 0 < w ∧ 378 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_379 (hc : Odd 379) :
    ∃ w x y z : ℕ, 0 < w ∧ 379 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 1, 15, 12, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_380 (hc : Odd 380) :
    ∃ w x y z : ℕ, 0 < w ∧ 380 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_381 (hc : Odd 381) :
    ∃ w x y z : ℕ, 0 < w ∧ 381 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 16, 10, 4, by norm_num, by norm_num, ⟨286, by norm_num⟩⟩
private theorem exists_382 (hc : Odd 382) :
    ∃ w x y z : ℕ, 0 < w ∧ 382 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_383 (hc : Odd 383) :
    ∃ w x y z : ℕ, 0 < w ∧ 383 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 17, 3, 9, by norm_num, by norm_num, ⟨375, by norm_num⟩⟩
private theorem exists_384 (hc : Odd 384) :
    ∃ w x y z : ℕ, 0 < w ∧ 384 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_385 (hc : Odd 385) :
    ∃ w x y z : ℕ, 0 < w ∧ 385 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨7, 4, 8, 16, by norm_num, by norm_num, ⟨678, by norm_num⟩⟩
private theorem exists_386 (hc : Odd 386) :
    ∃ w x y z : ℕ, 0 < w ∧ 386 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_387 (hc : Odd 387) :
    ∃ w x y z : ℕ, 0 < w ∧ 387 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 15, 12, 3, by norm_num, by norm_num, ⟨273, by norm_num⟩⟩
private theorem exists_388 (hc : Odd 388) :
    ∃ w x y z : ℕ, 0 < w ∧ 388 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_389 (hc : Odd 389) :
    ∃ w x y z : ℕ, 0 < w ∧ 389 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨7, 4, 18, 0, by norm_num, by norm_num, ⟨234, by norm_num⟩⟩
private theorem exists_390 (hc : Odd 390) :
    ∃ w x y z : ℕ, 0 < w ∧ 390 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_391 (hc : Odd 391) :
    ∃ w x y z : ℕ, 0 < w ∧ 391 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 18, 3, 7, by norm_num, by norm_num, ⟨312, by norm_num⟩⟩
private theorem exists_392 (hc : Odd 392) :
    ∃ w x y z : ℕ, 0 < w ∧ 392 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_393 (hc : Odd 393) :
    ∃ w x y z : ℕ, 0 < w ∧ 393 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 17, 0, 10, by norm_num, by norm_num, ⟨375, by norm_num⟩⟩
private theorem exists_394 (hc : Odd 394) :
    ∃ w x y z : ℕ, 0 < w ∧ 394 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_395 (hc : Odd 395) :
    ∃ w x y z : ℕ, 0 < w ∧ 395 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 5, 15, 12, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_396 (hc : Odd 396) :
    ∃ w x y z : ℕ, 0 < w ∧ 396 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_397 (hc : Odd 397) :
    ∃ w x y z : ℕ, 0 < w ∧ 397 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 18, 0, 8, by norm_num, by norm_num, ⟨312, by norm_num⟩⟩
private theorem exists_398 (hc : Odd 398) :
    ∃ w x y z : ℕ, 0 < w ∧ 398 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_399 (hc : Odd 399) :
    ∃ w x y z : ℕ, 0 < w ∧ 399 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 17, 10, 3, by norm_num, by norm_num, ⟨247, by norm_num⟩⟩
private theorem exists_400 (hc : Odd 400) :
    ∃ w x y z : ℕ, 0 < w ∧ 400 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_401 (hc : Odd 401) :
    ∃ w x y z : ℕ, 0 < w ∧ 401 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 20, 0, 0, by norm_num, by norm_num, ⟨110, by norm_num⟩⟩
private theorem exists_402 (hc : Odd 402) :
    ∃ w x y z : ℕ, 0 < w ∧ 402 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_403 (hc : Odd 403) :
    ∃ w x y z : ℕ, 0 < w ∧ 403 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 8, 13, 13, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_404 (hc : Odd 404) :
    ∃ w x y z : ℕ, 0 < w ∧ 404 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_405 (hc : Odd 405) :
    ∃ w x y z : ℕ, 0 < w ∧ 405 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 16, 12, 2, by norm_num, by norm_num, ⟨234, by norm_num⟩⟩
private theorem exists_406 (hc : Odd 406) :
    ∃ w x y z : ℕ, 0 < w ∧ 406 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_407 (hc : Odd 407) :
    ∃ w x y z : ℕ, 0 < w ∧ 407 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 19, 3, 6, by norm_num, by norm_num, ⟨273, by norm_num⟩⟩
private theorem exists_408 (hc : Odd 408) :
    ∃ w x y z : ℕ, 0 < w ∧ 408 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_409 (hc : Odd 409) :
    ∃ w x y z : ℕ, 0 < w ∧ 409 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 20, 2, 2, by norm_num, by norm_num, ⟨146, by norm_num⟩⟩
private theorem exists_410 (hc : Odd 410) :
    ∃ w x y z : ℕ, 0 < w ∧ 410 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_411 (hc : Odd 411) :
    ∃ w x y z : ℕ, 0 < w ∧ 411 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 19, 0, 7, by norm_num, by norm_num, ⟨273, by norm_num⟩⟩
private theorem exists_412 (hc : Odd 412) :
    ∃ w x y z : ℕ, 0 < w ∧ 412 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_413 (hc : Odd 413) :
    ∃ w x y z : ℕ, 0 < w ∧ 413 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 19, 6, 0, by norm_num, by norm_num, ⟨153, by norm_num⟩⟩
private theorem exists_414 (hc : Odd 414) :
    ∃ w x y z : ℕ, 0 < w ∧ 414 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_415 (hc : Odd 415) :
    ∃ w x y z : ℕ, 0 < w ∧ 415 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 10, 17, 1, by norm_num, by norm_num, ⟨260, by norm_num⟩⟩
private theorem exists_416 (hc : Odd 416) :
    ∃ w x y z : ℕ, 0 < w ∧ 416 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_417 (hc : Odd 417) :
    ∃ w x y z : ℕ, 0 < w ∧ 417 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 8, 2, 18, by norm_num, by norm_num, ⟨678, by norm_num⟩⟩
private theorem exists_418 (hc : Odd 418) :
    ∃ w x y z : ℕ, 0 < w ∧ 418 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_419 (hc : Odd 419) :
    ∃ w x y z : ℕ, 0 < w ∧ 419 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 11, 17, 0, by norm_num, by norm_num, ⟨221, by norm_num⟩⟩
private theorem exists_420 (hc : Odd 420) :
    ∃ w x y z : ℕ, 0 < w ∧ 420 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_421 (hc : Odd 421) :
    ∃ w x y z : ℕ, 0 < w ∧ 421 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨6, 5, 6, 18, by norm_num, by norm_num, ⟨725, by norm_num⟩⟩
private theorem exists_422 (hc : Odd 422) :
    ∃ w x y z : ℕ, 0 < w ∧ 422 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_423 (hc : Odd 423) :
    ∃ w x y z : ℕ, 0 < w ∧ 423 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 15, 14, 1, by norm_num, by norm_num, ⟨221, by norm_num⟩⟩
private theorem exists_424 (hc : Odd 424) :
    ∃ w x y z : ℕ, 0 < w ∧ 424 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_425 (hc : Odd 425) :
    ∃ w x y z : ℕ, 0 < w ∧ 425 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 15, 14, 0, by norm_num, by norm_num, ⟨193, by norm_num⟩⟩
private theorem exists_426 (hc : Odd 426) :
    ∃ w x y z : ℕ, 0 < w ∧ 426 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_427 (hc : Odd 427) :
    ∃ w x y z : ℕ, 0 < w ∧ 427 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 20, 5, 1, by norm_num, by norm_num, ⟨146, by norm_num⟩⟩
private theorem exists_428 (hc : Odd 428) :
    ∃ w x y z : ℕ, 0 < w ∧ 428 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_429 (hc : Odd 429) :
    ∃ w x y z : ℕ, 0 < w ∧ 429 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 8, 18, 5, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_430 (hc : Odd 430) :
    ∃ w x y z : ℕ, 0 < w ∧ 430 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_431 (hc : Odd 431) :
    ∃ w x y z : ℕ, 0 < w ∧ 431 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 17, 9, 6, by norm_num, by norm_num, ⟨351, by norm_num⟩⟩
private theorem exists_432 (hc : Odd 432) :
    ∃ w x y z : ℕ, 0 < w ∧ 432 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_433 (hc : Odd 433) :
    ∃ w x y z : ℕ, 0 < w ∧ 433 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨12, 17, 0, 0, by norm_num, by norm_num, ⟨205, by norm_num⟩⟩
private theorem exists_434 (hc : Odd 434) :
    ∃ w x y z : ℕ, 0 < w ∧ 434 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_435 (hc : Odd 435) :
    ∃ w x y z : ℕ, 0 < w ∧ 435 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 12, 17, 1, by norm_num, by norm_num, ⟨250, by norm_num⟩⟩
private theorem exists_436 (hc : Odd 436) :
    ∃ w x y z : ℕ, 0 < w ∧ 436 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_437 (hc : Odd 437) :
    ∃ w x y z : ℕ, 0 < w ∧ 437 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨6, 20, 0, 1, by norm_num, by norm_num, ⟨164, by norm_num⟩⟩
private theorem exists_438 (hc : Odd 438) :
    ∃ w x y z : ℕ, 0 < w ∧ 438 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_439 (hc : Odd 439) :
    ∃ w x y z : ℕ, 0 < w ∧ 439 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 18, 9, 5, by norm_num, by norm_num, ⟨312, by norm_num⟩⟩
private theorem exists_440 (hc : Odd 440) :
    ∃ w x y z : ℕ, 0 < w ∧ 440 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_441 (hc : Odd 441) :
    ∃ w x y z : ℕ, 0 < w ∧ 441 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 4, 20, 0, by norm_num, by norm_num, ⟨250, by norm_num⟩⟩
private theorem exists_442 (hc : Odd 442) :
    ∃ w x y z : ℕ, 0 < w ∧ 442 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_443 (hc : Odd 443) :
    ∃ w x y z : ℕ, 0 < w ∧ 443 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 16, 13, 3, by norm_num, by norm_num, ⟨286, by norm_num⟩⟩
private theorem exists_444 (hc : Odd 444) :
    ∃ w x y z : ℕ, 0 < w ∧ 444 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_445 (hc : Odd 445) :
    ∃ w x y z : ℕ, 0 < w ∧ 445 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 21, 0, 0, by norm_num, by norm_num, ⟨125, by norm_num⟩⟩
private theorem exists_446 (hc : Odd 446) :
    ∃ w x y z : ℕ, 0 < w ∧ 446 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_447 (hc : Odd 447) :
    ∃ w x y z : ℕ, 0 < w ∧ 447 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 9, 19, 2, by norm_num, by norm_num, ⟨305, by norm_num⟩⟩
private theorem exists_448 (hc : Odd 448) :
    ∃ w x y z : ℕ, 0 < w ∧ 448 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_449 (hc : Odd 449) :
    ∃ w x y z : ℕ, 0 < w ∧ 449 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 20, 6, 2, by norm_num, by norm_num, ⟨194, by norm_num⟩⟩
private theorem exists_450 (hc : Odd 450) :
    ∃ w x y z : ℕ, 0 < w ∧ 450 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_301 hc
  · exact exists_302 hc
  · exact exists_303 hc
  · exact exists_304 hc
  · exact exists_305 hc
  · exact exists_306 hc
  · exact exists_307 hc
  · exact exists_308 hc
  · exact exists_309 hc
  · exact exists_310 hc
  · exact exists_311 hc
  · exact exists_312 hc
  · exact exists_313 hc
  · exact exists_314 hc
  · exact exists_315 hc
  · exact exists_316 hc
  · exact exists_317 hc
  · exact exists_318 hc
  · exact exists_319 hc
  · exact exists_320 hc
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_321 hc
  · exact exists_322 hc
  · exact exists_323 hc
  · exact exists_324 hc
  · exact exists_325 hc
  · exact exists_326 hc
  · exact exists_327 hc
  · exact exists_328 hc
  · exact exists_329 hc
  · exact exists_330 hc
  · exact exists_331 hc
  · exact exists_332 hc
  · exact exists_333 hc
  · exact exists_334 hc
  · exact exists_335 hc
  · exact exists_336 hc
  · exact exists_337 hc
  · exact exists_338 hc
  · exact exists_339 hc
  · exact exists_340 hc
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_341 hc
  · exact exists_342 hc
  · exact exists_343 hc
  · exact exists_344 hc
  · exact exists_345 hc
  · exact exists_346 hc
  · exact exists_347 hc
  · exact exists_348 hc
  · exact exists_349 hc
  · exact exists_350 hc
  · exact exists_351 hc
  · exact exists_352 hc
  · exact exists_353 hc
  · exact exists_354 hc
  · exact exists_355 hc
  · exact exists_356 hc
  · exact exists_357 hc
  · exact exists_358 hc
  · exact exists_359 hc
  · exact exists_360 hc
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_361 hc
  · exact exists_362 hc
  · exact exists_363 hc
  · exact exists_364 hc
  · exact exists_365 hc
  · exact exists_366 hc
  · exact exists_367 hc
  · exact exists_368 hc
  · exact exists_369 hc
  · exact exists_370 hc
  · exact exists_371 hc
  · exact exists_372 hc
  · exact exists_373 hc
  · exact exists_374 hc
  · exact exists_375 hc
  · exact exists_376 hc
  · exact exists_377 hc
  · exact exists_378 hc
  · exact exists_379 hc
  · exact exists_380 hc
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_381 hc
  · exact exists_382 hc
  · exact exists_383 hc
  · exact exists_384 hc
  · exact exists_385 hc
  · exact exists_386 hc
  · exact exists_387 hc
  · exact exists_388 hc
  · exact exists_389 hc
  · exact exists_390 hc
  · exact exists_391 hc
  · exact exists_392 hc
  · exact exists_393 hc
  · exact exists_394 hc
  · exact exists_395 hc
  · exact exists_396 hc
  · exact exists_397 hc
  · exact exists_398 hc
  · exact exists_399 hc
  · exact exists_400 hc
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_401 hc
  · exact exists_402 hc
  · exact exists_403 hc
  · exact exists_404 hc
  · exact exists_405 hc
  · exact exists_406 hc
  · exact exists_407 hc
  · exact exists_408 hc
  · exact exists_409 hc
  · exact exists_410 hc
  · exact exists_411 hc
  · exact exists_412 hc
  · exact exists_413 hc
  · exact exists_414 hc
  · exact exists_415 hc
  · exact exists_416 hc
  · exact exists_417 hc
  · exact exists_418 hc
  · exact exists_419 hc
  · exact exists_420 hc
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_421 hc
  · exact exists_422 hc
  · exact exists_423 hc
  · exact exists_424 hc
  · exact exists_425 hc
  · exact exists_426 hc
  · exact exists_427 hc
  · exact exists_428 hc
  · exact exists_429 hc
  · exact exists_430 hc
  · exact exists_431 hc
  · exact exists_432 hc
  · exact exists_433 hc
  · exact exists_434 hc
  · exact exists_435 hc
  · exact exists_436 hc
  · exact exists_437 hc
  · exact exists_438 hc
  · exact exists_439 hc
  · exact exists_440 hc
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  interval_cases n
  · exact exists_441 hc
  · exact exists_442 hc
  · exact exists_443 hc
  · exact exists_444 hc
  · exact exists_445 hc
  · exact exists_446 hc
  · exact exists_447 hc
  · exact exists_448 hc
  · exact exists_449 hc
  · exact exists_450 hc

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (hc : Odd n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hc
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) hc
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) hc
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) hc
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) hc
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) hc
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hc
  exact exists_block_441_450 n h441 hN hc

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Odd n →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → Odd n →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

theorem H1_holds : H1 := by
  intro n hn hN hc
  exact exists_of_range n hn hN hc

theorem main : H1 → H2 → OMA.R_oeis_a271714_R1_H2_R1.H1 := by
  intro h1 h2 n hn hc
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hc
  · exact h1 n hn h hc

end OMA.R_oeis_a271714_R1_H2_R1_H1_R1
