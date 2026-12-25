import OMAReductions.R_oeis_a271714_R1_H2_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a271714.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a271714_R1_H2_R1_H2_R1

private theorem exists_301 (hc : 301 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 301 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_302 (hc : 302 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 302 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 3, 0, 17, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_303 (hc : 303 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 303 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_304 (hc : 304 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 304 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_305 (hc : 305 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 305 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_306 (hc : 306 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 306 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 14, 3, 10, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_307 (hc : 307 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 307 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_308 (hc : 308 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 308 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_309 (hc : 309 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 309 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_310 (hc : 310 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 310 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 17, 2, 4, by norm_num, by norm_num, ⟨193, by norm_num⟩⟩
private theorem exists_311 (hc : 311 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 311 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_312 (hc : 312 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 312 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_313 (hc : 313 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 313 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_314 (hc : 314 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 314 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 14, 6, 9, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_315 (hc : 315 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 315 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_316 (hc : 316 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 316 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_317 (hc : 317 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 317 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_318 (hc : 318 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 318 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 14, 0, 11, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_319 (hc : 319 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 319 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_320 (hc : 320 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 320 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_321 (hc : 321 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 321 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_322 (hc : 322 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 322 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 7, 16, 4, by norm_num, by norm_num, ⟨339, by norm_num⟩⟩
private theorem exists_323 (hc : 323 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 323 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_324 (hc : 324 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 324 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_325 (hc : 325 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 325 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_326 (hc : 326 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 326 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 3, 12, 13, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_327 (hc : 327 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 327 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_328 (hc : 328 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 328 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_329 (hc : 329 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 329 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_330 (hc : 330 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 330 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 6, 1, 17, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_331 (hc : 331 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 331 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_332 (hc : 332 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 332 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_333 (hc : 333 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 333 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_334 (hc : 334 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 334 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 15, 0, 10, by norm_num, by norm_num, ⟨375, by norm_num⟩⟩
private theorem exists_335 (hc : 335 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 335 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_336 (hc : 336 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 336 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_337 (hc : 337 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 337 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_338 (hc : 338 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 338 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 15, 10, 3, by norm_num, by norm_num, ⟨247, by norm_num⟩⟩
private theorem exists_339 (hc : 339 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 339 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_340 (hc : 340 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 340 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_341 (hc : 341 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 341 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_342 (hc : 342 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 342 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 14, 9, 8, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_343 (hc : 343 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 343 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_344 (hc : 344 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 344 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_345 (hc : 345 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 345 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_346 (hc : 346 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 346 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨6, 9, 15, 2, by norm_num, by norm_num, ⟨273, by norm_num⟩⟩
private theorem exists_347 (hc : 347 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 347 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_348 (hc : 348 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 348 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_349 (hc : 349 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 349 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_350 (hc : 350 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 350 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 11, 15, 0, by norm_num, by norm_num, ⟨195, by norm_num⟩⟩
private theorem exists_351 (hc : 351 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 351 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_352 (hc : 352 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 352 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_353 (hc : 353 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 353 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_354 (hc : 354 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 354 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 17, 6, 5, by norm_num, by norm_num, ⟨273, by norm_num⟩⟩
private theorem exists_355 (hc : 355 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 355 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_356 (hc : 356 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 356 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_357 (hc : 357 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 357 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_358 (hc : 358 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 358 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 17, 8, 2, by norm_num, by norm_num, ⟨193, by norm_num⟩⟩
private theorem exists_359 (hc : 359 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 359 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_360 (hc : 360 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 360 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_361 (hc : 361 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 361 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_362 (hc : 362 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 362 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 19, 0, 0, by norm_num, by norm_num, ⟨105, by norm_num⟩⟩
private theorem exists_363 (hc : 363 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 363 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_364 (hc : 364 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 364 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_365 (hc : 365 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 365 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_366 (hc : 366 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 366 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 5, 17, 6, by norm_num, by norm_num, ⟨425, by norm_num⟩⟩
private theorem exists_367 (hc : 367 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 367 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_368 (hc : 368 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 368 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_369 (hc : 369 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 369 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_370 (hc : 370 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 370 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 13, 14, 1, by norm_num, by norm_num, ⟨221, by norm_num⟩⟩
private theorem exists_371 (hc : 371 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 371 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_372 (hc : 372 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 372 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_373 (hc : 373 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 373 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_374 (hc : 374 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 374 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 13, 14, 0, by norm_num, by norm_num, ⟨193, by norm_num⟩⟩
private theorem exists_375 (hc : 375 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 375 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_376 (hc : 376 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 376 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_377 (hc : 377 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 377 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_378 (hc : 378 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 378 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 6, 13, 13, by norm_num, by norm_num, ⟨626, by norm_num⟩⟩
private theorem exists_379 (hc : 379 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 379 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_380 (hc : 380 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 380 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_381 (hc : 381 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 381 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_382 (hc : 382 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 382 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 3, 15, 12, by norm_num, by norm_num, ⟨613, by norm_num⟩⟩
private theorem exists_383 (hc : 383 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 383 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_384 (hc : 384 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 384 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_385 (hc : 385 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 385 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_386 (hc : 386 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 386 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 9, 17, 0, by norm_num, by norm_num, ⟨221, by norm_num⟩⟩
private theorem exists_387 (hc : 387 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 387 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_388 (hc : 388 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 388 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_389 (hc : 389 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 389 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_390 (hc : 390 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 390 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 14, 12, 7, by norm_num, by norm_num, ⟨404, by norm_num⟩⟩
private theorem exists_391 (hc : 391 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 391 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_392 (hc : 392 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 392 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_393 (hc : 393 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 393 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_394 (hc : 394 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 394 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 10, 17, 1, by norm_num, by norm_num, ⟨250, by norm_num⟩⟩
private theorem exists_395 (hc : 395 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 395 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_396 (hc : 396 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 396 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_397 (hc : 397 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 397 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_398 (hc : 398 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 398 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨12, 7, 13, 6, by norm_num, by norm_num, ⟨403, by norm_num⟩⟩
private theorem exists_399 (hc : 399 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 399 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_400 (hc : 400 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 400 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_401 (hc : 401 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 401 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_402 (hc : 402 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 402 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 15, 13, 2, by norm_num, by norm_num, ⟨247, by norm_num⟩⟩
private theorem exists_403 (hc : 403 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 403 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_404 (hc : 404 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 404 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_405 (hc : 405 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 405 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_406 (hc : 406 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 406 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨6, 15, 12, 1, by norm_num, by norm_num, ⟨225, by norm_num⟩⟩
private theorem exists_407 (hc : 407 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 407 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_408 (hc : 408 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 408 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_409 (hc : 409 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 409 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_410 (hc : 410 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 410 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 9, 17, 6, by norm_num, by norm_num, ⟨425, by norm_num⟩⟩
private theorem exists_411 (hc : 411 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 411 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_412 (hc : 412 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 412 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_413 (hc : 413 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 413 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_414 (hc : 414 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 414 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 3, 20, 2, by norm_num, by norm_num, ⟨313, by norm_num⟩⟩
private theorem exists_415 (hc : 415 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 415 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_416 (hc : 416 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 416 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_417 (hc : 417 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 417 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_418 (hc : 418 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 418 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 7, 19, 2, by norm_num, by norm_num, ⟨305, by norm_num⟩⟩
private theorem exists_419 (hc : 419 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 419 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_420 (hc : 420 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 420 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_421 (hc : 421 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 421 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_422 (hc : 422 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 422 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 18, 9, 1, by norm_num, by norm_num, ⟨194, by norm_num⟩⟩
private theorem exists_423 (hc : 423 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 423 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_424 (hc : 424 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 424 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_425 (hc : 425 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 425 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_426 (hc : 426 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 426 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 14, 15, 1, by norm_num, by norm_num, ⟨234, by norm_num⟩⟩
private theorem exists_427 (hc : 427 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 427 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_428 (hc : 428 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 428 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_429 (hc : 429 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 429 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_430 (hc : 430 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 430 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨4, 10, 5, 17, by norm_num, by norm_num, ⟨678, by norm_num⟩⟩
private theorem exists_431 (hc : 431 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 431 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_432 (hc : 432 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 432 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_433 (hc : 433 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 433 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_434 (hc : 434 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 434 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨5, 7, 6, 18, by norm_num, by norm_num, ⟨725, by norm_num⟩⟩
private theorem exists_435 (hc : 435 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 435 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_436 (hc : 436 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 436 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_437 (hc : 437 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 437 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_438 (hc : 438 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 438 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨6, 17, 8, 7, by norm_num, by norm_num, ⟨377, by norm_num⟩⟩
private theorem exists_439 (hc : 439 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 439 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_440 (hc : 440 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 440 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_441 (hc : 441 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 441 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_442 (hc : 442 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 442 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨1, 21, 0, 0, by norm_num, by norm_num, ⟨115, by norm_num⟩⟩
private theorem exists_443 (hc : 443 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 443 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_444 (hc : 444 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 444 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_445 (hc : 445 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 445 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_446 (hc : 446 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 446 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨2, 17, 12, 3, by norm_num, by norm_num, ⟨273, by norm_num⟩⟩
private theorem exists_447 (hc : 447 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 447 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_448 (hc : 448 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 448 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_449 (hc : 449 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 449 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  absurd hc (by decide)
private theorem exists_450 (hc : 450 % 4 = 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 450 = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) :=
  ⟨3, 21, 0, 0, by norm_num, by norm_num, ⟨135, by norm_num⟩⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hc : n % 4 = 2) :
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hc : n % 4 = 2) :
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hc : n % 4 = 2) :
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hc : n % 4 = 2) :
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hc : n % 4 = 2) :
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hc : n % 4 = 2) :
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hc : n % 4 = 2) :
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (hc : n % 4 = 2) :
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (hc : n % 4 = 2) :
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → n % 4 = 2 →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n % 4 = 2 →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

theorem H1_holds : H1 := by
  intro n hn hN hc
  exact exists_of_range n hn hN hc

theorem main : H1 → H2 → OMA.R_oeis_a271714_R1_H2_R1.H2 := by
  intro h1 h2 n hn hc
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hc
  · exact h1 n hn h hc

end OMA.R_oeis_a271714_R1_H2_R1_H2_R1
