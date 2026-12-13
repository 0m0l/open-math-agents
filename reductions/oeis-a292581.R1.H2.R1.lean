import OMAReductions.R_oeis_a292581_R1
import Mathlib

/-
  Every n with 300 < n ≤ 500 has an explicit Egyptian-fraction witness
  4 / n = 1 / x + 1 / y + 1 / z (Erdős–Straus). The leftover is the same
  claim for every n > 500.
-/

namespace OMA.R_oeis_a292581_R1_H2_R1

private theorem exists_301 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 301 = 1 / x + 1 / y + 1 / z :=
  ⟨210, 215, 258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 302 = 1 / x + 1 / y + 1 / z :=
  ⟨151, 302, 302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 303 = 1 / x + 1 / y + 1 / z :=
  ⟨156, 156, 2626, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 304 = 1 / x + 1 / y + 1 / z :=
  ⟨190, 247, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 305 = 1 / x + 1 / y + 1 / z :=
  ⟨122, 220, 2684, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 306 = 1 / x + 1 / y + 1 / z :=
  ⟨198, 221, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 307 = 1 / x + 1 / y + 1 / z :=
  ⟨154, 154, 23639, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 308 = 1 / x + 1 / y + 1 / z :=
  ⟨198, 224, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 309 = 1 / x + 1 / y + 1 / z :=
  ⟨90, 618, 4635, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 310 = 1 / x + 1 / y + 1 / z :=
  ⟨155, 310, 310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 311 = 1 / x + 1 / y + 1 / z :=
  ⟨156, 156, 24258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 312 = 1 / x + 1 / y + 1 / z :=
  ⟨190, 247, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 313 = 1 / x + 1 / y + 1 / z :=
  ⟨90, 626, 14085, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 314 = 1 / x + 1 / y + 1 / z :=
  ⟨157, 314, 314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 315 = 1 / x + 1 / y + 1 / z :=
  ⟨126, 310, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 316 = 1 / x + 1 / y + 1 / z :=
  ⟨158, 316, 316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 317 = 1 / x + 1 / y + 1 / z :=
  ⟨106, 317, 33602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 318 = 1 / x + 1 / y + 1 / z :=
  ⟨159, 318, 318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 319 = 1 / x + 1 / y + 1 / z :=
  ⟨220, 220, 290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 320 = 1 / x + 1 / y + 1 / z :=
  ⟨208, 230, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 321 = 1 / x + 1 / y + 1 / z :=
  ⟨132, 214, 4708, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 322 = 1 / x + 1 / y + 1 / z :=
  ⟨161, 322, 322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 323 = 1 / x + 1 / y + 1 / z :=
  ⟨153, 342, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 324 = 1 / x + 1 / y + 1 / z :=
  ⟨162, 324, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 325 = 1 / x + 1 / y + 1 / z :=
  ⟨208, 240, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 326 = 1 / x + 1 / y + 1 / z :=
  ⟨163, 326, 326, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 327 = 1 / x + 1 / y + 1 / z :=
  ⟨138, 218, 2507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 328 = 1 / x + 1 / y + 1 / z :=
  ⟨164, 328, 328, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 329 = 1 / x + 1 / y + 1 / z :=
  ⟨140, 235, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 330 = 1 / x + 1 / y + 1 / z :=
  ⟨220, 253, 276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 331 = 1 / x + 1 / y + 1 / z :=
  ⟨166, 166, 27473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 332 = 1 / x + 1 / y + 1 / z :=
  ⟨166, 332, 332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 333 = 1 / x + 1 / y + 1 / z :=
  ⟨171, 190, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 334 = 1 / x + 1 / y + 1 / z :=
  ⟨167, 334, 334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 335 = 1 / x + 1 / y + 1 / z :=
  ⟨180, 180, 1206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 336 = 1 / x + 1 / y + 1 / z :=
  ⟨189, 297, 308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 337 = 1 / x + 1 / y + 1 / z :=
  ⟨92, 1011, 93012, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 338 = 1 / x + 1 / y + 1 / z :=
  ⟨169, 338, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 339 = 1 / x + 1 / y + 1 / z :=
  ⟨174, 174, 3277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 340 = 1 / x + 1 / y + 1 / z :=
  ⟨170, 340, 340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 341 = 1 / x + 1 / y + 1 / z :=
  ⟨176, 208, 806, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 342 = 1 / x + 1 / y + 1 / z :=
  ⟨224, 266, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 343 = 1 / x + 1 / y + 1 / z :=
  ⟨126, 294, 3087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 344 = 1 / x + 1 / y + 1 / z :=
  ⟨172, 344, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 345 = 1 / x + 1 / y + 1 / z :=
  ⟨154, 330, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 346 = 1 / x + 1 / y + 1 / z :=
  ⟨173, 346, 346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 347 = 1 / x + 1 / y + 1 / z :=
  ⟨174, 174, 30189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 348 = 1 / x + 1 / y + 1 / z :=
  ⟨174, 348, 348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 349 = 1 / x + 1 / y + 1 / z :=
  ⟨100, 698, 34900, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 350 = 1 / x + 1 / y + 1 / z :=
  ⟨175, 350, 350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 351 = 1 / x + 1 / y + 1 / z :=
  ⟨230, 270, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 352 = 1 / x + 1 / y + 1 / z :=
  ⟨192, 320, 330, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 353 = 1 / x + 1 / y + 1 / z :=
  ⟨118, 353, 41654, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 354 = 1 / x + 1 / y + 1 / z :=
  ⟨177, 354, 354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 355 = 1 / x + 1 / y + 1 / z :=
  ⟨120, 456, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 356 = 1 / x + 1 / y + 1 / z :=
  ⟨178, 356, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 357 = 1 / x + 1 / y + 1 / z :=
  ⟨234, 273, 306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 358 = 1 / x + 1 / y + 1 / z :=
  ⟨179, 358, 358, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 359 = 1 / x + 1 / y + 1 / z :=
  ⟨180, 180, 32310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 360 = 1 / x + 1 / y + 1 / z :=
  ⟨238, 252, 340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 361 = 1 / x + 1 / y + 1 / z :=
  ⟨114, 570, 1805, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 362 = 1 / x + 1 / y + 1 / z :=
  ⟨181, 362, 362, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 363 = 1 / x + 1 / y + 1 / z :=
  ⟨126, 462, 1089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 364 = 1 / x + 1 / y + 1 / z :=
  ⟨182, 364, 364, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 365 = 1 / x + 1 / y + 1 / z :=
  ⟨130, 365, 1898, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 366 = 1 / x + 1 / y + 1 / z :=
  ⟨183, 366, 366, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 367 = 1 / x + 1 / y + 1 / z :=
  ⟨184, 184, 33764, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 368 = 1 / x + 1 / y + 1 / z :=
  ⟨184, 368, 368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 369 = 1 / x + 1 / y + 1 / z :=
  ⟨198, 198, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 370 = 1 / x + 1 / y + 1 / z :=
  ⟨185, 370, 370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 371 = 1 / x + 1 / y + 1 / z :=
  ⟨180, 252, 795, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 372 = 1 / x + 1 / y + 1 / z :=
  ⟨186, 372, 372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 373 = 1 / x + 1 / y + 1 / z :=
  ⟨175, 200, 104440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 374 = 1 / x + 1 / y + 1 / z :=
  ⟨238, 275, 350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 375 = 1 / x + 1 / y + 1 / z :=
  ⟨186, 250, 775, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 376 = 1 / x + 1 / y + 1 / z :=
  ⟨188, 376, 376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 377 = 1 / x + 1 / y + 1 / z :=
  ⟨150, 390, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 378 = 1 / x + 1 / y + 1 / z :=
  ⟨189, 378, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 379 = 1 / x + 1 / y + 1 / z :=
  ⟨190, 190, 36005, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 380 = 1 / x + 1 / y + 1 / z :=
  ⟨190, 380, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 381 = 1 / x + 1 / y + 1 / z :=
  ⟨120, 508, 5080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 382 = 1 / x + 1 / y + 1 / z :=
  ⟨191, 382, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 383 = 1 / x + 1 / y + 1 / z :=
  ⟨110, 766, 21065, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 384 = 1 / x + 1 / y + 1 / z :=
  ⟨253, 276, 352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 385 = 1 / x + 1 / y + 1 / z :=
  ⟨182, 325, 550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 386 = 1 / x + 1 / y + 1 / z :=
  ⟨193, 386, 386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 387 = 1 / x + 1 / y + 1 / z :=
  ⟨198, 286, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 388 = 1 / x + 1 / y + 1 / z :=
  ⟨194, 388, 388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 389 = 1 / x + 1 / y + 1 / z :=
  ⟨104, 1556, 40456, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 390 = 1 / x + 1 / y + 1 / z :=
  ⟨230, 299, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 391 = 1 / x + 1 / y + 1 / z :=
  ⟨230, 270, 459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 392 = 1 / x + 1 / y + 1 / z :=
  ⟨196, 392, 392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 393 = 1 / x + 1 / y + 1 / z :=
  ⟨120, 655, 3144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 394 = 1 / x + 1 / y + 1 / z :=
  ⟨197, 394, 394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 395 = 1 / x + 1 / y + 1 / z :=
  ⟨210, 210, 1659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 396 = 1 / x + 1 / y + 1 / z :=
  ⟨220, 342, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 397 = 1 / x + 1 / y + 1 / z :=
  ⟨114, 794, 22629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 398 = 1 / x + 1 / y + 1 / z :=
  ⟨199, 398, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 399 = 1 / x + 1 / y + 1 / z :=
  ⟨190, 390, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 400 = 1 / x + 1 / y + 1 / z :=
  ⟨200, 400, 400, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 401 = 1 / x + 1 / y + 1 / z :=
  ⟨134, 401, 53734, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 402 = 1 / x + 1 / y + 1 / z :=
  ⟨201, 402, 402, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 403 = 1 / x + 1 / y + 1 / z :=
  ⟨264, 312, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 404 = 1 / x + 1 / y + 1 / z :=
  ⟨202, 404, 404, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 405 = 1 / x + 1 / y + 1 / z :=
  ⟨184, 345, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 406 = 1 / x + 1 / y + 1 / z :=
  ⟨203, 406, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 407 = 1 / x + 1 / y + 1 / z :=
  ⟨253, 276, 444, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 408 = 1 / x + 1 / y + 1 / z :=
  ⟨204, 408, 408, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 409 = 1 / x + 1 / y + 1 / z :=
  ⟨117, 818, 95706, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 410 = 1 / x + 1 / y + 1 / z :=
  ⟨205, 410, 410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 411 = 1 / x + 1 / y + 1 / z :=
  ⟨132, 548, 3014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 412 = 1 / x + 1 / y + 1 / z :=
  ⟨206, 412, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 413 = 1 / x + 1 / y + 1 / z :=
  ⟨161, 322, 2714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 414 = 1 / x + 1 / y + 1 / z :=
  ⟨272, 306, 368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 415 = 1 / x + 1 / y + 1 / z :=
  ⟨220, 220, 1826, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 416 = 1 / x + 1 / y + 1 / z :=
  ⟨208, 416, 416, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 417 = 1 / x + 1 / y + 1 / z :=
  ⟨210, 210, 14595, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 418 = 1 / x + 1 / y + 1 / z :=
  ⟨209, 418, 418, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 419 = 1 / x + 1 / y + 1 / z :=
  ⟨210, 210, 43995, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 420 = 1 / x + 1 / y + 1 / z :=
  ⟨255, 323, 399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 421 = 1 / x + 1 / y + 1 / z :=
  ⟨158, 316, 133036, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 422 = 1 / x + 1 / y + 1 / z :=
  ⟨211, 422, 422, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 423 = 1 / x + 1 / y + 1 / z :=
  ⟨234, 273, 658, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 424 = 1 / x + 1 / y + 1 / z :=
  ⟨212, 424, 424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 425 = 1 / x + 1 / y + 1 / z :=
  ⟨190, 323, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 426 = 1 / x + 1 / y + 1 / z :=
  ⟨213, 426, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 427 = 1 / x + 1 / y + 1 / z :=
  ⟨238, 238, 1037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 428 = 1 / x + 1 / y + 1 / z :=
  ⟨214, 428, 428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 429 = 1 / x + 1 / y + 1 / z :=
  ⟨234, 306, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 430 = 1 / x + 1 / y + 1 / z :=
  ⟨215, 430, 430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 431 = 1 / x + 1 / y + 1 / z :=
  ⟨216, 216, 46548, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 432 = 1 / x + 1 / y + 1 / z :=
  ⟨216, 432, 432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 433 = 1 / x + 1 / y + 1 / z :=
  ⟨124, 866, 53692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 434 = 1 / x + 1 / y + 1 / z :=
  ⟨217, 434, 434, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 435 = 1 / x + 1 / y + 1 / z :=
  ⟨286, 319, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 436 = 1 / x + 1 / y + 1 / z :=
  ⟨218, 436, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 437 = 1 / x + 1 / y + 1 / z :=
  ⟨266, 322, 437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 438 = 1 / x + 1 / y + 1 / z :=
  ⟨219, 438, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 439 = 1 / x + 1 / y + 1 / z :=
  ⟨126, 878, 27657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 440 = 1 / x + 1 / y + 1 / z :=
  ⟨231, 406, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 441 = 1 / x + 1 / y + 1 / z :=
  ⟨196, 399, 684, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 442 = 1 / x + 1 / y + 1 / z :=
  ⟨221, 442, 442, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 443 = 1 / x + 1 / y + 1 / z :=
  ⟨222, 222, 49173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 444 = 1 / x + 1 / y + 1 / z :=
  ⟨222, 444, 444, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 445 = 1 / x + 1 / y + 1 / z :=
  ⟨130, 890, 5785, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 446 = 1 / x + 1 / y + 1 / z :=
  ⟨223, 446, 446, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 447 = 1 / x + 1 / y + 1 / z :=
  ⟨228, 228, 5662, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 448 = 1 / x + 1 / y + 1 / z :=
  ⟨240, 406, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 449 = 1 / x + 1 / y + 1 / z :=
  ⟨150, 449, 67350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 450 = 1 / x + 1 / y + 1 / z :=
  ⟨225, 450, 450, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 451 = 1 / x + 1 / y + 1 / z :=
  ⟨286, 286, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 452 = 1 / x + 1 / y + 1 / z :=
  ⟨226, 452, 452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 453 = 1 / x + 1 / y + 1 / z :=
  ⟨228, 228, 17214, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 454 = 1 / x + 1 / y + 1 / z :=
  ⟨227, 454, 454, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 455 = 1 / x + 1 / y + 1 / z :=
  ⟨224, 288, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 456 = 1 / x + 1 / y + 1 / z :=
  ⟨228, 456, 456, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 457 = 1 / x + 1 / y + 1 / z :=
  ⟨122, 1828, 111508, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 458 = 1 / x + 1 / y + 1 / z :=
  ⟨229, 458, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 459 = 1 / x + 1 / y + 1 / z :=
  ⟨297, 374, 374, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 460 = 1 / x + 1 / y + 1 / z :=
  ⟨230, 460, 460, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 461 = 1 / x + 1 / y + 1 / z :=
  ⟨124, 1844, 14291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 462 = 1 / x + 1 / y + 1 / z :=
  ⟨304, 336, 418, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 463 = 1 / x + 1 / y + 1 / z :=
  ⟨232, 232, 53708, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 464 = 1 / x + 1 / y + 1 / z :=
  ⟨232, 464, 464, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 465 = 1 / x + 1 / y + 1 / z :=
  ⟨162, 810, 837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 466 = 1 / x + 1 / y + 1 / z :=
  ⟨233, 466, 466, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 467 = 1 / x + 1 / y + 1 / z :=
  ⟨134, 934, 31289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 468 = 1 / x + 1 / y + 1 / z :=
  ⟨234, 468, 468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 469 = 1 / x + 1 / y + 1 / z :=
  ⟨234, 252, 3484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 470 = 1 / x + 1 / y + 1 / z :=
  ⟨235, 470, 470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 471 = 1 / x + 1 / y + 1 / z :=
  ⟨240, 240, 6280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 472 = 1 / x + 1 / y + 1 / z :=
  ⟨236, 472, 472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 473 = 1 / x + 1 / y + 1 / z :=
  ⟨210, 330, 1505, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 474 = 1 / x + 1 / y + 1 / z :=
  ⟨237, 474, 474, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 475 = 1 / x + 1 / y + 1 / z :=
  ⟨275, 418, 418, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 476 = 1 / x + 1 / y + 1 / z :=
  ⟨294, 392, 408, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 477 = 1 / x + 1 / y + 1 / z :=
  ⟨252, 252, 2226, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 478 = 1 / x + 1 / y + 1 / z :=
  ⟨239, 478, 478, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 479 = 1 / x + 1 / y + 1 / z :=
  ⟨240, 240, 57480, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 480 = 1 / x + 1 / y + 1 / z :=
  ⟨240, 480, 480, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 481 = 1 / x + 1 / y + 1 / z :=
  ⟨234, 333, 962, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 482 = 1 / x + 1 / y + 1 / z :=
  ⟨241, 482, 482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 483 = 1 / x + 1 / y + 1 / z :=
  ⟨276, 391, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 484 = 1 / x + 1 / y + 1 / z :=
  ⟨242, 484, 484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 485 = 1 / x + 1 / y + 1 / z :=
  ⟨165, 582, 2134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 486 = 1 / x + 1 / y + 1 / z :=
  ⟨243, 486, 486, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 487 = 1 / x + 1 / y + 1 / z :=
  ⟨244, 244, 59414, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 488 = 1 / x + 1 / y + 1 / z :=
  ⟨244, 488, 488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 489 = 1 / x + 1 / y + 1 / z :=
  ⟨156, 652, 4238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 490 = 1 / x + 1 / y + 1 / z :=
  ⟨294, 406, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 491 = 1 / x + 1 / y + 1 / z :=
  ⟨246, 246, 60393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 492 = 1 / x + 1 / y + 1 / z :=
  ⟨246, 492, 492, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 493 = 1 / x + 1 / y + 1 / z :=
  ⟨290, 340, 580, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 494 = 1 / x + 1 / y + 1 / z :=
  ⟨304, 377, 464, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 495 = 1 / x + 1 / y + 1 / z :=
  ⟨324, 396, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 496 = 1 / x + 1 / y + 1 / z :=
  ⟨248, 496, 496, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 497 = 1 / x + 1 / y + 1 / z :=
  ⟨210, 426, 1065, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 498 = 1 / x + 1 / y + 1 / z :=
  ⟨249, 498, 498, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 499 = 1 / x + 1 / y + 1 / z :=
  ⟨250, 250, 62375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 500 = 1 / x + 1 / y + 1 / z :=
  ⟨250, 500, 500, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  interval_cases n
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  interval_cases n
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 500) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 500 := hN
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
  rcases Nat.lt_or_ge n 461 with hcut461 | hcut461
  · exact exists_block_441_460 n hcut441 (Nat.lt_succ_iff.mp hcut461)
  rcases Nat.lt_or_ge n 481 with hcut481 | hcut481
  · exact exists_block_461_480 n hcut461 (Nat.lt_succ_iff.mp hcut481)
  exact exists_block_481_500 n hcut481 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 500 → 1 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → 1 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a292581_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h hn1
  · exact h1 n hn h hn1

end OMA.R_oeis_a292581_R1_H2_R1
