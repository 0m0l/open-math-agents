import OMAReductions.R_oeis_a306606_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a306606.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a306606_R1_H2_R1

open OMA.S_oeis_a306606
private theorem exists_301 (h0 : 0 < 301) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (301 : ℤ) :=
  ⟨1, 5, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_302 (h0 : 0 < 302) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (302 : ℤ) :=
  ⟨1, 2, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_303 (h0 : 0 < 303) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (303 : ℤ) :=
  ⟨3, 4, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_304 (h0 : 0 < 304) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (304 : ℤ) :=
  ⟨2, 5, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_305 (h0 : 0 < 305) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (305 : ℤ) :=
  ⟨2, 2, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_306 (h0 : 0 < 306) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (306 : ℤ) :=
  ⟨3, 2, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_307 (h0 : 0 < 307) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (307 : ℤ) :=
  ⟨3, 2, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_308 (h0 : 0 < 308) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (308 : ℤ) :=
  ⟨4, 0, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_309 (h0 : 0 < 309) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (309 : ℤ) :=
  ⟨3, 5, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_310 (h0 : 0 < 310) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (310 : ℤ) :=
  ⟨3, 2, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_311 (h0 : 0 < 311) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (311 : ℤ) :=
  ⟨6, 0, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_312 (h0 : 0 < 312) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (312 : ℤ) :=
  ⟨1, 3, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_313 (h0 : 0 < 313) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (313 : ℤ) :=
  ⟨4, 2, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_314 (h0 : 0 < 314) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (314 : ℤ) :=
  ⟨1, 0, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_315 (h0 : 0 < 315) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (315 : ℤ) :=
  ⟨1, 1, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_316 (h0 : 0 < 316) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (316 : ℤ) :=
  ⟨4, 5, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_317 (h0 : 0 < 317) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (317 : ℤ) :=
  ⟨2, 0, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_318 (h0 : 0 < 318) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (318 : ℤ) :=
  ⟨2, 1, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_319 (h0 : 0 < 319) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (319 : ℤ) :=
  ⟨5, 4, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_320 (h0 : 0 < 320) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (320 : ℤ) :=
  ⟨3, 3, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_321 (h0 : 0 < 321) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (321 : ℤ) :=
  ⟨13, 0, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_322 (h0 : 0 < 322) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (322 : ℤ) :=
  ⟨3, 0, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_323 (h0 : 0 < 323) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (323 : ℤ) :=
  ⟨1, 2, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_324 (h0 : 0 < 324) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (324 : ℤ) :=
  ⟨1, 0, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_325 (h0 : 0 < 325) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (325 : ℤ) :=
  ⟨1, 1, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_326 (h0 : 0 < 326) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (326 : ℤ) :=
  ⟨1, 3, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_327 (h0 : 0 < 327) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (327 : ℤ) :=
  ⟨2, 0, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_328 (h0 : 0 < 328) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (328 : ℤ) :=
  ⟨1, 4, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_329 (h0 : 0 < 329) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (329 : ℤ) :=
  ⟨1, 3, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_330 (h0 : 0 < 330) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (330 : ℤ) :=
  ⟨4, 1, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_331 (h0 : 0 < 331) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (331 : ℤ) :=
  ⟨2, 4, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_332 (h0 : 0 < 332) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (332 : ℤ) :=
  ⟨2, 3, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_333 (h0 : 0 < 333) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (333 : ℤ) :=
  ⟨1, 2, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_334 (h0 : 0 < 334) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (334 : ℤ) :=
  ⟨1, 4, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_335 (h0 : 0 < 335) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (335 : ℤ) :=
  ⟨18, 2, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_336 (h0 : 0 < 336) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (336 : ℤ) :=
  ⟨2, 2, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_337 (h0 : 0 < 337) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (337 : ℤ) :=
  ⟨2, 4, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_338 (h0 : 0 < 338) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (338 : ℤ) :=
  ⟨1, 0, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_339 (h0 : 0 < 339) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (339 : ℤ) :=
  ⟨1, 1, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_340 (h0 : 0 < 340) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (340 : ℤ) :=
  ⟨4, 1, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_341 (h0 : 0 < 341) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (341 : ℤ) :=
  ⟨2, 0, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_342 (h0 : 0 < 342) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (342 : ℤ) :=
  ⟨2, 1, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_343 (h0 : 0 < 343) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (343 : ℤ) :=
  ⟨1, 4, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_344 (h0 : 0 < 344) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (344 : ℤ) :=
  ⟨4, 3, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_345 (h0 : 0 < 345) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (345 : ℤ) :=
  ⟨14, 4, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_346 (h0 : 0 < 346) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (346 : ℤ) :=
  ⟨2, 4, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_347 (h0 : 0 < 347) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (347 : ℤ) :=
  ⟨1, 2, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_348 (h0 : 0 < 348) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (348 : ℤ) :=
  ⟨4, 2, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_349 (h0 : 0 < 349) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (349 : ℤ) :=
  ⟨1, 5, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_350 (h0 : 0 < 350) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (350 : ℤ) :=
  ⟨1, 3, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_351 (h0 : 0 < 351) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (351 : ℤ) :=
  ⟨3, 4, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_352 (h0 : 0 < 352) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (352 : ℤ) :=
  ⟨2, 5, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_353 (h0 : 0 < 353) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (353 : ℤ) :=
  ⟨2, 3, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_354 (h0 : 0 < 354) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (354 : ℤ) :=
  ⟨4, 1, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_355 (h0 : 0 < 355) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (355 : ℤ) :=
  ⟨3, 2, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_356 (h0 : 0 < 356) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (356 : ℤ) :=
  ⟨8, 0, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_357 (h0 : 0 < 357) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (357 : ℤ) :=
  ⟨3, 5, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_358 (h0 : 0 < 358) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (358 : ℤ) :=
  ⟨3, 3, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_359 (h0 : 0 < 359) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (359 : ℤ) :=
  ⟨6, 0, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_360 (h0 : 0 < 360) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (360 : ℤ) :=
  ⟨1, 3, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_361 (h0 : 0 < 361) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (361 : ℤ) :=
  ⟨6, 3, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_362 (h0 : 0 < 362) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (362 : ℤ) :=
  ⟨4, 2, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_363 (h0 : 0 < 363) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (363 : ℤ) :=
  ⟨2, 3, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_364 (h0 : 0 < 364) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (364 : ℤ) :=
  ⟨4, 5, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_365 (h0 : 0 < 365) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (365 : ℤ) :=
  ⟨4, 3, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_366 (h0 : 0 < 366) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (366 : ℤ) :=
  ⟨18, 2, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_367 (h0 : 0 < 367) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (367 : ℤ) :=
  ⟨5, 4, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_368 (h0 : 0 < 368) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (368 : ℤ) :=
  ⟨3, 3, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_369 (h0 : 0 < 369) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (369 : ℤ) :=
  ⟨6, 4, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_370 (h0 : 0 < 370) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (370 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_371 (h0 : 0 < 371) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (371 : ℤ) :=
  ⟨5, 2, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_372 (h0 : 0 < 372) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (372 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_373 (h0 : 0 < 373) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (373 : ℤ) :=
  ⟨1, 5, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_374 (h0 : 0 < 374) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (374 : ℤ) :=
  ⟨1, 3, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_375 (h0 : 0 < 375) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (375 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_376 (h0 : 0 < 376) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (376 : ℤ) :=
  ⟨1, 4, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_377 (h0 : 0 < 377) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (377 : ℤ) :=
  ⟨2, 3, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_378 (h0 : 0 < 378) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (378 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_379 (h0 : 0 < 379) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (379 : ℤ) :=
  ⟨2, 4, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_380 (h0 : 0 < 380) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (380 : ℤ) :=
  ⟨3, 5, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_381 (h0 : 0 < 381) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (381 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_382 (h0 : 0 < 382) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (382 : ℤ) :=
  ⟨3, 3, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_383 (h0 : 0 < 383) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (383 : ℤ) :=
  ⟨16, 4, (2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_384 (h0 : 0 < 384) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (384 : ℤ) :=
  ⟨3, 4, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_385 (h0 : 0 < 385) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (385 : ℤ) :=
  ⟨4, 5, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_386 (h0 : 0 < 386) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (386 : ℤ) :=
  ⟨3, 5, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_387 (h0 : 0 < 387) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (387 : ℤ) :=
  ⟨4, 5, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_388 (h0 : 0 < 388) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (388 : ℤ) :=
  ⟨4, 5, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_389 (h0 : 0 < 389) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (389 : ℤ) :=
  ⟨1, 4, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_390 (h0 : 0 < 390) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (390 : ℤ) :=
  ⟨1, 4, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_391 (h0 : 0 < 391) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (391 : ℤ) :=
  ⟨4, 4, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_392 (h0 : 0 < 392) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (392 : ℤ) :=
  ⟨2, 4, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_393 (h0 : 0 < 393) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (393 : ℤ) :=
  ⟨1, 4, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_394 (h0 : 0 < 394) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (394 : ℤ) :=
  ⟨5, 5, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_395 (h0 : 0 < 395) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (395 : ℤ) :=
  ⟨6, 3, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_396 (h0 : 0 < 396) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (396 : ℤ) :=
  ⟨2, 4, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_397 (h0 : 0 < 397) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (397 : ℤ) :=
  ⟨3, 4, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_398 (h0 : 0 < 398) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (398 : ℤ) :=
  ⟨3, 4, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_399 (h0 : 0 < 399) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (399 : ℤ) :=
  ⟨11, 3, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_400 (h0 : 0 < 400) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (400 : ℤ) :=
  ⟨5, 4, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_401 (h0 : 0 < 401) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (401 : ℤ) :=
  ⟨3, 4, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_402 (h0 : 0 < 402) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (402 : ℤ) :=
  ⟨5, 5, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_403 (h0 : 0 < 403) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (403 : ℤ) :=
  ⟨9, 2, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_404 (h0 : 0 < 404) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (404 : ℤ) :=
  ⟨4, 4, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_405 (h0 : 0 < 405) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (405 : ℤ) :=
  ⟨4, 4, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_406 (h0 : 0 < 406) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (406 : ℤ) :=
  ⟨8, 4, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_407 (h0 : 0 < 407) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (407 : ℤ) :=
  ⟨6, 5, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_408 (h0 : 0 < 408) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (408 : ℤ) :=
  ⟨4, 4, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_409 (h0 : 0 < 409) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (409 : ℤ) :=
  ⟨6, 3, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_410 (h0 : 0 < 410) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (410 : ℤ) :=
  ⟨8, 2, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_411 (h0 : 0 < 411) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (411 : ℤ) :=
  ⟨6, 4, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_412 (h0 : 0 < 412) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (412 : ℤ) :=
  ⟨8, 5, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_413 (h0 : 0 < 413) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (413 : ℤ) :=
  ⟨5, 4, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_414 (h0 : 0 < 414) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (414 : ℤ) :=
  ⟨1, 4, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_415 (h0 : 0 < 415) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (415 : ℤ) :=
  ⟨11, 4, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_416 (h0 : 0 < 416) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (416 : ℤ) :=
  ⟨13, 4, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_417 (h0 : 0 < 417) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (417 : ℤ) :=
  ⟨2, 4, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_418 (h0 : 0 < 418) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (418 : ℤ) :=
  ⟨7, 5, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_419 (h0 : 0 < 419) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (419 : ℤ) :=
  ⟨9, 1, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_420 (h0 : 0 < 420) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (420 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_421 (h0 : 0 < 421) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (421 : ℤ) :=
  ⟨7, 5, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_422 (h0 : 0 < 422) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (422 : ℤ) :=
  ⟨3, 4, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_423 (h0 : 0 < 423) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (423 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_424 (h0 : 0 < 424) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (424 : ℤ) :=
  ⟨1, 4, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_425 (h0 : 0 < 425) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (425 : ℤ) :=
  ⟨6, 4, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_426 (h0 : 0 < 426) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (426 : ℤ) :=
  ⟨7, 5, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_427 (h0 : 0 < 427) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (427 : ℤ) :=
  ⟨2, 4, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_428 (h0 : 0 < 428) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (428 : ℤ) :=
  ⟨3, 5, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_429 (h0 : 0 < 429) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (429 : ℤ) :=
  ⟨4, 4, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_430 (h0 : 0 < 430) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (430 : ℤ) :=
  ⟨9, 3, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_431 (h0 : 0 < 431) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (431 : ℤ) :=
  ⟨16, 4, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_432 (h0 : 0 < 432) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (432 : ℤ) :=
  ⟨3, 4, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_433 (h0 : 0 < 433) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (433 : ℤ) :=
  ⟨1, 0, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_434 (h0 : 0 < 434) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (434 : ℤ) :=
  ⟨1, 1, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_435 (h0 : 0 < 435) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (435 : ℤ) :=
  ⟨4, 5, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_436 (h0 : 0 < 436) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (436 : ℤ) :=
  ⟨2, 0, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_437 (h0 : 0 < 437) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (437 : ℤ) :=
  ⟨2, 1, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_438 (h0 : 0 < 438) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (438 : ℤ) :=
  ⟨1, 4, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_439 (h0 : 0 < 439) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (439 : ℤ) :=
  ⟨4, 4, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_440 (h0 : 0 < 440) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (440 : ℤ) :=
  ⟨9, 3, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_441 (h0 : 0 < 441) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (441 : ℤ) :=
  ⟨2, 4, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_442 (h0 : 0 < 442) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (442 : ℤ) :=
  ⟨1, 2, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_443 (h0 : 0 < 443) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (443 : ℤ) :=
  ⟨1, 6, (1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_444 (h0 : 0 < 444) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (444 : ℤ) :=
  ⟨1, 6, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_445 (h0 : 0 < 445) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (445 : ℤ) :=
  ⟨1, 6, (1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_446 (h0 : 0 < 446) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (446 : ℤ) :=
  ⟨1, 6, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_447 (h0 : 0 < 447) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (447 : ℤ) :=
  ⟨2, 6, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_448 (h0 : 0 < 448) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (448 : ℤ) :=
  ⟨1, 6, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_449 (h0 : 0 < 449) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (449 : ℤ) :=
  ⟨2, 6, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_450 (h0 : 0 < 450) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (450 : ℤ) :=
  ⟨1, 6, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) h0
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) h0
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) h0
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) h0
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) h0
  exact exists_block_441_450 n h441 hN h0

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < n →
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN h0
  exact exists_of_range n hn hN h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1.H2 := by
  intro h1 h2 n hn h0
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h0
  · exact h1 n hn h h0

end OMA.R_oeis_a306606_R1_H2_R1
