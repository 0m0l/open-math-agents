import OMAReductions.R_oeis_a156642_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has an explicit split 4 n + 2 = p + q with both
  p and q prime and congruent to 3 modulo 4. The leftover is the same claim
  for every n > 450.
-/

namespace OMA.R_oeis_a156642_R1_H2_R1

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_1163 : Nat.Prime 1163 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1187 : Nat.Prime 1187 := by norm_num
private theorem prime_1223 : Nat.Prime 1223 := by norm_num
private theorem prime_1231 : Nat.Prime 1231 := by norm_num
private theorem prime_1259 : Nat.Prime 1259 := by norm_num
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
private theorem prime_1283 : Nat.Prime 1283 := by norm_num
private theorem prime_1291 : Nat.Prime 1291 := by norm_num
private theorem prime_1303 : Nat.Prime 1303 := by norm_num
private theorem prime_1307 : Nat.Prime 1307 := by norm_num
private theorem prime_1319 : Nat.Prime 1319 := by norm_num
private theorem prime_1327 : Nat.Prime 1327 := by norm_num
private theorem prime_1367 : Nat.Prime 1367 := by norm_num
private theorem prime_1399 : Nat.Prime 1399 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1427 : Nat.Prime 1427 := by norm_num
private theorem prime_1439 : Nat.Prime 1439 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1451 : Nat.Prime 1451 := by norm_num
private theorem prime_1459 : Nat.Prime 1459 := by norm_num
private theorem prime_1471 : Nat.Prime 1471 := by norm_num
private theorem prime_1483 : Nat.Prime 1483 := by norm_num
private theorem prime_1487 : Nat.Prime 1487 := by norm_num
private theorem prime_1499 : Nat.Prime 1499 := by norm_num
private theorem prime_1511 : Nat.Prime 1511 := by norm_num
private theorem prime_1523 : Nat.Prime 1523 := by norm_num
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1559 : Nat.Prime 1559 := by norm_num
private theorem prime_1567 : Nat.Prime 1567 := by norm_num
private theorem prime_1571 : Nat.Prime 1571 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1583 : Nat.Prime 1583 := by norm_num
private theorem prime_1607 : Nat.Prime 1607 := by norm_num
private theorem prime_1619 : Nat.Prime 1619 := by norm_num
private theorem prime_1627 : Nat.Prime 1627 := by norm_num
private theorem prime_1663 : Nat.Prime 1663 := by norm_num
private theorem prime_1667 : Nat.Prime 1667 := by norm_num
private theorem prime_1699 : Nat.Prime 1699 := by norm_num
private theorem prime_1723 : Nat.Prime 1723 := by norm_num
private theorem prime_1747 : Nat.Prime 1747 := by norm_num
private theorem prime_1759 : Nat.Prime 1759 := by norm_num
private theorem prime_1783 : Nat.Prime 1783 := by norm_num
private theorem prime_1787 : Nat.Prime 1787 := by norm_num

private theorem exists_301 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 301 + 2 :=
  ⟨19, 1187, prime_19, prime_1187, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 302 + 2 :=
  ⟨23, 1187, prime_23, prime_1187, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 303 + 2 :=
  ⟨43, 1171, prime_43, prime_1171, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 304 + 2 :=
  ⟨31, 1187, prime_31, prime_1187, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 305 + 2 :=
  ⟨59, 1163, prime_59, prime_1163, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 306 + 2 :=
  ⟨3, 1223, prime_3, prime_1223, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 307 + 2 :=
  ⟨7, 1223, prime_7, prime_1223, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 308 + 2 :=
  ⟨3, 1231, prime_3, prime_1231, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 309 + 2 :=
  ⟨7, 1231, prime_7, prime_1231, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 310 + 2 :=
  ⟨11, 1231, prime_11, prime_1231, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 311 + 2 :=
  ⟨23, 1223, prime_23, prime_1223, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 312 + 2 :=
  ⟨19, 1231, prime_19, prime_1231, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 313 + 2 :=
  ⟨23, 1231, prime_23, prime_1231, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 314 + 2 :=
  ⟨71, 1187, prime_71, prime_1187, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 315 + 2 :=
  ⟨3, 1259, prime_3, prime_1259, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 316 + 2 :=
  ⟨7, 1259, prime_7, prime_1259, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 317 + 2 :=
  ⟨11, 1259, prime_11, prime_1259, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 318 + 2 :=
  ⟨43, 1231, prime_43, prime_1231, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 319 + 2 :=
  ⟨19, 1259, prime_19, prime_1259, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 320 + 2 :=
  ⟨3, 1279, prime_3, prime_1279, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 321 + 2 :=
  ⟨3, 1283, prime_3, prime_1283, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 322 + 2 :=
  ⟨7, 1283, prime_7, prime_1283, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 323 + 2 :=
  ⟨3, 1291, prime_3, prime_1291, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 324 + 2 :=
  ⟨7, 1291, prime_7, prime_1291, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 325 + 2 :=
  ⟨11, 1291, prime_11, prime_1291, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 326 + 2 :=
  ⟨3, 1303, prime_3, prime_1303, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 327 + 2 :=
  ⟨3, 1307, prime_3, prime_1307, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 328 + 2 :=
  ⟨7, 1307, prime_7, prime_1307, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 329 + 2 :=
  ⟨11, 1307, prime_11, prime_1307, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 330 + 2 :=
  ⟨3, 1319, prime_3, prime_1319, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 331 + 2 :=
  ⟨7, 1319, prime_7, prime_1319, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 332 + 2 :=
  ⟨3, 1327, prime_3, prime_1327, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 333 + 2 :=
  ⟨7, 1327, prime_7, prime_1327, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 334 + 2 :=
  ⟨11, 1327, prime_11, prime_1327, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 335 + 2 :=
  ⟨23, 1319, prime_23, prime_1319, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 336 + 2 :=
  ⟨19, 1327, prime_19, prime_1327, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 337 + 2 :=
  ⟨23, 1327, prime_23, prime_1327, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 338 + 2 :=
  ⟨47, 1307, prime_47, prime_1307, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 339 + 2 :=
  ⟨31, 1327, prime_31, prime_1327, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 340 + 2 :=
  ⟨43, 1319, prime_43, prime_1319, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 341 + 2 :=
  ⟨47, 1319, prime_47, prime_1319, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 342 + 2 :=
  ⟨3, 1367, prime_3, prime_1367, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 343 + 2 :=
  ⟨7, 1367, prime_7, prime_1367, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 344 + 2 :=
  ⟨11, 1367, prime_11, prime_1367, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 345 + 2 :=
  ⟨79, 1303, prime_79, prime_1303, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 346 + 2 :=
  ⟨19, 1367, prime_19, prime_1367, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 347 + 2 :=
  ⟨23, 1367, prime_23, prime_1367, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 348 + 2 :=
  ⟨67, 1327, prime_67, prime_1327, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 349 + 2 :=
  ⟨31, 1367, prime_31, prime_1367, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 350 + 2 :=
  ⟨3, 1399, prime_3, prime_1399, by decide, by decide, by decide⟩
private theorem exists_351 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 351 + 2 :=
  ⟨7, 1399, prime_7, prime_1399, by decide, by decide, by decide⟩
private theorem exists_352 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 352 + 2 :=
  ⟨11, 1399, prime_11, prime_1399, by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 353 + 2 :=
  ⟨47, 1367, prime_47, prime_1367, by decide, by decide, by decide⟩
private theorem exists_354 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 354 + 2 :=
  ⟨19, 1399, prime_19, prime_1399, by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 355 + 2 :=
  ⟨23, 1399, prime_23, prime_1399, by decide, by decide, by decide⟩
private theorem exists_356 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 356 + 2 :=
  ⟨3, 1423, prime_3, prime_1423, by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 357 + 2 :=
  ⟨3, 1427, prime_3, prime_1427, by decide, by decide, by decide⟩
private theorem exists_358 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 358 + 2 :=
  ⟨7, 1427, prime_7, prime_1427, by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 359 + 2 :=
  ⟨11, 1427, prime_11, prime_1427, by decide, by decide, by decide⟩
private theorem exists_360 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 360 + 2 :=
  ⟨3, 1439, prime_3, prime_1439, by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 361 + 2 :=
  ⟨7, 1439, prime_7, prime_1439, by decide, by decide, by decide⟩
private theorem exists_362 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 362 + 2 :=
  ⟨3, 1447, prime_3, prime_1447, by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 363 + 2 :=
  ⟨3, 1451, prime_3, prime_1451, by decide, by decide, by decide⟩
private theorem exists_364 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 364 + 2 :=
  ⟨7, 1451, prime_7, prime_1451, by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 365 + 2 :=
  ⟨3, 1459, prime_3, prime_1459, by decide, by decide, by decide⟩
private theorem exists_366 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 366 + 2 :=
  ⟨7, 1459, prime_7, prime_1459, by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 367 + 2 :=
  ⟨11, 1459, prime_11, prime_1459, by decide, by decide, by decide⟩
private theorem exists_368 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 368 + 2 :=
  ⟨3, 1471, prime_3, prime_1471, by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 369 + 2 :=
  ⟨7, 1471, prime_7, prime_1471, by decide, by decide, by decide⟩
private theorem exists_370 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 370 + 2 :=
  ⟨11, 1471, prime_11, prime_1471, by decide, by decide, by decide⟩
private theorem exists_371 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 371 + 2 :=
  ⟨3, 1483, prime_3, prime_1483, by decide, by decide, by decide⟩
private theorem exists_372 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 372 + 2 :=
  ⟨3, 1487, prime_3, prime_1487, by decide, by decide, by decide⟩
private theorem exists_373 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 373 + 2 :=
  ⟨7, 1487, prime_7, prime_1487, by decide, by decide, by decide⟩
private theorem exists_374 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 374 + 2 :=
  ⟨11, 1487, prime_11, prime_1487, by decide, by decide, by decide⟩
private theorem exists_375 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 375 + 2 :=
  ⟨3, 1499, prime_3, prime_1499, by decide, by decide, by decide⟩
private theorem exists_376 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 376 + 2 :=
  ⟨7, 1499, prime_7, prime_1499, by decide, by decide, by decide⟩
private theorem exists_377 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 377 + 2 :=
  ⟨11, 1499, prime_11, prime_1499, by decide, by decide, by decide⟩
private theorem exists_378 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 378 + 2 :=
  ⟨3, 1511, prime_3, prime_1511, by decide, by decide, by decide⟩
private theorem exists_379 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 379 + 2 :=
  ⟨7, 1511, prime_7, prime_1511, by decide, by decide, by decide⟩
private theorem exists_380 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 380 + 2 :=
  ⟨11, 1511, prime_11, prime_1511, by decide, by decide, by decide⟩
private theorem exists_381 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 381 + 2 :=
  ⟨3, 1523, prime_3, prime_1523, by decide, by decide, by decide⟩
private theorem exists_382 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 382 + 2 :=
  ⟨7, 1523, prime_7, prime_1523, by decide, by decide, by decide⟩
private theorem exists_383 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 383 + 2 :=
  ⟨3, 1531, prime_3, prime_1531, by decide, by decide, by decide⟩
private theorem exists_384 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 384 + 2 :=
  ⟨7, 1531, prime_7, prime_1531, by decide, by decide, by decide⟩
private theorem exists_385 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 385 + 2 :=
  ⟨11, 1531, prime_11, prime_1531, by decide, by decide, by decide⟩
private theorem exists_386 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 386 + 2 :=
  ⟨3, 1543, prime_3, prime_1543, by decide, by decide, by decide⟩
private theorem exists_387 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 387 + 2 :=
  ⟨7, 1543, prime_7, prime_1543, by decide, by decide, by decide⟩
private theorem exists_388 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 388 + 2 :=
  ⟨11, 1543, prime_11, prime_1543, by decide, by decide, by decide⟩
private theorem exists_389 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 389 + 2 :=
  ⟨47, 1511, prime_47, prime_1511, by decide, by decide, by decide⟩
private theorem exists_390 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 390 + 2 :=
  ⟨3, 1559, prime_3, prime_1559, by decide, by decide, by decide⟩
private theorem exists_391 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 391 + 2 :=
  ⟨7, 1559, prime_7, prime_1559, by decide, by decide, by decide⟩
private theorem exists_392 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 392 + 2 :=
  ⟨3, 1567, prime_3, prime_1567, by decide, by decide, by decide⟩
private theorem exists_393 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 393 + 2 :=
  ⟨3, 1571, prime_3, prime_1571, by decide, by decide, by decide⟩
private theorem exists_394 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 394 + 2 :=
  ⟨7, 1571, prime_7, prime_1571, by decide, by decide, by decide⟩
private theorem exists_395 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 395 + 2 :=
  ⟨3, 1579, prime_3, prime_1579, by decide, by decide, by decide⟩
private theorem exists_396 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 396 + 2 :=
  ⟨3, 1583, prime_3, prime_1583, by decide, by decide, by decide⟩
private theorem exists_397 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 397 + 2 :=
  ⟨7, 1583, prime_7, prime_1583, by decide, by decide, by decide⟩
private theorem exists_398 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 398 + 2 :=
  ⟨11, 1583, prime_11, prime_1583, by decide, by decide, by decide⟩
private theorem exists_399 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 399 + 2 :=
  ⟨19, 1579, prime_19, prime_1579, by decide, by decide, by decide⟩
private theorem exists_400 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 400 + 2 :=
  ⟨19, 1583, prime_19, prime_1583, by decide, by decide, by decide⟩
private theorem exists_401 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 401 + 2 :=
  ⟨23, 1583, prime_23, prime_1583, by decide, by decide, by decide⟩
private theorem exists_402 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 402 + 2 :=
  ⟨3, 1607, prime_3, prime_1607, by decide, by decide, by decide⟩
private theorem exists_403 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 403 + 2 :=
  ⟨7, 1607, prime_7, prime_1607, by decide, by decide, by decide⟩
private theorem exists_404 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 404 + 2 :=
  ⟨11, 1607, prime_11, prime_1607, by decide, by decide, by decide⟩
private theorem exists_405 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 405 + 2 :=
  ⟨3, 1619, prime_3, prime_1619, by decide, by decide, by decide⟩
private theorem exists_406 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 406 + 2 :=
  ⟨7, 1619, prime_7, prime_1619, by decide, by decide, by decide⟩
private theorem exists_407 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 407 + 2 :=
  ⟨3, 1627, prime_3, prime_1627, by decide, by decide, by decide⟩
private theorem exists_408 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 408 + 2 :=
  ⟨7, 1627, prime_7, prime_1627, by decide, by decide, by decide⟩
private theorem exists_409 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 409 + 2 :=
  ⟨11, 1627, prime_11, prime_1627, by decide, by decide, by decide⟩
private theorem exists_410 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 410 + 2 :=
  ⟨23, 1619, prime_23, prime_1619, by decide, by decide, by decide⟩
private theorem exists_411 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 411 + 2 :=
  ⟨19, 1627, prime_19, prime_1627, by decide, by decide, by decide⟩
private theorem exists_412 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 412 + 2 :=
  ⟨23, 1627, prime_23, prime_1627, by decide, by decide, by decide⟩
private theorem exists_413 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 413 + 2 :=
  ⟨47, 1607, prime_47, prime_1607, by decide, by decide, by decide⟩
private theorem exists_414 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 414 + 2 :=
  ⟨31, 1627, prime_31, prime_1627, by decide, by decide, by decide⟩
private theorem exists_415 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 415 + 2 :=
  ⟨43, 1619, prime_43, prime_1619, by decide, by decide, by decide⟩
private theorem exists_416 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 416 + 2 :=
  ⟨3, 1663, prime_3, prime_1663, by decide, by decide, by decide⟩
private theorem exists_417 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 417 + 2 :=
  ⟨3, 1667, prime_3, prime_1667, by decide, by decide, by decide⟩
private theorem exists_418 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 418 + 2 :=
  ⟨7, 1667, prime_7, prime_1667, by decide, by decide, by decide⟩
private theorem exists_419 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 419 + 2 :=
  ⟨11, 1667, prime_11, prime_1667, by decide, by decide, by decide⟩
private theorem exists_420 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 420 + 2 :=
  ⟨19, 1663, prime_19, prime_1663, by decide, by decide, by decide⟩
private theorem exists_421 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 421 + 2 :=
  ⟨19, 1667, prime_19, prime_1667, by decide, by decide, by decide⟩
private theorem exists_422 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 422 + 2 :=
  ⟨23, 1667, prime_23, prime_1667, by decide, by decide, by decide⟩
private theorem exists_423 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 423 + 2 :=
  ⟨31, 1663, prime_31, prime_1663, by decide, by decide, by decide⟩
private theorem exists_424 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 424 + 2 :=
  ⟨31, 1667, prime_31, prime_1667, by decide, by decide, by decide⟩
private theorem exists_425 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 425 + 2 :=
  ⟨3, 1699, prime_3, prime_1699, by decide, by decide, by decide⟩
private theorem exists_426 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 426 + 2 :=
  ⟨7, 1699, prime_7, prime_1699, by decide, by decide, by decide⟩
private theorem exists_427 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 427 + 2 :=
  ⟨11, 1699, prime_11, prime_1699, by decide, by decide, by decide⟩
private theorem exists_428 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 428 + 2 :=
  ⟨47, 1667, prime_47, prime_1667, by decide, by decide, by decide⟩
private theorem exists_429 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 429 + 2 :=
  ⟨19, 1699, prime_19, prime_1699, by decide, by decide, by decide⟩
private theorem exists_430 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 430 + 2 :=
  ⟨23, 1699, prime_23, prime_1699, by decide, by decide, by decide⟩
private theorem exists_431 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 431 + 2 :=
  ⟨3, 1723, prime_3, prime_1723, by decide, by decide, by decide⟩
private theorem exists_432 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 432 + 2 :=
  ⟨7, 1723, prime_7, prime_1723, by decide, by decide, by decide⟩
private theorem exists_433 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 433 + 2 :=
  ⟨11, 1723, prime_11, prime_1723, by decide, by decide, by decide⟩
private theorem exists_434 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 434 + 2 :=
  ⟨71, 1667, prime_71, prime_1667, by decide, by decide, by decide⟩
private theorem exists_435 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 435 + 2 :=
  ⟨19, 1723, prime_19, prime_1723, by decide, by decide, by decide⟩
private theorem exists_436 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 436 + 2 :=
  ⟨23, 1723, prime_23, prime_1723, by decide, by decide, by decide⟩
private theorem exists_437 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 437 + 2 :=
  ⟨3, 1747, prime_3, prime_1747, by decide, by decide, by decide⟩
private theorem exists_438 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 438 + 2 :=
  ⟨7, 1747, prime_7, prime_1747, by decide, by decide, by decide⟩
private theorem exists_439 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 439 + 2 :=
  ⟨11, 1747, prime_11, prime_1747, by decide, by decide, by decide⟩
private theorem exists_440 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 440 + 2 :=
  ⟨3, 1759, prime_3, prime_1759, by decide, by decide, by decide⟩
private theorem exists_441 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 441 + 2 :=
  ⟨7, 1759, prime_7, prime_1759, by decide, by decide, by decide⟩
private theorem exists_442 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 442 + 2 :=
  ⟨11, 1759, prime_11, prime_1759, by decide, by decide, by decide⟩
private theorem exists_443 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 443 + 2 :=
  ⟨107, 1667, prime_107, prime_1667, by decide, by decide, by decide⟩
private theorem exists_444 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 444 + 2 :=
  ⟨19, 1759, prime_19, prime_1759, by decide, by decide, by decide⟩
private theorem exists_445 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 445 + 2 :=
  ⟨23, 1759, prime_23, prime_1759, by decide, by decide, by decide⟩
private theorem exists_446 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 446 + 2 :=
  ⟨3, 1783, prime_3, prime_1783, by decide, by decide, by decide⟩
private theorem exists_447 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 447 + 2 :=
  ⟨3, 1787, prime_3, prime_1787, by decide, by decide, by decide⟩
private theorem exists_448 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 448 + 2 :=
  ⟨7, 1787, prime_7, prime_1787, by decide, by decide, by decide⟩
private theorem exists_449 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 449 + 2 :=
  ⟨11, 1787, prime_11, prime_1787, by decide, by decide, by decide⟩
private theorem exists_450 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * 450 + 2 :=
  ⟨19, 1783, prime_19, prime_1783, by decide, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a156642_R1.H2 := by
  intro h1 h2 n hn _hn1
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a156642_R1_H2_R1
