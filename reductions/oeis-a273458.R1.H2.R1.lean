import OMAReductions.R_oeis_a273458_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of four integer squares with the stated
  ordering and a cubic linear form. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a273458_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (301 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (2 : ℤ), (8 : ℤ), (13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_302 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (302 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (0 : ℤ), (5 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_303 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (303 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (1 : ℤ), (5 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_304 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (304 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (6 : ℤ), (-6 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_305 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (305 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (4 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_306 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (306 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (3 : ℤ), (8 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_307 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (307 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (8 : ℤ), (-9 : ℤ), (9 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_308 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (308 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (3 : ℤ), (7 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_309 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (309 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (7 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_310 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (310 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (1 : ℤ), (7 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_311 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (311 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (1 : ℤ), (6 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_312 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (312 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (0 : ℤ), (4 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_313 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (313 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (2 : ℤ), (7 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_314 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (314 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (1 : ℤ), (6 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_315 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (315 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (1 : ℤ), (5 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_316 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (316 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(13 : ℤ), (11 : ℤ), (1 : ℤ), (5 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_317 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (317 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (0 : ℤ), (5 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_318 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (318 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (6 : ℤ), (-7 : ℤ), (13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_319 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (319 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (6 : ℤ), (9 : ℤ), (-11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_320 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (320 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(12 : ℤ), (4 : ℤ), (4 : ℤ), (-12 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_321 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (321 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (0 : ℤ), (4 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_322 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (322 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (5 : ℤ), (-8 : ℤ), (13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_323 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (323 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (1 : ℤ), (4 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_324 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (324 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (9 : ℤ), (-9 : ℤ), (9 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_325 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (325 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (1 : ℤ), (8 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_326 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (326 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (8 : ℤ), (9 : ℤ), (-10 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_327 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (327 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (2 : ℤ), (7 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_328 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (328 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (2 : ℤ), (8 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_329 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (329 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (1 : ℤ), (6 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_330 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (330 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (6 : ℤ), (-7 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_331 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (331 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (1 : ℤ), (5 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_332 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (332 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (7 : ℤ), (9 : ℤ), (-11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_333 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (333 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (3 : ℤ), (8 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_334 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (334 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (4 : ℤ), (7 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_335 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (335 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (2 : ℤ), (5 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_336 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (336 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (2 : ℤ), (6 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_337 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (337 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (1 : ℤ), (4 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_338 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (338 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (7 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_339 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (339 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (0 : ℤ), (5 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_340 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (340 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (7 : ℤ), (-7 : ℤ), (11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_341 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (341 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (0 : ℤ), (4 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_342 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (342 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (0 : ℤ), (6 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_343 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (343 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (9 : ℤ), (-9 : ℤ), (10 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_344 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (344 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (0 : ℤ), (10 : ℤ), (-12 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_345 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (345 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (2 : ℤ), (6 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_346 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (346 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (0 : ℤ), (9 : ℤ), (-12 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_347 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (347 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (0 : ℤ), (3 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_348 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (348 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (7 : ℤ), (-7 : ℤ), (13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_349 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (349 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (2 : ℤ), (5 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_350 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (350 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (3 : ℤ), (8 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_351 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (351 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (1 : ℤ), (5 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_352 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (352 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(12 : ℤ), (0 : ℤ), (8 : ℤ), (-12 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_353 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (353 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (8 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_354 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (354 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (1 : ℤ), (8 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_355 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (355 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (1 : ℤ), (4 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_356 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (356 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (1 : ℤ), (7 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_357 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (357 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (2 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_358 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (358 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (7 : ℤ), (-7 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_359 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (359 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (3 : ℤ), (5 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_360 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (360 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (6 : ℤ), (-8 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_361 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (361 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (0 : ℤ), (6 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_362 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (362 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (1 : ℤ), (6 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_363 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (363 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (3 : ℤ), (7 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_364 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (364 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (5 : ℤ), (7 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_365 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (365 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (0 : ℤ), (4 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_366 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (366 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (8 : ℤ), (9 : ℤ), (-11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_367 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (367 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (2 : ℤ), (5 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_368 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (368 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(18 : ℤ), (2 : ℤ), (-2 : ℤ), (-6 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_369 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (369 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (0 : ℤ), (3 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_370 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (370 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (8 : ℤ), (8 : ℤ), (-11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_371 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (371 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (0 : ℤ), (1 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_372 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (372 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (7 : ℤ), (-7 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_373 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (373 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (2 : ℤ), (4 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_374 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (374 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (2 : ℤ), (8 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_375 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (375 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (1 : ℤ), (5 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_376 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (376 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (4 : ℤ), (8 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_377 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (377 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (1 : ℤ), (4 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_378 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (378 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (2 : ℤ), (7 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_379 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (379 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (1 : ℤ), (1 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_380 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (380 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(13 : ℤ), (3 : ℤ), (9 : ℤ), (-11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_381 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (381 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (3 : ℤ), (4 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_382 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (382 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (7 : ℤ), (-8 : ℤ), (13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_383 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (383 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (1 : ℤ), (3 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_384 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (384 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (8 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_385 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (385 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (4 : ℤ), (7 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_386 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (386 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (0 : ℤ), (7 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_387 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (387 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (3 : ℤ), (5 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_388 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (388 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(13 : ℤ), (5 : ℤ), (5 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_389 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (389 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (2 : ℤ), (5 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_390 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (390 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (7 : ℤ), (-8 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_391 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (391 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (2 : ℤ), (9 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_392 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (392 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (0 : ℤ), (6 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_393 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (393 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(4 : ℤ), (0 : ℤ), (4 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_394 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (394 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (6 : ℤ), (-9 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_395 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (395 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (0 : ℤ), (3 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_396 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (396 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (3 : ℤ), (9 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_397 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (397 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (2 : ℤ), (2 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_398 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (398 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (3 : ℤ), (8 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_399 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (399 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (5 : ℤ), (7 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_400 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (400 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (10 : ℤ), (-10 : ℤ), (10 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_401 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (401 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (0 : ℤ), (2 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_402 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (402 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (7 : ℤ), (-8 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_403 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (403 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (1 : ℤ), (4 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_404 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (404 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (3 : ℤ), (7 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_405 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (405 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (3 : ℤ), (6 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_406 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (406 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (1 : ℤ), (7 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_407 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (407 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (1 : ℤ), (3 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_408 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (408 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (8 : ℤ), (10 : ℤ), (-12 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_409 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (409 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (5 : ℤ), (8 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_410 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (410 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (8 : ℤ), (9 : ℤ), (-12 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_411 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (411 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (0 : ℤ), (1 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_412 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (412 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (1 : ℤ), (11 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_413 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (413 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (3 : ℤ), (4 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_414 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (414 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (1 : ℤ), (6 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_415 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (415 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (2 : ℤ), (5 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_416 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (416 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(12 : ℤ), (0 : ℤ), (4 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_417 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (417 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (2 : ℤ), (4 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_418 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (418 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (7 : ℤ), (10 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_419 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (419 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (1 : ℤ), (9 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_420 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (420 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (7 : ℤ), (-9 : ℤ), (13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_421 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (421 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (1 : ℤ), (8 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨1, by decide⟩⟩
private theorem exists_422 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (422 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (2 : ℤ), (9 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_423 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (423 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (2 : ℤ), (3 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_424 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (424 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (2 : ℤ), (8 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_425 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (425 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(4 : ℤ), (0 : ℤ), (3 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_426 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (426 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (7 : ℤ), (-9 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_427 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (427 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (1 : ℤ), (1 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_428 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (428 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(13 : ℤ), (3 : ℤ), (5 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_429 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (429 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (0 : ℤ), (2 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_430 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (430 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (2 : ℤ), (7 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_431 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (431 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (3 : ℤ), (5 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_432 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (432 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (6 : ℤ), (-10 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_433 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (433 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(4 : ℤ), (1 : ℤ), (4 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_434 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (434 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (0 : ℤ), (8 : ℤ), (-17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_435 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (435 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (1 : ℤ), (3 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_436 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (436 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (7 : ℤ), (-9 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_437 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (437 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (0 : ℤ), (1 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_438 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (438 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (0 : ℤ), (7 : ℤ), (-17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_439 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (439 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (5 : ℤ), (5 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_440 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (440 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(12 : ℤ), (0 : ℤ), (10 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_441 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (441 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (1 : ℤ), (2 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_442 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (442 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (10 : ℤ), (10 : ℤ), (-11 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_443 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (443 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (3 : ℤ), (3 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_444 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (444 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(15 : ℤ), (1 : ℤ), (7 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_445 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (445 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(5 : ℤ), (2 : ℤ), (4 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_446 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (446 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (3 : ℤ), (9 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_447 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (447 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (5 : ℤ), (7 : ℤ), (18 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_448 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (448 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (8 : ℤ), (-8 : ℤ), (16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_449 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (449 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(6 : ℤ), (2 : ℤ), (3 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_450 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (450 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (5 : ℤ), (10 : ℤ), (-15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
      |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
      |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a273458_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a273458_R1_H2_R1

