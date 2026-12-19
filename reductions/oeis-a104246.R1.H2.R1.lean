import OMAReductions.R_oeis_a104246_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is an explicit sum of five tetrahedral numbers
  k (k + 1) (k + 2) / 6. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a104246_R1_H2_R1

private theorem exists_301 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 301 := by
  refine ⟨(![0, 1, 2, 3, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_302 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 302 := by
  refine ⟨(![1, 1, 2, 3, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_303 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 303 := by
  refine ⟨(![2, 2, 3, 8, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_304 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 304 := by
  refine ⟨(![0, 0, 0, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_305 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 305 := by
  refine ⟨(![0, 0, 1, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_306 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 306 := by
  refine ⟨(![0, 0, 0, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_307 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 307 := by
  refine ⟨(![0, 0, 1, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_308 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 308 := by
  refine ⟨(![0, 0, 2, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_309 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 309 := by
  refine ⟨(![0, 1, 2, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_310 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 310 := by
  refine ⟨(![0, 0, 2, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_311 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 311 := by
  refine ⟨(![0, 0, 5, 6, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_312 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 312 := by
  refine ⟨(![0, 1, 5, 6, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_313 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 313 := by
  refine ⟨(![1, 1, 5, 6, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_314 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 314 := by
  refine ⟨(![0, 0, 3, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_315 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 315 := by
  refine ⟨(![0, 1, 3, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_316 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 316 := by
  refine ⟨(![0, 0, 3, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_317 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 317 := by
  refine ⟨(![0, 1, 3, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_318 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 318 := by
  refine ⟨(![0, 2, 3, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_319 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 319 := by
  refine ⟨(![0, 5, 5, 7, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_320 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 320 := by
  refine ⟨(![0, 0, 5, 8, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_321 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 321 := by
  refine ⟨(![0, 0, 0, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_322 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 322 := by
  refine ⟨(![0, 0, 1, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_323 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 323 := by
  refine ⟨(![0, 1, 1, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_324 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 324 := by
  refine ⟨(![0, 0, 4, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_325 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 325 := by
  refine ⟨(![0, 0, 2, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_326 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 326 := by
  refine ⟨(![0, 0, 4, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_327 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 327 := by
  refine ⟨(![0, 1, 4, 4, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_328 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 328 := by
  refine ⟨(![0, 2, 4, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_329 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 329 := by
  refine ⟨(![0, 2, 2, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_330 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 330 := by
  refine ⟨(![0, 0, 0, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_331 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 331 := by
  refine ⟨(![0, 0, 1, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_332 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 332 := by
  refine ⟨(![0, 0, 6, 6, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_333 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 333 := by
  refine ⟨(![0, 0, 7, 7, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_334 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 334 := by
  refine ⟨(![0, 0, 2, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_335 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 335 := by
  refine ⟨(![0, 1, 2, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_336 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 336 := by
  refine ⟨(![0, 2, 6, 6, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_337 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 337 := by
  refine ⟨(![0, 2, 7, 7, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_338 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 338 := by
  refine ⟨(![0, 2, 2, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_339 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 339 := by
  refine ⟨(![0, 0, 5, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_340 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 340 := by
  refine ⟨(![0, 0, 0, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_341 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 341 := by
  refine ⟨(![0, 0, 1, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_342 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 342 := by
  refine ⟨(![0, 0, 0, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_343 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 343 := by
  refine ⟨(![0, 0, 1, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_344 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 344 := by
  refine ⟨(![0, 0, 2, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_345 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 345 := by
  refine ⟨(![0, 1, 2, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_346 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 346 := by
  refine ⟨(![0, 0, 2, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_347 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 347 := by
  refine ⟨(![0, 1, 2, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_348 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 348 := by
  refine ⟨(![0, 2, 2, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_349 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 349 := by
  refine ⟨(![0, 3, 5, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_350 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 350 := by
  refine ⟨(![0, 0, 3, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_351 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 351 := by
  refine ⟨(![0, 1, 3, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_352 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 352 := by
  refine ⟨(![0, 0, 3, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_353 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 353 := by
  refine ⟨(![0, 1, 3, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_354 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 354 := by
  refine ⟨(![0, 2, 3, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_355 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 355 := by
  refine ⟨(![0, 5, 5, 8, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_356 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 356 := by
  refine ⟨(![0, 0, 5, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_357 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 357 := by
  refine ⟨(![0, 1, 5, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_358 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 358 := by
  refine ⟨(![1, 1, 5, 5, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_359 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 359 := by
  refine ⟨(![0, 4, 5, 7, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_360 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 360 := by
  refine ⟨(![0, 0, 4, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_361 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 361 := by
  refine ⟨(![0, 1, 4, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_362 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 362 := by
  refine ⟨(![0, 0, 4, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_363 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 363 := by
  refine ⟨(![0, 1, 4, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_364 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 364 := by
  refine ⟨(![0, 0, 0, 0, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_365 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 365 := by
  refine ⟨(![0, 0, 0, 1, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_366 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 366 := by
  refine ⟨(![0, 0, 1, 1, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_367 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 367 := by
  refine ⟨(![0, 1, 1, 1, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_368 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 368 := by
  refine ⟨(![0, 0, 0, 2, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_369 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 369 := by
  refine ⟨(![0, 0, 1, 2, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_370 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 370 := by
  refine ⟨(![0, 0, 0, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_371 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 371 := by
  refine ⟨(![0, 0, 1, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_372 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 372 := by
  refine ⟨(![0, 0, 2, 2, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_373 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 373 := by
  refine ⟨(![0, 1, 2, 2, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_374 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 374 := by
  refine ⟨(![0, 0, 0, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_375 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 375 := by
  refine ⟨(![0, 0, 1, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_376 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 376 := by
  refine ⟨(![0, 1, 1, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_377 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 377 := by
  refine ⟨(![0, 0, 5, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_378 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 378 := by
  refine ⟨(![0, 0, 2, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_379 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 379 := by
  refine ⟨(![0, 1, 2, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_380 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 380 := by
  refine ⟨(![0, 0, 3, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_381 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 381 := by
  refine ⟨(![0, 1, 3, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_382 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 382 := by
  refine ⟨(![0, 2, 2, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_383 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 383 := by
  refine ⟨(![1, 2, 2, 3, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_384 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 384 := by
  refine ⟨(![0, 0, 0, 4, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_385 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 385 := by
  refine ⟨(![0, 0, 0, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_386 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 386 := by
  refine ⟨(![0, 0, 1, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_387 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 387 := by
  refine ⟨(![0, 1, 1, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_388 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 388 := by
  refine ⟨(![0, 0, 2, 4, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_389 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 389 := by
  refine ⟨(![0, 0, 2, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_390 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 390 := by
  refine ⟨(![0, 0, 4, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_391 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 391 := by
  refine ⟨(![0, 1, 4, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_392 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 392 := by
  refine ⟨(![0, 2, 2, 4, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_393 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 393 := by
  refine ⟨(![0, 2, 2, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_394 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 394 := by
  refine ⟨(![0, 0, 3, 4, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_395 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 395 := by
  refine ⟨(![0, 0, 3, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_396 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 396 := by
  refine ⟨(![0, 0, 6, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_397 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 397 := by
  refine ⟨(![0, 1, 6, 8, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_398 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 398 := by
  refine ⟨(![0, 0, 6, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_399 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 399 := by
  refine ⟨(![0, 0, 0, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_400 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 400 := by
  refine ⟨(![0, 0, 1, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_401 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 401 := by
  refine ⟨(![0, 1, 1, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_402 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 402 := by
  refine ⟨(![0, 2, 6, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_403 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 403 := by
  refine ⟨(![0, 0, 2, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_404 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 404 := by
  refine ⟨(![0, 0, 4, 4, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_405 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 405 := by
  refine ⟨(![0, 0, 4, 9, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_406 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 406 := by
  refine ⟨(![0, 0, 0, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_407 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 407 := by
  refine ⟨(![0, 0, 1, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_408 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 408 := by
  refine ⟨(![0, 1, 1, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_409 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 409 := by
  refine ⟨(![0, 0, 3, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_410 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 410 := by
  refine ⟨(![0, 0, 2, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_411 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 411 := by
  refine ⟨(![0, 1, 2, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_412 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 412 := by
  refine ⟨(![0, 5, 5, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_413 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 413 := by
  refine ⟨(![0, 2, 3, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_414 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 414 := by
  refine ⟨(![0, 0, 7, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_415 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 415 := by
  refine ⟨(![0, 1, 7, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_416 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 416 := by
  refine ⟨(![0, 0, 3, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_417 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 417 := by
  refine ⟨(![0, 1, 3, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_418 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 418 := by
  refine ⟨(![0, 2, 7, 9, 9] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_419 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 419 := by
  refine ⟨(![0, 0, 4, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_420 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 420 := by
  refine ⟨(![0, 0, 0, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_421 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 421 := by
  refine ⟨(![0, 0, 1, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_422 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 422 := by
  refine ⟨(![0, 1, 1, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_423 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 423 := by
  refine ⟨(![0, 2, 4, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_424 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 424 := by
  refine ⟨(![0, 0, 2, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_425 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 425 := by
  refine ⟨(![0, 1, 2, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_426 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 426 := by
  refine ⟨(![0, 0, 4, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_427 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 427 := by
  refine ⟨(![0, 1, 4, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_428 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 428 := by
  refine ⟨(![0, 2, 2, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_429 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 429 := by
  refine ⟨(![0, 3, 4, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_430 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 430 := by
  refine ⟨(![0, 0, 3, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_431 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 431 := by
  refine ⟨(![0, 1, 3, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_432 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 432 := by
  refine ⟨(![1, 1, 3, 6, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_433 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 433 := by
  refine ⟨(![0, 5, 6, 6, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_434 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 434 := by
  refine ⟨(![0, 0, 5, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_435 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 435 := by
  refine ⟨(![0, 1, 5, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_436 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 436 := by
  refine ⟨(![0, 3, 4, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_437 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 437 := by
  refine ⟨(![1, 3, 4, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_438 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 438 := by
  refine ⟨(![0, 2, 5, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_439 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 439 := by
  refine ⟨(![0, 4, 4, 5, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_440 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 440 := by
  refine ⟨(![0, 0, 0, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_441 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 441 := by
  refine ⟨(![0, 0, 1, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_442 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 442 := by
  refine ⟨(![0, 1, 1, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_443 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 443 := by
  refine ⟨(![1, 1, 1, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_444 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 444 := by
  refine ⟨(![0, 0, 2, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_445 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 445 := by
  refine ⟨(![0, 1, 2, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_446 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 446 := by
  refine ⟨(![0, 4, 4, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_447 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 447 := by
  refine ⟨(![1, 4, 4, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_448 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 448 := by
  refine ⟨(![0, 0, 0, 7, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_449 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 449 := by
  refine ⟨(![0, 0, 1, 7, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_450 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 450 := by
  refine ⟨(![0, 0, 3, 10, 10] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 ≤ n →
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 ≤ n →
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a104246_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hn1
  · exact h1 n hn h hn1

end OMA.R_oeis_a104246_R1_H2_R1
