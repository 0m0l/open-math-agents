import OMAReductions.R_oeis_a104246_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is an explicit sum of five tetrahedral numbers
k (k + 1) (k + 2) / 6. The leftover is the same claim for every n > 470.
-/

namespace OMA.R_oeis_a104246_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 451 := by
  refine ⟨(![0, 0, 0, 9, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_452 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 452 := by
  refine ⟨(![0, 0, 1, 9, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_453 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 453 := by
  refine ⟨(![0, 1, 1, 9, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_454 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 454 := by
  refine ⟨(![0, 0, 7, 7, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_455 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 455 := by
  refine ⟨(![0, 0, 0, 0, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_456 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 456 := by
  refine ⟨(![0, 0, 0, 1, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_457 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 457 := by
  refine ⟨(![0, 0, 1, 1, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_458 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 458 := by
  refine ⟨(![0, 0, 3, 7, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_459 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 459 := by
  refine ⟨(![0, 0, 0, 2, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_460 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 460 := by
  refine ⟨(![0, 0, 1, 2, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_461 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 461 := by
  refine ⟨(![0, 0, 3, 9, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_462 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 462 := by
  refine ⟨(![0, 0, 6, 8, 11] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_463 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 463 := by
  refine ⟨(![0, 0, 2, 2, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_464 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 464 := by
  refine ⟨(![0, 1, 2, 2, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_465 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 465 := by
  refine ⟨(![0, 0, 0, 3, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_466 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 466 := by
  refine ⟨(![0, 0, 1, 3, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_467 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 467 := by
  refine ⟨(![0, 1, 1, 3, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_468 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 468 := by
  refine ⟨(![0, 0, 4, 7, 12] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_469 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 469 := by
  refine ⟨(![0, 0, 2, 3, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num
private theorem exists_470 :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = 470 := by
  refine ⟨(![0, 1, 2, 3, 13] : Fin 5 → ℕ), ?_⟩
  simp [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  try norm_num

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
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

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 → 1 ≤ n →
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 1 ≤ n →
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a104246_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h1n
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle h1n
  · exact h2 n (Nat.lt_of_not_ge hle) h1n

end OMA.R_oeis_a104246_R1_H2_R1_H2_R1
