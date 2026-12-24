import OMAReductions.R_oeis_a254687_R1_H1_R1

/-! Prime offsets at centers divisible by six in https://oeis.org/A254687. -/
-- Credit: @kimihiro64

namespace OMA.R_oeis_a254687_R1_H1_R1_H1_R1

private def row (m j : ℕ) : Prop :=
  6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime

private instance (m j : ℕ) : Decidable (row m j) := by unfold row; infer_instance

private def checked (b : ℕ) : List ℕ → Bool
  | [] => true
  | j :: js => decide (row b j) && checked (b+1) js

private theorem fromBlock (m b : ℕ) (rs : List ℕ) (hl : b ≤ m)
    (hh : m < b + rs.length) (ok : checked b rs = true) :
    ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧
      (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  induction rs generalizing b with
  | nil => simp at hh; omega
  | cons j js ih =>
    simp only [List.length_cons] at hh
    change (decide (row b j) && checked (b+1) js) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases eq : m = b
    · subst m
      exact ⟨j, by omega, ok.1⟩
    · exact ih (b+1) (by omega) (by omega) ok.2

set_option maxRecDepth 16384 in
private theorem block28 (m : ℕ) (hl : 28 ≤ m) (hh : m ≤ 43) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 28 [5, 1, 5, 1, 3, 5, 1, 3, 19, 8, 8, 1, 15, 29, 3, 3] hl (by change m < 44; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block44 (m : ℕ) (hl : 44 ≤ m) (hh : m ≤ 59) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 44 [1, 1, 1, 5, 3, 6, 1, 19, 3, 8, 1, 3, 16, 5, 5, 31] hl (by change m < 60; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block60 (m : ℕ) (hl : 60 ≤ m) (hh : m ≤ 75) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 60 [1, 1, 15, 3, 6, 1, 6, 3, 8, 26, 3, 1, 5, 3, 9, 1] hl (by change m < 76; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block76 (m : ℕ) (hl : 76 ≤ m) (hh : m ≤ 91) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 76 [1, 13, 3, 26, 3, 6, 5, 8, 6, 5, 1, 3, 3, 29, 5, 9] hl (by change m < 92; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block92 (m : ℕ) (hl : 92 ≤ m) (hh : m ≤ 107) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 92 [8, 8, 1, 1, 9, 3, 3, 1, 1, 1, 3, 9, 1, 5, 6, 8] hl (by change m < 108; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block108 (m : ℕ) (hl : 108 ≤ m) (hh : m ≤ 123) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 108 [13, 1, 15, 1, 3, 5, 1, 6, 6, 8, 5, 6, 3, 1, 9, 3] hl (by change m < 124; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block124 (m : ℕ) (hl : 124 ≤ m) (hh : m ≤ 139) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 124 [29, 1, 9, 19, 15, 9, 1, 51, 3, 9, 1, 8, 1, 28, 5, 26] hl (by change m < 140; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block140 (m : ℕ) (hl : 140 ≤ m) (hh : m ≤ 155) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 140 [3, 1, 5, 3, 9, 1, 19, 9, 5, 16, 3, 31, 9, 13, 16, 15] hl (by change m < 156; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block156 (m : ℕ) (hl : 156 ≤ m) (hh : m ≤ 171) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 156 [9, 9, 3, 16, 1, 9, 3, 5, 1, 1, 9, 3, 5, 6, 8, 1] hl (by change m < 172; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block172 (m : ℕ) (hl : 172 ≤ m) (hh : m ≤ 187) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 172 [3, 9, 26, 3, 1, 5, 3, 9, 8, 6, 5, 19, 29, 1, 1, 5] hl (by change m < 188; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block188 (m : ℕ) (hl : 188 ≤ m) (hh : m ≤ 203) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 188 [29, 6, 5, 9, 8, 9, 19, 13, 19, 3, 15, 1, 6, 16, 3, 5] hl (by change m < 204; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block204 (m : ℕ) (hl : 204 ≤ m) (hh : m ≤ 219) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 204 [1, 1, 9, 8, 5, 6, 5, 6, 8, 3, 1, 1, 1, 3, 3, 1] hl (by change m < 220; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block220 (m : ℕ) (hl : 220 ≤ m) (hh : m ≤ 235) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 220 [23, 16, 8, 19, 6, 5, 16, 28, 13, 1, 3, 16, 5, 5, 29, 6] hl (by change m < 236; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block236 (m : ℕ) (hl : 236 ≤ m) (hh : m ≤ 251) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 236 [1, 8, 3, 19, 1, 1, 3, 5, 26, 3, 31, 8, 9, 9, 8, 31] hl (by change m < 252; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block252 (m : ℕ) (hl : 252 ≤ m) (hh : m ≤ 267) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 252 [3, 5, 16, 3, 36, 9, 8, 9, 1, 9, 8, 3, 26, 1, 16, 3] hl (by change m < 268; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block268 (m : ℕ) (hl : 268 ≤ m) (hh : m ≤ 283) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 268 [8, 1, 1, 19, 5, 3, 26, 8, 6, 13, 5, 19, 13, 19, 9, 13] hl (by change m < 284; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block284 (m : ℕ) (hl : 284 ≤ m) (hh : m ≤ 299) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 284 [6, 15, 1, 9, 3, 16, 1, 6, 5, 20, 16, 36, 9, 8, 13, 1] hl (by change m < 300; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block300 (m : ℕ) (hl : 300 ≤ m) (hh : m ≤ 315) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 300 [13, 31, 29, 33, 6, 20, 19, 3, 23, 1, 23, 59, 23, 9, 64, 45] hl (by change m < 316; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block316 (m : ℕ) (hl : 316 ≤ m) (hh : m ≤ 331) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 316 [31, 5, 20, 6, 5, 34, 3, 8, 9, 6, 9, 5, 3, 31, 1, 1] hl (by change m < 332; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block332 (m : ℕ) (hl : 332 ≤ m) (hh : m ≤ 347) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 332 [3, 3, 1, 1, 6, 15, 9, 9, 15, 1, 13, 5, 19, 15, 1, 9] hl (by change m < 348; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block348 (m : ℕ) (hl : 348 ≤ m) (hh : m ≤ 363) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 348 [8, 31, 5, 1, 5, 3, 6, 5, 1, 13, 20, 19, 3, 6, 5, 15] hl (by change m < 364; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block364 (m : ℕ) (hl : 364 ≤ m) (hh : m ≤ 379) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 364 [9, 8, 9, 8, 13, 1, 15, 19, 3, 5, 1, 6, 19, 3, 19, 1] hl (by change m < 380; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block380 (m : ℕ) (hl : 380 ≤ m) (hh : m ≤ 395) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 380 [1, 31, 3, 15, 1, 6, 31, 8, 3, 6, 1, 6, 3, 3, 1, 3] hl (by change m < 396; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block396 (m : ℕ) (hl : 396 ≤ m) (hh : m ≤ 411) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 396 [51, 23, 8, 26, 26, 16, 9, 3, 19, 1, 6, 5, 9, 16, 13, 1] hl (by change m < 412; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block412 (m : ℕ) (hl : 412 ≤ m) (hh : m ≤ 427) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 412 [5, 13, 6, 5, 9, 9, 5, 6, 16, 31, 19, 13, 31, 1, 19, 5] hl (by change m < 428; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block428 (m : ℕ) (hl : 428 ≤ m) (hh : m ≤ 443) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 428 [15, 16, 6, 1, 19, 3, 9, 13, 29, 15, 3, 9, 1, 6, 3, 8] hl (by change m < 444; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block444 (m : ℕ) (hl : 444 ≤ m) (hh : m ≤ 459) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 444 [1, 1, 9, 8, 5, 6, 1, 1, 3, 5, 64, 3, 19, 8, 3, 16] hl (by change m < 460; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block460 (m : ℕ) (hl : 460 ≤ m) (hh : m ≤ 475) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 460 [1, 6, 3, 13, 1, 16, 1, 8, 13, 6, 5, 1, 9, 3, 1, 1] hl (by change m < 476; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block476 (m : ℕ) (hl : 476 ≤ m) (hh : m ≤ 491) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 476 [19, 29, 8, 16, 6, 29, 38, 3, 19, 1, 6, 13, 15, 6, 5, 1] hl (by change m < 492; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block492 (m : ℕ) (hl : 492 ≤ m) (hh : m ≤ 507) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 492 [8, 13, 1, 5, 31, 3, 5, 9, 6, 51, 8, 3, 9, 1, 36, 3] hl (by change m < 508; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block508 (m : ℕ) (hl : 508 ≤ m) (hh : m ≤ 523) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 508 [20, 9, 3, 9, 8, 23, 29, 13, 26, 3, 33, 19, 16, 6, 8, 8] hl (by change m < 524; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block524 (m : ℕ) (hl : 524 ≤ m) (hh : m ≤ 539) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 524 [29, 5, 19, 23, 8, 1, 15, 29, 28, 5, 19, 1, 16, 5, 15, 16] hl (by change m < 540; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block540 (m : ℕ) (hl : 540 ≤ m) (hh : m ≤ 555) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 540 [3, 9, 8, 8, 1, 8, 9, 5, 5, 6, 15, 1, 20, 19, 31, 5] hl (by change m < 556; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block556 (m : ℕ) (hl : 556 ≤ m) (hh : m ≤ 571) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 556 [1, 3, 35, 1, 5, 1, 28, 9, 29, 23, 6, 5, 8, 9, 8, 6] hl (by change m < 572; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block572 (m : ℕ) (hl : 572 ≤ m) (hh : m ≤ 587) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 572 [29, 5, 9, 13, 1, 8, 13, 36, 3, 16, 13, 5, 6, 3, 9, 19] hl (by change m < 588; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block588 (m : ℕ) (hl : 588 ≤ m) (hh : m ≤ 603) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 588 [13, 1, 1, 16, 3, 28, 1, 6, 6, 8, 8, 6, 1, 36, 3, 13] hl (by change m < 604; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block604 (m : ℕ) (hl : 604 ≤ m) (hh : m ≤ 619) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 604 [1, 1, 9, 8, 15, 6, 6, 1, 9, 3, 1, 3, 6, 5, 5, 9] hl (by change m < 620; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block620 (m : ℕ) (hl : 620 ≤ m) (hh : m ≤ 635) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 620 [3, 1, 19, 19, 31, 26, 6, 15, 29, 19, 31, 1, 5, 13, 59, 36] hl (by change m < 636; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block636 (m : ℕ) (hl : 636 ≤ m) (hh : m ≤ 651) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 636 [6, 9, 8, 9, 1, 29, 9, 33, 31, 1, 9, 8, 9, 36, 3, 31] hl (by change m < 652; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block652 (m : ℕ) (hl : 652 ≤ m) (hh : m ≤ 667) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 652 [5, 23, 1, 16, 1, 13, 3, 26, 16, 6, 8, 8, 6, 23, 1, 9] hl (by change m < 668; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block668 (m : ℕ) (hl : 668 ≤ m) (hh : m ≤ 683) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 668 [3, 1, 1, 29, 3, 3, 9, 8, 6, 8, 34, 9, 5, 1, 3, 13] hl (by change m < 684; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block684 (m : ℕ) (hl : 684 ≤ m) (hh : m ≤ 699) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 684 [9, 3, 6, 5, 8, 34, 15, 1, 13, 3, 6, 5, 16, 8, 5, 6] hl (by change m < 700; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block700 (m : ℕ) (hl : 700 ≤ m) (hh : m ≤ 715) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 700 [61, 26, 35, 13, 1, 16, 1, 5, 15, 51, 31, 1, 9, 3, 9, 1] hl (by change m < 716; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block716 (m : ℕ) (hl : 716 ≤ m) (hh : m ≤ 731) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 716 [36, 35, 3, 51, 6, 6, 15, 35, 34, 15, 1, 13, 13, 36, 23, 6] hl (by change m < 732; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block732 (m : ℕ) (hl : 732 ≤ m) (hh : m ≤ 747) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 732 [9, 8, 19, 6, 1, 23, 3, 34, 26, 6, 5, 8, 9, 8, 31, 5] hl (by change m < 748; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block748 (m : ℕ) (hl : 748 ≤ m) (hh : m ≤ 763) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 748 [5, 16, 1, 9, 8, 20, 19, 6, 9, 3, 9, 1, 6, 26, 8, 34] hl (by change m < 764; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block764 (m : ℕ) (hl : 764 ≤ m) (hh : m ≤ 767) : ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  exact fromBlock m 764 [6, 1, 31, 3] hl (by change m < 768; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

theorem bounded (m : ℕ) (hl : 28 ≤ m) (hh : m ≤ 767) :
    ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime := by
  rcases le_or_gt m 395 with hlo | hhi
  ·
    rcases le_or_gt m 203 with hlo | hhi
    ·
      rcases le_or_gt m 107 with hlo | hhi
      ·
        rcases le_or_gt m 59 with hlo | hhi
        ·
          rcases le_or_gt m 43 with hlo | hhi
          ·
            exact block28 m (by omega) (by omega)
          ·
            exact block44 m (by omega) (by omega)
        ·
          rcases le_or_gt m 75 with hlo | hhi
          ·
            exact block60 m (by omega) (by omega)
          ·
            rcases le_or_gt m 91 with hlo | hhi
            ·
              exact block76 m (by omega) (by omega)
            ·
              exact block92 m (by omega) (by omega)
      ·
        rcases le_or_gt m 155 with hlo | hhi
        ·
          rcases le_or_gt m 123 with hlo | hhi
          ·
            exact block108 m (by omega) (by omega)
          ·
            rcases le_or_gt m 139 with hlo | hhi
            ·
              exact block124 m (by omega) (by omega)
            ·
              exact block140 m (by omega) (by omega)
        ·
          rcases le_or_gt m 171 with hlo | hhi
          ·
            exact block156 m (by omega) (by omega)
          ·
            rcases le_or_gt m 187 with hlo | hhi
            ·
              exact block172 m (by omega) (by omega)
            ·
              exact block188 m (by omega) (by omega)
    ·
      rcases le_or_gt m 299 with hlo | hhi
      ·
        rcases le_or_gt m 251 with hlo | hhi
        ·
          rcases le_or_gt m 219 with hlo | hhi
          ·
            exact block204 m (by omega) (by omega)
          ·
            rcases le_or_gt m 235 with hlo | hhi
            ·
              exact block220 m (by omega) (by omega)
            ·
              exact block236 m (by omega) (by omega)
        ·
          rcases le_or_gt m 267 with hlo | hhi
          ·
            exact block252 m (by omega) (by omega)
          ·
            rcases le_or_gt m 283 with hlo | hhi
            ·
              exact block268 m (by omega) (by omega)
            ·
              exact block284 m (by omega) (by omega)
      ·
        rcases le_or_gt m 347 with hlo | hhi
        ·
          rcases le_or_gt m 315 with hlo | hhi
          ·
            exact block300 m (by omega) (by omega)
          ·
            rcases le_or_gt m 331 with hlo | hhi
            ·
              exact block316 m (by omega) (by omega)
            ·
              exact block332 m (by omega) (by omega)
        ·
          rcases le_or_gt m 363 with hlo | hhi
          ·
            exact block348 m (by omega) (by omega)
          ·
            rcases le_or_gt m 379 with hlo | hhi
            ·
              exact block364 m (by omega) (by omega)
            ·
              exact block380 m (by omega) (by omega)
  ·
    rcases le_or_gt m 587 with hlo | hhi
    ·
      rcases le_or_gt m 491 with hlo | hhi
      ·
        rcases le_or_gt m 443 with hlo | hhi
        ·
          rcases le_or_gt m 411 with hlo | hhi
          ·
            exact block396 m (by omega) (by omega)
          ·
            rcases le_or_gt m 427 with hlo | hhi
            ·
              exact block412 m (by omega) (by omega)
            ·
              exact block428 m (by omega) (by omega)
        ·
          rcases le_or_gt m 459 with hlo | hhi
          ·
            exact block444 m (by omega) (by omega)
          ·
            rcases le_or_gt m 475 with hlo | hhi
            ·
              exact block460 m (by omega) (by omega)
            ·
              exact block476 m (by omega) (by omega)
      ·
        rcases le_or_gt m 539 with hlo | hhi
        ·
          rcases le_or_gt m 507 with hlo | hhi
          ·
            exact block492 m (by omega) (by omega)
          ·
            rcases le_or_gt m 523 with hlo | hhi
            ·
              exact block508 m (by omega) (by omega)
            ·
              exact block524 m (by omega) (by omega)
        ·
          rcases le_or_gt m 555 with hlo | hhi
          ·
            exact block540 m (by omega) (by omega)
          ·
            rcases le_or_gt m 571 with hlo | hhi
            ·
              exact block556 m (by omega) (by omega)
            ·
              exact block572 m (by omega) (by omega)
    ·
      rcases le_or_gt m 683 with hlo | hhi
      ·
        rcases le_or_gt m 635 with hlo | hhi
        ·
          rcases le_or_gt m 603 with hlo | hhi
          ·
            exact block588 m (by omega) (by omega)
          ·
            rcases le_or_gt m 619 with hlo | hhi
            ·
              exact block604 m (by omega) (by omega)
            ·
              exact block620 m (by omega) (by omega)
        ·
          rcases le_or_gt m 651 with hlo | hhi
          ·
            exact block636 m (by omega) (by omega)
          ·
            rcases le_or_gt m 667 with hlo | hhi
            ·
              exact block652 m (by omega) (by omega)
            ·
              exact block668 m (by omega) (by omega)
      ·
        rcases le_or_gt m 731 with hlo | hhi
        ·
          rcases le_or_gt m 699 with hlo | hhi
          ·
            exact block684 m (by omega) (by omega)
          ·
            rcases le_or_gt m 715 with hlo | hhi
            ·
              exact block700 m (by omega) (by omega)
            ·
              exact block716 m (by omega) (by omega)
        ·
          rcases le_or_gt m 747 with hlo | hhi
          ·
            exact block732 m (by omega) (by omega)
          ·
            rcases le_or_gt m 763 with hlo | hhi
            ·
              exact block748 m (by omega) (by omega)
            ·
              exact block764 m (by omega) (by omega)

def H1 : Prop := ∀ m : ℕ, 767 < m → m % 2 = 0 →
  ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime

def H2 : Prop := ∀ m : ℕ, 767 < m → m % 2 ≠ 0 →
  ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < 6*m ∧ (6*m-(6*j+1)).Prime ∧ (6*m+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a254687_R1_H1_R1.H1 := by
  intro heven hodd n hn he hx h3
  change ∃ j : ℕ, 0 < 6*j+1 ∧ 6*j+1 < n ∧ (n-(6*j+1)).Prime ∧
    (n+(6*j+1)).Prime ∧ (2*(6*j+1)-1).Prime
  have ev : n % 2 = 0 := Nat.even_iff.mp he
  let m := n / 6
  have eq : n = 6*m := by omega
  have hlo : 28 ≤ m := by omega
  rw [eq]
  rcases le_or_gt m 767 with hb | hb
  · exact bounded m hlo hb
  · by_cases hm : m % 2 = 0
    · exact heven m hb hm
    · exact hodd m hb hm

end OMA.R_oeis_a254687_R1_H1_R1_H1_R1
