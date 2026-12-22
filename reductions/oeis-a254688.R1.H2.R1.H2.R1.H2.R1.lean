import OMAReductions.R_oeis_a254688_R1_H2_R1_H2_R1

/-! Centered prime witnesses for https://oeis.org/A254688. -/
-- Credit: @kimihiro64

namespace OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1

private def row (n d : ℕ) : Prop :=
  0 < d ∧ d < n ∧ (n-d).Prime ∧ (n+d).Prime ∧ (2*d+1).Prime

private instance (n d : ℕ) : Decidable (row n d) := by unfold row; infer_instance

private def checked (b : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (row b d) && checked (b+1) ds

private theorem fromBlock (n b : ℕ) (rs : List ℕ) (hl : b ≤ n)
    (hh : n < b + rs.length) (ok : checked b rs = true) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (n-d).Prime ∧ (n+d).Prime ∧ (2*d+1).Prime := by
  induction rs generalizing b with
  | nil => simp at hh; omega
  | cons d ds ih =>
    simp only [List.length_cons] at hh
    change (decide (row b d) && checked (b+1) ds) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases eq : n = b
    · subst n
      exact ⟨d, ok.1⟩
    · exact ih (b+1) (by omega) (by omega) ok.2

set_option maxRecDepth 16384 in
private theorem block371 (m : ℕ) (hl : 371 ≤ m) (hh : m ≤ 386) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 371 [18, 89, 6, 15, 8, 3, 114, 5, 30, 21, 2, 15, 36, 5, 36, 3] hl (by change m < 387; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block387 (m : ℕ) (hl : 387 ≤ m) (hh : m ≤ 402) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 387 [14, 9, 30, 11, 18, 9, 26, 15, 6, 23, 90, 51, 2, 21, 18, 29] hl (by change m < 403; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block403 (m : ℕ) (hl : 403 ≤ m) (hh : m ≤ 418) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 403 [6, 15, 26, 33, 54, 11, 30, 9, 98, 75, 30, 5, 6, 15, 44, 21] hl (by change m < 419; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block419 (m : ℕ) (hl : 419 ≤ m) (hh : m ≤ 434) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 419 [30, 1, 198, 21, 26, 15, 6, 5, 6, 39, 20, 9, 30, 1, 54, 15] hl (by change m < 435; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block435 (m : ℕ) (hl : 435 ≤ m) (hh : m ≤ 450) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 435 [14, 3, 6, 5, 18, 9, 2, 21, 174, 5, 78, 3, 14, 9, 18, 11] hl (by change m < 451; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block451 (m : ℕ) (hl : 451 ≤ m) (hh : m ≤ 466) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 451 [120, 9, 14, 33, 6, 23, 90, 9, 2, 3, 18, 1, 114, 3, 2, 33] hl (by change m < 467; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block467 (m : ℕ) (hl : 467 ≤ m) (hh : m ≤ 482) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 467 [36, 11, 30, 9, 8, 15, 6, 35, 96, 15, 14, 21, 30, 23, 18, 21] hl (by change m < 483; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block483 (m : ℕ) (hl : 483 ≤ m) (hh : m ≤ 498) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 483 [20, 63, 6, 23, 54, 21, 2, 33, 30, 29, 6, 15, 8, 75, 6, 11] hl (by change m < 499; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block499 (m : ℕ) (hl : 499 ≤ m) (hh : m ≤ 514) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 499 [78, 9, 2, 39, 54, 5, 18, 3, 50, 69, 48, 11, 90, 9, 50, 105] hl (by change m < 515; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block515 (m : ℕ) (hl : 515 ≤ m) (hh : m ≤ 530) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 515 [6, 53, 30, 39, 98, 21, 78, 1, 90, 33, 68, 105, 36, 29, 90, 39] hl (by change m < 531; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block531 (m : ℕ) (hl : 531 ≤ m) (hh : m ≤ 546) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 531 [68, 9, 30, 35, 36, 33, 50, 39, 18, 53, 78, 21, 20, 3, 54, 23] hl (by change m < 547; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block547 (m : ℕ) (hl : 547 ≤ m) (hh : m ≤ 562) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 547 [114, 39, 8, 51, 48, 5, 54, 33, 8, 15, 36, 11, 18, 3, 98, 15] hl (by change m < 563; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block563 (m : ℕ) (hl : 563 ≤ m) (hh : m ≤ 578) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 563 [6, 23, 78, 3, 20, 105, 48, 1, 30, 15, 26, 3, 18, 245, 30, 9] hl (by change m < 579; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block579 (m : ℕ) (hl : 579 ≤ m) (hh : m ≤ 594) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 579 [8, 33, 18, 5, 36, 15, 8, 15, 30, 11, 18, 3, 50, 15, 6, 23] hl (by change m < 595; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block595 (m : ℕ) (hl : 595 ≤ m) (hh : m ≤ 610) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 595 [18, 3, 20, 21, 78, 1, 30, 15, 56, 3, 36, 35, 6, 9, 8, 3] hl (by change m < 611; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block611 (m : ℕ) (hl : 611 ≤ m) (hh : m ≤ 626) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 611 [48, 5, 6, 105, 2, 3, 30, 1, 120, 21, 20, 9, 30, 23, 6, 33] hl (by change m < 627; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block627 (m : ℕ) (hl : 627 ≤ m) (hh : m ≤ 642) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 627 [14, 15, 30, 11, 30, 15, 14, 135, 18, 5, 6, 21, 8, 21, 78, 1] hl (by change m < 643; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block643 (m : ℕ) (hl : 643 ≤ m) (hh : m ≤ 658) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 643 [30, 3, 2, 15, 6, 5, 78, 3, 8, 9, 6, 23, 36, 3, 26, 15] hl (by change m < 659; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block659 (m : ℕ) (hl : 659 ≤ m) (hh : m ≤ 674) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 659 [18, 1, 30, 15, 20, 63, 18, 35, 6, 9, 8, 39, 30, 11, 54, 153] hl (by change m < 675; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block675 (m : ℕ) (hl : 675 ≤ m) (hh : m ≤ 690) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 675 [2, 15, 120, 5, 48, 3, 20, 9, 36, 113, 54, 33, 14, 69, 30, 29] hl (by change m < 691; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block691 (m : ℕ) (hl : 691 ≤ m) (hh : m ≤ 706) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 691 [18, 9, 50, 33, 48, 5, 36, 21, 98, 9, 18, 41, 30, 105, 14, 33] hl (by change m < 707; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block707 (m : ℕ) (hl : 707 ≤ m) (hh : m ≤ 722) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 707 [54, 35, 18, 9, 50, 21, 30, 5, 54, 315, 26, 9, 78, 89, 30, 21] hl (by change m < 723; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block723 (m : ℕ) (hl : 723 ≤ m) (hh : m ≤ 738) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 723 [50, 15, 48, 35, 96, 69, 68, 3, 30, 41, 6, 75, 8, 3, 36, 5] hl (by change m < 739; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block739 (m : ℕ) (hl : 739 ≤ m) (hh : m ≤ 754) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 739 [30, 21, 2, 9, 96, 53, 6, 63, 14, 9, 48, 11, 18, 9, 20, 3] hl (by change m < 755; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block755 (m : ℕ) (hl : 755 ≤ m) (hh : m ≤ 770) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 755 [54, 5, 30, 15, 2, 9, 78, 11, 6, 63, 8, 153, 6, 29, 18, 51] hl (by change m < 771; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block771 (m : ℕ) (hl : 771 ≤ m) (hh : m ≤ 786) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 771 [2, 15, 54, 23, 36, 33, 20, 9, 18, 29, 30, 39, 14, 75, 168, 35] hl (by change m < 787; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block787 (m : ℕ) (hl : 787 ≤ m) (hh : m ≤ 802) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 787 [36, 69, 20, 21, 18, 5, 36, 33, 26, 63, 114, 11, 30, 39, 128, 51] hl (by change m < 803; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block803 (m : ℕ) (hl : 803 ≤ m) (hh : m ≤ 818) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 803 [6, 35, 18, 33, 20, 21, 48, 1, 198, 15, 26, 63, 6, 5, 6, 9] hl (by change m < 819; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block819 (m : ℕ) (hl : 819 ≤ m) (hh : m ≤ 834) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 819 [8, 9, 120, 1, 36, 3, 2, 3, 30, 1, 78, 9, 8, 21, 6, 5] hl (by change m < 835; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block835 (m : ℕ) (hl : 835 ≤ m) (hh : m ≤ 850) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 835 [48, 75, 26, 15, 18, 89, 18, 15, 14, 15, 18, 35, 36, 9, 98, 141] hl (by change m < 851; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block851 (m : ℕ) (hl : 851 ≤ m) (hh : m ≤ 866) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 851 [30, 29, 30, 33, 2, 3, 30, 1, 48, 3, 2, 75, 90, 113, 54, 105] hl (by change m < 867; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block867 (m : ℕ) (hl : 867 ≤ m) (hh : m ≤ 882) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 867 [14, 9, 228, 11, 48, 9, 14, 63, 36, 53, 90, 51, 2, 3, 138, 1] hl (by change m < 883; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block883 (m : ℕ) (hl : 883 ≤ m) (hh : m ≤ 898) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 883 [54, 3, 2, 33, 90, 65, 30, 51, 140, 15, 36, 35, 138, 15, 14, 21] hl (by change m < 899; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block899 (m : ℕ) (hl : 899 ≤ m) (hh : m ≤ 914) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 899 [78, 41, 18, 39, 26, 135, 48, 23, 30, 21, 2, 81, 30, 29, 6, 33] hl (by change m < 915; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block915 (m : ℕ) (hl : 915 ≤ m) (hh : m ≤ 930) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 915 [56, 105, 30, 11, 90, 9, 98, 15, 96, 5, 96, 15, 20, 9, 18, 11] hl (by change m < 931; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block931 (m : ℕ) (hl : 931 ≤ m) (hh : m ≤ 946) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 931 [78, 21, 14, 75, 6, 83, 30, 9, 2, 81, 30, 5, 90, 3, 8, 63] hl (by change m < 947; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block947 (m : ℕ) (hl : 947 ≤ m) (hh : m ≤ 962) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 947 [6, 29, 90, 3, 68, 15, 96, 95, 36, 15, 20, 39, 18, 23, 78, 9] hl (by change m < 963; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block963 (m : ℕ) (hl : 963 ≤ m) (hh : m ≤ 978) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 963 [56, 105, 18, 83, 30, 15, 2, 51, 90, 5, 36, 3, 8, 153, 6, 41] hl (by change m < 979; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block979 (m : ℕ) (hl : 979 ≤ m) (hh : m ≤ 994) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 979 [270, 3, 128, 15, 30, 65, 48, 33, 176, 21, 228, 23, 138, 21, 26, 3] hl (by change m < 995; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block995 (m : ℕ) (hl : 995 ≤ m) (hh : m ≤ 1010) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 995 [18, 113, 90, 15, 230, 9, 18, 11, 6, 183, 8, 15, 54, 11, 270, 39] hl (by change m < 1011; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

set_option maxRecDepth 16384 in
private theorem block1011 (m : ℕ) (hl : 1011 ≤ m) (hh : m ≤ 1024) : ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  exact fromBlock m 1011 [2, 21, 36, 5, 6, 3, 134, 21, 78, 1, 30, 9, 26, 15] hl (by change m < 1025; omega) (by
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' constructor <;> norm_num [row])

theorem bounded (m : ℕ) (hl : 371 ≤ m) (hh : m ≤ 1024) :
    ∃ d : ℕ, 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime := by
  rcases le_or_gt m 690 with hlo | hhi
  ·
    rcases le_or_gt m 530 with hlo | hhi
    ·
      rcases le_or_gt m 450 with hlo | hhi
      ·
        rcases le_or_gt m 402 with hlo | hhi
        ·
          rcases le_or_gt m 386 with hlo | hhi
          ·
            exact block371 m (by omega) (by omega)
          ·
            exact block387 m (by omega) (by omega)
        ·
          rcases le_or_gt m 418 with hlo | hhi
          ·
            exact block403 m (by omega) (by omega)
          ·
            rcases le_or_gt m 434 with hlo | hhi
            ·
              exact block419 m (by omega) (by omega)
            ·
              exact block435 m (by omega) (by omega)
      ·
        rcases le_or_gt m 482 with hlo | hhi
        ·
          rcases le_or_gt m 466 with hlo | hhi
          ·
            exact block451 m (by omega) (by omega)
          ·
            exact block467 m (by omega) (by omega)
        ·
          rcases le_or_gt m 498 with hlo | hhi
          ·
            exact block483 m (by omega) (by omega)
          ·
            rcases le_or_gt m 514 with hlo | hhi
            ·
              exact block499 m (by omega) (by omega)
            ·
              exact block515 m (by omega) (by omega)
    ·
      rcases le_or_gt m 610 with hlo | hhi
      ·
        rcases le_or_gt m 562 with hlo | hhi
        ·
          rcases le_or_gt m 546 with hlo | hhi
          ·
            exact block531 m (by omega) (by omega)
          ·
            exact block547 m (by omega) (by omega)
        ·
          rcases le_or_gt m 578 with hlo | hhi
          ·
            exact block563 m (by omega) (by omega)
          ·
            rcases le_or_gt m 594 with hlo | hhi
            ·
              exact block579 m (by omega) (by omega)
            ·
              exact block595 m (by omega) (by omega)
      ·
        rcases le_or_gt m 642 with hlo | hhi
        ·
          rcases le_or_gt m 626 with hlo | hhi
          ·
            exact block611 m (by omega) (by omega)
          ·
            exact block627 m (by omega) (by omega)
        ·
          rcases le_or_gt m 658 with hlo | hhi
          ·
            exact block643 m (by omega) (by omega)
          ·
            rcases le_or_gt m 674 with hlo | hhi
            ·
              exact block659 m (by omega) (by omega)
            ·
              exact block675 m (by omega) (by omega)
  ·
    rcases le_or_gt m 850 with hlo | hhi
    ·
      rcases le_or_gt m 770 with hlo | hhi
      ·
        rcases le_or_gt m 722 with hlo | hhi
        ·
          rcases le_or_gt m 706 with hlo | hhi
          ·
            exact block691 m (by omega) (by omega)
          ·
            exact block707 m (by omega) (by omega)
        ·
          rcases le_or_gt m 738 with hlo | hhi
          ·
            exact block723 m (by omega) (by omega)
          ·
            rcases le_or_gt m 754 with hlo | hhi
            ·
              exact block739 m (by omega) (by omega)
            ·
              exact block755 m (by omega) (by omega)
      ·
        rcases le_or_gt m 802 with hlo | hhi
        ·
          rcases le_or_gt m 786 with hlo | hhi
          ·
            exact block771 m (by omega) (by omega)
          ·
            exact block787 m (by omega) (by omega)
        ·
          rcases le_or_gt m 818 with hlo | hhi
          ·
            exact block803 m (by omega) (by omega)
          ·
            rcases le_or_gt m 834 with hlo | hhi
            ·
              exact block819 m (by omega) (by omega)
            ·
              exact block835 m (by omega) (by omega)
    ·
      rcases le_or_gt m 930 with hlo | hhi
      ·
        rcases le_or_gt m 882 with hlo | hhi
        ·
          rcases le_or_gt m 866 with hlo | hhi
          ·
            exact block851 m (by omega) (by omega)
          ·
            exact block867 m (by omega) (by omega)
        ·
          rcases le_or_gt m 898 with hlo | hhi
          ·
            exact block883 m (by omega) (by omega)
          ·
            rcases le_or_gt m 914 with hlo | hhi
            ·
              exact block899 m (by omega) (by omega)
            ·
              exact block915 m (by omega) (by omega)
      ·
        rcases le_or_gt m 978 with hlo | hhi
        ·
          rcases le_or_gt m 946 with hlo | hhi
          ·
            exact block931 m (by omega) (by omega)
          ·
            rcases le_or_gt m 962 with hlo | hhi
            ·
              exact block947 m (by omega) (by omega)
            ·
              exact block963 m (by omega) (by omega)
        ·
          rcases le_or_gt m 994 with hlo | hhi
          ·
            exact block979 m (by omega) (by omega)
          ·
            rcases le_or_gt m 1010 with hlo | hhi
            ·
              exact block995 m (by omega) (by omega)
            ·
              exact block1011 m (by omega) (by omega)

def H1 : Prop := ∀ m : ℕ, 1024 < m → Even m →
  ∃ d : ℕ, Odd d ∧ 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime

def H2 : Prop := ∀ m : ℕ, 1024 < m → Odd m →
  ∃ d : ℕ, Even d ∧ 0 < d ∧ d < m ∧ (m-d).Prime ∧ (m+d).Prime ∧ (2*d+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a254688_R1_H2_R1_H2_R1.H2 := by
  intro he ho n hn _ _
  obtain ⟨d, hd, hdn, hp, hq, hr⟩ : ∃ d : ℕ, 0 < d ∧ d < n ∧ (n-d).Prime ∧
      (n+d).Prime ∧ (2*d+1).Prime := by
    rcases le_or_gt n 1024 with hb | hb
    · exact bounded n (by omega) hb
    · rcases Nat.even_or_odd n with hev | hod
      · obtain ⟨d, _, h⟩ := he n hb hev; exact ⟨d, h⟩
      · obtain ⟨d, _, h⟩ := ho n hb hod; exact ⟨d, h⟩
  refine ⟨n-d, n+d, hp, hq, by omega, by omega, ?_⟩
  rwa [show n+d-(n-d)+1 = 2*d+1 by omega]

end OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1
