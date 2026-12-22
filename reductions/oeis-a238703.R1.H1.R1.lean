import OMAReductions.R_oeis_a238703_R1

/-!
For the denominator-two branch, check explicit witnesses in a bounded
range, certifying the actual progression value prime. The remaining
inputs are split by the parity of the offset (n-1)/2.
Source: https://oeis.org/A238703
-/

namespace OMA.R_oeis_a238703_R1_H1_R1

private def good (n j : ℕ) : Prop :=
  n % 2 = 1 → ¬ n.Prime → 9 ≤ n → ¬ ((n-1)/2).Prime →
    j < (n-1)/2 ∧ Nat.Prime (j*n+(n-1)/2)

private instance (n j : ℕ) : Decidable (good n j) := by
  unfold good
  infer_instance

private def checked (b : ℕ) : List ℕ → Bool
  | [] => true
  | j :: js => decide (good b j) && checked (b+1) js

private def Rep (n : ℕ) : Prop :=
  Odd n → ¬ n.Prime → 9 ≤ n → ¬ ((n-1)/2).Prime →
    ∃ j : ℕ, j < (n-1)/2 ∧ Nat.Prime (j*n+(n-1)/2)

private theorem fromBlock (n b : ℕ) (js : List ℕ) (hl : b ≤ n)
    (hh : n < b + js.length) (ok : checked b js = true) : Rep n := by
  induction js generalizing b with
  | nil => simp at hh; omega
  | cons j js ih =>
    simp only [List.length_cons] at hh
    change (decide (good b j) && checked (b+1) js) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases eq : n = b
    · subst n
      intro ho hnp h9 hqp
      exact ⟨j, ok.1 (Nat.odd_iff.mp ho) hnp h9 hqp⟩
    · exact ih (b+1) (by omega) (by omega) ok.2

set_option maxRecDepth 32768 in
private theorem block0 (n : ℕ) (hl : 0 ≤ n) (hh : n ≤ 47) : Rep n := by
  exact fromBlock n 0
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
     0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] hl (by change n < 48; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block48 (n : ℕ) (hl : 48 ≤ n) (hh : n ≤ 95) : Rep n := by
  exact fromBlock n 48
    [0, 1, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0,
     0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0] hl (by change n < 96; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block96 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 143) : Rep n := by
  exact fromBlock n 96
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2,
     0, 0, 0, 8, 0, 3, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0,
     0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] hl (by change n < 144; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block144 (n : ℕ) (hl : 144 ≤ n) (hh : n ≤ 191) : Rep n := by
  exact fromBlock n 144
    [0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 10, 0, 0, 0, 0,
     0, 1, 0, 0, 0, 3, 0, 0, 0, 5, 0, 4, 0, 0, 0, 4,
     0, 3, 0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0] hl (by change n < 192; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block192 (n : ℕ) (hl : 192 ≤ n) (hh : n ≤ 239) : Rep n := by
  exact fromBlock n 192
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 1, 0, 0,
     0, 1, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0,
     0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0] hl (by change n < 240; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block240 (n : ℕ) (hl : 240 ≤ n) (hh : n ≤ 287) : Rep n := by
  exact fromBlock n 240
    [0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0,
     0, 0, 0, 2, 0, 11, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0,
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4] hl (by change n < 288; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block288 (n : ℕ) (hl : 288 ≤ n) (hh : n ≤ 335) : Rep n := by
  exact fromBlock n 288
    [0, 1, 0, 2, 0, 0, 0, 4, 0, 3, 0, 0, 0, 11, 0, 0,
     0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
     0, 3, 0, 4, 0, 1, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0] hl (by change n < 336; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block336 (n : ℕ) (hl : 336 ≤ n) (hh : n ≤ 383) : Rep n := by
  exact fromBlock n 336
    [0, 0, 0, 6, 0, 3, 0, 2, 0, 11, 0, 0, 0, 0, 0, 2,
     0, 0, 0, 2, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
     0, 3, 0, 4, 0, 0, 0, 2, 0, 3, 0, 0, 0, 1, 0, 0] hl (by change n < 384; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block384 (n : ℕ) (hl : 384 ≤ n) (hh : n ≤ 431) : Rep n := by
  exact fromBlock n 384
    [0, 1, 0, 0, 0, 0, 0, 2, 0, 5, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 10, 0, 1, 0, 4, 0, 0, 0, 6, 0, 1, 0, 4,
     0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 10, 0, 1, 0, 0] hl (by change n < 432; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block432 (n : ℕ) (hl : 432 ≤ n) (hh : n ≤ 479) : Rep n := by
  exact fromBlock n 432
    [0, 0, 0, 2, 0, 19, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0,
     0, 0, 0, 4, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 3, 0, 0, 0, 5, 0, 6, 0, 1, 0, 2, 0, 3, 0, 0] hl (by change n < 480; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block480 (n : ℕ) (hl : 480 ≤ n) (hh : n ≤ 527) : Rep n := by
  exact fromBlock n 480
    [0, 7, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2,
     0, 7, 0, 0, 0, 1, 0, 0, 0, 1, 0, 4, 0, 0, 0, 2,
     0, 1, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0] hl (by change n < 528; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block528 (n : ℕ) (hl : 528 ≤ n) (hh : n ≤ 575) : Rep n := by
  exact fromBlock n 528
    [0, 5, 0, 2, 0, 25, 0, 8, 0, 3, 0, 0, 0, 0, 0, 0,
     0, 3, 0, 0, 0, 1, 0, 6, 0, 1, 0, 0, 0, 0, 0, 8,
     0, 11, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 1, 0, 10] hl (by change n < 576; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block576 (n : ℕ) (hl : 576 ≤ n) (hh : n ≤ 623) : Rep n := by
  exact fromBlock n 576
    [0, 0, 0, 2, 0, 7, 0, 10, 0, 1, 0, 0, 0, 1, 0, 4,
     0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0,
     0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] hl (by change n < 624; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block624 (n : ℕ) (hl : 624 ≤ n) (hh : n ≤ 671) : Rep n := by
  exact fromBlock n 624
    [0, 1, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 13, 0, 2,
     0, 0, 0, 0, 0, 1, 0, 0, 0, 13, 0, 2, 0, 0, 0, 2,
     0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4] hl (by change n < 672; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block672 (n : ℕ) (hl : 672 ≤ n) (hh : n ≤ 719) : Rep n := by
  exact fromBlock n 672
    [0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 5, 0, 8,
     0, 1, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0, 0, 4,
     0, 3, 0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 5, 0, 0] hl (by change n < 720; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block720 (n : ℕ) (hl : 720 ≤ n) (hh : n ≤ 767) : Rep n := by
  exact fromBlock n 720
    [0, 7, 0, 4, 0, 1, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0,
     0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
     0, 1, 0, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0] hl (by change n < 768; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block768 (n : ℕ) (hl : 768 ≤ n) (hh : n ≤ 815) : Rep n := by
  exact fromBlock n 768
    [0, 0, 0, 4, 0, 0, 0, 20, 0, 3, 0, 0, 0, 1, 0, 10,
     0, 9, 0, 0, 0, 5, 0, 4, 0, 17, 0, 0, 0, 0, 0, 2,
     0, 1, 0, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 9, 0, 6] hl (by change n < 816; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block816 (n : ℕ) (hl : 816 ≤ n) (hh : n ≤ 863) : Rep n := by
  exact fromBlock n 816
    [0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4,
     0, 1, 0, 2, 0, 5, 0, 0, 0, 13, 0, 0, 0, 3, 0, 10,
     0, 3, 0, 6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0] hl (by change n < 864; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block864 (n : ℕ) (hl : 864 ≤ n) (hh : n ≤ 911) : Rep n := by
  exact fromBlock n 864
    [0, 1, 0, 0, 0, 1, 0, 4, 0, 5, 0, 10, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 6, 0, 15, 0, 2,
     0, 5, 0, 0, 0, 13, 0, 6, 0, 3, 0, 0, 0, 3, 0, 0] hl (by change n < 912; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block912 (n : ℕ) (hl : 912 ≤ n) (hh : n ≤ 959) : Rep n := by
  exact fromBlock n 912
    [0, 5, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0,
     0, 0, 0, 14, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2,
     0, 3, 0, 0, 0, 1, 0, 2, 0, 0, 0, 4, 0, 7, 0, 0] hl (by change n < 960; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block960 (n : ℕ) (hl : 960 ≤ n) (hh : n ≤ 1007) : Rep n := by
  exact fromBlock n 960
    [0, 7, 0, 10, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
     0, 0, 0, 2, 0, 1, 0, 0, 0, 5, 0, 2, 0, 1, 0, 0,
     0, 1, 0, 12, 0, 0, 0, 0, 0, 7, 0, 4, 0, 3, 0, 0] hl (by change n < 1008; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

set_option maxRecDepth 32768 in
private theorem block1008 (n : ℕ) (hl : 1008 ≤ n) (hh : n ≤ 1023) : Rep n := by
  exact fromBlock n 1008
    [0, 0, 0, 4, 0, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 2] hl (by change n < 1024; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [good] )

theorem bounded (n : ℕ) (hn : n ≤ 1023) : Rep n := by
  rcases le_or_gt n 527 with hlo | hhi
  ·
    rcases le_or_gt n 239 with hlo | hhi
    ·
      rcases le_or_gt n 95 with hlo | hhi
      ·
        rcases le_or_gt n 47 with hlo | hhi
        ·
          exact block0 n (by omega) (by omega)
        ·
          exact block48 n (by omega) (by omega)
      ·
        rcases le_or_gt n 143 with hlo | hhi
        ·
          exact block96 n (by omega) (by omega)
        ·
          rcases le_or_gt n 191 with hlo | hhi
          ·
            exact block144 n (by omega) (by omega)
          ·
            exact block192 n (by omega) (by omega)
    ·
      rcases le_or_gt n 383 with hlo | hhi
      ·
        rcases le_or_gt n 287 with hlo | hhi
        ·
          exact block240 n (by omega) (by omega)
        ·
          rcases le_or_gt n 335 with hlo | hhi
          ·
            exact block288 n (by omega) (by omega)
          ·
            exact block336 n (by omega) (by omega)
      ·
        rcases le_or_gt n 431 with hlo | hhi
        ·
          exact block384 n (by omega) (by omega)
        ·
          rcases le_or_gt n 479 with hlo | hhi
          ·
            exact block432 n (by omega) (by omega)
          ·
            exact block480 n (by omega) (by omega)
  ·
    rcases le_or_gt n 767 with hlo | hhi
    ·
      rcases le_or_gt n 623 with hlo | hhi
      ·
        rcases le_or_gt n 575 with hlo | hhi
        ·
          exact block528 n (by omega) (by omega)
        ·
          exact block576 n (by omega) (by omega)
      ·
        rcases le_or_gt n 671 with hlo | hhi
        ·
          exact block624 n (by omega) (by omega)
        ·
          rcases le_or_gt n 719 with hlo | hhi
          ·
            exact block672 n (by omega) (by omega)
          ·
            exact block720 n (by omega) (by omega)
    ·
      rcases le_or_gt n 911 with hlo | hhi
      ·
        rcases le_or_gt n 815 with hlo | hhi
        ·
          exact block768 n (by omega) (by omega)
        ·
          rcases le_or_gt n 863 with hlo | hhi
          ·
            exact block816 n (by omega) (by omega)
          ·
            exact block864 n (by omega) (by omega)
      ·
        rcases le_or_gt n 959 with hlo | hhi
        ·
          exact block912 n (by omega) (by omega)
        ·
          rcases le_or_gt n 1007 with hlo | hhi
          ·
            exact block960 n (by omega) (by omega)
          ·
            exact block1008 n (by omega) (by omega)

def H1 : Prop := ∀ n : ℕ, 1023 < n → n % 4 = 1 → ¬ n.Prime →
  ¬ ((n-1)/2).Prime → ∃ j : ℕ, j < (n-1)/2 ∧ Odd j ∧ Nat.Prime (j*n+(n-1)/2)

def H2 : Prop := ∀ n : ℕ, 1023 < n → n % 4 = 3 → ¬ n.Prime →
  ¬ ((n-1)/2).Prime → ∃ j : ℕ, j < (n-1)/2 ∧ Even j ∧ Nat.Prime (j*n+(n-1)/2)

theorem main : H1 → H2 → OMA.R_oeis_a238703_R1.H1 := by
  intro e o n ho hnp h9 hqp
  rcases le_or_gt n 1023 with hn | hn
  · exact bounded n hn ho hnp h9 hqp
  · have odd := Nat.odd_iff.mp ho
    by_cases h : n % 4 = 1
    · obtain ⟨j, hj, _, hp⟩ := e n hn h hnp hqp
      exact ⟨j, hj, hp⟩
    · obtain ⟨j, hj, _, hp⟩ := o n hn (by omega) hnp hqp
      exact ⟨j, hj, hp⟩

end OMA.R_oeis_a238703_R1_H1_R1
