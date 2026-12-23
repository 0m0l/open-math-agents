import OMAReductions.R_oeis_a254687_R1_H1_R1

/-! Checked prime offsets for the even, nonzero-modulo-three branch.
See https://oeis.org/A254687. -/
-- Credit: @kimihiro64

namespace OMA.R_oeis_a254687_R1_H1_R1_H2_R1

private def test (n j : ℕ) : Prop :=
  6*j+3 < n ∧ (n-(6*j+3)).Prime ∧ (n+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime

private instance (n j : ℕ) : Decidable (test n j) := by unfold test; infer_instance

private def checked (b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | r :: rs => decide (test (6*b+2) r.1 ∧ test (6*b+4) r.2) && checked (b+1) rs

private theorem fromBlock (m b : ℕ) (rs : List (ℕ × ℕ)) (hl : b ≤ m)
    (hh : m < b + rs.length)
    (ok : checked b rs = true) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  induction rs generalizing b with
  | nil => simp at hh; omega
  | cons r rs ih =>
    simp only [List.length_cons] at hh
    change (decide (test (6*b+2) r.1 ∧ test (6*b+4) r.2) && checked (b+1) rs) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases eq : m = b
    · subst m
      exact ⟨⟨r.1, by omega, ok.1.1⟩, ⟨r.2, by omega, ok.1.2⟩⟩
    · exact ih (b+1) (by omega) (by omega) ok.2

set_option maxRecDepth 16384 in
private theorem block28 (m : ℕ) (hl : 28 ≤ m) (hh : m ≤ 43) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 28
    [(0, 1), (0, 2), (1, 4), (1, 1), (0, 0), (4, 1), (4, 2), (2, 2),
     (3, 1), (4, 0), (0, 1), (0, 7), (1, 14), (1, 3), (0, 2), (0, 3)] hl (by change m < 44; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block44 (m : ℕ) (hl : 44 ≤ m) (hh : m ≤ 59) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 44
    [(0, 7), (1, 0), (2, 0), (4, 7), (3, 2), (2, 2), (1, 4), (7, 0),
     (0, 19), (4, 1), (9, 3), (2, 0), (3, 1), (12, 12), (0, 2), (0, 1)] hl (by change m < 60; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block60 (m : ℕ) (hl : 60 ≤ m) (hh : m ≤ 75) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 60
    [(11, 2), (2, 0), (2, 0), (3, 2), (0, 1), (1, 2), (7, 3), (2, 4),
     (1, 7), (2, 3), (3, 2), (12, 1), (2, 0), (1, 3), (0, 1), (1, 7)] hl (by change m < 76; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block76 (m : ℕ) (hl : 76 ≤ m) (hh : m ≤ 91) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 76
    [(1, 0), (0, 9), (1, 2), (2, 3), (3, 14), (3, 8), (2, 12), (1, 7),
     (0, 11), (1, 4), (8, 3), (7, 14), (4, 1), (4, 12), (3, 0), (7, 4)] hl (by change m < 92; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block92 (m : ℕ) (hl : 92 ≤ m) (hh : m ≤ 107) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 92
    [(7, 2), (0, 2), (0, 7), (2, 0), (1, 24), (2, 2), (0, 2), (0, 3),
     (2, 0), (1, 0), (4, 0), (3, 1), (4, 2), (2, 4), (3, 3), (0, 2)] hl (by change m < 108; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block108 (m : ℕ) (hl : 108 ≤ m) (hh : m ≤ 123) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 108
    [(0, 1), (0, 2), (2, 7), (1, 9), (4, 2), (0, 1), (14, 7), (1, 12),
     (3, 1), (9, 7), (1, 3), (9, 1), (3, 2), (7, 0), (12, 0), (3, 1)] hl (by change m < 124; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block124 (m : ℕ) (hl : 124 ≤ m) (hh : m ≤ 139) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 124
    [(4, 1), (1, 0), (2, 1), (7, 9), (4, 2), (22, 1), (16, 4), (11, 3),
     (19, 4), (4, 8), (24, 3), (2, 7), (1, 1), (0, 0), (1, 3), (4, 2)] hl (by change m < 140; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block140 (m : ℕ) (hl : 140 ≤ m) (hh : m ≤ 155) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 140
    [(2, 2), (1, 4), (4, 0), (0, 12), (7, 1), (1, 7), (8, 0), (0, 22),
     (8, 2), (2, 3), (7, 19), (3, 4), (4, 24), (1, 2), (2, 1), (3, 9)] hl (by change m < 156; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block156 (m : ℕ) (hl : 156 ≤ m) (hh : m ≤ 171) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 156
    [(1, 9), (0, 14), (0, 2), (2, 8), (1, 4), (2, 8), (0, 9), (0, 2),
     (7, 3), (3, 0), (2, 1), (4, 2), (16, 3), (0, 3), (1, 2), (12, 1)] hl (by change m < 172; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block172 (m : ℕ) (hl : 172 ≤ m) (hh : m ≤ 187) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 172
    [(2, 0), (1, 1), (2, 2), (16, 2), (7, 1), (7, 0), (3, 3), (2, 1),
     (3, 7), (12, 0), (0, 4), (0, 2), (0, 2), (8, 19), (11, 0), (4, 0)] hl (by change m < 188; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block188 (m : ℕ) (hl : 188 ≤ m) (hh : m ≤ 203) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 188
    [(3, 11), (4, 2), (7, 4), (7, 3), (22, 22), (9, 1), (2, 7), (1, 9),
     (2, 8), (0, 2), (0, 3), (14, 21), (2, 12), (2, 14), (32, 2), (0, 1)] hl (by change m < 204; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block204 (m : ℕ) (hl : 204 ≤ m) (hh : m ≤ 219) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 204
    [(0, 12), (7, 0), (3, 1), (2, 7), (4, 8), (4, 3), (7, 2), (1, 3),
     (2, 4), (0, 7), (0, 1), (1, 0), (1, 0), (0, 2), (1, 1), (9, 37)] hl (by change m < 220; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block220 (m : ℕ) (hl : 220 ≤ m) (hh : m ≤ 235) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 220
    [(7, 0), (7, 8), (4, 7), (3, 21), (4, 8), (12, 4), (8, 11), (0, 14),
     (0, 8), (9, 8), (16, 14), (3, 1), (14, 12), (4, 3), (7, 26), (32, 2)] hl (by change m < 236; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block236 (m : ℕ) (hl : 236 ≤ m) (hh : m ≤ 251) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 236
    [(1, 21), (2, 0), (0, 8), (0, 1), (1, 2), (12, 0), (4, 0), (3, 1),
     (2, 2), (3, 2), (7, 1), (0, 0), (0, 33), (0, 7), (1, 7), (2, 3)] hl (by change m < 252; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

set_option maxRecDepth 16384 in
private theorem block252 (m : ℕ) (hl : 252 ≤ m) (hh : m ≤ 255) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  exact fromBlock m 252
    [(14, 4), (14, 12), (4, 11), (3, 7)] hl (by change m < 256; omega) (by
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' constructor <;> norm_num [test])

theorem bounded (m : ℕ) (hl : 28 ≤ m) (hh : m ≤ 255) :
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
      (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) ∧
    (∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
      (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime) := by
  rcases le_or_gt m 139 with hlo | hhi
  ·
    rcases le_or_gt m 75 with hlo | hhi
    ·
      rcases le_or_gt m 43 with hlo | hhi
      ·
        exact block28 m (by omega) (by omega)
      ·
        rcases le_or_gt m 59 with hlo | hhi
        ·
          exact block44 m (by omega) (by omega)
        ·
          exact block60 m (by omega) (by omega)
    ·
      rcases le_or_gt m 107 with hlo | hhi
      ·
        rcases le_or_gt m 91 with hlo | hhi
        ·
          exact block76 m (by omega) (by omega)
        ·
          exact block92 m (by omega) (by omega)
      ·
        rcases le_or_gt m 123 with hlo | hhi
        ·
          exact block108 m (by omega) (by omega)
        ·
          exact block124 m (by omega) (by omega)
  ·
    rcases le_or_gt m 203 with hlo | hhi
    ·
      rcases le_or_gt m 171 with hlo | hhi
      ·
        rcases le_or_gt m 155 with hlo | hhi
        ·
          exact block140 m (by omega) (by omega)
        ·
          exact block156 m (by omega) (by omega)
      ·
        rcases le_or_gt m 187 with hlo | hhi
        ·
          exact block172 m (by omega) (by omega)
        ·
          exact block188 m (by omega) (by omega)
    ·
      rcases le_or_gt m 235 with hlo | hhi
      ·
        rcases le_or_gt m 219 with hlo | hhi
        ·
          exact block204 m (by omega) (by omega)
        ·
          exact block220 m (by omega) (by omega)
      ·
        rcases le_or_gt m 251 with hlo | hhi
        ·
          exact block236 m (by omega) (by omega)
        ·
          exact block252 m (by omega) (by omega)

def H1 : Prop := ∀ m : ℕ, 255 < m →
  ∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+2 ∧ (6*m+2-(6*j+3)).Prime ∧
    (6*m+2+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime

def H2 : Prop := ∀ m : ℕ, 255 < m →
  ∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < 6*m+4 ∧ (6*m+4-(6*j+3)).Prime ∧
    (6*m+4+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a254687_R1_H1_R1.H2 := by
  intro h2 h4 n hn he hx h3
  change ∃ j : ℕ, 0 < 6*j+3 ∧ 6*j+3 < n ∧ (n-(6*j+3)).Prime ∧
    (n+(6*j+3)).Prime ∧ (2*(6*j+3)-1).Prime
  by_cases hn166 : n = 166
  · subst n; refine ⟨2, ?_⟩; norm_num
  have ev : n % 2 = 0 := Nat.even_iff.mp he
  let m := n / 6
  have hcase : n = 6*m+2 ∨ n = 6*m+4 := by omega
  have hlo : 28 ≤ m := by omega
  rcases hcase with eq | eq
  · rw [eq]; rcases le_or_gt m 255 with hb | hb
    · exact (bounded m hlo hb).1
    · exact h2 m hb
  · rw [eq]; rcases le_or_gt m 255 with hb | hb
    · exact (bounded m hlo hb).2
    · exact h4 m hb

end OMA.R_oeis_a254687_R1_H1_R1_H2_R1
