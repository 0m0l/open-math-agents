import OMAReductions.R_oeis_a364608_R1
import Mathlib

/-!
A table of exponents `k` for `1 ≤ n < 1000` (the Mersenne hypothesis is not needed in this
range). The binary digits of `(2 n + 1) ^ k` are counted by a fuelled loop that follows
`Nat.digits 2`, and the table is checked by kernel evaluation.
-/

namespace BalancedPowers

/-- Does `x` have `z` more ones than zeros compensated, i.e. `z + #zeros = o + #ones`? -/
private def score : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, z, o => (x == 0) && (z == o)
  | f + 1, x, z, o =>
    if x = 0 then z == o
    else if x % 2 = 0 then score f (x / 2) (z + 1) o
    else score f (x / 2) z (o + 1)

private theorem score_spec (f : ℕ) : ∀ x z o : ℕ, score f x z o = true →
    z + (Nat.digits 2 x).count 0 = o + (Nat.digits 2 x).count 1 := by
  induction f with
  | zero =>
    intro x z o h
    simp only [score, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ f ih =>
    intro x z o h
    rw [score] at h
    by_cases hx : x = 0
    · rw [if_pos hx] at h
      subst hx
      have : z = o := by simpa using h
      simp [this]
    · rw [if_neg hx] at h
      have hd : Nat.digits 2 x = x % 2 :: Nat.digits 2 (x / 2) :=
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx)
      by_cases h2 : x % 2 = 0
      · rw [if_pos h2] at h
        have := ih _ _ _ h
        rw [hd, h2, List.count_cons_self, List.count_cons_of_ne (by decide)]
        omega
      · rw [if_neg h2] at h
        have h1 : x % 2 = 1 := by omega
        have := ih _ _ _ h
        rw [hd, h1, List.count_cons_self, List.count_cons_of_ne (by decide)]
        omega

private def runL (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => (decide (1 ≤ k) && score 12000 ((2 * n + 1) ^ k) 0 0) && runL (n + 1) ks

private theorem runL_spec (l : List ℕ) : ∀ a : ℕ, runL a l = true → ∀ n : ℕ, a ≤ n →
    n < a + l.length → ∃ k : ℕ, 1 ≤ k ∧
      (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1 := by
  induction l with
  | nil => intro a _ n lo hi; simp at hi; omega
  | cons k ks ih =>
    intro a h n lo hi
    simp only [runL, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : n = a
    · subst e
      have := score_spec _ _ _ _ h.1.2
      exact ⟨k, h.1.1, by omega⟩
    · refine ih (a + 1) h.2 n (by omega) ?_
      simp only [List.length_cons] at hi
      omega

private def table : List ℕ :=
  [
    2, 4, 2, 1, 4, 2, 2, 21, 8, 5, 10, 2, 4, 2, 2, 61, 1, 1, 34, 1,
    18, 12, 6, 1, 63, 11, 49, 2, 496, 2, 2, 58, 24, 12, 11, 40, 7, 43, 59, 3,
    3, 53, 31, 54, 15, 7, 59, 30, 5, 185, 2, 5, 97, 28, 10, 2, 6, 4, 42, 2,
    27, 2, 2, 15, 3, 72, 1, 7, 1, 1, 15, 37, 1, 1, 129, 1, 3, 3, 16, 51,
    1, 1, 11, 1, 5, 43, 34, 1, 5, 4, 5, 52, 6, 52, 15, 50, 1, 1, 2, 1,
    2, 3, 2, 1, 10, 2, 72, 9, 66, 10, 5, 1, 26, 52, 128, 17, 71, 22, 102, 2,
    30, 3, 5, 2, 235, 2, 2, 192, 116, 286, 35, 63, 54, 46, 134, 128, 17, 33, 11, 102,
    7, 38, 21, 22, 10, 51, 9, 15, 6, 14, 16, 14, 22, 20, 5, 19, 92, 18, 5, 10,
    10, 9, 21, 3, 32, 3, 13, 124, 131, 19, 32, 7, 4, 43, 39, 47, 4, 48, 24, 4,
    27, 15, 3, 14, 235, 6, 3, 3, 20, 10, 16, 10, 52, 2, 85, 2, 2, 3, 15, 6,
    21, 21, 5, 2, 8, 132, 5, 45, 22, 2, 5, 7, 7, 8, 2, 2, 2, 41, 2, 9,
    32, 44, 153, 12, 4, 9, 7, 11, 6, 145, 4, 60, 4, 43, 4, 13, 53, 13, 6, 2,
    4, 28, 8, 57, 4, 6, 25, 2, 54, 4, 100, 2, 34, 2, 2, 23, 25, 5, 3, 169,
    3, 328, 1, 5, 15, 96, 1, 9, 1, 1, 11, 56, 5, 234, 1, 66, 1, 1, 21, 106,
    1, 1, 12, 1, 58, 10, 41, 5, 5, 30, 1, 5, 1, 1, 33, 13, 1, 1, 135, 1,
    6, 3, 6, 11, 1, 1, 11, 1, 4, 3, 26, 1, 7, 6, 44, 21, 15, 6, 136, 255,
    4, 6, 1, 7, 1, 1, 88, 50, 1, 1, 10, 1, 53, 76, 47, 18, 1, 1, 14, 1,
    5, 15, 15, 1, 5, 18, 338, 4, 11, 132, 8, 8, 1, 1, 36, 1, 147, 5, 8, 1,
    5, 5, 45, 2, 34, 84, 10, 1, 39, 6, 6, 45, 19, 2, 15, 5, 11, 10, 90, 5,
    34, 16, 7, 504, 50, 5, 1, 17, 1, 1, 2, 32, 1, 1, 12, 1, 2, 12, 18, 8,
    1, 1, 18, 1, 109, 2, 130, 1, 95, 2, 2, 9, 7, 2, 40, 3, 1, 1, 127, 1,
    67, 2, 2, 1, 2, 2, 2, 64, 17, 187, 2, 1, 2, 11, 103, 3, 20, 3, 29, 104,
    58, 69, 4, 51, 14, 3, 13, 14, 1, 1, 13, 1, 5, 3, 2, 1, 2, 5, 4, 3,
    32, 16, 18, 1, 3, 225, 20, 2, 71, 2, 6, 4, 43, 3, 4, 5, 3, 27, 31, 1,
    30, 124, 5, 32, 35, 2, 87, 13, 32, 6, 6, 3, 8, 9, 7, 2, 11, 11, 9, 6,
    3, 4, 6, 2, 7, 6, 4, 2, 3, 2, 2, 1009, 269, 756, 109, 103, 111, 57, 62, 326,
    62, 37, 42, 55, 195, 26, 44, 41, 24, 312, 26, 165, 89, 58, 88, 19, 20, 71, 68, 98,
    15, 12, 20, 192, 14, 33, 15, 12, 19, 132, 31, 12, 33, 100, 130, 63, 13, 90, 9, 61,
    24, 11, 9, 39, 38, 25, 7, 22, 8, 10, 58, 19, 21, 21, 20, 35, 6, 41, 77, 8,
    8, 21, 218, 30, 6, 7, 78, 25, 29, 182, 28, 92, 6, 6, 6, 16, 70, 61, 78, 8,
    56, 279, 50, 22, 6, 6, 7, 29, 46, 4, 38, 5, 45, 36, 5, 110, 4, 182, 13, 64,
    7, 4, 20, 26, 4, 40, 88, 66, 32, 132, 17, 11, 24, 24, 145, 4, 6, 6, 5, 134,
    47, 42, 4, 10, 33, 3, 4, 4, 417, 5, 3, 9, 215, 11, 5, 15, 109, 21, 20, 42,
    16, 3, 4, 24, 3, 99, 3, 5, 92, 5, 13, 76, 54, 24, 14, 38, 8, 34, 23, 52,
    3, 27, 166, 3, 9, 31, 12, 13, 3, 18, 36, 12, 4, 21, 72, 31, 4, 25, 30, 44,
    122, 13, 69, 7, 16, 7, 81, 98, 7, 108, 24, 19, 12, 4, 8, 3, 28, 27, 4, 16,
    7, 11, 36, 14, 15, 165, 6, 65, 30, 151, 3, 15, 45, 64, 71, 38, 243, 14, 7, 56,
    21, 10, 2, 3, 3, 28, 13, 3, 76, 57, 21, 39, 10, 10, 2, 45, 7, 2, 97, 17,
    104, 38, 47, 3, 3, 89, 74, 183, 173, 19, 56, 6, 9, 26, 49, 13, 2, 9, 3, 2,
    2, 6, 3, 3, 9, 113, 22, 2, 37, 2, 162, 27, 2, 15, 5, 2, 2, 2, 316, 18,
    2, 11, 6, 9, 186, 14, 2, 5, 5, 39, 8, 9, 271, 59, 74, 11, 55, 38, 14, 23,
    23, 8, 17, 54, 205, 16, 2, 2, 34, 114, 37, 13, 22, 14, 2, 2, 5, 5, 28, 35,
    2, 60, 2, 5, 16, 71, 24, 2, 235, 10, 8, 2, 5, 148, 2, 21, 45, 47, 2, 2,
    2, 95, 52, 2, 2, 5, 12, 52, 162, 446, 4, 10, 106, 10, 10, 15, 41, 4, 2, 2,
    12, 4, 20, 30, 22, 4, 60, 5, 12, 2, 122, 52, 89, 14, 17, 56, 17, 29, 4, 16,
    12, 105, 2, 31, 46, 116, 82, 26, 9, 7, 2, 7, 11, 2, 21, 30, 2, 227, 2, 42,
    2, 7, 4, 9, 2, 6, 44, 120, 83, 2, 4, 29, 9, 2, 2, 2, 84, 2, 59, 20,
    2, 58, 20, 2, 51, 8, 13, 2, 121, 2, 29, 102, 51, 11, 10, 8, 6, 6, 39, 92,
    37, 8, 48, 2, 8, 13, 60, 6, 4, 23, 2, 8, 88, 4, 6, 15, 2, 2, 23, 31,
    4, 23, 4, 6, 4, 16, 2, 65, 33, 67, 10, 2, 39, 66, 10, 12, 58, 39, 4]

set_option maxRecDepth 100000 in
private theorem table_length : table.length = 999 := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_ok : runL 1 table = true := by decide +kernel

end BalancedPowers

open BalancedPowers in
theorem OMA.solution : OMA.R_oeis_a364608_R1.H1 := by
  intro n lo _ hi
  exact runL_spec table 1 table_ok n lo (by rw [table_length]; omega)
