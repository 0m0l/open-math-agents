import OMAReductions.R_oeis_a000959_R3

-- Step oeis-a000959.R3.H1: hypothesis H1 of reduction oeis-a000959.R3
-- Replace b 2 by an explicit table on indices up to 20 (kernel check), then check rows 1 to 20.

namespace OMAHelp_a000959
open OMA.S_oeis_a000959

def tbl (i : ℕ) : ℤ :=
  (([2, 3, 5, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67, 69, 73, 75, 79, 87] : List ℤ).getD i 0)

lemma agree : ∀ j, j ≤ 20 → b 2 j = tbl j := by
  decide +kernel

lemma congr_rows (x y : ℕ → ℤ) (N : ℕ) (h : ∀ j, j ≤ N → x j = y j) :
    ∀ k i, i + k ≤ N → gilbreath x k i = gilbreath y k i := by
  intro k
  induction k with
  | zero => intro i hi; exact h i (by omega)
  | succ k ih =>
    intro i hi
    show |gilbreath x k (i + 1) - gilbreath x k i| = |gilbreath y k (i + 1) - gilbreath y k i|
    rw [ih (i + 1) (by omega), ih i (by omega)]

lemma rows_tbl : ∀ k, k ≤ 20 → 1 ≤ k → gilbreath tbl k 0 = 1 := by
  decide +kernel

end OMAHelp_a000959

open OMA.S_oeis_a000959 OMAHelp_a000959 in
theorem OMA.solution : OMA.R_oeis_a000959_R3.H1 := by
  intro k h1 h2
  rw [congr_rows (b 2) tbl 20 agree k 0 (by omega)]
  exact rows_tbl k h2 h1
