import OMAReductions.R_oeis_a255999_R1
import Mathlib

/-!
# A255999, spiral geometry (step `oeis-a255999.R1.H1`)

The spiral visits `(0,0), (1,0), (1,-1), (0,-1), (-1,-1), (-1,0), (-1,1), (0,1), (1,1), (2,1), …`.
The property `Q` = "some coordinate has absolute value at least 2" holds at index 9 and is preserved
by `nextPosition` (each of the four moves keeps the ring `max |x| |y|` or enlarges it), so every
cell from index 9 on is at lattice distance at least 2 from the centre. The cells 2, 4, 6, 8 are
the diagonal neighbours, checked directly.
-/

namespace OMA.P_oeis_a255999_R1_H1

open OMA.S_oeis_a255999

/-- Some coordinate has absolute value at least two. -/
def Q (p : ℤ × ℤ) : Prop := 2 ≤ p.1 ∨ p.1 ≤ -2 ∨ 2 ≤ p.2 ∨ p.2 ≤ -2

lemma Q_next (x y : ℤ) (h : Q (x, y)) : Q (nextPosition x y) := by
  unfold Q at *
  unfold nextPosition
  simp only at h
  split_ifs with h1 h2 h3 <;> simp only <;> omega

lemma position_succ (n : ℕ) :
    position (n + 1) = nextPosition (position n).1 (position n).2 := rfl

lemma Q_pos (m : ℕ) : Q (position (9 + m)) := by
  induction m with
  | zero => unfold Q; decide
  | succ m ih =>
    rw [show 9 + (m + 1) = (9 + m) + 1 by omega, position_succ]
    exact Q_next _ _ ih

end OMA.P_oeis_a255999_R1_H1

open OMA.S_oeis_a255999 OMA.P_oeis_a255999_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a255999_R1.H1 := by
  intro n hn hadj
  unfold Adjacent at hadj
  by_cases h9 : 9 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + m := ⟨n - 9, by omega⟩
    have hq := Q_pos m
    unfold Q at hq
    have h0 : position 0 = (0, 0) := rfl
    rw [h0] at hadj
    simp only at hadj
    omega
  · interval_cases n
    all_goals first
      | exact hn (by unfold IsSeed; decide)
      | (revert hadj; decide)
