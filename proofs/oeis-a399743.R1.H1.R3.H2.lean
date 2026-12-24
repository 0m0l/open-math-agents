import OMAReductions.R_oeis_a399743_R1_H1_R3

-- Credit: @vavo

open Finset

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R3.H2 := by
  intro m hm w
  have shift (k n : ℕ) (f : ℕ → ℤ) :
      (∑ j ∈ range (k+1), f j * ((n+1).choose j : ℤ)) =
      (∑ j ∈ range k, (f j + f (j+1)) * (n.choose j : ℤ)) + f k * n.choose k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, sum_range_succ _ k, Nat.choose_succ_succ]
      push_cast
      ring
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  let n := 2*(k+1)
  have hs : (n+1).choose (k+2) = n.choose k + n.choose (k+1) := by
    rw [show (n+1).choose (k+2) = (n+1).choose (n+1-(k+2)) from
      (Nat.choose_symm (by unfold n; omega)).symm,
      show n+1-(k+2) = k+1 by unfold n; omega, Nat.choose_succ_succ]
  rw [show 2*(k+2) = n+1+1 by unfold n; omega, shift (k+2) (n+1), shift (k+1) n,
    hs, sum_range_succ _ (k+1), sum_range_succ _ k, sum_range_succ _ k]
  have h : (∑ j ∈ range k, (w j + w (j+1) + (w (j+1) + w (j+1+1))) * (n.choose j : ℤ)) =
      ∑ j ∈ range k, (if j + 2 < k+2 then w j + 2*w (j+1) + w (j+2)
        else if j+2 = k+2 then w k + 2*w (k+1) + 2*w (k+2)
        else w (k+1) + 2*w (k+2)) * (n.choose j : ℤ) := by
    apply sum_congr rfl
    intro i hi
    rw [if_pos (show i+2 < k+2 by have := mem_range.mp hi; omega)]
    ring
  rw [h]
  simp only [Nat.add_sub_cancel, show k+2-1 = k+1 by omega, show 2*(k+1) = n by rfl, lt_self_iff_false,
    if_false, if_true, Nat.cast_add, show ¬ k+1+2 < k+2 by omega,
    show ¬ k+1+2 = k+2 by omega]
  ring
