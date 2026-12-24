import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1

-- Credit: @vavo

open Finset

private theorem expandTwo (n : ℕ) (δ : ℕ → ℤ) (d : ℕ) :
    (∑ k ∈ range (d + 2), δ k * ((n + 2).choose k : ℤ)) =
      (∑ j ∈ range d, (δ j + 2 * δ (j + 1) + δ (j + 2)) * (n.choose j : ℤ)) +
        (δ d + 2 * δ (d + 1)) * (n.choose d : ℤ) +
        δ (d + 1) * (n.choose (d + 1) : ℤ) := by
  induction d with
  | zero =>
    simp [sum_range_succ, Nat.choose_one_right]
    ring
  | succ d ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => (δ j + 2 * δ (j + 1) + δ (j + 2)) * (n.choose j : ℤ)) d]
    rw [Nat.choose_succ_succ (n + 1) (d + 1), Nat.choose_succ_succ n d,
      Nat.choose_succ_succ n (d + 1)]
    push_cast
    ring

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro m hm cut δ
  have h := expandTwo (2 * m - 2) δ (cut - 2)
  rw [show 2 * m - 2 + 2 = 2 * m by omega,
    show cut - 2 + 2 = cut by unfold cut; omega,
    show cut - 2 + 1 = cut - 1 by unfold cut; omega] at h
  exact h
