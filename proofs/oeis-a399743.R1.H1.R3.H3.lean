import OMAReductions.R_oeis_a399743_R1_H1_R3

-- Credit: @vavo

open Finset

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R3.H3 := by
  intro m hm q c w
  let f (i j : ℕ) := (-1 : ℤ) ^ (j-i) * (((j-i+1 : ℕ) : ℤ) * q j)
  let a (i : ℕ) := (∑ j ∈ Ico i m, f i j) + (-1 : ℤ) ^ (m-i) * (2*c)
  have last : a m = 2*c := by simp [a]
  have eq (i : ℕ) (hi : i < m) : w i = a i := if_pos hi
  have wm : w m = c := by simp [w]
  have peel (i : ℕ) (hi : i < m) (g : ℕ → ℤ) :
      ∑ j ∈ Ico i m, g j = g i + ∑ j ∈ Ico (i+1) m, g j := by
    have h : Ico i m = insert i (Ico (i+1) m) := by
      ext j
      simp only [mem_Ico, mem_insert]
      omega
    rw [h, sum_insert (by simp)]
  have recu (i : ℕ) (hi : i+2 ≤ m) : a i + 2*a (i+1) + a (i+2) = q i := by
    have cancel : (∑ j ∈ Ico (i+2) m, f i j) + 2*(∑ j ∈ Ico (i+2) m, f (i+1) j) +
        (∑ j ∈ Ico (i+2) m, f (i+2) j) = 0 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_eq_zero
      intro j hj
      have h := (mem_Ico.mp hj).1
      unfold f
      rw [show j-i = j-(i+2)+2 by omega, show j-(i+1) = j-(i+2)+1 by omega,
        pow_add, pow_add]
      push_cast
      ring
    unfold a
    rw [peel i (by omega), peel (i+1) (by omega) (f i), peel (i+1) (by omega) (f (i+1))]
    rw [show f i i = q i by simp [f], show f (i+1) (i+1) = q (i+1) by simp [f],
        show f i (i+1) = -2*q (i+1) by simp [f],
        show m-i = m-(i+2)+2 by omega, show m-(i+1) = m-(i+2)+1 by omega, pow_add, pow_add]
    rw [show (∑ j ∈ Ico (i+2) m, f i j) = _ from eq_neg_of_add_eq_zero_left
      (show (∑ j ∈ Ico (i+2) m, f i j) + (2*(∑ j ∈ Ico (i+2) m, f (i+1) j) +
        (∑ j ∈ Ico (i+2) m, f (i+2) j)) = 0 by rw [← add_assoc]; exact cancel)]
    ring
  refine ⟨wm, ?_⟩
  intro j hj
  split
  · rw [eq j hj, eq (j+1) (by omega), eq (j+2) (by omega)]
    exact recu j (by omega)
  split
  · rw [show m-2 = j by omega, show m-1 = j+1 by omega, eq j hj, eq (j+1) (by omega), wm, ← last,
      ← show j+2 = m by omega]
    exact recu j (by omega)
  · rw [show m-1 = j by omega, eq j hj, wm]
    unfold a
    rw [peel j hj, show j+1 = m by omega, show m-j = 1 by omega]
    simp [f]
