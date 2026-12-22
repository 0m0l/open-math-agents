import OMAStatements.S_oeis_a081923
import Mathlib.Tactic

open OMA.S_oeis_a081923 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a081923.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let F (k : ℕ) := (m + 1).choose k * 2 ^ (m + 2 - k) * (k + 1).factorial
  have h1 : a (m + 2) = 2 * a (m + 1) +
      ∑ j ∈ range (m + 2), (m + 1).choose j * 2 ^ (m + 1 - j) * (j + 2).factorial := by
    have hs : (∑ j ∈ range (m + 2), (m + 2).choose (j + 1) * 2 ^ (m + 2 - (j + 1)) * (j + 1 + 1).factorial) =
        (∑ j ∈ range (m + 2), F (j + 1)) +
        ∑ j ∈ range (m + 2), (m + 1).choose j * 2 ^ (m + 1 - j) * (j + 2).factorial := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [F]; rw [show m + 2 - (j + 1) = m + 1 - j by omega, show j + 1 + 1 = j + 2 by omega, Nat.choose_succ_succ]; ring
    have hF : (∑ j ∈ range (m + 2), F (j + 1)) + F 0 = 2 * a (m + 1) := by
      rw [← sum_range_succ' F (m + 2), sum_range_succ, show F (m + 2) = 0 by simp [F], add_zero, a, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      dsimp only [F]; rw [show m + 2 - k = (m + 1 - k) + 1 by omega, pow_succ']; ring
    have h0 : (m + 2).choose 0 * 2 ^ (m + 2 - 0) * (0 + 1).factorial = F 0 := by simp [F]
    rw [a, sum_range_succ', hs, h0]; linarith
  have h2 : 2 * (m + 1) * a m =
      ∑ j ∈ range (m + 2), (m + 1).choose j * 2 ^ (m + 1 - j) * (m + 1 - j) * (j + 1).factorial := by
    rw [sum_range_succ, show (m + 1).choose (m + 1) * 2 ^ (m + 1 - (m + 1)) * (m + 1 - (m + 1)) *
      (m + 2).factorial = 0 by simp, add_zero, a, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hch : (m + 1).choose j * (m + 1 - j) = (m + 1) * m.choose j := by
      rw [← Nat.choose_symm (by omega : j ≤ m + 1), ← Nat.choose_symm hj',
        show m + 1 - j = (m - j) + 1 by omega, mul_comm _ (m - j + 1)]
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq m (m - j)).symm
    rw [show 2 ^ (m + 1 - j) = 2 * 2 ^ (m - j) by rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']]
    calc _ = ((m + 1) * m.choose j) * (2 * 2 ^ (m - j)) * (j + 1).factorial := by ring
      _ = ((m + 1).choose j * (m + 1 - j)) * (2 * 2 ^ (m - j)) * (j + 1).factorial := by rw [← hch]
      _ = _ := by ring
  have h3 : (∑ j ∈ range (m + 2), (m + 1).choose j * 2 ^ (m + 1 - j) * (j + 2).factorial) +
      ∑ j ∈ range (m + 2), (m + 1).choose j * 2 ^ (m + 1 - j) * (m + 1 - j) * (j + 1).factorial =
      (m + 3) * a (m + 1) := by
    rw [← sum_add_distrib, a, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [Nat.factorial_succ (j + 1)]
    calc _ = ((j + 2) + (m + 1 - j)) * ((m + 1).choose j * 2 ^ (m + 1 - j) * (j + 1).factorial) := by ring
      _ = _ := by rw [show (j + 2) + (m + 1 - j) = m + 3 by omega]
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 2 + 3 = m + 5 by omega,
    h1, h2, add_assoc, h3]
  ring
