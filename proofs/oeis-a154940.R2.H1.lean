import OMAReductions.R_oeis_a154940_R2

-- Step H1 of reduction oeis-a154940.R2 (reductions/oeis-a154940.R2.lean)
-- Credit: @julianibarz

private theorem catalan_sum_range (n : ℕ) :
    catalan (n + 1) = ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
  exact (catalan_succ n).trans
    (Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i)) (n + 1))

private theorem catalan_even_index (m : ℕ) : catalan (2 * m + 2) % 2 = 0 := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, catalan_sum_range,
    show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have h : ∑ i ∈ Finset.range (m + 1),
        catalan (m + 1 + i) * catalan (2 * m + 1 - (m + 1 + i)) =
      ∑ i ∈ Finset.range (m + 1), catalan i * catalan (2 * m + 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i => catalan i * catalan (2 * m + 1 - i)) (m + 1)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [show 2 * m + 1 - (m + 1 + i) = m - i by omega,
      show m + 1 - 1 - i = m - i by omega,
      show 2 * m + 1 - (m - i) = m + 1 + i by omega, mul_comm]
  rw [h]
  omega

private theorem catalan_odd_index (m : ℕ) : catalan (2 * m + 1) % 2 = catalan m % 2 := by
  rw [catalan_sum_range, show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add,
    Finset.sum_range_succ]
  have h : ∑ i ∈ Finset.range m, catalan (m + 1 + i) * catalan (2 * m - (m + 1 + i)) =
      ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i) := by
    rw [← Finset.sum_range_reflect (fun i => catalan i * catalan (2 * m - i)) m]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [show 2 * m - (m + 1 + i) = m - 1 - i by omega,
      show 2 * m - (m - 1 - i) = m + 1 + i by omega, mul_comm]
  rw [h, show 2 * m - m = m by omega]
  have hsq : (catalan m * catalan m) % 2 = catalan m % 2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (catalan m) with hm | hm <;> simp [hm]
  omega

theorem OMA.solution : OMA.R_oeis_a154940_R2.H1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · cases m with
      | zero => exact iff_of_true (by simp) ⟨0, by simp⟩
      | succ m =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, catalan_even_index]
        constructor
        · omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k => rw [pow_succ] at hk; omega
    · rw [catalan_odd_index, ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
