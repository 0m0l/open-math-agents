import OMAReductions.R_Erdos243_erdos_243_R3

-- Step Erdos243.erdos_243.R3.H2 (telescoping tail bound).
-- Proof by @YevhenDiachenko0; reduction reductions/Erdos243.erdos_243.R3.lean by @raineyjanella22-jpg.
-- With b_k = a (n + k): b_(k+1) - 1 ≥ b_k (b_k - 1) gives 1/b_k + 1/(b_(k+1) - 1) ≤ 1/(b_k - 1), so every partial
-- sum of the tail plus 1/(b_m - 1) stays below 1/(b_0 - 1); the tsum bound follows from the partial sums.

theorem OMA.solution : OMA.R_Erdos243_erdos_243_R3.H2 := by
  intro a N _ ha₂ hrec n hn
  have hshift : Summable (fun k ↦ (1 : ℚ) / (a (n + k) : ℚ)) := by
    have := (summable_nat_add_iff n).mpr ha₂
    simpa [Nat.add_comm] using this
  have h2 : ∀ k, (2 : ℚ) ≤ (a (n + k) : ℚ) := fun k => by
    exact_mod_cast (hrec (n + k) (by omega)).1
  have hstep : ∀ k, (a (n + k) : ℚ) * ((a (n + k) : ℚ) - 1) ≤ (a (n + (k + 1)) : ℚ) - 1 := by
    intro k
    obtain ⟨h2k, hk⟩ := hrec (n + k) (by omega)
    have hk' : ((a (n + k) ^ 2 - a (n + k) + 1 : ℕ) : ℚ) ≤ (a (n + k + 1) : ℚ) := by exact_mod_cast hk
    have hsq : a (n + k) ≤ a (n + k) ^ 2 := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at hk'
    rw [show n + (k + 1) = n + k + 1 by ring]
    nlinarith
  have key : ∀ m, (∑ i ∈ Finset.range m, (1 : ℚ) / (a (n + i) : ℚ)) + 1 / ((a (n + m) : ℚ) - 1)
      ≤ 1 / ((a n : ℚ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hx := h2 m
      have hy := hstep m
      have hx0 : (a (n + m) : ℚ) ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
      have hx1 : (a (n + m) : ℚ) - 1 ≠ 0 := by intro h; linarith
      have hpos2 : (0 : ℚ) < (a (n + m) : ℚ) * ((a (n + m) : ℚ) - 1) := by
        apply mul_pos <;> linarith
      have h3 : 1 / ((a (n + (m + 1)) : ℚ) - 1) ≤ 1 / ((a (n + m) : ℚ) * ((a (n + m) : ℚ) - 1)) :=
        one_div_le_one_div_of_le hpos2 hy
      have h4 : 1 / (a (n + m) : ℚ) + 1 / ((a (n + m) : ℚ) * ((a (n + m) : ℚ) - 1))
          = 1 / ((a (n + m) : ℚ) - 1) := by
        field_simp
        ring
      linarith
  apply hshift.tsum_le_of_sum_range_le
  intro m
  have hm := key m
  have h0 : (0 : ℚ) ≤ 1 / ((a (n + m) : ℚ) - 1) := by
    have := h2 m
    apply le_of_lt
    apply one_div_pos.mpr
    linarith
  linarith
