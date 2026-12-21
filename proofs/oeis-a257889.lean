import OMAStatements.S_oeis_a257889

theorem OMA.solution : type_of% @OMA.S_oeis_a257889.main := by
  intro a b h0 h1 hb hrec
  have be n : b n = ∑ i ∈ Finset.range (n + 1), a i * a (n - i) := by
    rw [hb n, pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have b1 : b 1 = 2 := by norm_num [be, Finset.sum_range_succ, h0, h1]
  have a2 : a 2 = 2 := by simpa [h1, b1] using (hrec 1 le_rfl).1
  have a3 : a 3 = 5 := by
    rw [(hrec 1 le_rfl).2, h1]
    norm_num [be, Finset.sum_range_succ, h0, h1, a2]
  intro n
  induction n with
  | zero => simp [a3]
  | succ k ih =>
    rw [show 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) by ring,
      (hrec _ (Nat.one_le_iff_ne_zero.mpr (by positivity))).1]
    exact ih.mul_right _
