import OMAReductions.R_Rule30_centerColumn_frequency_half_R1

theorem OMA.solution : OMA.R_Rule30_centerColumn_frequency_half_R1.H1 := by
  intro h
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := (one_div_pos.2 hε).trans hk
  obtain ⟨A, hA⟩ := h k (by exact_mod_cast hk0)
  refine ⟨A + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi := hA n (by omega)
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun j => Rule30.centerColumn j = true)
  rw [Finset.sum_ite] at hi
  have hs : ({j | Rule30.centerColumn j} ∩ Set.Iio n : Set ℕ) =
      ↑((Finset.range n).filter fun j => Rule30.centerColumn j) := by
    ext; simp [and_comm]
  simp only [Real.dist_eq, Set.partialDensity, Set.inter_univ, Set.univ_inter, hs,
    Set.ncard_coe_finset, Set.ncard_Iio_nat]
  simp at hc hi
  generalize ({j ∈ Finset.range n | Rule30.centerColumn j = true}.card) = c at hc hi ⊢
  generalize ({j ∈ Finset.range n | Rule30.centerColumn j = false}.card) = f at hc hi
  have hc' : (c : ℝ) + f = n := by exact_mod_cast hc
  have : (c : ℝ) / n - 1 / 2 = (c - f) / (2 * n) := by field_simp; linarith
  have h2 : (0 : ℝ) < 2 * n := by linarith
  rw [this, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  rw [div_lt_iff₀ hε] at hk
  have hi' : (k : ℝ) * |(c : ℝ) - f| ≤ n := by rw [← sub_eq_add_neg] at hi; exact_mod_cast hi
  nlinarith [mul_le_mul_of_nonneg_left hi' hε.le, mul_nonneg (abs_nonneg ((c : ℝ) - f)) (sub_nonneg.2 hk.le), mul_pos hε hn0]
