import OMAStatements.S_mo_489438

open Finset Matrix Real Complex

theorem OMA.solution : type_of% @OMA.S_mo_489438.main := by
  intro n T hT i
  let hH := isHermitian_conjTranspose_mul_self T
  let e := hH.eigenvalues
  have he : ∀ j, 0 ≤ e j := eigenvalues_conjTranspose_mul_self_nonneg T
  have htr : ∑ j, e j = ∑ j, ∑ k, normSq (T k j) := by
    have ht := congrArg re hH.trace_eq_sum_eigenvalues
    simp only [re_sum, coe_algebraMap, ofReal_re] at ht
    rw [← ht]
    simp [trace, Matrix.diag, mul_apply, mul_comm, mul_conj]
  have hdet : ∏ j, e j = ∏ j, normSq (T j j) := by
    have hd := congrArg re hH.det_eq_prod_eigenvalues
    rw [← map_prod (algebraMap ℝ ℂ), det_mul, det_conjTranspose, det_of_isUpperTriangular hT,
      star_def, mul_comm, mul_conj, coe_algebraMap, ofReal_re, ofReal_re] at hd
    rw [← hd, map_prod]
  refine sqrt_le_sqrt ?_
  rcases le_or_gt n 1 with hn | hn
  · obtain rfl : n = 1 := by have := i.2; omega
    simpa [Subsingleton.elim i 0] using hdet.ge
  · let s := univ.erase i
    have hsc : (s.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by simp [s]
    have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (s.card : ℝ) ≠ 0 := hsc ▸ hm.ne'
    have hprod : ∏ j ∈ s, e j ≤ ((∑ j, e j) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
      have ham := geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹) e
        (fun _ _ => by positivity) (by simp [mul_inv_cancel₀ hne]) (fun j _ => he j)
      calc ∏ j ∈ s, e j = (∏ j ∈ s, e j ^ ((s.card : ℝ)⁻¹)) ^ (n - 1) := by
            rw [← prod_pow]
            refine prod_congr rfl fun j _ => ?_
            rw [← rpow_natCast, ← rpow_mul (he j), ← hsc, inv_mul_cancel₀ hne, rpow_one]
        _ ≤ (∑ j ∈ s, (s.card : ℝ)⁻¹ * e j) ^ (n - 1) :=
            pow_le_pow_left₀ (prod_nonneg fun j _ => rpow_nonneg (he j) _) ham _
        _ ≤ ((∑ j, e j) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
            refine pow_le_pow_left₀ (sum_nonneg fun j _ => mul_nonneg (by positivity) (he j)) ?_ _
            rw [← mul_sum, hsc, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right
              (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => he _) hm.le
    change (∏ j, normSq (T j j)) / ((∑ j, ∑ k, normSq (T k j)) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ e i
    rw [← hdet, ← htr, ← mul_prod_erase univ e (mem_univ i)]
    rcases eq_or_lt_of_le (sum_nonneg fun j _ => he j) with h0 | hpos
    · rw [← h0, zero_div, zero_pow (by omega), div_zero]; exact he i
    · rw [div_le_iff₀ (pow_pos (div_pos hpos hm) _)]
      exact mul_le_mul_of_nonneg_left hprod (he i)
