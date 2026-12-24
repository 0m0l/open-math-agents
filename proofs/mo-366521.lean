import OMAStatements.S_mo_366521

open OMA.S_mo_366521

theorem OMA.solution : type_of% @OMA.S_mo_366521.main := by
  intro E _ _ M hM hne
  refine ⟨hM, fun x hx y hy a b ha hb hab => ?_⟩
  by_contra hlt
  push Not at hlt
  set dx := Metric.infDist x Mᶜ
  set dy := Metric.infDist y Mᶜ
  set z := a • x + b • y
  set s := a * dx + b * dy
  have hdx : 0 ≤ dx := Metric.infDist_nonneg
  have hdy : 0 ≤ dy := Metric.infDist_nonneg
  have hz : 0 ≤ Metric.infDist z Mᶜ := Metric.infDist_nonneg
  have hs : 0 < s := lt_of_le_of_lt hz hlt
  obtain ⟨w, hw, hzw⟩ := (Metric.infDist_lt_iff hne).mp hlt
  set h := w - z
  have hnorm : ‖h‖ < s := by
    simpa [h, dist_eq_norm, norm_sub_rev] using hzw
  have hmem_shift : ∀ {u : E}, u ∈ M → u + (Metric.infDist u Mᶜ / s) • h ∈ M := by
    intro u hu
    set du := Metric.infDist u Mᶜ
    by_cases hdu : du = 0
    · simpa [hdu] using hu
    · have hdu_pos : 0 < du := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hdu)
      by_contra hnot
      have hle : du ≤ dist u (u + (du / s) • h) := Metric.infDist_le_dist_of_mem hnot
      have hdist : dist u (u + (du / s) • h) = (du / s) * ‖h‖ := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hdu_pos.le hs.le)]
      rw [hdist] at hle
      have hstrict : (du / s) * ‖h‖ < du := by
        calc
          (du / s) * ‖h‖ < (du / s) * s := mul_lt_mul_of_pos_left hnorm (div_pos hdu_pos hs)
          _ = du := div_mul_cancel₀ du hs.ne'
      exact not_lt_of_ge hle hstrict
  have hx' : x + (dx / s) • h ∈ M := hmem_shift hx
  have hy' : y + (dy / s) • h ∈ M := hmem_shift hy
  have hwM : w ∈ M := by
    have hcomb : a • (x + (dx / s) • h) + b • (y + (dy / s) • h) = w := by
      calc
        a • (x + (dx / s) • h) + b • (y + (dy / s) • h)
            = (a • x + b • y) + ((a * (dx / s) + b * (dy / s)) • h) := by
              rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_add_add_comm]
        _ = z + ((s / s) • h) := by
              congr 2
              simp only [s, mul_div_assoc, add_div]
        _ = z + h := by
              rw [div_self hs.ne', one_smul]
        _ = w := add_sub_cancel z w
    rw [← hcomb]
    exact hM hx' hy' ha hb hab
  exact hw hwM
