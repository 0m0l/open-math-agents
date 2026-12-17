import OMAStatements.S_mo_263135

open OMA.S_mo_263135
open Set MeasureTheory Function
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_263135.main := by
  refine ⟨0, 1, 0, -1, 2, ?_, by decide, ?_⟩
  · norm_num [cubicDiscriminant]
  let B (n : ℕ) : Set (ℝ × ℝ) :=
    Ioc ((2 : ℝ)^n) (2 * (2 : ℝ)^n) ×ˢ Ioo 0 (2 * (2 : ℝ)^n)⁻¹
  have hone (n : ℕ) : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hdis : Pairwise (Disjoint on B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro p hi hj
    have hi' := hi.1
    have hj' := hj.1
    rcases lt_or_gt_of_ne hij with h | h
    · have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt h)
      rw [pow_succ, mul_comm] at hh
      exact (not_lt_of_ge (hi'.2.trans hh)) hj'.1
    · have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt h)
      rw [pow_succ, mul_comm] at hh
      exact (not_lt_of_ge (hj'.2.trans hh)) hi'.1
  have hmeas (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hvol (n : ℕ) : volume (B n) = ENNReal.ofReal (1 / 2) := by
    have hp : 0 < (2 : ℝ)^n := by positivity
    change (volume.prod volume) (_ ×ˢ _) = _
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * (2 : ℝ)^n - 2^n)]
    congr 1
    field_simp
    <;> ring
  have hsub : (⋃ n, B n) ⊆ {p : ℝ × ℝ |
      0 < |cubic 0 1 0 (-1) p.1 (p.2 ^ 2)| ∧
      |cubic 0 1 0 (-1) p.1 (p.2 ^ 2)| ≤ 1} := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨n, hn⟩
    rcases p with ⟨x,y⟩
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hn
    have ht : 0 < 2 * (2 : ℝ)^n := by positivity
    have hx1 : 1 < x := (hone n).trans_lt hx
    have hx0 : 0 < x := by linarith
    have hy1 : y < 1 := by
      have hh : (2 * (2 : ℝ)^n)⁻¹ ≤ (1 : ℝ)⁻¹ :=
        (inv_le_inv₀ ht (by norm_num)).2 (by linarith [hone n])
      simpa using hy'.trans_le hh
    have hxy : x * y ≤ 1 := by
      calc
        x * y ≤ (2 * (2 : ℝ)^n) * y := mul_le_mul_of_nonneg_right hx' hy.le
        _ ≤ (2 * (2 : ℝ)^n) * (2 * (2 : ℝ)^n)⁻¹ :=
          mul_le_mul_of_nonneg_left hy'.le ht.le
        _ = 1 := mul_inv_cancel₀ ht.ne'
    have hpos : 0 < x^2 * y^2 - (y^2)^3 := by
      have hfac : 0 < y^2 * (x - y^2) * (x + y^2) := by
        have hyy : y^2 < 1 := by nlinarith [mul_pos hy (sub_pos.mpr hy1)]
        exact mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)
      convert hfac using 1 <;> ring
    have hbound : x^2 * y^2 - (y^2)^3 ≤ 1 := by
      have hsq : (x * y)^2 ≤ 1 := by
        have h0 : 0 ≤ x * y := by positivity
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr hxy)]
      have he : (x*y)^2 = x^2*y^2 := by ring
      rw [he] at hsq
      exact sub_le_self _ (by positivity) |>.trans hsq
    have hc : cubic 0 1 0 (-1) x (y^2) = x^2 * y^2 - (y^2)^3 := by
      norm_num [cubic, sub_eq_add_neg]
    change 0 < |cubic 0 1 0 (-1) x (y^2)| ∧ |cubic 0 1 0 (-1) x (y^2)| ≤ 1
    rw [hc, abs_of_pos hpos]
    exact ⟨hpos, hbound⟩
  have hu : volume (⋃ n, B n) = ⊤ := by
    rw [measure_iUnion hdis hmeas]
    simp_rw [hvol]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
  exact top_unique (hu ▸ measure_mono hsub)
