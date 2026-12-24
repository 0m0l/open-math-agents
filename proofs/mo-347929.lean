import OMAStatements.S_mo_347929

namespace LipschitzHelper

private theorem bound {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nontrivial X]
    (f : X ≃ Y) {a b : NNReal} (ha : LipschitzWith a f) (hb : LipschitzWith b f.symm) :
    1 ≤ (a : ℝ) * b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h := (hb.comp ha).dist_le_mul_of_le (le_refl (dist x y))
  apply le_of_mul_le_mul_right _ (dist_pos.mpr hxy)
  simpa only [one_mul, Function.comp_apply, Equiv.symm_apply_apply, NNReal.coe_mul,
    mul_comm (b : ℝ) (a : ℝ)] using h

end LipschitzHelper

theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g Kf Kfi Kg Kgi hf hfi hg hgi
  letI : Nontrivial Y := f.injective.nontrivial
  have h := LipschitzHelper.bound f hf hfi
  have k := LipschitzHelper.bound g hg hgi
  have hmax : 1 ≤ max (Kf : ℝ) (Kfi : ℝ) := by
    by_contra! hlt
    obtain ⟨ha, hb⟩ := max_lt_iff.mp hlt
    exact (not_lt_of_ge h) (by simpa using
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha.le hb Kfi.property zero_lt_one))
  have pf : 0 < (Kf : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le h) Kfi.property
  have pg : 0 < (Kg : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le k) Kgi.property
  refine ⟨h, Real.log_nonneg hmax, hg.comp hf, hfi.comp hgi, ?_⟩
  simp only [NNReal.coe_mul]
  rw [← Real.log_mul (zero_lt_one.trans_le hmax).ne' (pg.trans_le (le_max_left _ _)).ne']
  apply Real.log_le_log ((mul_pos pg pf).trans_le (le_max_left _ _))
  apply max_le
  · rw [mul_comm (Kg : ℝ)]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) pg.le (zero_le_one.trans hmax)
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) Kgi.property (zero_le_one.trans hmax)
