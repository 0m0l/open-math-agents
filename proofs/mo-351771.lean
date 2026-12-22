import OMAStatements.S_mo_351771
import Mathlib
open Filter
theorem OMA.solution : type_of% @OMA.S_mo_351771.main := by
  rintro ⟨A, hA, hb⟩
  have := Ioo_mem_nhdsGT (zero_lt_one' ℝ)
  refine not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono' _ (mem_of_superset this fun t ht => ?_) (Real.tendsto_log_nhdsGT_zero.const_mul_atBot two_pos)) (A 0) ((hA 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, mem_of_superset this fun t ht => ?_⟩))
  · have := hb t (by simp [abs_of_pos ht.1, ht.2]) (by simp [ht.1.ne'])
    simp [abs_of_pos ht.1, Real.log_pow] at this ⊢
    linarith
  · simp [abs_of_pos ht.1, ht.2]
