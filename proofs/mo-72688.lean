import OMAStatements.S_mo_72688
import Mathlib
open MeasureTheory Set OMA.S_mo_72688 intervalIntegral
theorem OMA.solution : type_of% @OMA.S_mo_72688.main := by
  intro Ω m P _ X a b k T M hk hT hX f hreg hf hg hM
  obtain ⟨F, -, -, -, law⟩ := hX.law
  have dyn p (hp : ContDiff ℝ 2 p) (hfin : finiteTest P X a b p T) u (hu : u ∈ Icc 0 T) : mean P X p u = mean P X p 0 + ∫ r in (0:ℝ)..u, mean P X (gen a b p) r := by
    simpa [mean] using law p hp hfin 0 ⟨le_rfl, hT.le⟩ u hu univ .univ
  have hi := (hf T ⟨hT.le, le_rfl⟩).2.2.2
  have := norm_integral_le_of_norm_le (μ := volume) hT.le (f := fun u => mean P X (gen a b f) u - mean P X (gen a b f) 0) (g := (· * M)) (.of_forall fun u hu => ?_) ((continuous_mul_const M).intervalIntegrable ..)
  · rw [integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id] at this; rw [dyn f (contDiff_id.pow k) hf T ⟨hT.le, le_rfl⟩]
    simp at this; convert this using 2 <;> ring
  rw [dyn _ hreg hg u ⟨hu.1.le, hu.2⟩, add_sub_cancel_left]
  have := norm_integral_le_of_norm_le_const (f := mean P X (gen a b (gen a b f))) fun v hv => hM v (by rw [uIoc_of_le hu.1.le] at hv; exact ⟨hv.1.le, hv.2.trans hu.2⟩)
  rwa [sub_zero, abs_of_pos hu.1, mul_comm] at this
