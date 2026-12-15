import OMAStatements.S_mo_433664
import Mathlib

/-!
The map g t = pi * sqrt (t * (1 - t)) is continuous with g 0 = 0 and is positive on (0, 1),
so it tends to 0 from the right along the right neighbourhoods of 0; then 1 / g tends to
infinity since inversion sends right neighbourhoods of 0 to atTop.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hc : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
    have h0 := h.tendsto 0
    simp only [zero_mul, Real.sqrt_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.pi * Real.sqrt (t * (1 - t)) ∈ Set.Ioi 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos ht.1 (by linarith [ht.2])))
  have hg := tendsto_nhdsWithin_iff.2 ⟨hc, hpos⟩
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp hg
