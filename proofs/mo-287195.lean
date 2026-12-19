import OMAStatements.S_mo_287195

open OMA.S_mo_287195
open Filter
open scoped Topology

namespace OMA.P_mo_287195

noncomputable def Y (e t : ℝ) : ℝ := 1 + e⁻¹ - (t + e)⁻¹

lemma Y_pos (e t : ℝ) (he : 0 < e) (ht : 0 ≤ t) : 0 < Y e t := by
  have h : (t + e)⁻¹ ≤ e⁻¹ := inv_anti₀ he (by linarith)
  unfold Y
  linarith

lemma Y_deriv (e t : ℝ) (he : 0 < e) (ht : 0 ≤ t) :
    HasDerivAt (Y e) (1 / (t + e)^2) t := by
  have hne : t + e ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).add_const e).fun_inv hne
  have h' := h.const_sub (1 + e⁻¹)
  convert h' using 1 <;> first | rfl | ring | simp [neg_div]

end OMA.P_mo_287195

open OMA.P_mo_287195

theorem OMA.solution : type_of% @OMA.S_mo_287195.main := by
  refine ⟨fun e t => (Y e t)⁻¹, Y, fun e t => (1 - (Y e t)^3)/3, ?_, ?_⟩
  · intro e he
    have h0 : Y e 0 = 1 := by simp [Y]
    refine ⟨by simp [h0], h0, by norm_num [h0], ?_⟩
    intro t ht
    have hp := Y_pos e t he ht
    have hn := ne_of_gt hp
    have hy := Y_deriv e t he ht
    refine ⟨?_, ?_, ?_⟩
    · convert hy.fun_inv hn using 1 <;> first | rfl | ring | (simp [div_eq_mul_inv, inv_pow] <;> ring)
    · simpa [inv_mul_cancel₀ hn] using hy
    · have h := ((hy.fun_pow 3).const_sub 1).div_const 3
      convert h using 1 <;> first | rfl | (norm_num <;> ring)
  · intro t ht
    have h := (tendsto_inv_nhdsGT_zero : Tendsto (fun e : ℝ => e⁻¹) (𝓝[>] (0 : ℝ)) atTop)
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 h (b + t⁻¹), self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with e he1 he2
    have he : 0 < e := he2
    have hb : (t + e)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith)
    unfold Y
    linarith
