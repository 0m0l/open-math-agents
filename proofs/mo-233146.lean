import OMAStatements.S_mo_233146
import Mathlib.Tactic.Ring

open Set OMA.S_mo_233146

theorem OMA.solution : type_of% @OMA.S_mo_233146.main := by
  constructor
  · intro x
    refine ⟨by simp [value], by unfold value; fun_prop, ?_⟩
    intro t _
    simpa [value, mul_comm] using (((hasDerivAt_id' t).sub_const 1).mul_const |x|).exp
  intro u hu t ht
  have he : u t = value t := by
    funext x
    obtain ⟨h1,hc,hd⟩ := hu x
    let f := fun s => u s x * Real.exp ((1 - s) * |x|)
    have cf : ContinuousOn f (Icc t 1) :=
      (hc.mono (Icc_subset_Icc_left ht.1.le)).mul (by fun_prop)
    have df (s : ℝ) (hs : s ∈ Ioo t 1) : HasDerivAt f 0 s := by
      have h := (hd s ⟨ht.1.trans hs.1, hs.2⟩).fun_mul
        (((hasDerivAt_id' s).const_sub 1).mul_const |x|).exp
      convert! h using 1 <;> first | rfl | ring
    obtain ⟨c,_,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht.2 cf df
    have hz : f 1 - f t = 0 := by
      rw [eq_div_iff (sub_ne_zero.mpr ht.2.ne'), zero_mul] at h
      exact h.symm
    have hv := (sub_eq_zero.mp hz).symm
    simp only [f, h1, sub_self, zero_mul, Real.exp_zero, one_mul] at hv
    rw [value, show (t - 1) * |x| = -((1 - t) * |x|) by ring, Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left hv
  refine ⟨he, fun h => ?_⟩
  rw [he] at h
  have hlog := (h.log (Real.exp_pos _).ne').const_mul (t - 1)⁻¹
  simp only [value, Real.log_exp, inv_mul_cancel_left₀ (sub_ne_zero.mpr ht.2.ne)] at hlog
  exact not_differentiableAt_abs_zero hlog
