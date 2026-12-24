import OMAStatements.S_mo_267520

open OMA.S_mo_267520

namespace OMA.P_mo_267520

lemma a_diff : Differentiable ℝ a :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)

lemma b_zero (t : ℝ) (ht : t < 0 ∨ 1 < t) : b t = 0 := by
  unfold b
  rcases ht with ht | ht
  · have h : a =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [h.deriv_eq]; simp
  · have h : a =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [h.deriv_eq]; simp

lemma C_fderiv (x u : Phase) : fderiv ℝ C x u = -u := by
  have h : HasFDerivAt C (-ContinuousLinearMap.id ℝ Phase) x := by
    have := (hasFDerivAt_id (𝕜 := ℝ) x).neg
    exact this
  rw [h.fderiv]; rfl

end OMA.P_mo_267520

open OMA.P_mo_267520 in
theorem OMA.solution : type_of% @OMA.S_mo_267520.main := by
  refine ⟨Real.smoothTransition.contDiff, b_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    constructor
    · have h1 : HasDerivAt (fun s : ℝ => x.1 + s * x.2 + a s) (x.2 + b t) t := by
        have := (((hasDerivAt_id t).mul_const x.2).const_add x.1).add (a_diff t).hasDerivAt
        refine this.congr_deriv ?_
        simp [b]
      have h2 : deriv (fun p => H t (trajectory x t).1 p) (trajectory x t).2 = x.2 + b t := by
        have : HasDerivAt (fun p : ℝ => p ^ 2 / 2 + b t * p) (x.2 + b t) x.2 := by
          have := ((hasDerivAt_pow 2 x.2).div_const 2).add ((hasDerivAt_id x.2).const_mul (b t))
          refine this.congr_deriv ?_
          first | ring | (norm_num; done) | (simp; ring) | (norm_num; ring)
        exact this.deriv
      rw [h2]
      exact h1
    · have h2 : deriv (fun q => H t q (trajectory x t).2) (trajectory x t).1 = 0 := by
        simp [H]
      rw [h2, neg_zero]
      exact hasDerivAt_const t x.2
  · intro x t ht
    simp [trajectory, free, a, Real.smoothTransition.zero_of_nonpos ht]
  · intro x t ht
    simp only [trajectory, free, S, a, Real.smoothTransition.one_of_one_le ht]
    ext <;> simp; ring
  · refine ⟨fun x => neg_neg x, fun x => neg_neg x, contDiff_neg, contDiff_neg, ?_⟩
    intro x u v
    rw [C_fderiv, C_fderiv]
    simp [omega]
  · intro h
    have := congrFun h (0, 0)
    simp [C, S] at this
    norm_num at this
