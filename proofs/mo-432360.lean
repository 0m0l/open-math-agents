import OMAStatements.S_mo_432360

open Set Filter OMA.S_mo_432360
open scoped Topology

private theorem inc_from_zero {f d : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (d t) t)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ d t) {t : ℝ} (ht : 0 ≤ t) : f 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))
  exact hm (by simp) ht ht

private theorem exp_neg_deriv (t : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
  simpa [Function.comp_def,Pi.neg_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg

private theorem exp_neg_integral (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) := by
  simp

theorem OMA.solution : type_of% @OMA.S_mo_432360.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro S I R flow s0 i0 r0
    have hS (t : ℝ) (ht : 0 ≤ t) : S t ≤ 1 := by
      let d := fun t => Real.exp t * (S t * I t)
      have hd (z : ℝ) (hz : 0 ≤ z) :
          HasDerivAt (fun x => Real.exp x * (1 - S x)) (d z) z := by
        convert! (Real.hasDerivAt_exp z).mul
          ((hasDerivAt_const z (1 : ℝ)).sub (flow z hz).2.2.2.1) using 1
        simp [d]
        ring
      have h := inc_from_zero hd (fun x hx =>
        mul_nonneg (Real.exp_pos x).le (mul_nonneg (flow x hx).1 (flow x hx).2.1)) ht
      simp only [s0, sub_self, mul_zero] at h
      have := nonneg_of_mul_nonneg_right h (Real.exp_pos t)
      linarith
    have hI (t : ℝ) (ht : 0 ≤ t) : I t ≤ 1 := by
      have hd (x : ℝ) (hx : 0 ≤ x) := (flow x hx).2.2.2.2.1.neg
      have h := inc_from_zero hd (fun x hx => by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hS x hx)) (flow x hx).2.1,
          (flow x hx).2.1]) ht
      simpa [i0] using h
    have hR (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ R t := by
      have hd (x : ℝ) (hx : 0 ≤ x) :
          HasDerivAt (fun z => Real.exp z * R z) (Real.exp x * I x) x := by
        convert! (Real.hasDerivAt_exp x).mul (flow x hx).2.2.2.2.2 using 1
        ring
      have h := inc_from_zero hd (fun x hx => mul_nonneg (Real.exp_pos x).le (flow x hx).2.1) ht
      simpa [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos t),r0,mul_comm] using h
    let F := fun t => (S t - 1)^2 + (I t)^2 + R t
    let D := fun t => -(1 - S t * I t - S t) + (3/2 : ℝ) * (S t * I t - 3 * I t) + (I t - R t)
    let V := fun t => (1 - S t) + (3/2 : ℝ) * I t + R t
    have dV (t : ℝ) (ht : 0 ≤ t) : HasDerivAt V (D t) t := by
      have := (((hasDerivAt_const t (1:ℝ)).sub (flow t ht).2.2.2.1).add
        ((flow t ht).2.2.2.2.1.const_mul (3/2 : ℝ))).add (flow t ht).2.2.2.2.2
      simpa [V,D,Pi.add_def,Pi.sub_def] using this
    have bounds (T : ℝ) (hT : 0 ≤ T) :
        1 - Real.exp (-T) ≤ cumulative S I R T ∧ cumulative S I R T ≤ 5/2 := by
      have on {x : ℝ} (hx : x ∈ uIcc 0 T) : 0 ≤ x := (uIcc_of_le hT ▸ hx : x ∈ Icc 0 T).1
      have cs : ContinuousOn S (uIcc 0 T) := fun x hx =>
        (flow x (on hx)).2.2.2.1.continuousAt.continuousWithinAt
      have ci : ContinuousOn I (uIcc 0 T) := fun x hx =>
        (flow x (on hx)).2.2.2.2.1.continuousAt.continuousWithinAt
      have cr : ContinuousOn R (uIcc 0 T) := fun x hx =>
        (flow x (on hx)).2.2.2.2.2.continuousAt.continuousWithinAt
      have fct : ContinuousOn F (uIcc 0 T) := by dsimp [F]; fun_prop
      have dct : ContinuousOn D (uIcc 0 T) := by dsimp [D]; fun_prop
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => dV x (on hx)) dct.intervalIntegrable
      constructor
      · rw [← exp_neg_integral T]
        apply intervalIntegral.integral_mono_on hT ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-x))).intervalIntegrable _ _) fct.intervalIntegrable
        intro x hx
        dsimp [F]
        nlinarith [hR x hx.1, sq_nonneg (S x - 1),sq_nonneg (I x)]
      · have cmp : (∫ x in (0:ℝ)..T, F x) ≤ ∫ x in (0:ℝ)..T, -D x := by
          apply intervalIntegral.integral_mono_on hT fct.intervalIntegrable dct.neg.intervalIntegrable
          intro x hx
          obtain ⟨hs,hi,_,_⟩ := flow x hx.1
          have hs1 := hS x hx.1
          have hi1 := hI x hx.1
          dsimp [F,D]
          nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1),mul_nonneg hi (sub_nonneg.mpr hi1),
            mul_nonneg hi (sub_nonneg.mpr hs1)]
        rw [intervalIntegral.integral_neg, ftc] at cmp
        change (∫ x in (0:ℝ)..T, F x) ≤ _
        dsimp [V] at cmp
        rw [s0,i0,r0] at cmp
        linarith [hS T hT,(flow T hT).2.1,(flow T hT).2.2.1]
    refine ⟨bounds, ?_, ?_⟩
    · have lim : Tendsto (fun T : ℝ => (5/2 : ℝ) / T) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (5/2 : ℝ))).mul
          (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
      apply squeeze_zero' _ _ lim
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        exact div_nonneg (le_trans (by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le); linarith)
          (bounds t ht.le).1) ht.le
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        exact div_le_div_of_nonneg_right (bounds t ht.le).2 ht.le
    · intro hz
      let e := (1 - Real.exp (-1)) / 2
      have he : 0 < e := by
        have := Real.exp_lt_one_iff.mpr (show (-1:ℝ)<0 by norm_num)
        dsimp [e]; linarith
      obtain ⟨t,ht,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and (hz e he)).exists
      have low := (bounds t (by linarith)).1
      have cmp : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      dsimp [e] at he hb
      linarith
  · constructor
    · intro t ht
      refine ⟨by norm_num, by norm_num, (Real.exp_pos _).le, ?_, ?_, ?_⟩
      · simpa using hasDerivAt_const t (1 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using exp_neg_deriv t
    · intro T hT
      simp [cumulative]
