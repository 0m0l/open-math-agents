import OMAStatements.S_mo_277168
import Mathlib

open Filter MeasureTheory OMA.S_mo_277168

private lemma second_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ} {x0 : ℝ}
    (hC2 : ContDiff ℝ 2 φ) (hloc : IsLocalMax φ x0) :
    deriv (deriv φ) x0 ≤ 0 := by
  by_contra hgt; push Not at hgt
  have hdx0 : deriv φ x0 = 0 := hloc.deriv_eq_zero
  have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) x0) x0 :=
    hC2.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hd2.hasDerivWithinAt (s := Set.Ioi x0))
  rw [show Set.Ioi x0 \ {x0} = Set.Ioi x0 by ext s; simp] at hsl
  have hmem : ∀ᶠ y in nhdsWithin x0 (Set.Ioi x0), 0 < deriv φ y := by
    filter_upwards [hsl.eventually (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with y hy hygt
    rw [slope_def_field, hdx0, sub_zero, div_pos_iff_of_pos_right (by linarith [Set.mem_Ioi.mp hygt])] at hy
    exact hy
  obtain ⟨δ1, hδ1, hsub1⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  obtain ⟨δ2, hδ2, hsub2⟩ := Metric.mem_nhds_iff.mp hloc
  set y1 := x0 + min (δ1 / 2) (δ2 / 2)
  have hy1_gt : x0 < y1 := by simp only [y1]; linarith [lt_min (half_pos hδ1) (half_pos hδ2)]
  have hstrict : StrictMonoOn φ (Set.Icc x0 y1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x0 y1) hC2.continuous.continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    have hd : dist y x0 < δ1 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have : y1 - x0 ≤ δ1 / 2 := by simp only [y1]; linarith [min_le_left (δ1 / 2) (δ2 / 2)]
      linarith [hy.2]
    exact hsub1 ⟨hd, hy.1⟩
  have hlt := hstrict ⟨le_rfl, hy1_gt.le⟩ ⟨hy1_gt.le, le_rfl⟩ hy1_gt
  have hle : φ y1 ≤ φ x0 := hsub2 (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy1_gt)]
    simp only [y1]; linarith [min_le_right (δ1 / 2) (δ2 / 2)])
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_277168.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) c_1(TX_0) sign obstruction and discriminant positivity
    intro μ ω1 ω2 c1 c2 d
    refine ⟨?_, ?_⟩
    · intro h1 h2 hc1 hc2
      refine ⟨fun ⟨hl, hz⟩ => ?_, fun ⟨hp, hn⟩ => ?_, fun ⟨hl, hp⟩ => ?_⟩
      · have hμ0 : μ = 0 := (mul_eq_zero.mp (hc2.symm.trans hz)).resolve_right h2.ne'
        subst hμ0; linarith
      · have hμp : 0 < μ := pos_of_mul_pos_left (hc1 ▸ hp) h1.le
        linarith [mul_pos hμp h2]
      · have hμn : μ < 0 := neg_of_mul_neg_left (hc1 ▸ hl) h1.le
        linarith [mul_neg_of_neg_of_pos hμn h2]
    · intro hd
      have hpos : (0 : ℤ) < (d : ℤ) - 1 := by omega
      exact mul_pos (by norm_num) (pow_pos hpos 3)
  · -- (2) Fiberwise scaling ODE f' = -f + I
    intro f I M s hIc hf
    have hsol : ∀ t : ℝ, f t = Real.exp (-t) * (f 0 + ∫ r in (0 : ℝ)..t, Real.exp r * I r) := by
      intro t
      let g : ℝ → ℝ := fun u => Real.exp u * f u
      have hgd : ∀ u : ℝ, HasDerivAt g (Real.exp u * I u) u := fun u =>
        ((Real.hasDerivAt_exp u).mul (hf u)).congr_deriv (by ring)
      have hc : Continuous (fun r : ℝ => Real.exp r * I r) := Real.continuous_exp.mul hIc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hgd u) (hc.intervalIntegrable 0 t)
      simp only [g, Real.exp_zero, one_mul] at hftc
      have heq : Real.exp t * f t = f 0 + ∫ r in (0 : ℝ)..t, Real.exp r * I r := by linarith
      have hm := congrArg (fun z : ℝ => Real.exp (-t) * z) heq
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
    refine ⟨hsol s, ?_, ?_⟩
    · intro hI0
      have hfn : f = fun t => Real.exp (-t) * f 0 := funext fun t => by
        rw [hsol t]; simp [hI0]
      refine ⟨congrFun hfn s, ?_⟩
      rw [hfn]
      have ht : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using ht.mul_const (f 0)
    · intro hs hM hIbd
      have hbd1 : |f s| ≤ Real.exp (-s) * |f 0| + (1 - Real.exp (-s)) * M := by
        rw [hsol s, abs_mul, abs_of_pos (Real.exp_pos (-s))]
        have hint_bd : |∫ r in (0 : ℝ)..s, Real.exp r * I r| ≤ ∫ r in (0 : ℝ)..s, Real.exp r * M := by
          calc |∫ r in (0 : ℝ)..s, Real.exp r * I r|
              ≤ ∫ r in (0 : ℝ)..s, |Real.exp r * I r| :=
                intervalIntegral.abs_integral_le_integral_abs hs
            _ ≤ ∫ r in (0 : ℝ)..s, Real.exp r * M := by
                refine intervalIntegral.integral_mono_on hs
                  ((Real.continuous_exp.mul hIc).abs.intervalIntegrable 0 s)
                  ((Real.continuous_exp.mul continuous_const).intervalIntegrable 0 s) fun r hr => ?_
                rw [abs_mul, abs_of_pos (Real.exp_pos r)]
                exact mul_le_mul_of_nonneg_left (hIbd r hr) (Real.exp_pos r).le
        have hint_val : ∫ r in (0 : ℝ)..s, Real.exp r * M = (Real.exp s - 1) * M := by
          have hd : ∀ r ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun u => Real.exp u * M) (Real.exp r * M) r :=
            fun r _ => (Real.hasDerivAt_exp r).mul_const M
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((Real.continuous_exp.mul continuous_const).intervalIntegrable 0 s), Real.exp_zero]; ring
        rw [hint_val] at hint_bd
        have htri : |f 0 + ∫ r in (0 : ℝ)..s, Real.exp r * I r| ≤ |f 0| + (Real.exp s - 1) * M :=
          (abs_add_le _ _).trans (by linarith [hint_bd])
        have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-s)).le
        have hsimp : Real.exp (-s) * (|f 0| + (Real.exp s - 1) * M) =
            Real.exp (-s) * |f 0| + (1 - Real.exp (-s)) * M := by
          have hexp : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination M * hexp
        linarith
      refine ⟨hbd1, hbd1.trans ?_⟩
      have he_nn : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
      have he_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : |f 0| ≤ max |f 0| M := le_max_left _ _
      have h2 : M ≤ max |f 0| M := le_max_right _ _
      nlinarith
  · -- (3) Relative volume log properties
    intro n a b c lam ha hb hc hlam
    refine ⟨by simp [volLog, div_self ha.ne'],
      by simp [volLog, Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne'],
      by simp only [volLog, Real.log_div ha.ne' hc.ne', Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' hc.ne']; ring,
      by rw [volLog, Real.log_div (mul_pos (pow_pos hlam n) ha).ne' hb.ne',
        Real.log_mul (pow_pos hlam n).ne' ha.ne', Real.log_pow, volLog, Real.log_div ha.ne' hb.ne']; ring⟩
  · -- (4) Matrix determinant monotonicity for negative KE uniqueness
    intro n a h φ ha hah hlog
    have hpa : 0 < ∏ i : Fin n, a i := Finset.prod_pos fun i _ => ha i
    have hpah : 0 < ∏ i : Fin n, (a i + h i) := Finset.prod_pos fun i _ => hah i
    refine ⟨?_, ?_⟩
    · intro hle
      have hprod : ∏ i : Fin n, (a i + h i) ≤ ∏ i : Fin n, a i :=
        Finset.prod_le_prod (fun i _ => (hah i).le) (fun i _ => by linarith [hle i])
      rw [← hlog]
      exact Real.log_nonpos (div_nonneg hpah.le hpa.le) ((div_le_one hpa).mpr hprod)
    · intro hge
      have hprod : ∏ i : Fin n, a i ≤ ∏ i : Fin n, (a i + h i) :=
        Finset.prod_le_prod (fun i _ => (ha i).le) (fun i _ => by linarith [hge i])
      rw [← hlog]
      exact Real.log_nonneg ((one_le_div hpa).mpr hprod)
  · -- (5) 1D Yau-Aubin uniqueness for negative KE potential
    intro φ g a b hab hC2 hg ha hb heq x hx
    have hle0 : φ x ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hC2.continuous.continuousOn
      have hpx0 : 0 < φ x0 := lt_of_lt_of_le hpos (hmax hx)
      have ha_lt : a < x0 := by
        by_contra h0; have : x0 = a := le_antisymm (le_of_not_gt h0) hx0.1; rw [this, ha] at hpx0; linarith
      have hb_lt : x0 < b := by
        by_contra h0; have : x0 = b := le_antisymm hx0.2 (le_of_not_gt h0); rw [this, hb] at hpx0; linarith
      have hloc : IsLocalMax φ x0 := by
        filter_upwards [Icc_mem_nhds ha_lt hb_lt] with y hy; exact hmax hy
      have hd2 : deriv (deriv φ) x0 ≤ 0 := second_deriv_nonpos_of_isLocalMax hC2 hloc
      have hexp_le : Real.exp (φ x0) ≤ 1 := by
        rw [heq x0 hx0]; linarith [div_nonpos_of_nonpos_of_nonneg hd2 (hg x0 hx0).le]
      linarith [Real.one_lt_exp_iff.mpr hpx0]
    have hge0 : 0 ≤ φ x := by
      by_contra hneg; push Not at hneg
      obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hC2.continuous.continuousOn
      have hpx0 : φ x0 < 0 := lt_of_le_of_lt (hmin hx) hneg
      have ha_lt : a < x0 := by
        by_contra h0; have : x0 = a := le_antisymm (le_of_not_gt h0) hx0.1; rw [this, ha] at hpx0; linarith
      have hb_lt : x0 < b := by
        by_contra h0; have : x0 = b := le_antisymm hx0.2 (le_of_not_gt h0); rw [this, hb] at hpx0; linarith
      have hloc : IsLocalMax (fun y => -φ y) x0 := by
        filter_upwards [Icc_mem_nhds ha_lt hb_lt] with y hy
        exact neg_le_neg (hmin hy)
      have hd2_neg : deriv (deriv (fun y => -φ y)) x0 ≤ 0 :=
        second_deriv_nonpos_of_isLocalMax hC2.neg hloc
      have hd2_eq : deriv (deriv (fun y => -φ y)) x0 = -deriv (deriv φ) x0 := by
        have h1 : deriv (fun y => -φ y) = -deriv φ := funext fun y => deriv.neg
        rw [h1]; exact deriv.neg
      have hd2 : 0 ≤ deriv (deriv φ) x0 := by linarith
      have hexp_ge : 1 ≤ Real.exp (φ x0) := by
        rw [heq x0 hx0]; linarith [div_nonneg hd2 (hg x0 hx0).le]
      linarith [Real.exp_lt_one_iff.mpr hpx0]
    linarith
