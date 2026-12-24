import OMAStatements.S_mo_433179

open OMA.S_mo_433179
open Filter Topology Asymptotics
open scoped Filter

namespace OMA.P_mo_433179

private lemma point_ne_one (t : ℝ) : point t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [point] at this

private lemma point_ne_zero (t : ℝ) : point t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [point] at this

private lemma point_inj : Function.Injective point := by
  intro x y h
  have := congrArg Complex.im h
  simpa [point] using this

private lemma polarAt_arg (z : ℂ) : polarAt z (Complex.arg z) :=
  Complex.norm_mul_exp_arg_mul_I z

private lemma polarAt_mul {z w : ℂ} {u v : ℝ} (hz : polarAt z u) (hw : polarAt w v) :
    polarAt (z * w) (u + v) := by
  unfold polarAt at hz hw ⊢
  calc
    (‖z * w‖ : ℂ) * Complex.exp (((u + v : ℝ) : ℂ) * Complex.I)
      = ((‖z‖ : ℂ) * (‖w‖ : ℂ)) * (Complex.exp ((u : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I)) := by
          rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = ((‖z‖ : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) * ((‖w‖ : ℂ) * Complex.exp ((v : ℂ) * Complex.I)) := by
          ring
    _ = z * w := by rw [hz, hw]

private lemma polarAt_pos_real_mul {c : ℝ} (hc : 0 < c) {z : ℂ} {u : ℝ} (hz : polarAt z u) :
    polarAt ((c : ℂ) * z) u := by
  unfold polarAt at hz ⊢
  rw [norm_mul, Complex.norm_of_nonneg hc.le, Complex.ofReal_mul, mul_assoc, hz]

private lemma polarAt_of_div {z w : ℂ} (hw : w ≠ 0) {u : ℝ} (hu : polarAt w u) :
    polarAt z (u + Complex.arg (z / w)) := by
  have hz : z = w * (z / w) := (mul_div_cancel₀ z hw).symm
  nth_rw 1 [hz]
  exact polarAt_mul hu (polarAt_arg (z / w))

private lemma zetaLimit_of_ne_zero {t u : ℝ} (hne : riemannZeta (point t) ≠ 0)
    (hu : polarAt (riemannZeta (point t)) u) : zetaLimit t u := by
  refine ⟨fun d => u + Complex.arg (riemannZeta (point t + d) / riemannZeta (point t)), ?_, ?_⟩
  · exact Eventually.of_forall fun d => polarAt_of_div hne hu
  · have hcont_z : ContinuousAt (fun d : ℝ => riemannZeta (point t + (d : ℂ))) 0 :=
      (differentiableAt_riemannZeta (by simpa using point_ne_one t)).continuousAt.comp
        (continuous_const.add Complex.continuous_ofReal).continuousAt
    have hdiv : Tendsto (fun d : ℝ => riemannZeta (point t + d) / riemannZeta (point t)) (𝓝[>] 0) (𝓝 1) := by
      have ht : Tendsto (fun d : ℝ => riemannZeta (point t + (d : ℂ))) (𝓝[>] 0) (𝓝 (riemannZeta (point t + 0))) :=
        hcont_z.tendsto.mono_left nhdsWithin_le_nhds
      simpa [div_self hne] using ht.div_const (riemannZeta (point t))
    have harg : Tendsto (fun d : ℝ => Complex.arg (riemannZeta (point t + d) / riemannZeta (point t)))
        (𝓝[>] 0) (𝓝 (Complex.arg 1)) :=
      (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp hdiv
    simpa [Complex.arg_one] using tendsto_const_nhds.add harg

private lemma differentiableAt_arg_one : DifferentiableAt ℝ Complex.arg 1 := by
  have hlog : DifferentiableAt ℝ Complex.log (1 : ℂ) :=
    (Complex.differentiableAt_log (by simp : (1 : ℂ) ∈ Complex.slitPlane)).restrictScalars ℝ
  have him : DifferentiableAt ℝ (fun z : ℂ => z.im) (Complex.log 1) :=
    Complex.imCLM.differentiableAt
  simpa only [Function.comp_def, Complex.log_im] using him.comp (1 : ℂ) hlog

private lemma riemannZeta_analyticOrderAt_ne_top (s : ℂ) (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hs ?_
  have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  simp [(analyticOn_riemannZeta 2 (by simp)).analyticOrderAt_eq_zero.mpr h2]

private lemma completedRiemannZeta_eventually_ne_zero (t : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, completedRiemannZeta (point t + d) ≠ 0 := by
  have hfin : ({0, 1} : Set ℂ).Finite := by simp
  have hU_conn : IsConnected (({0, 1} : Set ℂ)ᶜ) :=
    hfin.countable.isConnected_compl_of_one_lt_rank (by simp)
  have hU_open : IsOpen (({0, 1} : Set ℂ)ᶜ) := hfin.isClosed.isOpen_compl
  have hdiff : DifferentiableOn ℂ completedRiemannZeta ({0, 1}ᶜ) := fun z hz =>
    (differentiableAt_completedZeta (fun h => hz (by simp [h]))
      (fun h => hz (by simp [h]))).differentiableWithinAt
  have han : AnalyticOnNhd ℂ completedRiemannZeta ({0, 1}ᶜ) := hdiff.analyticOnNhd hU_open
  have h2z : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h2 : completedRiemannZeta 2 ≠ 0 := by
    intro h
    rw [riemannZeta_def_of_ne_zero (by norm_num), h, zero_div] at h2z
    exact h2z rfl
  have hcod : completedRiemannZeta ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (({0, 1} : Set ℂ)ᶜ) :=
    han.preimage_zero_mem_codiscreteWithin h2 (by norm_num) hU_conn
  have hpt_mem : point t ∈ (({0, 1} : Set ℂ)ᶜ) := by
    simp [point_ne_zero t, point_ne_one t]
  have hnhds : ∀ᶠ z in 𝓝[≠] (point t), completedRiemannZeta z ≠ 0 := by
    have h1 := mem_codiscreteWithin.mp hcod (point t) hpt_mem
    rw [Filter.disjoint_principal_right] at h1
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hpt_mem)] with z hz1 hz2 hc
    exact hz1 ⟨hz2, by simpa using hc⟩
  have htend : Tendsto (fun d : ℝ => point t + (d : ℂ)) (𝓝[>] 0) (𝓝[≠] (point t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : ContinuousAt (fun d : ℝ => point t + (d : ℂ)) 0 :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      simp [hd.ne']
  exact htend.eventually hnhds

private lemma pairB_not_tendsto_zero (t : ℝ) :
    ¬ Tendsto (fun d : ℝ => pairB (point t + d)) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have hnorm : Tendsto (fun d : ℝ => ‖pairB (point t + d)‖) (𝓝[>] 0) (𝓝 ‖(0 : ℂ)‖) :=
    h.norm
  have hconst : ∀ d : ℝ, ‖pairB (point t + d)‖ = 2 := by
    intro d
    unfold pairB
    rw [completedRiemannZeta_one_sub, ← two_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hexp : ‖Complex.exp ((Complex.arg (completedRiemannZeta (point t + d)) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    rw [h2, hexp, mul_one]
  simp only [hconst, norm_zero] at hnorm
  have h0 : (0 : ℝ) = 2 := tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) hnorm |>.symm
  norm_num at h0

private lemma exists_zetaLimit (t : ℝ) : ∃ u, zetaLimit t u := by
  have han : AnalyticAt ℂ riemannZeta (point t) := analyticOn_riemannZeta (point t) (point_ne_one t)
  have hord := riemannZeta_analyticOrderAt_ne_top (point t) (point_ne_one t)
  obtain ⟨h, hh, hh0, hfac⟩ := han.analyticOrderAt_ne_top.mp hord
  let m := analyticOrderNatAt riemannZeta (point t)
  refine ⟨Complex.arg (h (point t)),
    fun d => Complex.arg (h (point t)) + Complex.arg (h (point t + d) / h (point t)), ?_, ?_⟩
  · have htend : Tendsto (fun d : ℝ => point t + (d : ℂ)) (𝓝[>] 0) (𝓝 (point t)) := by
      have : ContinuousAt (fun d : ℝ => point t + (d : ℂ)) 0 :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [htend.eventually hfac, self_mem_nhdsWithin] with d hd (hd0 : 0 < d)
    rw [hd]
    have hsub : point t + (d : ℂ) - point t = (d : ℂ) := by ring
    rw [hsub]
    have hpow : (d : ℂ) ^ m = ((d ^ m : ℝ) : ℂ) := by norm_cast
    rw [hpow]
    exact polarAt_pos_real_mul (pow_pos hd0 m) (polarAt_of_div hh0 (polarAt_arg (h (point t))))
  · have htend : Tendsto (fun d : ℝ => point t + (d : ℂ)) (𝓝[>] 0) (𝓝 (point t)) := by
      have : ContinuousAt (fun d : ℝ => point t + (d : ℂ)) 0 :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun d : ℝ => h (point t + d) / h (point t)) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_self hh0] using (hh.continuousAt.tendsto.comp htend).div_const (h (point t))
    have harg : Tendsto (fun d : ℝ => Complex.arg (h (point t + d) / h (point t)))
        (𝓝[>] 0) (𝓝 (Complex.arg 1)) :=
      (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp hdiv
    simpa [Complex.arg_one] using tendsto_const_nhds.add harg

private lemma exists_differentiable_polarAt_strong :
    ∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannZeta (point t) ≠ 0 ∧ polarAt (riemannZeta (point t)) (a t) := by
  have han : AnalyticAt ℂ riemannZeta (point 0) := analyticOn_riemannZeta (point 0) (point_ne_one 0)
  have hord := riemannZeta_analyticOrderAt_ne_top (point 0) (point_ne_one 0)
  obtain ⟨h, hh, hh0, hfac⟩ := han.analyticOrderAt_ne_top.mp hord
  let m := analyticOrderNatAt riemannZeta (point 0)
  let c : ℂ := Complex.I ^ m * h (point 0)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero m Complex.I_ne_zero) hh0
  let a : ℝ → ℝ := fun t => Complex.arg c + Complex.arg (Complex.I ^ m * h (point t) / c)
  refine ⟨a, ?_, ?_⟩
  · have hpt_diff : DifferentiableAt ℝ (fun t : ℝ => point t) 0 := by
      have : (fun t : ℝ => point t) = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := rfl
      rw [this]
      exact (differentiableAt_const _).add
        (Complex.ofRealCLM.differentiableAt.mul_const Complex.I)
    have hh_diff : DifferentiableAt ℝ (fun t : ℝ => h (point t)) 0 :=
      (hh.differentiableAt.restrictScalars ℝ).comp 0 hpt_diff
    have hq_diff : DifferentiableAt ℝ (fun t : ℝ => Complex.I ^ m * h (point t) / c) 0 :=
      ((hh_diff.const_mul (Complex.I ^ m)).div_const c)
    have hq0 : Complex.I ^ m * h (point 0) / c = 1 := div_self hc
    have harg1 : DifferentiableAt ℝ Complex.arg (Complex.I ^ m * h (point 0) / c) := by
      rw [hq0]; exact differentiableAt_arg_one
    have harg_diff : DifferentiableAt ℝ (fun t : ℝ => Complex.arg (Complex.I ^ m * h (point t) / c)) 0 :=
      DifferentiableAt.comp (g := Complex.arg) (f := fun t : ℝ => Complex.I ^ m * h (point t) / c)
        0 harg1 hq_diff
    exact (differentiableAt_const _).add harg_diff
  · have htend : Tendsto point (𝓝[>] (0 : ℝ)) (𝓝 (point 0)) := by
      have hcont : Continuous point := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (point t) ≠ 0 :=
      htend.eventually (hh.continuousAt.eventually_ne hh0)
    filter_upwards [htend.eventually hfac, hne, self_mem_nhdsWithin] with t ht_fac ht_ne (ht0 : 0 < t)
    have hsub : point t - point 0 = (t : ℂ) * Complex.I := by
      simp [point]
    rw [ht_fac, hsub, mul_pow]
    have hpow : (t : ℂ) ^ m = ((t ^ m : ℝ) : ℂ) := by norm_cast
    rw [hpow]
    simp only [smul_eq_mul, mul_assoc]
    refine ⟨?_, ?_⟩
    · refine mul_ne_zero (by exact_mod_cast (pow_pos ht0 m).ne') ?_
      exact mul_ne_zero (pow_ne_zero m Complex.I_ne_zero) ht_ne
    · exact polarAt_pos_real_mul (pow_pos ht0 m) (polarAt_of_div hc (polarAt_arg c))

private lemma exists_branch_differentiable : ∃ a, branch a ∧ DifferentiableAt ℝ a 0 := by
  obtain ⟨a₀, ha₀_diff, ha₀_ev⟩ := exists_differentiable_polarAt_strong
  rw [eventually_nhdsWithin_iff] at ha₀_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp ha₀_ev
  let a : ℝ → ℝ := fun t => if t < δ then a₀ t else (exists_zetaLimit t).choose
  refine ⟨a, ?_, ?_⟩
  · intro t ht
    by_cases htd : t < δ
    · have hmem : t ∈ Metric.ball 0 δ := by simpa [Real.dist_eq, abs_of_pos ht] using htd
      obtain ⟨hne, hpol⟩ := hδ hmem ht
      have hzet := zetaLimit_of_ne_zero hne hpol
      simpa [a, htd] using hzet
    · simpa [a, htd] using (exists_zetaLimit t).choose_spec
  · refine ha₀_diff.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hδ_pos] with t (ht : t < δ)
    simp [a, ht]

private lemma riemannZeta_point_eventually_ne_zero_zero :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannZeta (point t) ≠ 0 := by
  obtain ⟨_, _, h⟩ := exists_differentiable_polarAt_strong
  filter_upwards [h] with t ht using ht.1

private lemma tendsto_mul_log_div_const_nhdsGT_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * Real.log (t / c)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_comm, Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h2 : Tendsto (fun t : ℝ => t * Real.log c) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const
      (Real.log c)
  have hsub : Tendsto (fun t : ℝ => t * Real.log t - t * Real.log c) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.sub h2
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.log_div ht.ne' hc.ne', mul_sub]

private lemma not_monotoneOn_lhs {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a 0) {S : Set ℝ}
    (hS : ∀ᶠ t in 𝓝[>] 0, t ∈ S) : ¬ MonotoneOn (lhs a) S := by
  intro hmono
  have htend_log : Tendsto (fun t : ℝ => t * Real.log (t / (2 * Real.pi * Real.exp 1))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_log_div_const_nhdsGT_zero (2 * Real.pi * Real.exp 1) (by positivity)
  have htend_lhs : Tendsto (lhs a) (𝓝[>] 0) (𝓝 (a 0 / Real.pi)) := by
    have hterm1 : Tendsto (fun t : ℝ => t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have : (fun t : ℝ => t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1))) =
          fun t : ℝ => (2 * Real.pi)⁻¹ * (t * Real.log (t / (2 * Real.pi * Real.exp 1))) := by
        ext t; ring
      rw [this]
      simpa using tendsto_const_nhds.mul htend_log
    have hterm2 : Tendsto (fun t : ℝ => a t / Real.pi) (𝓝[>] 0) (𝓝 (a 0 / Real.pi)) :=
      (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_const Real.pi
    unfold lhs
    simpa using hterm1.add hterm2
  have hlt_zero : ∀ᶠ t in 𝓝[>] 0, lhs a t < a 0 / Real.pi := by
    have hlog_bot : Tendsto (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1))) (𝓝[>] 0) atBot := by
      have hdiv : (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1))) =ᶠ[𝓝[>] 0]
          fun t : ℝ => Real.log t + (-Real.log (2 * Real.pi * Real.exp 1)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
        rw [Real.log_div ht.ne' hc.ne', sub_eq_add_neg]
      rw [tendsto_congr' hdiv]
      exact Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds
    have hslope : Tendsto (fun t : ℝ => (a t - a 0) / (Real.pi * t)) (𝓝[>] 0) (𝓝 (deriv a 0 / Real.pi)) := by
      have hs := (ha.hasDerivAt.tendsto_slope_zero).mono_left
        (nhdsWithin_mono 0 (fun _ (hx : 0 < _) => hx.ne'))
      have hs' := hs.div_const Real.pi
      refine hs'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [slope_def_field, smul_eq_mul, zero_add]
      field_simp
    have hbracket : Tendsto (fun t : ℝ => 1 / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) +
        (a t - a 0) / (Real.pi * t)) (𝓝[>] 0) atBot := by
      have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
      exact (hlog_bot.const_mul_atBot hc).atBot_add hslope
    filter_upwards [hbracket.eventually (eventually_lt_atBot 0), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have hmul := mul_neg_of_pos_of_neg ht0 ht
    have heq : lhs a t - a 0 / Real.pi = t * (1 / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) +
        (a t - a 0) / (Real.pi * t)) := by
      unfold lhs
      field_simp
      ring
    linarith
  obtain ⟨t₂, ht₂S, ht₂_pos, ht₂_lt⟩ :=
    (Filter.Eventually.and hS (Filter.Eventually.and self_mem_nhdsWithin hlt_zero)).exists
  have ht₁_ev : ∀ᶠ t in 𝓝[>] 0, t ∈ S ∧ t < t₂ ∧ lhs a t₂ < lhs a t :=
    hS.and ((eventually_lt_nhds ht₂_pos).filter_mono nhdsWithin_le_nhds |>.and
      (htend_lhs.eventually (eventually_gt_nhds ht₂_lt)))
  obtain ⟨t₁, ht₁S, ht₁_lt, ht₁_gt⟩ := ht₁_ev.exists
  have := hmono ht₁S ht₂S ht₁_lt.le
  linarith

private lemma exists_strictMono_ne_one :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Tendsto f atTop atTop ∧ ∀ t, f t ≠ 1 := by
  let f : ℝ → ℝ := fun t => if t ≤ 0 then t else t + 2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [f]
    split_ifs with hx hy hy <;> linarith
  · refine (tendsto_atTop_add_const_right atTop 2 tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t (ht : 0 < t)
    simp [f, ht.not_ge]
  · intro t
    simp only [f]
    split_ifs with ht <;> linarith

private lemma lineZeros_finite (x y : ℝ) : (lineZeros x y).Finite := by
  have hcomp : IsCompact (point '' Set.Icc x y) :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hfin := hcomp.inter_riemannZetaZeros_finite
  refine (hfin.preimage point_inj.injOn).subset ?_
  intro t ht
  exact ⟨⟨t, ⟨ht.1.le, ht.2.1⟩, rfl⟩, ht.2.2⟩

private lemma zeroCount_add {x z y : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) :
    zeroCount x y = zeroCount x z + zeroCount z y := by
  unfold zeroCount
  have hunion : lineZeros x y = lineZeros x z ∪ lineZeros z y := by
    ext t
    simp only [lineZeros, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hxt, hty, hζ⟩
      by_cases htz : t ≤ z
      · exact Or.inl ⟨hxt, htz, hζ⟩
      · exact Or.inr ⟨lt_of_not_ge htz, hty, hζ⟩
    · rintro (⟨hxt, htz, hζ⟩ | ⟨hzt, hty, hζ⟩)
      · exact ⟨hxt, htz.trans hzy, hζ⟩
      · exact ⟨hxz.trans_lt hzt, hty, hζ⟩
  have hdisj : Disjoint (lineZeros x z) (lineZeros z y) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2.1, ht2.1]
  rw [hunion]
  exact finsum_mem_union hdisj (lineZeros_finite x z) (lineZeros_finite z y)

private lemma localSteps_sub_eq {D : Set ℝ} {F : ℝ → ℝ} (hD : localSteps D F) :
    ∀ k : ℕ, ∀ x ∈ D, ∀ y ∈ D, x < y → (lineZeros x y).ncard = k → F y - F x = zeroCount x y := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx y hy hxy hcard
    by_cases hsplit : ∃ z ∈ D, x < z ∧ z < y ∧ (lineZeros x z).Nonempty ∧ (lineZeros z y).Nonempty
    · obtain ⟨z, hz, hxz, hzy, hne1, hne2⟩ := hsplit
      have hunion : lineZeros x y = lineZeros x z ∪ lineZeros z y := by
        ext t
        simp only [lineZeros, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hxt, hty, hζ⟩
          by_cases htz : t ≤ z
          · exact Or.inl ⟨hxt, htz, hζ⟩
          · exact Or.inr ⟨lt_of_not_ge htz, hty, hζ⟩
        · rintro (⟨hxt, htz, hζ⟩ | ⟨hzt, hty, hζ⟩)
          · exact ⟨hxt, htz.trans hzy.le, hζ⟩
          · exact ⟨hxz.le.trans_lt hzt, hty, hζ⟩
      have hdisj : Disjoint (lineZeros x z) (lineZeros z y) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        linarith [ht1.2.1, ht2.1]
      have hsum_card : (lineZeros x z).ncard + (lineZeros z y).ncard = k := by
        rw [← hcard, hunion]
        exact (Set.ncard_union_eq hdisj (lineZeros_finite x z) (lineZeros_finite z y)).symm
      have hpos1 : 0 < (lineZeros x z).ncard := (Set.ncard_pos (lineZeros_finite x z)).mpr hne1
      have hpos2 : 0 < (lineZeros z y).ncard := (Set.ncard_pos (lineZeros_finite z y)).mpr hne2
      have h1 := ih _ (by omega) x hx z hz hxz rfl
      have h2 := ih _ (by omega) z hz y hy hzy rfl
      have hzc := zeroCount_add hxz.le hzy.le
      have : (zeroCount x y : ℝ) = zeroCount x z + zeroCount z y := by exact_mod_cast hzc
      linarith
    · exact hD x hx y hy hxy hsplit

private lemma localSteps_iff (D : Set ℝ) (hD : D ⊆ Set.Ioi 0) (F : ℝ → ℝ) :
    (∃ C : ℝ, ∀ t ∈ D, F t = (zeroCount 0 t : ℝ) + C) ↔ localSteps D F := by
  constructor
  · rintro ⟨C, hC⟩ x hx y hy hxy _
    rw [hC y hy, hC x hx]
    have hx0 : 0 ≤ x := (hD hx).le
    have hzc : (zeroCount 0 y : ℝ) = zeroCount 0 x + zeroCount x y := by
      exact_mod_cast zeroCount_add hx0 hxy.le
    linarith
  · intro hloc
    by_cases hne : D.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨F x₀ - zeroCount 0 x₀, fun t ht => ?_⟩
      rcases lt_trichotomy t x₀ with hlt | rfl | hgt
      · have hsub := localSteps_sub_eq hloc _ t ht x₀ hx₀ hlt rfl
        have ht0 : 0 ≤ t := (hD ht).le
        have hzc : (zeroCount 0 x₀ : ℝ) = zeroCount 0 t + zeroCount t x₀ := by
          exact_mod_cast zeroCount_add ht0 hlt.le
        linarith
      · ring
      · have hsub := localSteps_sub_eq hloc _ x₀ hx₀ t ht hgt rfl
        have hx0 : 0 ≤ x₀ := (hD hx₀).le
        have hzc : (zeroCount 0 t : ℝ) = zeroCount 0 x₀ + zeroCount x₀ t := by
          exact_mod_cast zeroCount_add hx0 hgt.le
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, fun _ h => h.elim⟩

private lemma corrected_eq_exactIndex_sub (g a : ℝ → ℝ) (t : ℝ) :
    corrected g a t = exactIndex g a t - 11/8 := by
  simp only [corrected, lhs, remainder, exactIndex]
  ring

private lemma remainder_not_eventually_zero {g : ℝ → ℝ} (hg : siegelPhase g) :
    ¬ ∀ᶠ t in atTop, remainder g t = 0 := by
  intro hev
  let h : ℝ → ℝ := fun t => t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8
  have heq_atTop : g =ᶠ[atTop] h := by
    filter_upwards [hev, eventually_gt_atTop 0] with t ht _
    unfold remainder lhs at ht
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have : g t = t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 := by
      field_simp at ht ⊢
      linarith
    exact this
  obtain ⟨T, hT⟩ := eventually_atTop.mp heq_atTop
  have heq_nhds' : g =ᶠ[𝓝 (max T 1 + 1)] h := by
    filter_upwards [Ioi_mem_nhds (by linarith : max T 1 < max T 1 + 1)] with t (ht : max T 1 < t)
    exact hT t (le_trans (le_max_left T 1) ht.le)
  have hg_an : AnalyticOnNhd ℝ g (Set.Ioi 0) := fun t _ => hg.1 t (Set.mem_univ t)
  have hh_an : AnalyticOnNhd ℝ h (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have h1 : AnalyticAt ℝ (fun x => x / (2 * Real.pi * Real.exp 1)) t :=
      (analyticAt_id (𝕜 := ℝ) (z := t)).div_const (c := 2 * Real.pi * Real.exp 1)
    have h2 : AnalyticAt ℝ (fun x => x / 2) t :=
      (analyticAt_id (𝕜 := ℝ) (z := t)).div_const (c := 2)
    exact (h2.mul (h1.log (div_pos ht (by positivity)))).sub analyticAt_const
  have heqOn : Set.EqOn g h (Set.Ioi 0) :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hh_an isPreconnected_Ioi
      (Set.mem_Ioi.mpr (by positivity)) heq_nhds'
  have htend_g : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [hg.2.1] using
      (hg.1 0 (Set.mem_univ 0)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htend_h : Tendsto h (𝓝[>] 0) (𝓝 (-Real.pi / 8)) := by
    have hlog_mul : Tendsto (fun t : ℝ => t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have hsub := (tendsto_mul_log_div_const_nhdsGT_zero (2 * Real.pi * Real.exp 1)
        (by positivity)).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      ring
    simpa [h, neg_div] using hlog_mul.sub_const (Real.pi / 8)
  have htend_gh : Tendsto g (𝓝[>] 0) (𝓝 (-Real.pi / 8)) :=
    htend_h.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (heqOn ht).symm)
  have hzero : (0 : ℝ) = -Real.pi / 8 := tendsto_nhds_unique htend_g htend_gh
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

private lemma conjunct9 {g : ℝ → ℝ} (hg : siegelPhase g) :
    (¬ ∀ᶠ t in atTop, remainder g t = 0) ∧
    (∀ (a : ℝ → ℝ) (t n : ℝ), g t + a t = (n - 3/2) * Real.pi ↔
      lhs a t + remainder g t = n - 11/8) ∧
    (remainder g =O[atTop] (fun t => t⁻¹) →
      ∀ (D : Set ℝ) (a N : ℝ → ℝ),
      (∀ t ∈ D, exactIndex g a t = N t) →
      (fun t => lhs a t - (N t - 11/8)) =O[atTop ⊓ 𝓟 D] (fun t => t⁻¹)) ∧
    (remainder g =O[atTop] (fun t => t⁻¹) →
      ∀ a : ℝ → ℝ, localSteps betweenZeros (exactIndex g a) →
      (∃ b ∈ betweenZeros, exactIndex g a b = (zeroCount 0 b : ℝ) + 1/2) →
      (fun t => (zeroCount 0 t : ℝ) - (lhs a t + 7/8))
        =O[atTop ⊓ 𝓟 betweenZeros] (fun t => t⁻¹)) := by
  refine ⟨remainder_not_eventually_zero hg, ?_, ?_, ?_⟩
  · intro a t n
    simp only [remainder, lhs]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    constructor <;> intro h
    · field_simp; linarith
    · field_simp at h ⊢; linarith
  · intro hO D a N hN
    have hO' : (fun t => -remainder g t) =O[atTop ⊓ 𝓟 D] (fun t => t⁻¹) :=
      (hO.mono inf_le_left).neg_left
    refine hO'.congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_inf_of_right (mem_principal_self D)] with t ht
    have heq : lhs a t - (N t - 11/8) = -remainder g t := by
      have := hN t ht
      simp only [exactIndex, remainder, lhs] at this ⊢
      rw [← this]
      ring
    exact heq.symm
  · intro hO a hloc ⟨b, hb, hbeq⟩
    have hsub : betweenZeros ⊆ Set.Ioi 0 := fun _ h => h.1
    obtain ⟨C, hC⟩ := (localSteps_iff betweenZeros hsub (exactIndex g a)).mpr hloc
    have hC_val : C = 1/2 := by
      have := hC b hb
      linarith
    have hN : ∀ t ∈ betweenZeros, exactIndex g a t = (zeroCount 0 t : ℝ) + 1/2 := by
      intro t ht
      rw [hC t ht, hC_val]
    have hO' : (fun t => -remainder g t) =O[atTop ⊓ 𝓟 betweenZeros] (fun t => t⁻¹) :=
      (hO.mono inf_le_left).neg_left
    have hO'' : (fun t => lhs a t - (((zeroCount 0 t : ℝ) + 1/2) - 11/8)) =O[atTop ⊓ 𝓟 betweenZeros]
        (fun t => t⁻¹) := by
      refine hO'.congr' ?_ EventuallyEq.rfl
      filter_upwards [mem_inf_of_right (mem_principal_self betweenZeros)] with t ht
      have := hN t ht
      simp only [exactIndex, remainder, lhs] at this ⊢
      rw [← this]
      ring
    refine hO''.neg_left.congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun t => ?_
    ring

private lemma conclusions_of_branch {g a : ℝ → ℝ} (ha : branch a) : conclusions g a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 2a
    intro t ht
    obtain ⟨v, hv_pol, hv_lim⟩ := ha t ht.1
    refine ⟨v, hv_pol, hv_lim, fun n => ?_⟩
    unfold phaseLabel
    have hadd : Tendsto (fun d => g t + v d) (𝓝[>] 0) (𝓝 (g t + a t)) :=
      tendsto_const_nhds.add hv_lim
    constructor
    · intro h
      rwa [h] at hadd
    · intro h
      exact tendsto_nhds_unique hadd h
  · -- Part 2b
    intro t _ n hn
    unfold phaseLabel at hn
    have heq : lhs a t - ((n : ℝ) - 11/8) = -remainder g t := by
      simp only [remainder, lhs]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      linarith
    refine ⟨heq, ?_⟩
    constructor <;> intro h <;> linarith
  · -- Part 2c
    intro C hC
    have hC' : ∀ᶠ t in atTop, 0 < t ∧ (C / Real.pi) / t ^ 3 < 1 / (96 * Real.pi * t) ∧
        stirlingBound g C t := by
      have hlarge : ∀ᶠ t in atTop, (96 * |C| + 1) < t ^ 2 := by
        have htend : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact htend.eventually (eventually_gt_atTop (96 * |C| + 1))
      filter_upwards [eventually_gt_atTop 0, hlarge, hC] with t ht0 ht2 hst
      refine ⟨ht0, ?_, hst⟩
      have hpi : 0 < Real.pi := Real.pi_pos
      have hC_lt : 96 * C < t ^ 2 := by linarith [le_abs_self C]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc
        C / Real.pi * (96 * Real.pi * t) = (96 * C) * t := by field_simp
        _ < t ^ 2 * t := by gcongr
        _ = 1 * t ^ 3 := by ring
    filter_upwards [hC'] with t ⟨ht0, hsmall, hst⟩ _ n hn
    unfold phaseLabel at hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have heq1 : lhs a t - ((n : ℝ) - 11/8) + 1 / (48 * Real.pi * t) =
        -(g t - (t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8) - 1 / (48 * t)) / Real.pi := by
      simp only [lhs]
      have hpi_ne : Real.pi ≠ 0 := hpi.ne'
      have ha_eq : a t = ((n : ℝ) - 3/2) * Real.pi - g t := by linarith
      rw [ha_eq]
      field_simp
      ring
    have hbound : |lhs a t - ((n : ℝ) - 11/8) + 1 / (48 * Real.pi * t)| ≤ C / (Real.pi * t ^ 3) := by
      unfold stirlingBound at hst
      rw [heq1, abs_div, abs_neg, abs_of_pos hpi]
      calc
        |g t - (t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8) - 1 / (48 * t)| / Real.pi
          ≤ (C / t ^ 3) / Real.pi := by gcongr
        _ = C / (Real.pi * t ^ 3) := by ring
    have hlt : lhs a t < (n : ℝ) - 11/8 - 1 / (96 * Real.pi * t) := by
      have habs := (abs_le.mp hbound).2
      have h1 : C / (Real.pi * t ^ 3) = (C / Real.pi) / t ^ 3 := by ring
      rw [h1] at habs
      have h2 : 1 / (48 * Real.pi * t) = 2 * (1 / (96 * Real.pi * t)) := by ring
      linarith
    have hne : lhs a t ≠ (n : ℝ) - 11/8 := by
      have hpos : 0 < 1 / (96 * Real.pi * t) := by positivity
      linarith
    exact ⟨hbound, hlt, hne⟩
  · -- Part 2d
    intro D hloc
    have hcor : ∀ x ∈ D, ∀ y ∈ D, x < y →
        corrected g a y - corrected g a x = (zeroCount x y : ℝ) := by
      intro x hx y hy hxy
      rw [corrected_eq_exactIndex_sub, corrected_eq_exactIndex_sub]
      have := localSteps_sub_eq hloc _ x hx y hy hxy rfl
      linarith
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · rfl
      · have := hcor x hx y hy hlt
        have hnn : (0 : ℝ) ≤ zeroCount x y := Nat.cast_nonneg _
        linarith
    · constructor
      · intro hmono x hx y hy hlt
        have hle := hmono hx hy hlt.le
        have hsub := hcor x hx y hy hlt
        unfold corrected at hsub
        linarith
      · intro hrem x hx y hy hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · have hsub := hcor x hx y hy hlt
          have hrem_xy := hrem x hx y hy hlt
          unfold corrected at hsub
          linarith
  · -- Part 2e
    intro ha_diff hloc
    refine ⟨not_monotoneOn_lhs ha_diff
      (Filter.Eventually.and self_mem_nhdsWithin riemannZeta_point_eventually_ne_zero_zero), ?_⟩
    have hcor : ∀ x ∈ betweenZeros, ∀ y ∈ betweenZeros, x < y →
        corrected g a y - corrected g a x = (zeroCount x y : ℝ) := by
      intro x hx y hy hxy
      rw [corrected_eq_exactIndex_sub, corrected_eq_exactIndex_sub]
      have := localSteps_sub_eq hloc _ x hx y hy hxy rfl
      linarith
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    · have := hcor x hx y hy hlt
      have hnn : (0 : ℝ) ≤ zeroCount x y := Nat.cast_nonneg _
      linarith
  · -- Part 2f
    intro n₀ hlab hmono ⟨b, hbH, hbn₀⟩ htop hgap
    have hcor_eq : ∀ t (m : ℤ), phaseLabel g a t m → corrected g a t = (m : ℝ) - 11/8 := by
      intro t m hm
      unfold phaseLabel at hm
      rw [corrected_eq_exactIndex_sub, exactIndex, hm]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have hind : ∀ k : ℕ, ∃ t ∈ heights, corrected g a t = ((n₀ + k : ℤ) : ℝ) - 11/8 := by
      intro k
      induction k with
      | zero =>
        exact ⟨b, hbH, by simpa using hcor_eq b n₀ hbn₀⟩
      | succ k ih =>
        obtain ⟨t, htH, ht_eq⟩ := ih
        obtain ⟨y, hyH, hy_le⟩ := htop (n₀ + k + 1)
        have hcor_lt : corrected g a t < corrected g a y := by
          rw [corrected_eq_exactIndex_sub (t := y), ht_eq]
          rw [Int.cast_add, Int.cast_one] at hy_le
          linarith
        have hty : t < y := by
          by_contra hle
          exact absurd (hmono.le_iff_le hyH htH |>.mpr (not_lt.mp hle)) (not_le_of_gt hcor_lt)
        let S : Set ℝ := {z ∈ heights | t < z ∧ z ≤ y}
        have hS_sub : S ⊆ lineZeros t y := fun z hz => ⟨hz.2.1, hz.2.2, hz.1.2⟩
        have hS_fin : S.Finite := (lineZeros_finite t y).subset hS_sub
        have hS_ne : S.Nonempty := ⟨y, hyH, hty, le_rfl⟩
        let z₀ : ℝ := hS_fin.toFinset.min' (by simpa using hS_ne)
        have hz₀_mem : z₀ ∈ S := (hS_fin.mem_toFinset).mp (Finset.min'_mem _ _)
        have hz₀H : z₀ ∈ heights := hz₀_mem.1
        have htz₀ : t < z₀ := hz₀_mem.2.1
        have hno_between : ¬ ∃ z ∈ heights, t < z ∧ z < z₀ := by
          rintro ⟨z, hzH, htz, hzz₀⟩
          have hz_mem : z ∈ S := ⟨hzH, htz, hzz₀.le.trans hz₀_mem.2.2⟩
          have hle := Finset.min'_le hS_fin.toFinset z ((hS_fin.mem_toFinset).mpr hz_mem)
          exact absurd hle (not_le_of_gt hzz₀)
        have hdiff_le : corrected g a z₀ - corrected g a t ≤ 1 := by
          by_contra hgt
          exact hno_between (hgap t htH z₀ hz₀H htz₀ (lt_of_not_ge hgt))
        obtain ⟨m, hm⟩ := hlab z₀ hz₀H
        have hm_eq := hcor_eq z₀ m hm
        have hlt_m : corrected g a t < corrected g a z₀ := hmono htH hz₀H htz₀
        have hhm : ((n₀ + (k : ℤ) : ℤ) : ℝ) < (m : ℝ) := by
          rw [ht_eq, hm_eq] at hlt_m
          linarith
        have hm_gt : n₀ + (k : ℤ) < m := by exact_mod_cast hhm
        have hhm2 : (m : ℝ) ≤ ((n₀ + (k : ℤ) + 1 : ℤ) : ℝ) := by
          rw [ht_eq, hm_eq] at hdiff_le
          rw [Int.cast_add, Int.cast_one]
          linarith
        have hm_le : m ≤ n₀ + (k : ℤ) + 1 := by exact_mod_cast hhm2
        have hm_val : m = n₀ + ((k + 1 : ℕ) : ℤ) := by omega
        refine ⟨z₀, hz₀H, ?_⟩
        simpa [hm_val] using hm_eq
    intro n hn
    obtain ⟨t, htH, ht_eq⟩ := hind (n - n₀).toNat
    have hcast : n₀ + ((n - n₀).toNat : ℤ) = n := by omega
    rw [hcast] at ht_eq
    refine ⟨t, ⟨htH, ht_eq⟩, ?_⟩
    rintro s ⟨hsH, hs_eq⟩
    exact (hmono.injOn htH hsH (ht_eq.trans hs_eq.symm)).symm

end OMA.P_mo_433179

theorem OMA.solution : type_of% @OMA.S_mo_433179.main := by
  refine ⟨OMA.P_mo_433179.exists_branch_differentiable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g _ a ha
    exact OMA.P_mo_433179.conclusions_of_branch ha
  · exact OMA.P_mo_433179.completedRiemannZeta_eventually_ne_zero
  · exact OMA.P_mo_433179.pairB_not_tendsto_zero
  · exact OMA.P_mo_433179.exists_zetaLimit
  · obtain ⟨a, ha_diff, ha_ev⟩ := OMA.P_mo_433179.exists_differentiable_polarAt_strong
    exact ⟨a, ha_diff, ha_ev.mono fun _ h => h.2⟩
  · intro a ha
    exact OMA.P_mo_433179.not_monotoneOn_lhs ha self_mem_nhdsWithin
  · exact OMA.P_mo_433179.exists_strictMono_ne_one
  · intro g hg
    exact OMA.P_mo_433179.conjunct9 hg
  · exact OMA.P_mo_433179.localSteps_iff
