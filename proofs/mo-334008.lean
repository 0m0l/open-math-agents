import OMAStatements.S_mo_334008

namespace OMA_334008

open OMA.S_mo_334008 MeasureTheory Filter Topology Real Complex
open scoped BigOperators

private abbrev P (m : ℕ) := (Fin m → ℂ) × ℂ

private lemma open_pd (m : ℕ) (r R : ℝ) : IsOpen (polydisc m r R) := by
  have h : {p : P m | ∀ j, ‖p.1 j‖ < r} = ⋂ j, {p : P m | ‖p.1 j‖ < r} := by ext; simp
  exact (h ▸ isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_apply j).comp continuous_fst).norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

private lemma mem_pd {m : ℕ} {r R : ℝ} {z : ℂ} {p : P m} (hz : ‖z‖ < r) (hp : p ∈ polydisc m r R) :
    ((Fin.cons z p.1 : Fin (m + 1) → ℂ), p.2) ∈ polydisc (m + 1) r R :=
  ⟨fun j => by cases j using Fin.cases with | zero => simpa | succ i => simpa using hp.1 i, hp.2⟩

private lemma diffL {m : ℕ} (p : P m) :
    Differentiable ℂ (fun z : ℂ => ((Fin.cons z p.1 : Fin (m + 1) → ℂ), p.2)) :=
  (differentiable_pi.mpr fun j => by
    cases j using Fin.cases with
    | zero => simp [differentiable_id]
    | succ i => simp [differentiable_const]).prodMk (differentiable_const _)

private lemma diffR {m : ℕ} (z : ℂ) :
    Differentiable ℂ (fun p : P m => ((Fin.cons z p.1 : Fin (m + 1) → ℂ), p.2)) :=
  (differentiable_pi.mpr fun j => by
    cases j using Fin.cases with
    | zero => simp [differentiable_const]
    | succ i =>
      simp only [Fin.cons_succ]
      exact (differentiable_apply (𝕜 := ℂ) i).comp
        (differentiable_fst : Differentiable ℂ (Prod.fst : P m → Fin m → ℂ))).prodMk
    differentiable_snd

private def e1 {m : ℕ} (j : Fin m) : P m := (Pi.single j 1, 0)
private def e2 {m : ℕ} : P m := (0, 1)

private lemma norm_e1 {m : ℕ} (j : Fin m) : ‖e1 j‖ ≤ 1 := by
  rw [e1, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) (by simp)
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma norm_e2 {m : ℕ} : ‖(e2 : P m)‖ ≤ 1 := by rw [e2, Prod.norm_def]; simp

private lemma decomp {m : ℕ} (h : P m) : h = (∑ j, h.1 j • e1 j) + h.2 • e2 := by
  refine Prod.ext ?_ (by simp [e1, e2, Prod.snd_sum])
  ext i; simp [e1, e2, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]

private lemma step {m : ℕ} {r R : ℝ} (hr : 0 < r) {f : P (m + 1) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc (m + 1) r R)) (d : ℕ) :
    DifferentiableOn ℂ
      (fun p : P m => ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z => f (Fin.cons z p.1, p.2)) 0))
      (polydisc m r R) := by
  intro p₀ hp₀
  apply DifferentiableAt.differentiableWithinAt
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp ((open_pd m r R).mem_nhds hp₀)
  let δ : ℝ := min (ε / 4) ((r - ρ) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hbs : Metric.closedBall p₀ (2 * δ) ⊆ polydisc m r R :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (ε / 4) ((r - ρ) / 4)])).trans hεs
  let K : Set (P (m + 1)) :=
    (fun q : ℂ × P m => ((Fin.cons q.1 q.2.1 : Fin (m + 1) → ℂ), q.2.2)) ''
      (Metric.closedBall 0 ρ ×ˢ Metric.closedBall p₀ (2 * δ))
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall p₀ (2 * δ))).image <|
      (continuous_pi fun j => by
        cases j using Fin.cases with
        | zero => simpa using (continuous_fst : Continuous (Prod.fst : ℂ × P m → ℂ))
        | succ i =>
          simp only [Fin.cons_succ]
          exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
  have hKs : K ⊆ polydisc (m + 1) r R := by
    rintro _ ⟨⟨z, p⟩, ⟨hz, hp⟩, rfl⟩
    exact mem_pd (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hρr) (hbs hp)
  obtain ⟨qm, _, hqm⟩ := hKc.exists_isMaxOn
    ⟨_, ⟨0, p₀⟩, ⟨Metric.mem_closedBall_self hρ.le, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
    (hf.continuousOn.mono hKs).norm
  let M : ℝ := max ‖f qm‖ 1
  have hM : ∀ q ∈ K, ‖f q‖ ≤ M := fun q hq => (hqm hq).trans (le_max_left _ _)
  let w : ℝ → ℂ := fun θ => (2 * π * I : ℂ)⁻¹ * (deriv (circleMap 0 ρ) θ * (1 / circleMap 0 ρ θ ^ (d + 1)))
  let F : P m → ℝ → ℂ := fun p θ => w θ * f (Fin.cons (circleMap 0 ρ θ) p.1, p.2)
  have hbp : ∀ p ∈ Metric.ball p₀ δ, p ∈ polydisc m r R := fun p hp =>
    hbs (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp))
  have hFeq : ∀ p ∈ Metric.ball p₀ δ,
      ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z => f (Fin.cons z p.1, p.2)) 0) =
      ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F p θ := by
    intro p hp
    have hdz : DiffContOnCl ℂ (fun z => f (Fin.cons z p.1, p.2)) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hρ.ne']
      intro z hz
      have hm := mem_pd (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hρr) (hbp p hp)
      exact ((hf.differentiableAt ((open_pd (m + 1) r R).mem_nhds hm)).comp z (diffL p z)).differentiableWithinAt
    have hci := hdz.circleIntegral_one_div_sub_center_pow_smul hρ d
    simp only [sub_zero, smul_eq_mul] at hci
    have hc : ((d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun z => f (Fin.cons z p.1, p.2)) 0) =
        (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ), (1 / z ^ (d + 1)) * f (Fin.cons z p.1, p.2) := by
      rw [hci]
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [h2, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]
    rw [hc, circleIntegral, intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
    congr 1; ext θ; simp only [F, w, smul_eq_mul]; ring
  let F' : P m → ℝ → (P m →L[ℂ] ℂ) := fun p θ =>
    w θ • fderiv ℂ (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p
  have hFd : ∀ θ, ∀ p ∈ Metric.ball p₀ δ, HasFDerivAt (F · θ) (F' p θ) p := by
    intro θ p hp
    have hm := mem_pd (z := circleMap 0 ρ θ) (by simpa [norm_circleMap_zero, abs_of_pos hρ] using hρr) (hbp p hp)
    exact ((hf.differentiableAt ((open_pd (m + 1) r R).mem_nhds hm)).comp p (diffR _ p)).hasFDerivAt.const_mul (w θ)
  have hwb : ∀ θ, ‖w θ‖ ≤ ρ⁻¹ ^ d := by
    intro θ
    have h1 : ‖w θ‖ = (2 * π)⁻¹ * (ρ * (1 / ρ ^ (d + 1))) := by
      simp [w, norm_circleMap_zero, deriv_circleMap, abs_of_pos hρ, abs_of_pos Real.pi_pos]
    rw [h1]
    have h2 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    calc _ ≤ 1 * (ρ * (1 / ρ ^ (d + 1))) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ρ⁻¹ ^ d := by
        rw [one_mul, pow_succ, one_div, mul_inv, ← mul_assoc, mul_comm ρ, mul_assoc,
          mul_inv_cancel₀ hρ.ne', mul_one, inv_pow]
  have hdb : ∀ θ, ∀ p ∈ Metric.ball p₀ δ, ∀ v : P m, ‖v‖ ≤ 1 →
      ‖fderiv ℂ (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p v‖ ≤ M / δ := by
    intro θ p hp v hv
    let g : ℂ → ℂ := fun ζ => f (Fin.cons (circleMap 0 ρ θ) (p + ζ • v).1, (p + ζ • v).2)
    have hsK : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ,
        ((Fin.cons (circleMap 0 ρ θ) (p + ζ • v).1 : Fin (m + 1) → ℂ), (p + ζ • v).2) ∈ K := by
      intro ζ hζ
      refine ⟨(circleMap 0 ρ θ, p + ζ • v), ⟨?_, ?_⟩, rfl⟩
      · simp [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ]
      · rw [Metric.mem_closedBall]
        have h1 : dist (p + ζ • v) p ≤ δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
          exact (mul_le_mul_of_nonneg_left hv (norm_nonneg ζ)).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
        exact (dist_triangle _ p p₀).trans (by linarith [Metric.mem_ball.mp hp])
    have hgd : DiffContOnCl ℂ g (Metric.ball 0 δ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hδ.ne']
      intro ζ hζ
      have hl : DifferentiableAt ℂ (fun t : ℂ => p + t • v) ζ :=
        (differentiableAt_const p).add (differentiableAt_id.smul_const v)
      have hm := (diffR (circleMap 0 ρ θ) (p + ζ • v)).comp ζ hl
      exact ((hf.differentiableAt ((open_pd (m + 1) r R).mem_nhds (hKs (hsK ζ hζ)))).comp ζ hm).differentiableWithinAt
    have hci : ∮ ζ in C(0, δ), (1 / (ζ - 0) ^ 2) • g ζ = (2 * π * I : ℂ) • deriv g 0 := by
      simpa using hgd.circleIntegral_one_div_sub_center_pow_smul hδ 1
    have hni : ‖∮ ζ in C(0, δ), (1 / (ζ - 0) ^ 2) • g ζ‖ ≤ 2 * π * δ * (M / δ ^ 2) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hδ.le fun ζ hζ => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hζ, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hM _ (hsK ζ (by simp [Metric.mem_closedBall, dist_zero_right, hζ]))) (sq_nonneg δ)
    rw [hci, smul_eq_mul, norm_mul] at hni
    have h2n : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h2n, show 2 * π * δ * (M / δ ^ 2) = 2 * π * (M / δ) by field_simp [hδ.ne']] at hni
    have hdl : ‖deriv g 0‖ ≤ M / δ := (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp hni
    have hfp : DifferentiableAt ℂ (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p :=
      (hf.differentiableAt ((open_pd (m + 1) r R).mem_nhds
        (by simpa using hKs (hsK 0 (Metric.mem_closedBall_self hδ.le))))).comp p (diffR _ p)
    have hfp0 : HasFDerivAt (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2))
        (fderiv ℂ (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p) (p + (0 : ℂ) • v) := by
      simpa using hfp.hasFDerivAt
    have hl0 : HasDerivAt (fun t : ℂ => p + t • v) v (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v |>.const_add p
    have hg0 : HasDerivAt g (fderiv ℂ (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p v) 0 := by
      exact hfp0.comp_hasDerivAt 0 hl0
    rwa [hg0.deriv] at hdl
  let B : ℝ := ρ⁻¹ ^ d * ((m + 1 : ℝ) * (M / δ))
  have hFb : ∀ θ, ∀ p ∈ Metric.ball p₀ δ, ‖F' p θ‖ ≤ B := by
    intro θ p hp
    dsimp only [F', B]; rw [norm_smul]
    refine mul_le_mul (hwb θ) ?_ (norm_nonneg _) (by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    let L := fderiv ℂ (fun q : P m => f (Fin.cons (circleMap 0 ρ θ) q.1, q.2)) p
    conv_lhs => rw [decomp h]
    rw [map_add, map_sum]
    have ht : ‖(∑ j, L (h.1 j • e1 j)) + L (h.2 • e2)‖ ≤
        (∑ j, ‖h.1 j‖ * ‖L (e1 j)‖) + ‖h.2‖ * ‖L e2‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [map_smul, norm_smul]))
        (by rw [map_smul, norm_smul]))
    have hs1 : ∑ j : Fin m, ‖h.1 j‖ * ‖L (e1 j)‖ ≤ (m : ℝ) * (M / δ) * ‖h‖ :=
      (Finset.sum_le_sum fun j _ => mul_le_mul
        (show ‖h.1 j‖ ≤ ‖h‖ from (norm_le_pi_norm h.1 j).trans (le_max_left _ _))
        (hdb θ p hp _ (norm_e1 j)) (norm_nonneg _) (norm_nonneg h)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hs2 : ‖h.2‖ * ‖L e2‖ ≤ (M / δ) * ‖h‖ :=
      (mul_le_mul (show ‖h.2‖ ≤ ‖h‖ from le_max_right _ _) (hdb θ p hp _ norm_e2)
        (norm_nonneg _) (norm_nonneg h)).trans_eq (mul_comm _ _)
    exact ht.trans (by linarith)
  have hwc : Continuous w := by
    have hcm := continuous_circleMap 0 ρ
    have hne : ∀ θ, circleMap 0 ρ θ ≠ 0 := fun θ h0 => by
      have := norm_circleMap_zero ρ θ; rw [h0, norm_zero, abs_of_pos hρ] at this; linarith
    have hdc : Continuous (deriv (circleMap 0 ρ)) := by
      rw [show deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I from funext (deriv_circleMap 0 ρ)]
      exact hcm.mul continuous_const
    exact continuous_const.mul (hdc.mul (continuous_const.div (hcm.pow _) fun θ => pow_ne_zero _ (hne θ)))
  have hFc : ∀ p ∈ Metric.ball p₀ δ, Continuous (F p) := fun p hp =>
    hwc.mul (hf.continuousOn.comp_continuous ((diffL p).continuous.comp (continuous_circleMap 0 ρ)) fun θ =>
      mem_pd (by simpa [norm_circleMap_zero, abs_of_pos hρ] using hρr) (hbp p hp))
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hFm : AEStronglyMeasurable (F' p₀) μ := by
    have hcm : ∀ v : P m, ‖v‖ ≤ 1 → AEStronglyMeasurable (fun θ => F' p₀ θ v) μ := by
      intro v hv
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      let seq : ℕ → ℝ → ℂ := fun n θ =>
        ((n + N + 1 : ℕ) : ℂ) * (F (p₀ + (((n + N + 1 : ℕ) : ℂ)⁻¹) • v) θ - F p₀ θ)
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun n => ?_) (Eventually.of_forall fun θ => ?_)
      · have hin : p₀ + (((n + N + 1 : ℕ) : ℂ)⁻¹) • v ∈ Metric.ball p₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_natCast]
          have hp : (0 : ℝ) < (n + N + 1 : ℕ) := by positivity
          calc (((n + N + 1 : ℕ) : ℝ)⁻¹) * ‖v‖ ≤ (((n + N + 1 : ℕ) : ℝ)⁻¹) := by
                simpa using mul_le_mul_of_nonneg_left hv (by positivity)
            _ < δ := by rw [inv_lt_comm₀ hp hδ, one_div] at *; push_cast; linarith
        exact (continuous_const.mul ((hFc _ hin).sub (hFc p₀ (Metric.mem_ball_self hδ)))).aestronglyMeasurable
      · have hfd : HasFDerivAt (F · θ) (F' p₀ θ) (p₀ + (0 : ℂ) • v) := by
          simpa using hFd θ p₀ (Metric.mem_ball_self hδ)
        have hl : HasDerivAt (fun t : ℂ => p₀ + t • v) v (0 : ℂ) := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const v |>.const_add p₀
        have hd0 : HasDerivAt (fun t : ℂ => F (p₀ + t • v) θ) (F' p₀ θ v) 0 := by
          exact hfd.comp_hasDerivAt 0 hl
        have hi : Tendsto (fun n : ℕ => (((n + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
          have hc := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (N : ℝ) + 1)))
          exact hc.congr fun n => by simp [Function.comp, add_assoc]
        have hcomp := hd0.tendsto_slope_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_ofReal.tendsto 0).comp hi)
            (Eventually.of_forall fun n => by
              simp only [Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
              exact inv_ne_zero (by positivity)))
        exact hcomp.congr fun n => by
          simp [seq, Function.comp_apply, slope_def_field]
    let ef : Fin m → (P m →L[ℂ] ℂ) := fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ ℂ)
    let es : P m →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ _ ℂ
    have hEq : F' p₀ = fun θ => (∑ j, (F' p₀ θ (e1 j)) • ef j) + (F' p₀ θ e2) • es := by
      funext θ; apply ContinuousLinearMap.ext; intro h
      conv_lhs => rw [decomp h]
      simp [ef, es, map_add, map_sum, map_smul, mul_comm]
    rw [hEq]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hcm _ (norm_e1 j)).smul_const _).add
      ((hcm _ norm_e2).smul_const _)
  haveI : IsFiniteMeasure μ := ⟨by simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hdi := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) fun p hp => (hFc p hp).aestronglyMeasurable)
    ((hFc p₀ (Metric.mem_ball_self hδ)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hFm
    (Eventually.of_forall fun θ p hp => hFb θ p hp)
    (integrable_const B)
    (Eventually.of_forall fun θ p hp => hFd θ p hp)
  exact (hdi.congr_of_eventuallyEq (Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hFeq)).differentiableAt

private lemma diffOn :
    ∀ (m : ℕ) (r R : ℝ), 0 < r → 0 < R →
      ∀ f : P m → ℂ, DifferentiableOn ℂ f (polydisc m r R) →
        ∀ k : Fin m → ℕ, DifferentiableOn ℂ (taylorCoeff m k f) (Metric.ball (0 : ℂ) R)
  | 0, r, R, _, _, f, hf, _ => fun w hw =>
      ((hf.differentiableAt ((open_pd 0 r R).mem_nhds
        ⟨fun j => Fin.elim0 j, by simpa [Metric.mem_ball, dist_zero_right] using hw⟩)).comp w
        ((differentiableAt_const (Fin.elim0 : Fin 0 → ℂ)).prodMk differentiableAt_id)).differentiableWithinAt
  | m + 1, r, R, hr, hR, f, hf, k => diffOn m r R hr hR _ (step hr hf (k 0)) (Fin.tail k)

end OMA_334008

theorem OMA.solution : type_of% @OMA.S_mo_334008.main := fun m r R hr hR f hf k =>
  let h := OMA_334008.diffOn m r R hr hR f hf k
  ⟨h, h.analyticOnNhd Metric.isOpen_ball⟩
