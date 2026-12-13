import OMAStatements.S_mo_337025

namespace OMA.S_mo_337025
open MeasureTheory Filter Set
open scoped ContDiff NNReal ENNReal Topology

abbrev E := State 1
noncomputable abbrev c : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
noncomputable def v : E := EuclideanSpace.single 0 2

@[local simp] lemma cv : c v = 2 := by simp [v]
lemma norm_sq_c (x : E) : ‖x‖ ^ 2 = (c x) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]
lemma norm_v : ‖v‖ = 2 := by
  have hh := norm_sq_c v
  rw [cv] at hh
  nlinarith [norm_nonneg v]
lemma v_ne_zero : v ≠ 0 := by
  intro h
  have hh := congrArg (fun x => c x) h
  change c v = c 0 at hh
  rw [cv, map_zero] at hh
  norm_num at hh
lemma v_ne_neg : v ≠ -v := by
  intro h
  have hh := congrArg (fun x => c x) h
  change c v = c (-v) at hh
  rw [map_neg, cv] at hh
  norm_num at hh

noncomputable def nu : Measure E := Measure.dirac v + Measure.dirac (-v)
noncomputable def rate (u : ℝ) : ℝ := Real.exp (u^2) * Real.smoothTransition (u + 1)
noncomputable def kap (x z : E) : ℝ :=
  if z = v then rate (c x) else if z = -v then rate (-(c x)) else 0

lemma rate_nonneg (u : ℝ) : 0 ≤ rate u :=
  mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)

lemma kap_nonneg (x z : E) : 0 ≤ kap x z := by
  unfold kap
  split_ifs <;> first | apply rate_nonneg | exact le_rfl

lemma kap_meas (x : E) : Measurable (kap x) := by
  unfold kap
  exact Measurable.ite (measurableSet_singleton v) measurable_const
    (Measurable.ite (measurableSet_singleton (-v)) measurable_const measurable_const)

lemma rate_smooth : ContDiff ℝ ∞ rate := by
  unfold rate
  fun_prop

lemma kap_smooth (z : E) : ContDiff ℝ ∞ (fun x => kap x z) := by
  unfold kap
  split_ifs
  · exact rate_smooth.comp c.contDiff
  · exact rate_smooth.comp c.contDiff.neg
  · exact contDiff_const

lemma nu_ofReal_fin (f : E → ℝ) : (∫⁻ z, ENNReal.ofReal (f z) ∂nu) < ⊤ := by
  rw [nu, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

lemma nu_symm : IsSymmetricLevyMeasure nu := by
  refine ⟨?_, ?_, nu_ofReal_fin _⟩
  · simp [nu, Measure.dirac_apply' _ (measurableSet_singleton _), v_ne_zero]
  · simp [nu, Measure.map_add, measurable_neg, add_comm]

lemma op_eq (f : E → ℝ) (x : E) :
    levyOperator nu kap f x =
    (f (x+v) - f x) * rate (c x) + (f (x + -v) - f x) * rate (-(c x)) := by
  let g : E → ℝ := fun z => (f (x+z) - f x - (if ‖z‖ ≤ 1 then fderiv ℝ f x z else 0)) * kap x z
  change (∫ z, g z ∂nu) = _
  rw [nu, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [g, integral_dirac, kap, Ne.symm v_ne_neg, norm_v]

noncomputable def b (n : ℕ) (u : ℝ) : ℝ :=
  -(Real.exp (-(u^2)) * Real.smoothTransition ((n : ℝ) - u^2))
noncomputable def bInf (u : ℝ) : ℝ := -Real.exp (-(u^2))
noncomputable def phi (n : ℕ) (x : E) : ℝ := b n (c x)
noncomputable def phiInf (x : E) : ℝ := bInf (c x)

lemma phi_smooth (n : ℕ) : ContDiff ℝ 2 (phi n) := by
  unfold phi b
  fun_prop

lemma phi_support (n : ℕ) : HasCompactSupport (phi n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ((n : ℝ)+1))
  intro x hx
  by_contra hn
  have hnx : (n : ℝ) + 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hn
  have hsq := norm_sq_c x
  have hz : (n : ℝ) - (c x)^2 ≤ 0 := by
    nlinarith [show 0 ≤ (n : ℝ) by positivity, sq_nonneg (‖x‖ - 1)]
  exact hx (by unfold phi b; rw [Real.smoothTransition.zero_of_nonpos hz, mul_zero, neg_zero])

lemma profile_bounds (n : ℕ) (u : ℝ) :
    -Real.exp (-(u^2)) ≤ b n u ∧ b n u ≤ 0 := by
  unfold b
  constructor
  · have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((n : ℝ) - u^2)) (Real.exp_pos (-(u^2))).le
    linarith
  · exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _))

lemma phi_bounds (n : ℕ) (x : E) : -1 ≤ phi n x ∧ phi n x ≤ 0 := by
  refine ⟨?_, (profile_bounds n (c x)).2⟩
  have hh : Real.exp (-((c x)^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hb := (profile_bounds n (c x)).1
  change -1 ≤ b n (c x)
  linarith

lemma profile_mono (n : ℕ) {u w : ℝ} (h : u^2 ≤ w^2) : b n u ≤ b n w := by
  unfold b
  apply neg_le_neg
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (Real.smoothTransition.monotone (by linarith))
    (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

lemma step_bounds (n : ℕ) (u : ℝ) :
    0 ≤ (b n (u+2) - b n u) * rate u ∧ (b n (u+2) - b n u) * rate u ≤ 1 := by
  constructor
  · by_cases h : u ≤ -1
    · simp [rate, Real.smoothTransition.zero_of_nonpos (show u + 1 ≤ 0 by linarith)]
    · exact mul_nonneg (sub_nonneg.mpr (profile_mono n (by nlinarith))) (rate_nonneg u)
  · calc
      _ ≤ Real.exp (-(u^2)) * rate u :=
        mul_le_mul_of_nonneg_right (by linarith [(profile_bounds n (u+2)).2, (profile_bounds n u).1]) (rate_nonneg u)
      _ = Real.smoothTransition (u+1) := by
        rw [rate, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ 1 := Real.smoothTransition.le_one _

lemma op_bound (n : ℕ) (x : E) : ‖levyOperator nu kap (phi n) x‖ ≤ 2 := by
  rw [op_eq]
  simp only [phi, map_add, map_neg, cv]
  have h := step_bounds n (c x)
  have h' := step_bounds n (-(c x))
  have h₁ : c x + -(2 : ℝ) = -(-(c x) + 2) := by ring
  have he (u : ℝ) : b n (-u) = b n u := by simp [b]
  rw [h₁, he (-(c x) + 2)]
  rw [he (c x)] at h'
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1, h'.1])]
  linarith [h.2, h'.2]

lemma profile_eventually (u : ℝ) : ∀ᶠ n : ℕ in atTop, b n u = bInf u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (u^2 + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp [b, bInf, Real.smoothTransition.one_of_one_le (show 1 ≤ (n : ℝ) - u^2 by linarith)]

lemma op_limit (x : E) : Tendsto (fun n => levyOperator nu kap (phi n) x) atTop
    (𝓝 (levyOperator nu kap phiInf x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [profile_eventually (c x), profile_eventually (c (x+v)),
    profile_eventually (c (x + -v))] with n h₁ h₂ h₃
  simp only [op_eq, phi, phiInf, h₁, h₂, h₃]

lemma step_inf_nonneg (u : ℝ) : 0 ≤ (bInf (u+2) - bInf u) * rate u := by
  by_cases h : u ≤ -1
  · simp [rate, Real.smoothTransition.zero_of_nonpos (show u + 1 ≤ 0 by linarith)]
  · apply mul_nonneg _ (rate_nonneg u)
    apply sub_nonneg.mpr
    exact neg_le_neg (Real.exp_le_exp.mpr (by nlinarith))

lemma step_inf_lower {u : ℝ} (hu : 0 ≤ u) :
    1/2 ≤ (bInf (u+2) - bInf u) * rate u := by
  have hh : Real.exp (-4) ≤ 1/2 := by
    have hp : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    have hh' : 0 ≤ Real.exp 4 - 2 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    nlinarith [mul_nonneg hh' (Real.exp_pos (-4)).le]
  have he : Real.exp (-(u+2)^2 + u^2) ≤ 1/2 :=
    (Real.exp_le_exp.mpr (show -(u+2)^2 + u^2 ≤ -4 by nlinarith)).trans hh
  unfold bInf rate
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u + 1), mul_one, sub_mul,
    neg_mul, neg_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

lemma op_lower (x : E) : 1/2 ≤ levyOperator nu kap phiInf x := by
  rw [op_eq]
  simp only [phiInf, map_add, map_neg, cv]
  have h₁ : c x + -(2 : ℝ) = -(-(c x) + 2) := by ring
  have he (u : ℝ) : bInf (-u) = bInf u := by simp [bInf]
  rw [h₁, he (-(c x) + 2)]
  by_cases h : 0 ≤ c x
  · have h' := step_inf_nonneg (-(c x))
    rw [he (c x)] at h'
    linarith [step_inf_lower h]
  · have h' := step_inf_lower (u := -(c x)) (by linarith)
    rw [he (c x)] at h'
    linarith [step_inf_nonneg (c x)]

lemma coord_meas (t : ℝ≥0) : Measurable (coordinate (d := 1) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma expectation_bound (P : ProbabilityMeasure (Path 1)) (ν : Measure E)
    (κ : E → E → ℝ) (f : E → ℝ) (hf : Measurable f)
    (hb : ∀ x, -1 ≤ f x ∧ f x ≤ 0)
    (hm : Martingale (fun t p => f (coordinate t p) - f (coordinate 0 p) -
      (∫ s in (0 : ℝ)..(t : ℝ), levyOperator ν κ f (coordinate s.toNNReal p)))
        (coordinateFiltration 1) (P : Measure (Path 1))) :
    let J : Path 1 → ℝ := fun p => ∫ s in (0 : ℝ)..4, levyOperator ν κ f (coordinate s.toNNReal p)
    Integrable J (P : Measure (Path 1)) ∧ (∫ p, J p ∂(P : Measure (Path 1))) ≤ 1 := by
  let μ : Measure (Path 1) := P
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let J : Path 1 → ℝ := fun p => ∫ s in (0 : ℝ)..4, levyOperator ν κ f (coordinate s.toNNReal p)
  let A : Path 1 → ℝ := fun p => f (coordinate 4 p) - f (coordinate 0 p)
  let B : Path 1 → ℝ := fun p => A p - J p
  change Integrable J μ ∧ (∫ p, J p ∂μ) ≤ 1
  have hB : Integrable B μ := hm.integrable 4
  have hA : Integrable A μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ ?_)
    · exact ((hf.comp (coord_meas 4)).sub (hf.comp (coord_meas 0))).aestronglyMeasurable
    · intro p
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp [A]; linarith [(hb (coordinate 4 p)).1, (hb (coordinate 0 p)).2],
        by dsimp [A]; linarith [(hb (coordinate 4 p)).2, (hb (coordinate 0 p)).1]⟩
  have hJ : Integrable J μ := (hA.sub hB).congr (ae_of_all _ (fun p => by dsimp [B]; ring))
  have hBE : (∫ p, B p ∂μ) = 0 := by
    have hh := hm.setIntegral_eq (i := (0 : ℝ≥0)) (j := (4 : ℝ≥0)) (by norm_num) MeasurableSet.univ
    have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
    symm
    simpa only [Measure.restrict_univ, NNReal.coe_zero, h4, intervalIntegral.integral_same,
      sub_self, sub_zero, integral_zero] using hh
  change (∫ p, A p - J p ∂μ) = 0 at hBE
  rw [integral_sub hA hJ] at hBE
  refine ⟨hJ, ?_⟩
  have hAE := integral_mono hA (integrable_const (1 : ℝ))
    (fun p => show A p ≤ 1 by dsimp [A]; linarith [(hb (coordinate 4 p)).2, (hb (coordinate 0 p)).1])
  simp at hAE
  linarith

lemma integral_limit_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {g : α → ℝ} (b : ℝ)
    (bi : Integrable (fun _ : α => b) μ) (fm : ∀ n, AEStronglyMeasurable (F n) μ)
    (fb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b)
    (fl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) ∧ Integrable g μ := by
  refine ⟨tendsto_integral_of_dominated_convergence _ fm bi fb fl,
    bi.mono' (aestronglyMeasurable_of_tendsto_ae atTop fm fl) ?_⟩
  filter_upwards [ae_all_iff.mpr fb, fl] with x hx hl
  exact le_of_tendsto hl.norm (Eventually.of_forall hx)

lemma no_prob (P : ProbabilityMeasure (Path 1))
    (F : ℕ → E → ℝ) (G : E → ℝ)
    (fb : ∀ n x, ‖F n x‖ ≤ 2)
    (gb : ∀ x, 1/2 ≤ G x)
    (lim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hi : ∀ n, ∀ᵐ p ∂(P : Measure (Path 1)), IntervalIntegrable
      (fun s : ℝ => F n (coordinate s.toNNReal p)) volume 0 4)
    (he : ∀ n, let J : Path 1 → ℝ := fun p => ∫ s in (0 : ℝ)..4, F n (coordinate s.toNNReal p)
       Integrable J (P : Measure (Path 1)) ∧ (∫ p, J p ∂(P : Measure (Path 1))) ≤ 1) : False := by
  let μ : Measure (Path 1) := P
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let ρ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 4)
  have hρ : ρ univ = 4 := by simp [ρ, Real.volume_Ioc]
  have hρr : ρ.real univ = 4 := by norm_num [Measure.real, hρ]
  have : IsFiniteMeasure ρ := ⟨by rw [hρ]; norm_num⟩
  let K (n : ℕ) (p : Path 1) : ℝ := ∫ s, F n (coordinate s.toNNReal p) ∂ρ
  let L (p : Path 1) : ℝ := ∫ s, G (coordinate s.toNNReal p) ∂ρ
  have he' (n : ℕ) : Integrable (K n) μ ∧ (∫ p, K n p ∂μ) ≤ 1 := by
    simpa only [K, ρ, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 4 by norm_num)] using he n
  have hkl : ∀ᵐ p ∂μ, Tendsto (fun n => K n p) atTop (𝓝 (L p)) ∧ 2 ≤ L p := by
    filter_upwards [ae_all_iff.mpr hi] with p hp
    have hm (n : ℕ) : AEStronglyMeasurable (fun s : ℝ => F n (coordinate s.toNNReal p)) ρ :=
      (hp n).1.aestronglyMeasurable
    obtain ⟨ht, hg⟩ := integral_limit_aux 2 (integrable_const 2) hm
      (fun n => ae_of_all _ (fun s => fb n (coordinate s.toNNReal p)))
      (ae_of_all _ (fun s => lim (coordinate s.toNNReal p)))
    refine ⟨ht, ?_⟩
    have hh := integral_mono (integrable_const (1/2 : ℝ)) hg (fun s => gb (coordinate s.toNNReal p))
    norm_num [integral_const, hρr] at hh
    exact hh
  have hk (n : ℕ) (p : Path 1) : ‖K n p‖ ≤ 8 := by
    have hh := norm_integral_le_of_norm_le_const (μ := ρ) (C := (2 : ℝ))
      (ae_of_all ρ (fun s => fb n (coordinate s.toNNReal p)))
    norm_num [hρr] at hh
    exact hh
  obtain ⟨ht, hL⟩ := integral_limit_aux 8 (integrable_const 8)
    (fun n => (he' n).1.aestronglyMeasurable) (fun n => ae_of_all _ (hk n))
    (hkl.mono (fun _ h => h.1))
  have hu := le_of_tendsto ht (Eventually.of_forall (fun n => (he' n).2))
  have hl := integral_mono_ae (integrable_const (2 : ℝ)) hL (hkl.mono (fun _ h => h.2))
  simp at hl
  linarith

end OMA.S_mo_337025

open OMA.S_mo_337025
open MeasureTheory
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337025.main) := by
  intro h
  obtain ⟨P, hP, _⟩ := h 1 (by norm_num) nu kap nu_symm kap_nonneg kap_meas kap_smooth
    (fun x => nu_ofReal_fin (fun z => levyWeight z * kap x z)) 0
  have hp (n : ℕ) := hP.2 (phi n) (phi_smooth n) (phi_support n)
  refine no_prob P (fun n => levyOperator nu kap (phi n)) (levyOperator nu kap phiInf)
    op_bound op_lower op_limit ?_ ?_
  · intro n
    have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
    simpa only [h4] using (hp n).1 (4 : ℝ≥0)
  · intro n
    exact expectation_bound P nu kap (phi n) (phi_smooth n).continuous.measurable
      (phi_bounds n) (hp n).2
