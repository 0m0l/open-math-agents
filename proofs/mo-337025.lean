import OMAStatements.S_mo_337025

namespace OMA.S_mo_337025
open MeasureTheory Filter Set
open scoped ContDiff NNReal ENNReal Topology

abbrev q0 := State 1
noncomputable abbrev q1 : q0 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
noncomputable def q2 : q0 := EuclideanSpace.single 0 2

@[local simp] lemma cv : q1 q2 = 2 := by simp [q2]
lemma q3 (x : q0) : ‖x‖ ^ 2 = (q1 x) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]
lemma q4 : ‖q2‖ = 2 := by
  have hh := q3 q2
  rw [cv] at hh
  nlinarith [norm_nonneg q2]
lemma q5 : q2 ≠ 0 := by
  intro h
  have hh := congrArg (fun x => q1 x) h
  change q1 q2 = q1 0 at hh
  rw [cv, map_zero] at hh
  norm_num at hh
lemma q6 : q2 ≠ -q2 := by
  intro h
  have hh := congrArg (fun x => q1 x) h
  change q1 q2 = q1 (-q2) at hh
  rw [map_neg, cv] at hh
  norm_num at hh

noncomputable def q7 : Measure q0 := Measure.dirac q2 + Measure.dirac (-q2)
noncomputable def q8 (u : ℝ) : ℝ := Real.exp (u^2) * Real.smoothTransition (u + 1)
noncomputable def q9 (x z : q0) : ℝ :=
  if z = q2 then q8 (q1 x) else if z = -q2 then q8 (-(q1 x)) else 0

lemma q10 (u : ℝ) : 0 ≤ q8 u :=
  mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)

lemma q11 (x z : q0) : 0 ≤ q9 x z := by
  unfold q9
  split_ifs <;> first | apply q10 | exact le_rfl

lemma q12 (x : q0) : Measurable (q9 x) := by
  unfold q9
  exact Measurable.ite (measurableSet_singleton q2) measurable_const
    (Measurable.ite (measurableSet_singleton (-q2)) measurable_const measurable_const)

lemma q13 : ContDiff ℝ ∞ q8 := by
  unfold q8
  fun_prop

lemma q14 (z : q0) : ContDiff ℝ ∞ (fun x => q9 x z) := by
  unfold q9
  split_ifs
  · exact q13.comp q1.contDiff
  · exact q13.comp q1.contDiff.neg
  · exact contDiff_const

lemma q15 (f : q0 → ℝ) : (∫⁻ z, ENNReal.ofReal (f z) ∂q7) < ⊤ := by
  rw [q7, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

lemma q16 : IsSymmetricLevyMeasure q7 := by
  refine ⟨?_, ?_, q15 _⟩
  · simp [q7, Measure.dirac_apply' _ (measurableSet_singleton _), q5]
  · simp [q7, Measure.map_add, measurable_neg, add_comm]

lemma q17 (f : q0 → ℝ) (x : q0) :
    levyOperator q7 q9 f x =
    (f (x+q2) - f x) * q8 (q1 x) + (f (x + -q2) - f x) * q8 (-(q1 x)) := by
  let g : q0 → ℝ := fun z => (f (x+z) - f x - (if ‖z‖ ≤ 1 then fderiv ℝ f x z else 0)) * q9 x z
  change (∫ z, g z ∂q7) = _
  rw [q7, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [g, integral_dirac, q9, Ne.symm q6, q4]

noncomputable def q18 (n : ℕ) (u : ℝ) : ℝ :=
  -(Real.exp (-(u^2)) * Real.smoothTransition ((n : ℝ) - u^2))
noncomputable def q19 (u : ℝ) : ℝ := -Real.exp (-(u^2))
noncomputable def q20 (n : ℕ) (x : q0) : ℝ := q18 n (q1 x)
noncomputable def q21 (x : q0) : ℝ := q19 (q1 x)

lemma q22 (n : ℕ) : ContDiff ℝ 2 (q20 n) := by
  unfold q20 q18
  fun_prop

lemma q23 (n : ℕ) : HasCompactSupport (q20 n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : q0) ((n : ℝ)+1))
  intro x hx
  by_contra hn
  have hnx : (n : ℝ) + 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hn
  have hsq := q3 x
  have hz : (n : ℝ) - (q1 x)^2 ≤ 0 := by
    nlinarith [show 0 ≤ (n : ℝ) by positivity, sq_nonneg (‖x‖ - 1)]
  exact hx (by unfold q20 q18; rw [Real.smoothTransition.zero_of_nonpos hz, mul_zero, neg_zero])

lemma q24 (n : ℕ) (u : ℝ) :
    -Real.exp (-(u^2)) ≤ q18 n u ∧ q18 n u ≤ 0 := by
  unfold q18
  constructor
  · have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((n : ℝ) - u^2)) (Real.exp_pos (-(u^2))).le
    linarith
  · exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _))

lemma q25 (n : ℕ) (x : q0) : -1 ≤ q20 n x ∧ q20 n x ≤ 0 := by
  refine ⟨?_, (q24 n (q1 x)).2⟩
  have hh : Real.exp (-((q1 x)^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hb := (q24 n (q1 x)).1
  change -1 ≤ q18 n (q1 x)
  linarith

lemma q26 (n : ℕ) {u w : ℝ} (h : u^2 ≤ w^2) : q18 n u ≤ q18 n w := by
  unfold q18
  apply neg_le_neg
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (Real.smoothTransition.monotone (by linarith))
    (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

lemma q27 (n : ℕ) (u : ℝ) :
    0 ≤ (q18 n (u+2) - q18 n u) * q8 u ∧ (q18 n (u+2) - q18 n u) * q8 u ≤ 1 := by
  constructor
  · by_cases h : u ≤ -1
    · simp [q8, Real.smoothTransition.zero_of_nonpos (show u + 1 ≤ 0 by linarith)]
    · exact mul_nonneg (sub_nonneg.mpr (q26 n (by nlinarith))) (q10 u)
  · calc
      _ ≤ Real.exp (-(u^2)) * q8 u :=
        mul_le_mul_of_nonneg_right (by linarith [(q24 n (u+2)).2, (q24 n u).1]) (q10 u)
      _ = Real.smoothTransition (u+1) := by
        rw [q8, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ 1 := Real.smoothTransition.le_one _

lemma q28 (n : ℕ) (x : q0) : ‖levyOperator q7 q9 (q20 n) x‖ ≤ 2 := by
  rw [q17]
  simp only [q20, map_add, map_neg, cv]
  have h := q27 n (q1 x)
  have h' := q27 n (-(q1 x))
  have h₁ : q1 x + -(2 : ℝ) = -(-(q1 x) + 2) := by ring
  have he (u : ℝ) : q18 n (-u) = q18 n u := by simp [q18]
  rw [h₁, he (-(q1 x) + 2)]
  rw [he (q1 x)] at h'
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1, h'.1])]
  linarith [h.2, h'.2]

lemma q29 (u : ℝ) : ∀ᶠ n : ℕ in atTop, q18 n u = q19 u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (u^2 + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp [q18, q19, Real.smoothTransition.one_of_one_le (show 1 ≤ (n : ℝ) - u^2 by linarith)]

lemma q30 (x : q0) : Tendsto (fun n => levyOperator q7 q9 (q20 n) x) atTop
    (𝓝 (levyOperator q7 q9 q21 x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [q29 (q1 x), q29 (q1 (x+q2)),
    q29 (q1 (x + -q2))] with n h₁ h₂ h₃
  simp only [q17, q20, q21, h₁, h₂, h₃]

lemma q31 (u : ℝ) : 0 ≤ (q19 (u+2) - q19 u) * q8 u := by
  by_cases h : u ≤ -1
  · simp [q8, Real.smoothTransition.zero_of_nonpos (show u + 1 ≤ 0 by linarith)]
  · apply mul_nonneg _ (q10 u)
    apply sub_nonneg.mpr
    exact neg_le_neg (Real.exp_le_exp.mpr (by nlinarith))

lemma q32 {u : ℝ} (hu : 0 ≤ u) :
    1/2 ≤ (q19 (u+2) - q19 u) * q8 u := by
  have hh : Real.exp (-4) ≤ 1/2 := by
    have hp : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    have hh' : 0 ≤ Real.exp 4 - 2 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    nlinarith [mul_nonneg hh' (Real.exp_pos (-4)).le]
  have he : Real.exp (-(u+2)^2 + u^2) ≤ 1/2 :=
    (Real.exp_le_exp.mpr (show -(u+2)^2 + u^2 ≤ -4 by nlinarith)).trans hh
  unfold q19 q8
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u + 1), mul_one, sub_mul,
    neg_mul, neg_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

lemma q33 (x : q0) : 1/2 ≤ levyOperator q7 q9 q21 x := by
  rw [q17]
  simp only [q21, map_add, map_neg, cv]
  have h₁ : q1 x + -(2 : ℝ) = -(-(q1 x) + 2) := by ring
  have he (u : ℝ) : q19 (-u) = q19 u := by simp [q19]
  rw [h₁, he (-(q1 x) + 2)]
  by_cases h : 0 ≤ q1 x
  · have h' := q31 (-(q1 x))
    rw [he (q1 x)] at h'
    linarith [q32 h]
  · have h' := q32 (u := -(q1 x)) (by linarith)
    rw [he (q1 x)] at h'
    linarith [q31 (q1 x)]

lemma q34 (t : ℝ≥0) : Measurable (coordinate (d := 1) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma q35 (P : ProbabilityMeasure (Path 1)) (ν : Measure q0)
    (κ : q0 → q0 → ℝ) (f : q0 → ℝ) (hf : Measurable f)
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
    · exact ((hf.comp (q34 4)).sub (hf.comp (q34 0))).aestronglyMeasurable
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

lemma q36 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {g : α → ℝ} (q18 : ℝ)
    (bi : Integrable (fun _ : α => q18) μ) (fm : ∀ n, AEStronglyMeasurable (F n) μ)
    (fb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ q18)
    (fl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) ∧ Integrable g μ := by
  refine ⟨tendsto_integral_of_dominated_convergence _ fm bi fb fl,
    bi.mono' (aestronglyMeasurable_of_tendsto_ae atTop fm fl) ?_⟩
  filter_upwards [ae_all_iff.mpr fb, fl] with x hx hl
  exact le_of_tendsto hl.norm (Eventually.of_forall hx)

lemma q37 (P : ProbabilityMeasure (Path 1))
    (F : ℕ → q0 → ℝ) (G : q0 → ℝ)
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
    obtain ⟨ht, hg⟩ := q36 2 (integrable_const 2) hm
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
  obtain ⟨ht, hL⟩ := q36 8 (integrable_const 8)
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
  obtain ⟨P, hP, _⟩ := h 1 (by norm_num) q7 q9 q16 q11 q12 q14
    (fun x => q15 (fun z => levyWeight z * q9 x z)) 0
  have hp (n : ℕ) := hP.2 (q20 n) (q22 n) (q23 n)
  refine q37 P (fun n => levyOperator q7 q9 (q20 n)) (levyOperator q7 q9 q21)
    q28 q33 q30 ?_ ?_
  · intro n
    have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
    simpa only [h4] using (hp n).1 (4 : ℝ≥0)
  · intro n
    exact q35 P q7 q9 (q20 n) (q22 n).continuous.measurable
      (q25 n) (hp n).2
