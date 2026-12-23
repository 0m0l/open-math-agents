import OMAStatements.S_mo_92074

noncomputable section

namespace OMA.S_mo_92074

open Set Filter MeasureTheory
open scoped Topology

private theorem original_eq (a f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, a (t - s) * f s) = causal a f t := by
  simpa [causal, intervalIntegral.integral_of_le ht] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun s => a s * f (t - s)) t)

private theorem sub_mem {s t T : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Ioc 0 t) :
    t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩

private def clip (T y : ℝ) := max 0 (min T y)

private theorem clip_mem {T : ℝ} (hT : 0 ≤ T) (y : ℝ) : clip T y ∈ Icc 0 T := by
  exact ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem clip_eq {T y : ℝ} (hy : y ∈ Icc 0 T) : clip T y = y := by
  rw [clip, min_eq_right hy.2, max_eq_right hy.1]

private theorem continuous_clip {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) : Continuous (fun y => f (clip T y)) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (clip_mem hT)

private theorem causal_cont {a f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : IntegrableOn a (Ioc 0 T)) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (causal a f) (Icc 0 T) := by
  let F : ℝ → ℝ := fun y => f (clip T y)
  have hF : Continuous F := continuous_clip hT hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let μ := volume.restrict (Ioc 0 T)
  have hrep : EqOn (causal a f)
      (fun t => ∫ s, (Iic t).indicator (fun s => a s * F (t - s)) s ∂μ) (Icc 0 T) := by
    intro t ht
    change (∫ s in Ioc 0 t, a s * f (t-s)) =
      ∫ s, (Iic t).indicator (fun s => a s * F (t-s)) s ∂μ
    rw [integral_indicator measurableSet_Iic, show μ.restrict (Iic t) =
      volume.restrict (Ioc 0 t) by
        rw [Measure.restrict_restrict measurableSet_Iic]
        congr 1
        ext s
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨hst, hs, _⟩
          exact ⟨hs, hst⟩
        · intro hs
          exact ⟨hs.2, hs.1, hs.2.trans ht.2⟩]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      simp [F, clip_eq (sub_mem ht hs)]
  apply ContinuousOn.congr _ hrep
  intro t ht
  refine continuousWithinAt_of_dominated (bound := fun s => ‖a s‖ * max C 0) ?_ ?_
    (ha.norm.mul_const _) ?_
  · exact Eventually.of_forall fun u =>
    (ha.aestronglyMeasurable.mul
      ((hF.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)).indicator
      measurableSet_Iic
  · exact Eventually.of_forall fun u => ae_of_all _ fun s => by
      by_cases hs : s ≤ u
      · rw [indicator_of_mem (show s ∈ Iic u from hs), norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC _ (clip_mem hT _)).trans (le_max_left _ _))
          (norm_nonneg _)
      · rw [indicator_of_notMem (show s ∉ Iic u from hs), norm_zero]
        positivity
  · have hne : ∀ᵐ s ∂μ, s ≠ t := by
      change μ {s | ¬ s ≠ t} = 0
      simp
    filter_upwards [hne] with s hs
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hs with hst | hst
    · have hFs : Continuous (fun u : ℝ => F (u-s)) :=
        hF.comp (continuous_id.sub continuous_const)
      apply (hFs.const_mul (a s)).continuousAt.congr
      filter_upwards [lt_mem_nhds hst] with u hu
      simp [indicator_of_mem (show s ∈ Iic u from hu.le)]
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [gt_mem_nhds hst] with u hu
      simp [indicator_of_notMem (show s ∉ Iic u from not_le.mpr hu)]

private theorem integrable_prod {a f : ℝ → ℝ} {t T : ℝ}
    (ht : t ∈ Icc 0 T) (ha : IntegrableOn a (Ioc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) :
    IntegrableOn (fun s => a s * f (t - s)) (Ioc 0 t) := by
  let F := fun y => f (clip T y)
  have hF : Continuous F := continuous_clip (ht.1.trans ht.2) hf
  have hFt : Continuous (fun s : ℝ => F (t-s)) := hF.comp (continuous_const.sub continuous_id)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have ha' := ha.mono_set (Ioc_subset_Ioc_right ht.2)
  refine (ha'.mul_bdd (c := C)
    hFt.aestronglyMeasurable ?_).congr ?_
  · exact ae_of_all _ fun s => hC _ (clip_mem (ht.1.trans ht.2) _)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
      with s hs
    simp [F, clip_eq (sub_mem ht hs)]

private theorem small_mass {a : ℝ → ℝ} {T : ℝ}
    (ha : IntegrableOn a (Ioc 0 T)) :
    ∃ c ≥ (0 : ℝ), (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c)) ≤ 1 / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hm : Tendsto (fun c : ℝ => ∫ s, ‖a s‖ * Real.exp (-s * c) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖a s‖)
      (Eventually.of_forall fun c => ha.norm.aestronglyMeasurable.mul
        (by fun_prop : Continuous (fun s : ℝ => Real.exp (-s * c))).aestronglyMeasurable)
      ?_ ha.norm ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
        with s hs
      rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), norm_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
        with s hs
      simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hs.1).mpr tendsto_id))).const_mul ‖a s‖
  have h := (eventually_ge_atTop (0 : ℝ)).and (hm.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
  obtain ⟨c, hc, hm'⟩ := h.exists
  exact ⟨c, hc, hm'.le⟩

private theorem causal_bound {a f : ℝ → ℝ} {T c D t : ℝ}
    (ht : t ∈ Icc 0 T) (ha : IntegrableOn a (Ioc 0 T))
    (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hm : (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c)) ≤ 1/2)
    (hf : ∀ y ∈ Icc 0 T, ‖f y‖ ≤ D * Real.exp (y * c)) :
    ‖causal a f t‖ ≤ (D / 2) * Real.exp (t * c) := by
  let b := fun s => ‖a s‖ * Real.exp (-s * c)
  have hb : IntegrableOn b (Ioc 0 T) := ha.norm.mul_bdd
    (c := 1) (by fun_prop : Continuous (fun s : ℝ => Real.exp (-s * c))).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
        with s hs
      exact (Real.norm_eq_abs _).trans_le <| (abs_of_pos (Real.exp_pos _)).trans_le <|
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) hc))
  have hb0 : ∀ s, 0 ≤ b s := fun s => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hb' : IntegrableOn b (Ioc 0 t) := hb.mono_set (Ioc_subset_Ioc_right ht.2)
  calc
    _ ≤ ∫ s in Ioc 0 t, ‖a s * f (t - s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 t, (D * Real.exp (t*c)) * b s := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hb'.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      calc
        _ ≤ ‖a s‖ * (D * Real.exp ((t-s)*c)) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hf _ (sub_mem ht hs)) (norm_nonneg _)
        _ = _ := by
          rw [show (t-s)*c = t*c + -s*c by ring, Real.exp_add]
          dsimp [b]
          ring
    _ = (D * Real.exp (t*c)) * (∫ s in Ioc 0 t, b s) := integral_const_mul _ _
    _ ≤ (D * Real.exp (t*c)) * (1/2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (setIntegral_mono_set hb (ae_of_all _ hb0)
        (ae_of_all _ (Ioc_subset_Ioc_right ht.2))).trans hm
    _ = _ := by ring

private theorem coeff_cont {a : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha : IntegrableOn a (Ioc 0 T)) :
    ∀ n, ContinuousOn (coeff a n) (Icc 0 T)
  | 0 => continuousOn_const
  | n + 1 => (causal_cont hT ha (coeff_cont hT ha n)).neg

private theorem coeff_bound {a : ℝ → ℝ} {T c : ℝ}
    (ha : IntegrableOn a (Ioc 0 T)) (hc : 0 ≤ c)
    (hm : (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s * c)) ≤ 1/2) :
    ∀ n t, t ∈ Icc 0 T → ‖coeff a n t‖ ≤ (1/2 : ℝ)^n * Real.exp (t*c) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa [coeff] using Real.one_le_exp (mul_nonneg ht.1 hc)
  | succ n ih =>
    intro t ht
    simp only [coeff, norm_neg, pow_succ]
    simpa [div_eq_mul_inv] using causal_bound ht ha hc (by positivity) hm ih

private theorem tail_bound {a : ℝ → ℝ} {T : ℝ} (ha : IntegrableOn a (Ioc 0 T)) :
    ∃ c ≥ 0, (∫ s in Ioc 0 T, ‖a s‖ * Real.exp (-s*c)) ≤ 1/2 ∧
      ∀ (N : ℕ) t, t ∈ Icc 0 T →
        ‖kernelSum a t - ∑ n ∈ Finset.range N, coeff a n t‖ ≤
          2 * (1/2 : ℝ)^N * Real.exp (T*c) := by
  obtain ⟨c, hc, hm⟩ := small_mass ha
  refine ⟨c, hc, hm, ?_⟩
  intro N t ht
  have hb (n : ℕ) : ‖coeff a n t‖ ≤ (1/2 : ℝ)^n * Real.exp (T*c) :=
    (coeff_bound ha hc hm n t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hc)) (by positivity))
  have hs := (summable_geometric_two.mul_right (Real.exp (T*c))).of_norm_bounded hb
  rw [kernelSum, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  let B := (1/2 : ℝ)^N * Real.exp (T*c)
  have hB : Summable (fun n : ℕ => (1/2 : ℝ)^n * B) := summable_geometric_two.mul_right B
  have hnb (n : ℕ) : ‖coeff a (n+N) t‖ ≤ (1/2 : ℝ)^n * B := by
    simpa only [pow_add, mul_assoc, B] using hb (n+N)
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (coeff a (n+N) t)) hnb hB
  calc
    _ ≤ ∑' n : ℕ, ‖coeff a (n+N) t‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (1/2 : ℝ)^n * B := hn.tsum_le_tsum hnb hB
    _ = _ := by rw [tsum_mul_right, tsum_geometric_two]; simp only [B, mul_assoc]

private theorem causal_series {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : IntegrableOn a (Ioc 0 T)) :
    ContinuousOn (kernelSum a) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, kernelSum a t = 1 - causal a (kernelSum a) t := by
  obtain ⟨c, hc, hm⟩ := small_mass ha
  let B := fun n : ℕ => (1/2 : ℝ)^n * Real.exp (T*c)
  have hB : Summable B := summable_geometric_two.mul_right _
  have hb : ∀ n t, t ∈ Icc 0 T → ‖coeff a n t‖ ≤ B n := fun n t ht =>
    (coeff_bound ha hc hm n t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hc)) (by positivity))
  refine ⟨continuousOn_tsum (coeff_cont hT ha) hB hb, ?_⟩
  intro t ht
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have ha' := ha.mono_set (Ioc_subset_Ioc_right ht.2)
  have hs : ∀ y ∈ Icc 0 T, Summable fun n => coeff a n y :=
    fun y hy => hB.of_norm_bounded (fun n => hb n y hy)
  have hswap := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun n s => a s * coeff a n (t-s))
    (f := fun s => a s * kernelSum a (t-s))
    (fun n s => B n * ‖a s‖)
    (fun n => (integrable_prod ht ha (coeff_cont hT ha n)).aestronglyMeasurable)
    (fun n => by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hst
      rw [norm_mul, mul_comm (B n)]
      exact mul_le_mul_of_nonneg_left (hb n _ (sub_mem ht hst)) (norm_nonneg _))
    (ae_of_all _ fun s => hB.mul_right ‖a s‖)
    (by
      simp_rw [tsum_mul_right]
      exact ha'.norm.const_mul _)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hst
      exact (hs _ (sub_mem ht hst)).hasSum.mul_left _)
  have hshift := (hs t ht).tsum_eq_zero_add
  change kernelSum a t = 1 + ∑' n, -(∫ s, a s * coeff a n (t-s) ∂μ) at hshift
  rw [tsum_neg, hswap.tsum_eq] at hshift
  simpa [sub_eq_add_neg, causal] using hshift

private theorem solves_sum {a : ℝ → ℝ} (ha : LocalKernel a) : Solves a (kernelSum a) := by
  constructor
  · intro t ht
    have hT : 0 ≤ t + 1 := by linarith [show 0 ≤ t from ht]
    apply ((causal_series hT (ha _ hT)).1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show t < t+1 by linarith))] with u hu hu'
    exact ⟨hu, hu'.le⟩
  · intro t ht
    rw [original_eq a _ ht]
    exact (causal_series ht (ha t ht)).2 t ⟨ht, le_rfl⟩

private theorem unique_solution {a x y : ℝ → ℝ} (ha : LocalKernel a)
    (hx : Solves a x) (hy : Solves a y) : EqOn x y (Ici 0) := by
  intro T hT
  have hT' : 0 ≤ T := hT
  have ha' := ha T hT'
  obtain ⟨c, hc, hm⟩ := small_mass ha'
  let f := fun t => x t - y t
  have hf : ContinuousOn f (Icc 0 T) := (hx.1.sub hy.1).mono Icc_subset_Ici_self
  have hfix : ∀ t ∈ Icc 0 T, f t = -causal a f t := by
    intro t ht
    have hxt := hx.2 _ ht.1
    have hyt := hy.2 _ ht.1
    rw [original_eq a x ht.1] at hxt
    rw [original_eq a y ht.1] at hyt
    have hsub : causal a f t = causal a x t - causal a y t := by
      simp only [causal, f, mul_sub]
      exact integral_sub (integrable_prod ht ha' (hx.1.mono Icc_subset_Ici_self))
        (integrable_prod ht ha' (hy.1.mono Icc_subset_Ici_self))
    change x t - y t = _
    linarith
  obtain ⟨m, hm', hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 T).Nonempty from ⟨T, hT', le_rfl⟩)
    (show ContinuousOn (fun t => ‖f t‖ * Real.exp (-(t*c))) (Icc 0 T) from
      hf.norm.mul (by fun_prop))
  let D := ‖f m‖ * Real.exp (-(m*c))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ D * Real.exp (t*c) := by
    intro t ht
    have h := mul_le_mul_of_nonneg_right (hmax ht) (Real.exp_pos (t*c)).le
    change (‖f t‖ * Real.exp (-(t*c))) * _ ≤ D * _ at h
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  have hd := causal_bound hm' ha' hc hD hm hbound
  rw [← norm_neg, ← hfix m hm'] at hd
  have hd' := mul_le_mul_of_nonneg_right hd (Real.exp_pos (-(m*c))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hd'
  change D ≤ D / 2 at hd'
  have h0 : D = 0 := by linarith
  have h := hbound T ⟨hT', le_rfl⟩
  rw [h0, zero_mul, norm_le_zero_iff] at h
  exact sub_eq_zero.mp h

private theorem convex_of_midpoints {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hm : ∀ u ≥ 0, ∀ v ≥ 0, f ((u+v)/2) ≤ (f u + f v)/2) :
    ConvexOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, ?_⟩
  intro u hu v hv a b ha hb hab
  let line := fun t : ℝ => (1-t)*u + t*v
  let chord := fun t : ℝ => (1-t)*f u + t*f v
  let g := fun t => f (line t) - chord t
  have hline : MapsTo line (Icc 0 1) (Ici 0) := by
    intro t ht
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg ht.1 hv)
  have hgc : ContinuousOn g (Icc 0 1) := (hf.comp (by dsimp [line]; fun_prop) hline).sub
    (by dsimp [chord]; fun_prop)
  have h0 : g 0 = 0 := by simp [g, line, chord]
  have h1 : g 1 = 0 := by simp [g, line, chord]
  have hstep : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      g ((r+s)/2) ≤ (g r + g s)/2 := by
    intro r hr s hs
    have h := hm _ (hline hr) _ (hline hs)
    rw [← show line ((r+s)/2) = (line r+line s)/2 by dsimp [line]; ring] at h
    have hc : chord ((r+s)/2) = (chord r+chord s)/2 := by dsimp [chord]; ring
    dsimp only [g]
    linarith
  obtain ⟨m, hm', hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hgc
  have hmax0 : g m ≤ 0 := by
    by_cases h : m ≤ 1/2
    · have h₂ : 2*m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm'.1], by linarith⟩
      have hh := hstep 0 (by norm_num) (2*m) h₂
      rw [h0, show (0+2*m)/2 = m by ring] at hh
      have hle : g (2*m) ≤ g m := hmax h₂
      linarith
    · have h₂ : 2*m-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hm'.2]⟩
      have hh := hstep (2*m-1) h₂ 1 (by norm_num)
      rw [h1, show ((2*m-1)+1)/2 = m by ring] at hh
      have hle : g (2*m-1) ≤ g m := hmax h₂
      linarith
  have hg := (hmax (show b ∈ Icc (0 : ℝ) 1 from ⟨hb, by linarith⟩)).trans hmax0
  change f (line b) - chord b ≤ 0 at hg
  have hab' : 1-b = a := by linarith
  simpa [line, chord, hab', smul_eq_mul] using (sub_nonpos.mp hg)

private theorem log_mid_iff {x : ℝ → ℝ} {u v : ℝ}
    (hu : 0 < x u) (hv : 0 < x v) (hm : 0 < x ((u+v)/2)) :
    Real.log (x ((u+v)/2)) ≤ (Real.log (x u) + Real.log (x v))/2 ↔
      x ((u+v)/2)^2 ≤ x u * x v := by
  rw [pow_two, ← Real.log_le_log_iff (mul_pos hm hm) (mul_pos hu hv),
    Real.log_mul hm.ne' hm.ne', Real.log_mul hu.ne' hv.ne']
  constructor <;> intro h <;> linarith

private theorem logconvex_iff {x : ℝ → ℝ} (hc : ContinuousOn x (Ici 0)) :
    LogConvex x ↔ (∀ t ≥ 0, 0 < x t) ∧
      ∀ u ≥ 0, ∀ v ≥ 0, x ((u+v)/2)^2 ≤ x u * x v := by
  constructor
  · rintro ⟨hp, hv⟩
    refine ⟨hp, fun u hu v hv' => (log_mid_iff (hp u hu) (hp v hv') (hp _ (by positivity))).mp ?_⟩
    have h := hv.2 (show u ∈ Ici 0 from hu) (show v ∈ Ici 0 from hv')
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
    simp only [smul_eq_mul, Function.comp_apply] at h
    rw [show (1/2 : ℝ)*u + (1/2)*v = (u+v)/2 by ring] at h
    linarith
  · rintro ⟨hp, hm⟩
    refine ⟨hp, convex_of_midpoints ?_ fun u hu v hv =>
      (log_mid_iff (hp u hu) (hp v hv) (hp _ (by positivity))).mpr (hm u hu v hv)⟩
    exact Real.continuousOn_log.comp hc (fun t ht => (hp t ht).ne')

private def decay (r t : ℝ) := Real.exp (-r * t)

private def exKernel (t : ℝ) := (48/13) * decay 4 t - (9/13) * decay 17 t

private def exSol (t : ℝ) := (17/32) + (18/32) * decay 8 t - (3/32) * decay 16 t

private theorem decay_cont (r : ℝ) : Continuous (decay r) := by
  unfold decay
  fun_prop

private theorem decay_deriv (r t : ℝ) :
    HasDerivAt (decay r) (-r * decay r t) t := by
  have hi : HasDerivAt (fun s : ℝ => -r*s) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have h := (Real.hasDerivAt_exp (-r*t)).comp t hi
  change HasDerivAt (decay r) (decay r t * -r) t at h
  rwa [mul_comm] at h

private theorem decay_int {r : ℝ} (hr : 0 < r) : IntegrableOn (decay r) (Ici 0) := by
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0)

private theorem exKernel_cont : Continuous exKernel :=
  ((decay_cont 4).const_mul _).sub ((decay_cont 17).const_mul _)

private theorem exSol_cont : Continuous exSol :=
  (continuous_const.add ((decay_cont 8).const_mul _)).sub ((decay_cont 16).const_mul _)

private theorem exKernel_pos (t : ℝ) (ht : 0 ≤ t) : 0 < exKernel t := by
  have h : decay 17 t ≤ decay 4 t := Real.exp_le_exp.mpr (by linarith)
  have h' : 0 < decay 4 t := Real.exp_pos _
  unfold exKernel
  linarith

private theorem exKernel_not_cm : ∃ t > 0, deriv (deriv exKernel) t < 0 := by
  have hd (t : ℝ) : deriv exKernel t =
      (48/13) * (-4 * decay 4 t) - (9/13) * (-17 * decay 17 t) :=
    (((decay_deriv 4 t).const_mul (48/13)).sub ((decay_deriv 17 t).const_mul (9/13))).deriv
  have hdd : deriv (deriv exKernel) =
      fun t => (48/13) * (-4 * (-4 * decay 4 t)) - (9/13) * (-17 * (-17 * decay 17 t)) := by
    rw [show deriv exKernel = _ from funext hd]
    funext t
    exact ((((decay_deriv 4 t).const_mul (-4)).const_mul (48/13)).sub
      (((decay_deriv 17 t).const_mul (-17)).const_mul (9/13))).deriv
  have hc : Continuous (deriv (deriv exKernel)) := by
    rw [hdd]
    exact ((((decay_cont 4).const_mul (-4)).const_mul (-4)).const_mul (48/13)).sub
      ((((decay_cont 17).const_mul (-17)).const_mul (-17)).const_mul (9/13))
  have hn : deriv (deriv exKernel) 0 < 0 := by rw [hdd]; norm_num [decay]
  by_contra! h
  have hle := ContinuousWithinAt.closure_le
    (show (0 : ℝ) ∈ closure (Ioi 0) by simp [closure_Ioi])
    (continuousWithinAt_const (b := (0 : ℝ))) hc.continuousWithinAt (fun t ht => h t ht)
  exact (not_le_of_gt hn) hle

private def primitive (r j t s : ℝ) := decay r s * decay j (t-s) / (j-r)

private theorem primitive_deriv {r j : ℝ} (h : j ≠ r) (t s : ℝ) :
    HasDerivAt (primitive r j t) (decay r s * decay j (t-s)) s := by
  have h' := (decay_deriv j (t-s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hd := ((decay_deriv r s).mul h').div_const (j-r)
  change HasDerivAt (primitive r j t) _ s at hd
  convert hd using 1
  simp only [Function.comp_apply]
  field_simp [sub_ne_zero.mpr h]
  ring

private def exPrimitive (t s : ℝ) :=
  (48/13) * ((17/32) * primitive 4 0 t s + (18/32) * primitive 4 8 t s -
    (3/32) * primitive 4 16 t s) -
  (9/13) * ((17/32) * primitive 17 0 t s + (18/32) * primitive 17 8 t s -
    (3/32) * primitive 17 16 t s)

private theorem exSol_solves : Solves exKernel exSol := by
  refine ⟨exSol_cont.continuousOn, fun t ht => ?_⟩
  have hd (s : ℝ) : HasDerivAt (exPrimitive t) (exKernel s * exSol (t-s)) s := by
    have h4 := (((primitive_deriv (r := 4) (j := 0) (by norm_num) t s).const_mul (17/32)).add
      ((primitive_deriv (r := 4) (j := 8) (by norm_num) t s).const_mul (18/32))).sub
      ((primitive_deriv (r := 4) (j := 16) (by norm_num) t s).const_mul (3/32))
    have h17 := (((primitive_deriv (r := 17) (j := 0) (by norm_num) t s).const_mul (17/32)).add
      ((primitive_deriv (r := 17) (j := 8) (by norm_num) t s).const_mul (18/32))).sub
      ((primitive_deriv (r := 17) (j := 16) (by norm_num) t s).const_mul (3/32))
    have h := (h4.const_mul (48/13)).sub (h17.const_mul (9/13))
    change HasDerivAt (exPrimitive t) _ s at h
    convert h using 1
    have hh (u : ℝ) : decay 0 u = 1 := by simp [decay]
    simp only [exKernel, exSol, hh]
    ring
  have hi : IntervalIntegrable (fun s => exKernel s * exSol (t-s)) volume 0 t :=
    (exKernel_cont.mul (exSol_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [original_eq _ _ ht, causal, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  have hz (r : ℝ) : decay r 0 = 1 := by simp [decay]
  have hzero (u : ℝ) : decay 0 u = 1 := by simp [decay]
  simp only [exSol, exPrimitive, primitive, sub_self, sub_zero, hz, hzero]
  ring

private theorem decay_sq (r t : ℝ) : decay (2*r) t = decay r t ^ 2 := by
  rw [decay, pow_two, decay, ← Real.exp_add]
  congr 1
  ring

private theorem exSol_logconvex : LogConvex exSol := by
  apply (logconvex_iff exSol_cont.continuousOn).mpr
  have h16 (t : ℝ) : decay 16 t = decay 8 t ^ 2 := by
    simpa only [show (2 : ℝ) * 8 = 16 by norm_num] using decay_sq 8 t
  have h8 (t : ℝ) : decay 8 t = decay 4 t ^ 2 := by
    simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using decay_sq 4 t
  have hdec {t : ℝ} (ht : 0 ≤ t) : decay 4 t ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨fun t ht => ?_, fun u hu v hv => ?_⟩
  · have h₁ : 0 < decay 8 t := Real.exp_pos _
    have h₂ : decay 8 t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hh := mul_nonneg h₁.le (sub_nonneg.mpr h₂)
    rw [exSol, h16]
    nlinarith
  · let P := fun z : ℝ => (17/32) + (18/32)*z - (3/32)*z^2
    let p := decay 4 u
    let q := decay 4 v
    have hm : decay 8 ((u+v)/2) = p*q := by
      rw [decay, show -(8 : ℝ)*((u+v)/2) = -4*u + -4*v by ring, Real.exp_add]
      rfl
    simp only [exSol, h16, hm, h8 u, h8 v]
    change P (p*q)^2 ≤ P (p^2) * P (q^2)
    have hp : 0 ≤ p := (Real.exp_pos _).le
    have hq : 0 ≤ q := (Real.exp_pos _).le
    have hpq : p*q ≤ 1 := mul_le_one₀ (hdec hu) hq (hdec hv)
    have hh : (p+q)^2 ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ 2-(p+q) by linarith [hdec hu, hdec hv])
        (show 0 ≤ 2+(p+q) by positivity)]
    have hh' : (p*q)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (by positivity : 0 ≤ 1+p*q)]
    have hid : P (p^2)*P (q^2) - P (p*q)^2 =
        (p-q)^2 * ((17/32)*(18/32) - (17/32)*(3/32)*(p+q)^2 - (18/32)*(3/32)*(p*q)^2) := by
      dsimp [P]
      ring
    apply sub_nonneg.mp
    rw [hid]
    exact mul_nonneg (sq_nonneg _) (by nlinarith)

end OMA.S_mo_92074

open OMA.S_mo_92074 Set in
theorem OMA.solution : type_of% @OMA.S_mo_92074.main := by
  refine ⟨?_, ⟨exKernel, exSol, exKernel_cont, ?_, exKernel_pos,
    exKernel_not_cm, exSol_solves, exSol_logconvex⟩⟩
  · intro a ha
    have hs := solves_sum ha
    have hu (x : ℝ → ℝ) (hx : Solves a x) := unique_solution ha hx hs
    refine ⟨hs, hu, ?_, fun T hT => tail_bound (ha T hT)⟩
    unfold Passes
    rw [← logconvex_iff hs.1]
    constructor
    · rintro ⟨x, hx, hl⟩
      have he := hu x hx
      refine ⟨fun t ht => ?_, hl.2.congr ?_⟩
      · rw [← he (show t ∈ Ici 0 from ht)]
        exact hl.1 t ht
      · intro t ht
        exact congrArg Real.log (he ht)
    · exact fun hl => ⟨kernelSum a, hs, hl⟩
  · exact ((decay_int (show 0 < (4 : ℝ) by norm_num)).const_mul (48/13)).sub
      ((decay_int (show 0 < (17 : ℝ) by norm_num)).const_mul (9/13))
