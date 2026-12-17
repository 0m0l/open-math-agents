import OMAStatements.S_mo_247275
import Mathlib

open OMA.S_mo_247275
open MeasureTheory Filter Set AddCircle
open scoped Topology ENNReal

namespace Mo247275Proof

set_option maxHeartbeats 6000000 in
lemma tendsto_weighted_interval
    (a : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (ha₀ : ∀ N k, 0 ≤ a N k) (ha : ∀ N, HasSum (a N) 1)
    (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1)
    (hCDF : ∀ b ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun N => ∑' k, if x k ≤ b then a N k else 0) atTop (𝓝 b))
    (g dg : ℝ → ℂ) (hg : ∀ b, HasDerivAt g (dg b) b) (hdg : Continuous dg) :
    Tendsto (fun N => ∑' k, (a N k : ℂ) * g (x k)) atTop
      (𝓝 (∫ b in (0 : ℝ)..1, g b)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let w (N k : ℕ) (b : ℝ) := if x k ≤ b then a N k else 0
  let cdf (N : ℕ) (b : ℝ) := ∑' k, w N k b
  let F (N k : ℕ) (b : ℝ) := (w N k b : ℂ) * dg b
  have hw₀ (N k : ℕ) (b : ℝ) : 0 ≤ w N k b := by
    by_cases h : x k ≤ b <;> simp [w, h, ha₀ N k]
  have hw_le (N k : ℕ) (b : ℝ) : w N k b ≤ a N k := by
    by_cases h : x k ≤ b <;> simp [w, h, ha₀ N k]
  have hw_mono (N k : ℕ) : Monotone (w N k) := by
    intro b c hbc
    by_cases hb : x k ≤ b
    · have hc : x k ≤ c := hb.trans hbc
      simp [w, hb, hc]
    · by_cases hc : x k ≤ c <;> simp [w, hb, hc, ha₀ N k]
  have hw_sum (N : ℕ) (b : ℝ) : Summable (fun k => w N k b) :=
    (ha N).summable.of_norm_bounded fun k => by
      rw [Real.norm_of_nonneg (hw₀ N k b)]
      exact hw_le N k b
  have hc_mono (N : ℕ) : Monotone (cdf N) := by
    intro b c hbc
    exact (hw_sum N b).tsum_le_tsum (fun k => hw_mono N k hbc) (hw_sum N c)
  have hc₀ (N : ℕ) (b : ℝ) : 0 ≤ cdf N b :=
    tsum_nonneg fun k => hw₀ N k b
  have hc₁ (N : ℕ) (b : ℝ) : cdf N b ≤ 1 := by
    calc
      cdf N b ≤ ∑' k, a N k :=
        (hw_sum N b).tsum_le_tsum (fun k => hw_le N k b) (ha N).summable
      _ = 1 := (ha N).tsum_eq
  have hdgi : Integrable dg μ := by
    change Integrable dg (volume.restrict (Icc (0 : ℝ) 1))
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hdg.intervalIntegrable 0 1)
  have hSeries (N : ℕ) :
      HasSum (fun k => ∫ b, F N k b ∂μ) (∫ b, (cdf N b : ℂ) * dg b ∂μ) := by
    have hbound (b : ℝ) : HasSum (fun k => a N k * ‖dg b‖) ‖dg b‖ := by
      simpa only [one_mul] using (ha N).mul_right ‖dg b‖
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k b => a N k * ‖dg b‖) ?_ ?_ ?_ ?_ ?_
    · intro k
      exact ((Complex.continuous_ofReal.measurable.comp (hw_mono N k).measurable).mul
        hdg.measurable).aestronglyMeasurable
    · intro k
      refine ae_of_all μ fun b => ?_
      change ‖(w N k b : ℂ) * dg b‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ N k b)]
      exact mul_le_mul_of_nonneg_right (hw_le N k b) (norm_nonneg _)
    · exact ae_of_all μ fun b => (hbound b).summable
    · have heq : (fun b => ∑' k, a N k * ‖dg b‖) = fun b => ‖dg b‖ :=
        funext fun b => (hbound b).tsum_eq
      rw [heq]
      exact hdgi.norm
    · refine ae_of_all μ fun b => ?_
      have hs : HasSum (fun k => w N k b) (cdf N b) := (hw_sum N b).hasSum
      exact (Complex.hasSum_ofReal.mpr hs).mul_right (dg b)
  have hTail (y : ℝ) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
      (∫ b, (Ici y).indicator dg b ∂μ) = g 1 - g y := by
    have hs : Ici y ∩ Icc (0 : ℝ) 1 = Icc y 1 := by
      ext b
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy₀.trans h.1, h.2⟩⟩
    rw [integral_indicator measurableSet_Ici]
    change (∫ b, dg b ∂(volume.restrict (Icc (0 : ℝ) 1)).restrict (Ici y)) = _
    rw [Measure.restrict_restrict measurableSet_Ici, hs, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy₁]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hg b)
      (hdg.intervalIntegrable y 1)
  have hTerm (N k : ℕ) :
      (∫ b, F N k b ∂μ) = (a N k : ℂ) * (g 1 - g (x k)) := by
    have heq : F N k = fun b => (a N k : ℂ) * (Ici (x k)).indicator dg b := by
      funext b
      by_cases h : x k ≤ b <;> simp [F, w, Set.indicator, h]
    rw [heq, integral_const_mul, hTail (x k) (hx k).1 (hx k).2]
  have hAverage (N : ℕ) :
      (∑' k, (a N k : ℂ) * g (x k)) =
        g 1 - (∫ b, (cdf N b : ℂ) * dg b ∂μ) := by
    have hCast : HasSum (fun k => (a N k : ℂ)) 1 := by
      simpa only [Complex.ofReal_one] using (Complex.hasSum_ofReal.mpr (ha N))
    have h := (hCast.mul_right (g 1)).sub (hSeries N)
    have heq :
        (fun k => (a N k : ℂ) * g 1 - (∫ b, F N k b ∂μ)) =
          fun k => (a N k : ℂ) * g (x k) := by
      funext k
      rw [hTerm]
      ring
    change HasSum (fun k => (a N k : ℂ) * g 1 - (∫ b, F N k b ∂μ)) _ at h
    rw [heq, one_mul] at h
    exact h.tsum_eq
  have hDCT :
      Tendsto (fun N => ∫ b, (cdf N b : ℂ) * dg b ∂μ) atTop
        (𝓝 (∫ b, (b : ℂ) * dg b ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun b => ‖dg b‖)
      ?_ hdgi.norm ?_ ?_
    · intro N
      exact ((Complex.continuous_ofReal.measurable.comp (hc_mono N).measurable).mul
        hdg.measurable).aestronglyMeasurable
    · intro N
      refine ae_of_all μ fun b => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc₀ N b)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc₁ N b) (norm_nonneg (dg b))
    · have hb : ∀ᵐ b ∂μ, b ∈ Ioo (0 : ℝ) 1 := by
        change ∀ᵐ b ∂volume.restrict (Icc (0 : ℝ) 1), b ∈ Ioo (0 : ℝ) 1
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hb] with b hb
      have hc : Tendsto (fun N => (cdf N b : ℂ)) atTop (𝓝 (b : ℂ)) :=
        (Complex.continuous_ofReal.tendsto b).comp (hCDF b hb)
      exact hc.mul tendsto_const_nhds
  have hRealDeriv (b : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 b := by
    simpa only [Complex.ofReal_one] using! (hasDerivAt_id b).ofReal_comp
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun b => (hg b).continuousAt
  have hParts :
      (∫ b in (0 : ℝ)..1, (b : ℂ) * dg b) = g 1 - (∫ b in (0 : ℝ)..1, g b) := by
    simpa only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, sub_zero] using
      (intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := 0) (b := 1) (u := fun t : ℝ => (t : ℂ)) (u' := fun _ => (1 : ℂ))
        (v := g) (v' := dg) Complex.continuous_ofReal.continuousOn hg_cont.continuousOn
        (fun b _ => hRealDeriv b) (fun b _ => hg b) intervalIntegrable_const
        (hdg.intervalIntegrable 0 1))
  have hLimit :
      g 1 - (∫ b, (b : ℂ) * dg b ∂μ) = ∫ b in (0 : ℝ)..1, g b := by
    change g 1 - (∫ b in Icc (0 : ℝ) 1, (b : ℂ) * dg b) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hParts]
    abel
  have hDiff :
      Tendsto (fun N => g 1 - (∫ b, (cdf N b : ℂ) * dg b ∂μ)) atTop
        (𝓝 (g 1 - (∫ b, (b : ℂ) * dg b ∂μ))) :=
    tendsto_const_nhds.sub hDCT
  rw [hLimit] at hDiff
  simp_rw [hAverage]
  exact hDiff

abbrev C := AddCircle (1 : ℝ)

noncomputable abbrev H := Lp ℂ 2 circleHaar

noncomputable abbrev mode (n : ℤ) : H := fourierLp (T := (1 : ℝ)) 2 n

noncomputable abbrev shift (γ : ℝ) (k : ℕ) : C := (((k : ℝ) * γ : ℝ) : C)

lemma tendsto_weighted_fourier
    (γ : ℝ) (a : ℕ → ℕ → ℝ)
    (ha₀ : ∀ N k, 0 ≤ a N k) (ha : ∀ N, HasSum (a N) 1)
    (hCDF : ∀ b ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun N => ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0)
        atTop (𝓝 b))
    (n : ℤ) :
    Tendsto (fun N => ∑' k, (a N k : ℂ) * fourier n (shift γ k)) atTop
      (𝓝 (∫ z : C, fourier n z ∂circleHaar)) := by
  let g (t : ℝ) : ℂ := fourier n (t : C)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
  have hg : g = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
    funext t
    simpa only [g, c, Complex.ofReal_one, div_one] using
      (fourier_coe_apply (T := (1 : ℝ)) (n := n) (x := t))
  have hd (t : ℝ) : HasDerivAt g (g t * c) t := by
    have h : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c t := by
      simpa only [Complex.ofReal_one, mul_one] using!
        ((hasDerivAt_id t).ofReal_comp.const_mul c)
    rw [hg]
    exact h.cexp
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have h := tendsto_weighted_interval a (fun k => Int.fract ((k : ℝ) * γ)) ha₀ ha
    (fun k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) hCDF
    g (fun t => g t * c) hd (hgc.mul continuous_const)
  have hInt : (∫ t in (0 : ℝ)..1, g t) = ∫ z : C, fourier n z ∂circleHaar := by
    calc
      (∫ t in (0 : ℝ)..1, g t) = ∫ z : C, fourier n z := by
        simpa only [g, zero_add] using
          (AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun z : C => fourier n z))
      _ = _ := by
        simp only [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)),
          ENNReal.ofReal_one, one_smul, circleHaar]
  have hFract (k : ℕ) : g (Int.fract ((k : ℝ) * γ)) = fourier n (shift γ k) := by
    unfold g
    rw [AddCircle.coe_fract]
  simpa only [hInt, hFract] using h

lemma rotMeasure (γ : ℝ) (k : ℕ) :
    MeasurePreserving (rotPow γ k) circleHaar circleHaar :=
  measurePreserving_add_right circleHaar (shift γ k)

noncomputable def rotOp (γ : ℝ) (k : ℕ) : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (rotPow γ k) (rotMeasure γ k)).toContinuousLinearMap

lemma rotOp_apply (γ : ℝ) (k : ℕ) (f : H) :
    rotOp γ k f = Lp.compMeasurePreserving (rotPow γ k) (rotMeasure γ k) f := rfl

lemma rotOp_mode (γ : ℝ) (k : ℕ) (n : ℤ) :
    rotOp γ k (mode n) = fourier n (shift γ k) • mode n := by
  rw [rotOp_apply]
  apply Lp.ext
  have hm := coeFn_fourierLp (T := (1 : ℝ)) 2 n
  have he : ∀ᵐ z ∂Measure.map (rotPow γ k) circleHaar, mode n z = fourier n z := by
    rw [(rotMeasure γ k).map_eq]
    exact hm
  have hp := ae_of_ae_map (rotMeasure γ k).measurable.aemeasurable he
  filter_upwards [Lp.coeFn_compMeasurePreserving (mode n) (rotMeasure γ k), hp,
    Lp.coeFn_smul (fourier n (shift γ k)) (mode n), hm] with z h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  change mode n (rotPow γ k z) = fourier n (shift γ k) * mode n z
  rw [h₂, h₄]
  change fourier n (z + shift γ k) = fourier n (shift γ k) * fourier n z
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  exact mul_comm _ _

noncomputable def avgOp (γ : ℝ) (a : ℕ → ℕ → ℝ) (N : ℕ) : H →L[ℂ] H :=
  ∑' k, (a N k : ℂ) • rotOp γ k

lemma norm_weighted_rotOp_le (γ : ℝ) (a : ℕ → ℕ → ℝ)
    (ha₀ : ∀ N k, 0 ≤ a N k) (N k : ℕ) :
    ‖(a N k : ℂ) • rotOp γ k‖ ≤ a N k := by
  have hrot : ‖rotOp γ k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul, rotOp_apply, Lp.norm_compMeasurePreserving]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha₀ N k)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hrot (ha₀ N k)

lemma avgOp_norm (γ : ℝ) (a : ℕ → ℕ → ℝ)
    (ha₀ : ∀ N k, 0 ≤ a N k) (ha : ∀ N, HasSum (a N) 1) (N : ℕ) :
    ‖avgOp γ a N‖ ≤ 1 :=
  tsum_of_norm_bounded (ha N) (norm_weighted_rotOp_le γ a ha₀ N)

lemma avgOp_apply (γ : ℝ) (a : ℕ → ℕ → ℝ)
    (ha₀ : ∀ N k, 0 ≤ a N k) (ha : ∀ N, HasSum (a N) 1) (N : ℕ) (f : H) :
    avgOp γ a N f = weightedAvg γ a N f := by
  have hs : Summable (fun k => (a N k : ℂ) • rotOp γ k) :=
    (ha N).summable.of_norm_bounded (norm_weighted_rotOp_le γ a ha₀ N)
  have h := (ContinuousLinearMap.apply ℂ H f).hasSum hs.hasSum
  unfold avgOp weightedAvg
  simpa only [ContinuousLinearMap.apply_apply, _root_.smul_apply, rotOp_apply]
    using h.tsum_eq.symm

lemma avgOp_mode (γ : ℝ) (a : ℕ → ℕ → ℝ)
    (ha₀ : ∀ N k, 0 ≤ a N k) (ha : ∀ N, HasSum (a N) 1) (N : ℕ) (n : ℤ) :
    avgOp γ a N (mode n) = (∑' k, (a N k : ℂ) * fourier n (shift γ k)) • mode n := by
  let b (k : ℕ) := (a N k : ℂ) * fourier n (shift γ k)
  have hs : Summable b := (ha N).summable.of_norm_bounded fun k => by
    change ‖(a N k : ℂ) * fourier n (shift γ k)‖ ≤ a N k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha₀ N k),
      fourier_apply, Circle.norm_coe, mul_one]
  rw [avgOp_apply γ a ha₀ ha]
  unfold weightedAvg
  calc
    _ = ∑' k, b k • mode n := by
      apply tsum_congr
      intro k
      change _ = ((a N k : ℂ) * fourier n (shift γ k)) • mode n
      rw [← rotOp_apply, rotOp_mode, smul_smul]
    _ = (∑' k, b k) • mode n := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
        ((ContinuousLinearMap.toSpanSingleton ℂ (mode n)).hasSum hs.hasSum).tsum_eq

noncomputable def meanOp : H →L[ℂ] H :=
  (innerSL ℂ (mode 0)).smulRight (mode 0)

lemma inner_mode_zero (f : H) :
    inner ℂ (mode 0) f = ∫ z, f z ∂circleHaar := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 0] with z hz
  change inner ℂ (mode 0 z) (f z) = f z
  rw [show mode 0 z = (1 : ℂ) from hz.trans fourier_zero]
  simp

lemma meanOp_apply (f : H) :
    meanOp f = (∫ z, f z ∂circleHaar) • mode 0 := by
  change inner ℂ (mode 0) f • mode 0 = _
  rw [inner_mode_zero]

lemma meanOp_mode (n : ℤ) :
    meanOp (mode n) = (∫ z : C, fourier n z ∂circleHaar) • mode n := by
  have he : (∫ z, mode n z ∂circleHaar) = ∫ z : C, fourier n z ∂circleHaar :=
    integral_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 2 n)
  by_cases hn : n = 0
  · subst n
    rw [meanOp_apply, he]
  · have ho : Orthonormal ℂ mode := orthonormal_fourier (T := (1 : ℝ))
    have hz : inner ℂ (mode 0) (mode n) = 0 := by
      simpa only [if_neg (Ne.symm hn)] using (orthonormal_iff_ite.mp ho 0 n)
    change inner ℂ (mode 0) (mode n) • mode 0 = _
    rw [← he, ← inner_mode_zero, hz]
    simp only [zero_smul]

end Mo247275Proof

open Mo247275Proof

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_247275.main := by
  intro γ _ a ha₀ ha hCDF f
  let V : Submodule ℂ H :=
    { carrier := {u | Tendsto (fun N => avgOp γ a N u) atTop (𝓝 (meanOp u))}
      zero_mem' := by
        change Tendsto (fun N => avgOp γ a N 0) atTop (𝓝 (meanOp 0))
        simpa only [map_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
      add_mem' := by
        intro u v hu hv
        change Tendsto (fun N => avgOp γ a N u) atTop (𝓝 (meanOp u)) at hu
        change Tendsto (fun N => avgOp γ a N v) atTop (𝓝 (meanOp v)) at hv
        change Tendsto (fun N => avgOp γ a N (u + v)) atTop (𝓝 (meanOp (u + v)))
        simpa only [map_add] using hu.add hv
      smul_mem' := by
        intro c u hu
        change Tendsto (fun N => avgOp γ a N u) atTop (𝓝 (meanOp u)) at hu
        change Tendsto (fun N => avgOp γ a N (c • u)) atTop (𝓝 (meanOp (c • u)))
        simpa only [map_smul] using hu.const_smul c }
  have hSpan : Submodule.span ℂ (range mode) ≤ V := by
    apply Submodule.span_le.2
    rintro _ ⟨n, rfl⟩
    change Tendsto (fun N => avgOp γ a N (mode n)) atTop (𝓝 (meanOp (mode n)))
    simp_rw [avgOp_mode γ a ha₀ ha, meanOp_mode]
    exact (tendsto_weighted_fourier γ a ha₀ ha hCDF n).smul tendsto_const_nhds
  have hDense : (Submodule.span ℂ (range mode)).topologicalClosure = ⊤ :=
    span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 2) (by simp)
  have hf : f ∈ closure (↑(Submodule.span ℂ (range mode)) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hDense]
    exact Submodule.mem_top
  have hLim : Tendsto (fun N => avgOp γ a N f) atTop (𝓝 (meanOp f)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε₃ : 0 < ε / 3 := by positivity
    have hc : ContinuousAt (fun u : H => meanOp u) f := meanOp.continuous.continuousAt
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc (ε / 3) hε₃
    obtain ⟨v, hv, hvf⟩ := Metric.mem_closure_iff.mp hf (min δ (ε / 3)) (lt_min hδ hε₃)
    have hMean : dist (meanOp v) (meanOp f) < ε / 3 := by
      apply hδ'
      rw [dist_comm]
      exact hvf.trans_le (min_le_left _ _)
    have hvLim : Tendsto (fun N => avgOp γ a N v) atTop (𝓝 (meanOp v)) := hSpan hv
    filter_upwards [Metric.tendsto_nhds.mp hvLim (ε / 3) hε₃] with N hN
    have hNear : dist (avgOp γ a N f) (avgOp γ a N v) < ε / 3 := by
      calc
        dist (avgOp γ a N f) (avgOp γ a N v) ≤ ‖avgOp γ a N‖ * dist f v :=
          (avgOp γ a N).dist_le_opNorm f v
        _ ≤ dist f v := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (avgOp_norm γ a ha₀ ha N) (dist_nonneg : 0 ≤ dist f v)
        _ < ε / 3 := hvf.trans_le (min_le_right _ _)
    calc
      dist (avgOp γ a N f) (meanOp f) ≤
          dist (avgOp γ a N f) (avgOp γ a N v) + dist (avgOp γ a N v) (meanOp f) :=
        dist_triangle _ _ _
      _ ≤ dist (avgOp γ a N f) (avgOp γ a N v) +
          (dist (avgOp γ a N v) (meanOp v) + dist (meanOp v) (meanOp f)) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
      _ < ε := by linarith
  simpa only [avgOp_apply γ a ha₀ ha, meanOp_apply] using hLim
