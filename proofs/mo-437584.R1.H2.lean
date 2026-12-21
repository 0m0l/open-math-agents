import OMAReductions.R_mo_437584_R1

/-!
# Finiteness of Intrinsic Volume and Nullity of Equidistance Bisectors

On a compact connected smooth Riemannian manifold `M` of dimension `m ≥ 2`:

1. **Finiteness of Hausdorff measure (`IsFiniteMeasure μH[m]`):** Around every point `x₀`,
   the inverse extended chart `(extChartAt I x₀).symm` has locally bounded differential norm,
   hence is Lipschitz on a closed Euclidean ball around `extChartAt I x₀ x₀`. Since the
   `m`-dimensional Hausdorff measure on `EuclideanSpace ℝ (Fin m)` is an additive Haar measure
   and closed balls are compact, every point has an open neighborhood of finite `μH[m]`-measure.
   Compactness of `M` gives a finite subcover, hence `μH[m] Set.univ < ⊤`.

2. **Nullity of equidistance bisectors (`∀ᵐ x ∂μH[m], dist x a ≠ dist x b` for `a ≠ b`):**
   Covering `M \ {a, b}` by countably many bi-Lipschitz coordinate balls avoiding `{a, b}`,
   it suffices to show that in each coordinate chart the locus `S = {u | f_a u = f_b u}` of
   equal distances has `μH[m]`-measure zero. Both `f_a` and `f_b` are Lipschitz, hence
   differentiable almost everywhere by Rademacher's theorem. By 1D Lebesgue differentiation
   and `ae_mem_of_ae_add_linearMap_mem` along coordinate axes, almost every `u ∈ S` satisfies
   `fderiv ℝ f_a u = fderiv ℝ f_b u`.

   At any such point `x = φ⁻¹(u)` with `dist x a = dist x b = L > 0`, midpoint bisection in the
   compact Riemannian length space produces unit-speed minimizing curves `γ_a, γ_b : [0, L] → M`
   from `x` to `a` and `b`. Local quadratic metric comparison and Cauchy-Schwarz force both curves
   to have the exact same initial velocity `v₀` at `t = 0`. Using Lipschitz fundamental theorem of
   calculus, Steklov smoothing, first variation of energy, and the 1D du Bois-Reymond lemma, every
   unit-speed minimizing curve is `C¹` in local coordinates and satisfies the smooth first-order
   Hamiltonian geodesic ODE. Grönwall uniqueness and connectedness of `[0, L]` then yield
   `γ_a = γ_b` on `[0, L]`, contradicting `a ≠ b`.
-/

namespace OMA.Mo437584H2

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open scoped ContDiff Manifold ENNReal NNReal BigOperators RealInnerProductSpace
open OMA.S_mo_437584 (Space)

noncomputable section

/- Part 1: Pure analysis helpers (Lipschitz FTC, IBP, du Bois-Reymond, coordinate differentiation) -/

private lemma lipschitz_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, deriv f t = f b - f a := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ f t :=
    hf.ae_differentiableAt
  have hslope_bound : ∀ h : ℝ, 0 < h → ∀ t : ℝ, ‖h⁻¹ • (f (t + h) - f t)‖ ≤ K := by
    intro h hh t
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, ← dist_eq_norm]
    have hd := hf.dist_le_mul (t + h) t
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at hd
    calc
      h⁻¹ * dist (f (t + h)) (f t) ≤ h⁻¹ * (K * h) :=
        mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)
      _ = K := by field_simp [hh.ne']
  have hmeas_slope : ∀ h : ℝ,
      AEStronglyMeasurable (fun t : ℝ => h⁻¹ • (f (t + h) - f t))
        (volume.restrict (Ioc a b)) := fun h => by
    have hcont : Continuous (fun t : ℝ => h⁻¹ • (f (t + h) - f t)) :=
      continuous_const.smul ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)
    exact hcont.aestronglyMeasurable
  have hlim_ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      Tendsto (fun h : ℝ => h⁻¹ • (f (t + h) - f t)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv f t)) := by
    filter_upwards [ae_restrict_of_ae hae] with t ht
    simpa [smul_eq_mul] using ht.hasDerivAt.tendsto_slope_zero_right
  have hdom : Tendsto (fun h : ℝ => ∫ t in Ioc a b, h⁻¹ • (f (t + h) - f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioc a b, deriv f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ))
      (Eventually.of_forall hmeas_slope) ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc])) hlim_ae
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact Eventually.of_forall fun t => hslope_bound h hh t
  have hdom' : Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ • (f (t + h) - f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in a..b, deriv f t)) := by
    simpa only [intervalIntegral.integral_of_le hab] using hdom
  have htel : ∀ h : ℝ, 0 < h →
      ∫ t in a..b, h⁻¹ • (f (t + h) - f t) =
        (h⁻¹ • ∫ t in b..(b + h), f t) - (h⁻¹ • ∫ t in a..(a + h), f t) := by
    intro h _
    have hf_shift : Continuous (fun x : ℝ => f (x + h)) :=
      hf.continuous.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
      (hf_shift.intervalIntegrable _ _)
      (hf.continuous.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_comp_add_right f h]
    have hsplit1 : ∫ t in (a + h)..(b + h), f t =
        (∫ t in (a + h)..b, f t) + ∫ t in b..(b + h), f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ t in a..b, f t =
        (∫ t in a..(a + h), f t) + ∫ t in (a + h)..b, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)).symm
    rw [hsplit1, hsplit2, smul_sub, smul_add, smul_add]
    abel
  have havg : ∀ x : ℝ, Tendsto (fun h : ℝ => h⁻¹ • ∫ t in x..(x + h), f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    intro x
    have hder : HasDerivAt (fun y : ℝ => ∫ t in x..y, f t) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable x x)
        (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
    have hslope := hder.tendsto_slope_zero_right
    simpa [intervalIntegral.integral_same, sub_zero] using hslope
  have hlim2 : Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ • (f (t + h) - f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (f b - f a)) := by
    refine ((havg b).sub (havg a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (htel h hh).symm
  exact tendsto_nhds_unique hdom' hlim2

private lemma lipschitz_clamp (a b : ℝ) : LipschitzWith 1 (fun t : ℝ => max a (min b t)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |min b x - min b y| ≤ |x - y| := by
    have := (LipschitzWith.const b |>.min LipschitzWith.id).dist_le_mul x y
    simpa [Real.dist_eq] using this
  have h2 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    have := (LipschitzWith.const a |>.max LipschitzWith.id).dist_le_mul (min b x) (min b y)
    simpa [Real.dist_eq] using this
  exact h2.trans h1

private lemma lipschitz_ibp_zero {P φ : ℝ → ℝ} {KP Kφ : ℝ≥0}
    (hP : LipschitzWith KP P) (hφ : LipschitzWith Kφ φ)
    {a b : ℝ} (hab : a ≤ b) (ha : φ a = 0) (hb : φ b = 0) :
    ∫ t in a..b, (deriv P t * φ t + P t * deriv φ t) = 0 := by
  let cl : ℝ → ℝ := fun t => max a (min b t)
  have hcl : LipschitzWith 1 cl := lipschitz_clamp a b
  have hmem : ∀ t : ℝ, cl t ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcomp_eq : ∀ t ∈ Icc a b, cl t = t := fun t ht => by
    simp only [cl, min_eq_right ht.2, max_eq_right ht.1]
  let MP : ℝ := ‖P a‖ + KP * (b - a)
  let Mφ : ℝ := ‖φ a‖ + Kφ * (b - a)
  have hP_bdd : ∀ t ∈ Icc a b, ‖P t‖ ≤ MP := fun t ht => by
    have hd := hP.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), ← Real.norm_eq_abs] at hd
    have hsub : ‖P t‖ - ‖P a‖ ≤ ‖P t - P a‖ := norm_sub_norm_le _ _
    have hle : t - a ≤ b - a := sub_le_sub_right ht.2 a
    nlinarith [KP.coe_nonneg]
  have hφ_bdd : ∀ t ∈ Icc a b, ‖φ t‖ ≤ Mφ := fun t ht => by
    have hd := hφ.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), ← Real.norm_eq_abs] at hd
    have hsub : ‖φ t‖ - ‖φ a‖ ≤ ‖φ t - φ a‖ := norm_sub_norm_le _ _
    have hle : t - a ≤ b - a := sub_le_sub_right ht.2 a
    nlinarith [Kφ.coe_nonneg]
  have hMP0 : 0 ≤ MP := by dsimp [MP]; have := sub_nonneg.mpr hab; positivity
  have hMφ0 : 0 ≤ Mφ := by dsimp [Mφ]; have := sub_nonneg.mpr hab; positivity
  let L : ℝ≥0 := ⟨MP * Kφ + Mφ * KP, by positivity⟩
  let g' : ℝ → ℝ := fun t => P (cl t) * φ (cl t)
  have hg'_lip : LipschitzWith L g' := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change |P (cl x) * φ (cl x) - P (cl y) * φ (cl y)| ≤ (MP * Kφ + Mφ * KP) * |x - y|
    have h1 : P (cl x) * φ (cl x) - P (cl y) * φ (cl y) =
        P (cl x) * (φ (cl x) - φ (cl y)) + (P (cl x) - P (cl y)) * φ (cl y) := by ring
    rw [h1]
    have hcl_xy : |cl x - cl y| ≤ |x - y| := by
      simpa [Real.dist_eq] using hcl.dist_le_mul x y
    have hPx : |P (cl x)| ≤ MP := by simpa [Real.norm_eq_abs] using hP_bdd (cl x) (hmem x)
    have hφy : |φ (cl y)| ≤ Mφ := by simpa [Real.norm_eq_abs] using hφ_bdd (cl y) (hmem y)
    have hdφ : |φ (cl x) - φ (cl y)| ≤ Kφ * |x - y| := by
      calc |φ (cl x) - φ (cl y)| ≤ Kφ * |cl x - cl y| := by
            simpa [Real.dist_eq] using hφ.dist_le_mul (cl x) (cl y)
        _ ≤ Kφ * |x - y| := mul_le_mul_of_nonneg_left hcl_xy Kφ.coe_nonneg
    have hdP : |P (cl x) - P (cl y)| ≤ KP * |x - y| := by
      calc |P (cl x) - P (cl y)| ≤ KP * |cl x - cl y| := by
            simpa [Real.dist_eq] using hP.dist_le_mul (cl x) (cl y)
        _ ≤ KP * |x - y| := mul_le_mul_of_nonneg_left hcl_xy KP.coe_nonneg
    calc
      |P (cl x) * (φ (cl x) - φ (cl y)) + (P (cl x) - P (cl y)) * φ (cl y)|
          ≤ |P (cl x)| * |φ (cl x) - φ (cl y)| + |P (cl x) - P (cl y)| * |φ (cl y)| := by
            simpa [abs_mul] using abs_add_le (P (cl x) * (φ (cl x) - φ (cl y)))
              ((P (cl x) - P (cl y)) * φ (cl y))
      _ ≤ MP * (Kφ * |x - y|) + (KP * |x - y|) * Mφ := by gcongr
      _ = (MP * Kφ + Mφ * KP) * |x - y| := by ring
  have hftc := lipschitz_ftc hg'_lip hab
  have hg'a : g' a = 0 := by simp [g', hcomp_eq a ⟨le_rfl, hab⟩, ha]
  have hg'b : g' b = 0 := by simp [g', hcomp_eq b ⟨hab, le_rfl⟩, hb]
  rw [hg'a, hg'b, sub_zero] at hftc
  have hcongr : ∫ t in a..b, (deriv P t * φ t + P t * deriv φ t) = ∫ t in a..b, deriv g' t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hP.ae_differentiableAt, hφ.ae_differentiableAt] with t hPt hφt ht
    have hev : g' =ᶠ[𝓝 t] (fun s => P s * φ s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [g', hcomp_eq s ⟨hs.1.le, hs.2.le⟩]
    rw [hev.deriv_eq]
    exact (hPt.hasDerivAt.mul hφt.hasDerivAt).deriv.symm
  rw [hcongr, hftc]

private lemma du_bois_reymond {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a b)))
    (hw_bdd : ∃ C : ℝ, ∀ t ∈ Icc a b, |w t| ≤ C)
    (horth : ∀ φ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) →
      (∀ t, t ≤ a → φ t = 0) → (∀ t, b ≤ t → φ t = 0) →
      ∫ t in a..b, w t * deriv φ t = 0) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), w t = (b - a)⁻¹ * ∫ s in a..b, w s := by
  obtain ⟨C, hC⟩ := hw_bdd
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (w a)) (hC a ⟨le_rfl, hab.le⟩)
  let c : ℝ := (b - a)⁻¹ * ∫ s in a..b, w s
  let w0 : ℝ → ℝ := fun t => if t ∈ Icc a b then w t - c else 0
  have hw_int : IntervalIntegrable w volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact Integrable.mono' (integrableOn_const (C := C) (hs := by simp [Real.volume_Icc])) hw_meas
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
        simpa [Real.norm_eq_abs] using hC t ht)
  have hw0_int : ∀ x y : ℝ, IntervalIntegrable w0 volume x y := fun x y => by
    have hint_all : Integrable w0 volume := by
      have h1 : IntegrableOn (fun t => w t - c) (Icc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mp hw_int).sub
          (integrableOn_const (hs := by simp [Real.volume_Icc]))
      have heq : w0 = (Icc a b).indicator (fun t => w t - c) := by
        funext t; simp [w0, Set.indicator_apply]
      rw [heq]
      exact h1.integrable_indicator measurableSet_Icc
    exact hint_all.intervalIntegrable
  have hw0_bdd : ∀ t : ℝ, ‖w0 t‖ ≤ C + |c| := fun t => by
    dsimp only [w0]
    split_ifs with ht
    · rw [Real.norm_eq_abs]
      calc |w t - c| ≤ |w t| + |c| := abs_sub _ _
        _ ≤ C + |c| := add_le_add (hC t ht) le_rfl
    · rw [norm_zero]; positivity
  let φ : ℝ → ℝ := fun t => ∫ s in a..t, w0 s
  have hφ_lip : LipschitzWith ⟨C + |c|, by positivity⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [φ]
    have hsub : (∫ s in a..x, w0 s) - (∫ s in a..y, w0 s) = ∫ s in y..x, w0 s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hw0_int a y) (hw0_int y x)
      linarith
    rw [hsub]
    change |∫ s in y..x, w0 s| ≤ (C + |c|) * |x - y|
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := C + |c|)
      (f := w0) (a := y) (b := x) (fun s _ => hw0_bdd s)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hb
  have hφ_le : ∀ t, t ≤ a → φ t = 0 := fun t ht => by
    dsimp only [φ]
    rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le ht,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hnot : s ∉ Icc a b := fun h => by linarith [hs.2, h.1]
    simp only [w0, if_neg hnot]
  have hφ_b : φ b = 0 := by
    dsimp only [φ]
    have h1 : ∫ s in a..b, w0 s = ∫ s in a..b, (w s - c) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp [w0, hs.1.le, hs.2]
    rw [h1, intervalIntegral.integral_sub hw_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [c]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hba]
    ring
  have hφ_ge : ∀ t, b ≤ t → φ t = 0 := fun t ht => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hw0_int a b) (hw0_int b t)
    have htail : ∫ s in b..t, w0 s = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnot : s ∉ Icc a b := fun h => by linarith [hs.1, h.2]
      simp only [w0, if_neg hnot]
    change φ t = 0
    dsimp only [φ]
    rw [← hadd, htail, add_zero]
    exact hφ_b
  have hzero := horth φ ⟨_, hφ_lip⟩ hφ_le hφ_ge
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), deriv φ t = w t - c := by
    have hle := (hw0_int a b).ae_hasDerivAt_integral
    have h1 : ∀ᵐ t ∂volume, t ∈ Ioo a b → deriv φ t = w0 t := by
      filter_upwards [hle] with t ht htoo
      exact (ht ⟨min_le_of_left_le htoo.1.le, le_max_of_le_right htoo.2.le⟩ a left_mem_uIcc).deriv
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae h1, self_mem_ae_restrict measurableSet_Ioo] with t ht htoo
    rw [ht htoo]
    simp [w0, htoo.1.le, htoo.2.le]
  have hsq_zero : ∫ t in Icc a b, (w t - c) ^ 2 = 0 := by
    have h1 : ∫ t in Icc a b, w t * deriv φ t = ∫ t in Icc a b, w t * (w t - c) :=
      MeasureTheory.integral_congr_ae (hderiv_ae.mono fun t ht => by dsimp only; rw [ht])
    have h2 : ∫ t in Icc a b, w t * deriv φ t = 0 := by
      rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab.le]
      exact hzero
    have h3 : ∫ t in Icc a b, (w t - c) = 0 := by
      rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab.le]
      rw [intervalIntegral.integral_sub hw_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [c]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      field_simp [hba]
      ring
    have h4 : ∫ t in Icc a b, c * (w t - c) = 0 := by
      rw [MeasureTheory.integral_const_mul, h3, mul_zero]
    have h5 : IntegrableOn (fun t => w t * (w t - c)) (Icc a b) volume := by
      refine Integrable.mono'
        (integrableOn_const (C := C * (C + |c|)) (hs := by simp [Real.volume_Icc]))
        (hw_meas.mul (hw_meas.sub aestronglyMeasurable_const))
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC t ht) ((abs_sub _ _).trans (add_le_add (hC t ht) le_rfl))
        (abs_nonneg _) hC0
    have h6 : IntegrableOn (fun t => c * (w t - c)) (Icc a b) volume :=
      (Integrable.sub (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mp hw_int)
        (integrableOn_const (hs := by simp [Real.volume_Icc]))).const_mul c
    have hsub := MeasureTheory.integral_sub h5 h6
    have heq : (fun t => (w t - c) ^ 2) = fun t => w t * (w t - c) - c * (w t - c) := by
      funext t; ring
    rw [heq, hsub, ← h1, h2, h4, sub_self]
  have hsq_int : IntegrableOn (fun t => (w t - c) ^ 2) (Icc a b) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := (C + |c|) ^ 2) (hs := by simp [Real.volume_Icc]))
      ((hw_meas.sub aestronglyMeasurable_const).pow 2)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC t ht) le_rfl)) 2
  have hsq_ae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => sq_nonneg (w t - c)) hsq_int).mp hsq_zero
  filter_upwards [hsq_ae] with t ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)

private lemma ae_deriv_zero_on_zero_set_real {A : Set ℝ} (hAm : MeasurableSet A)
    {h : ℝ → ℝ} (hzero : ∀ t ∈ A, h t = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ A → DifferentiableAt ℝ h t → deriv h t = 0 := by
  let ind : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hind_loc : LocallyIntegrable ind volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hAm
  have hind_int : ∀ a b : ℝ, IntervalIntegrable ind volume a b := fun a b =>
    intervalIntegrable_iff.mpr ((hind_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hind_loc] with t ht htA hdiff
  have ht0 := ht 0
  have ht1 : ind t = 1 := Set.indicator_of_mem htA _
  rw [ht1] at ht0
  have hslope := ht0.tendsto_slope_zero_right
  have hpos_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      0 < δ⁻¹ * ((∫ s in (0 : ℝ)..(t + δ), ind s) - ∫ s in (0 : ℝ)..t, ind s) :=
    hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hseq : ∀ n : ℕ, ∃ s ∈ A, t < s ∧ s ≤ t + ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hmem : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < ((n : ℝ) + 1)⁻¹ ∧
        0 < δ⁻¹ * ((∫ s in (0 : ℝ)..(t + δ), ind s) - ∫ s in (0 : ℝ)..t, ind s) :=
      Filter.inter_mem self_mem_nhdsWithin
        (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))) hpos_ev)
    obtain ⟨δ, hδ0, hδlt, hδpos⟩ := hmem.exists
    have hint_diff : (∫ s in (0 : ℝ)..(t + δ), ind s) - ∫ s in (0 : ℝ)..t, ind s =
        ∫ s in t..(t + δ), ind s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hind_int 0 t) (hind_int t (t + δ))
      linarith
    rw [hint_diff] at hδpos
    have hint_pos : 0 < ∫ s in t..(t + δ), ind s :=
      pos_of_mul_pos_right hδpos (inv_nonneg.mpr hδ0.le)
    rw [intervalIntegral.integral_of_le (by linarith : t ≤ t + δ)] at hint_pos
    by_contra! hnone
    have hzero_int : ∫ s in Ioc t (t + δ), ind s = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnotA : s ∉ A := fun hsA => by
        have := hnone s hsA hs.1
        linarith [hs.2]
      simp [ind, hnotA]
    linarith
  choose s hsA hts hslt using hseq
  have hs_lim : Tendsto s atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hts n).ne'⟩
    have hlo : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hhi : Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hlo.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => (hts n).le) hslt
  have h1 : Tendsto (fun n => (s n - t)⁻¹ * (h (s n) - h t)) atTop (𝓝 (deriv h t)) := by
    simpa [Function.comp_def, slope_def_field, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp hs_lim
  have h2 : Tendsto (fun n => (s n - t)⁻¹ * (h (s n) - h t)) atTop (𝓝 (0 : ℝ)) := by
    have hz : ∀ n, (s n - t)⁻¹ * (h (s n) - h t) = 0 := fun n => by
      rw [hzero (s n) (hsA n), hzero t htA, sub_self, mul_zero]
    simp_rw [hz]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

private lemma ae_fderiv_zero_on_zero_set {m : ℕ} {S : Set (Space m)} (hSm : MeasurableSet S)
    {h : Space m → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) (hzero : ∀ x ∈ S, h x = 0) :
    ∀ᵐ x ∂(μH[(m : ℝ)] : Measure (Space m)), x ∈ S → DifferentiableAt ℝ h x ∧ fderiv ℝ h x = 0 := by
  have hfin : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure (Space m)) := by
    simpa [hfin] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Space m))
  have haxis : ∀ i : Fin m, ∀ᵐ x ∂(μH[(m : ℝ)] : Measure (Space m)),
      x ∈ S → lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro i
    let v : Space m := EuclideanSpace.single i (1 : ℝ)
    let L : ℝ →L[ℝ] Space m := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    have hmeas_set : MeasurableSet {x : Space m | x ∈ S → lineDeriv ℝ h x v = 0} := by
      have heq : {x : Space m | x ∈ S → lineDeriv ℝ h x v = 0} =
          Sᶜ ∪ {x : Space m | lineDeriv ℝ h x v = 0} := by
        ext x; simp [imp_iff_not_or]
      rw [heq]
      exact hSm.compl.union ((measurable_lineDeriv hh.continuous) (measurableSet_singleton (0 : ℝ)))
    refine ae_mem_of_ae_add_linearMap_mem L.toLinearMap volume (μH[(m : ℝ)] : Measure (Space m))
      hmeas_set (fun p => ?_)
    let A : Set ℝ := (fun t : ℝ => p + t • v) ⁻¹' S
    have hAm : MeasurableSet A :=
      hSm.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable
    let hp : ℝ → ℝ := fun t => h (p + t • v)
    have hp_lip : LipschitzWith (K * ‖v‖₊) hp := by
      have hline : LipschitzWith ‖v‖₊ (fun t : ℝ => p + t • v) := by
        simpa [L] using (LipschitzWith.const p).add L.lipschitz
      exact hh.comp hline
    have h1 := ae_deriv_zero_on_zero_set_real hAm (fun t ht => hzero _ ht)
    filter_upwards [h1, hp_lip.ae_differentiableAt] with t ht hdiff htmem
    have htA : t ∈ A := by simpa [A, L] using htmem
    have h0 : deriv hp t = 0 := ht htA hdiff
    have hline_eq : lineDeriv ℝ h (p + t • v) v = deriv hp t := by
      have hshift : (fun s : ℝ => h (p + t • v + s • v)) = fun s : ℝ => hp (t + s) := by
        funext s; simp [hp, add_assoc, add_smul]
      change deriv (fun s : ℝ => h (p + t • v + s • v)) 0 = deriv hp t
      rw [hshift]
      have hcomp : HasDerivAt (fun s : ℝ => hp (t + s)) (deriv hp t) 0 := by
        have hdiff0 : HasDerivAt hp (deriv hp t) (t + 0) := by simpa [add_zero] using hdiff.hasDerivAt
        simpa [Function.comp_def, mul_one] using hdiff0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      exact hcomp.deriv
    simpa [L] using hline_eq.trans h0
  filter_upwards [hh.ae_differentiableAt, ae_all_iff.mpr haxis] with x hdiff hax hxS
  refine ⟨hdiff, ?_⟩
  ext w
  have hw : w = ∑ i : Fin m, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hw, map_sum]
  simp only [map_smul, zero_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hli : lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) :=
    hdiff.hasFDerivAt.hasLineDerivAt _ |>.lineDeriv
  rw [← hli, hax i hxS, mul_zero]

/- Part 2: Local Riemannian geometry, bi-Lipschitz charts, and finite Hausdorff measure -/

section ManifoldSetup

variable {m : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (Space m) M] [instM : IsManifold 𝓘(ℝ, Space m) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
  [instSRB : IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
    (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
  [instRM : IsRiemannianManifold 𝓘(ℝ, Space m) M]

omit instRM in
private lemma isContinuousRiemannianBundle_of_smooth :
    IsContinuousRiemannianBundle (Space m) (fun x : M => TangentSpace 𝓘(ℝ, Space m) x) := by
  obtain ⟨g, hg_smooth, hg⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, Space m)) (n := ∞) (F := Space m)
      (E := fun x : M => TangentSpace 𝓘(ℝ, Space m) x)
  exact ⟨g, hg_smooth.continuous, hg⟩

/- Coordinate metric tensor in extChartAt 𝓘(ℝ, Space m) x₀ -/

private def eb (i : Fin m) : Space m := EuclideanSpace.single i (1 : ℝ)

private def chartDiff (x₀ : M) (y : Space m) :
    Space m →L[ℝ] TangentSpace 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) :=
  mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm y

private def gBilin (x₀ : M) (y v w : Space m) : ℝ :=
  @inner ℝ (TangentSpace 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)) _
    (chartDiff x₀ y v) (chartDiff x₀ y w)

private def gMat (x₀ : M) (y : Space m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => gBilin x₀ y (eb i) (eb j)

omit instM instSRB instRM in
private lemma gBilin_symm (x₀ : M) (y v w : Space m) :
    gBilin x₀ y v w = gBilin x₀ y w v :=
  real_inner_comm _ _

omit instM instSRB instRM in
private lemma gBilin_eq_norm_sq (x₀ : M) (y v : Space m) :
    gBilin x₀ y v v = ‖chartDiff x₀ y v‖ ^ 2 := by
  simp only [gBilin, real_inner_self_eq_norm_sq]

omit instM instSRB instRM in
private lemma gBilin_nonneg (x₀ : M) (y v : Space m) : 0 ≤ gBilin x₀ y v v := by
  rw [gBilin_eq_norm_sq]; positivity

omit instSRB instRM in
private lemma gBilin_pos {x₀ : M} {y : Space m} (hy : y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {v : Space m} (hv : v ≠ 0) : 0 < gBilin x₀ y v v := by
  rw [gBilin_eq_norm_sq]
  have hne : chartDiff x₀ y v ≠ 0 := by
    intro h0
    apply hv
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Space m)) (x := x₀) hy
    have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
    rw [hr, mfderivWithin_univ] at hcomp
    have h1 := congrArg (fun L => L (v : TangentSpace 𝓘(ℝ, Space m) y)) hcomp
    change (mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀)
      ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)) (chartDiff x₀ y v) = v at h1
    rw [h0, map_zero] at h1
    exact h1.symm
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

omit instM instSRB instRM in
private lemma gBilin_eq_sum (x₀ : M) (y v w : Space m) :
    gBilin x₀ y v w = ∑ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * v i * w j := by
  have hv : v = ∑ i : Fin m, v i • eb i := by
    ext k; simp [eb, Pi.single_apply]
  have hw : w = ∑ j : Fin m, w j • eb j := by
    ext k; simp [eb, Pi.single_apply]
  conv_lhs => rw [hv, hw]
  dsimp only [gBilin]
  rw [map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, gMat, Matrix.of_apply, gBilin]
  ring

omit instSRB instRM in
private lemma gMat_det_ne_zero {x₀ : M} {y : Space m} (hy : y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) :
    (gMat x₀ y).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let vE : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm v
  have hvE_ne : vE ≠ 0 := fun h => hv_ne ((EuclideanSpace.equiv (Fin m) ℝ).symm.injective (by simpa [vE] using h))
  have hpos : 0 < gBilin x₀ y vE vE := gBilin_pos hy hvE_ne
  rw [gBilin_eq_sum] at hpos
  have hzero : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * vE i * vE j = 0 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * vE i * vE j =
        vE i * (gMat x₀ y).mulVec v i := fun i => by
      simp only [Matrix.mulVec, dotProduct, vE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm, mul_left_comm]
    simp_rw [h1, hv0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  linarith

omit instRM in
private lemma contDiffOn_gBilin (x₀ : M) (v w : Space m) :
    ContDiffOn ℝ ∞ (fun y : Space m => gBilin x₀ y v w) (extChartAt 𝓘(ℝ, Space m) x₀).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  have hsec : ∀ u : Space m,
      ContMDiffOn 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent ∞
        (fun y : Space m =>
          (TotalSpace.mk' (Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)
            (chartDiff x₀ y u) : TangentBundle 𝓘(ℝ, Space m) M))
        (extChartAt 𝓘(ℝ, Space m) x₀).target := by
    intro u
    have htm : ContMDiffOn 𝓘(ℝ, Space m).tangent 𝓘(ℝ, Space m).tangent ∞
        (tangentMapWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm
          (extChartAt 𝓘(ℝ, Space m) x₀).target)
        (π (Space m) (TangentSpace 𝓘(ℝ, Space m)) ⁻¹' (extChartAt 𝓘(ℝ, Space m) x₀).target) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        (isOpen_extChartAt_target x₀).uniqueMDiffOn
    have hlift : ContMDiffOn 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent ∞
        (fun y : Space m =>
          (TotalSpace.mk' (Space m) y (u : TangentSpace 𝓘(ℝ, Space m) y) :
            TangentBundle 𝓘(ℝ, Space m) (Space m)))
        (extChartAt 𝓘(ℝ, Space m) x₀).target := by
      have he : (extChartAt 𝓘(ℝ, Space m) x₀).target ⊆
          (trivializationAt (Space m) (TangentSpace 𝓘(ℝ, Space m)) (0 : Space m)).baseSet := by
        simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
      refine ((trivializationAt (Space m) (TangentSpace 𝓘(ℝ, Space m)) (0 : Space m)).contMDiffOn_section_iff
        (isOpen_extChartAt_target x₀) he).mpr ?_
      refine (contMDiffOn_const (c := u)).congr fun y _ => ?_
      change (trivializationAt (Space m) (TangentSpace 𝓘(ℝ, Space m)) (0 : Space m)
        (TotalSpace.mk' (Space m) y (u : TangentSpace 𝓘(ℝ, Space m) y))).2 = u
      rw [TangentBundle.trivializationAt_apply]
      rw [chartAt_self_eq, chartAt_self_eq]
      simp
    have hcomp := htm.comp hlift (fun y hy => hy)
    refine hcomp.congr fun y hy => ?_
    dsimp only [Function.comp_apply, tangentMapWithin, TotalSpace.mk']
    congr 1
    rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hy]
    rfl
  exact (hsec v).inner_bundle (hsec w)

omit instRM in
private lemma contDiffOn_gMat_entry (x₀ : M) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y : Space m => gMat x₀ y i j) (extChartAt 𝓘(ℝ, Space m) x₀).target :=
  contDiffOn_gBilin x₀ (eb i) (eb j)

omit instRM in
private lemma contDiffOn_gMat_inv_entry (x₀ : M) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y : Space m => (gMat x₀ y)⁻¹ i j) (extChartAt 𝓘(ℝ, Space m) x₀).target := by
  have hdet : ContDiffOn ℝ ∞ (fun y : Space m => (gMat x₀ y).det) (extChartAt 𝓘(ℝ, Space m) x₀).target := by
    simp only [Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
    exact contDiffOn_prod fun k _ => contDiffOn_gMat_entry x₀ (σ k) k
  have hadj : ContDiffOn ℝ ∞ (fun y : Space m => (gMat x₀ y).adjugate i j)
      (extChartAt 𝓘(ℝ, Space m) x₀).target := by
    simp only [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
    refine contDiffOn_prod fun k _ => ?_
    by_cases h : σ k = j
    · simp only [h, ↓reduceIte]; exact contDiffOn_const
    · simp only [h, ↓reduceIte]; exact contDiffOn_gMat_entry x₀ (σ k) k
  have hinv_eq : EqOn (fun y : Space m => (gMat x₀ y)⁻¹ i j)
      (fun y : Space m => ((gMat x₀ y).det)⁻¹ * (gMat x₀ y).adjugate i j)
      (extChartAt 𝓘(ℝ, Space m) x₀).target := fun y _ => by
    dsimp only
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((hdet.inv fun y hy => gMat_det_ne_zero hy).mul hadj).congr hinv_eq

omit instRM in
private lemma gBilin_continuousOn_pair (x₀ : M) :
    ContinuousOn (fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2)
      ((extChartAt 𝓘(ℝ, Space m) x₀).target ×ˢ Set.univ) := by
  have heq : (fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2) =
      fun p => ∑ i : Fin m, ∑ j : Fin m, gMat x₀ p.1 i j * p.2 i * p.2 j := by
    funext p; exact gBilin_eq_sum x₀ p.1 p.2 p.2
  rw [heq]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have h1 : ContinuousOn (fun p : Space m × Space m => gMat x₀ p.1 i j)
      ((extChartAt 𝓘(ℝ, Space m) x₀).target ×ˢ Set.univ) :=
    (contDiffOn_gMat_entry x₀ i j).continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have h2 : Continuous (fun p : Space m × Space m => p.2 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have h3 : Continuous (fun p : Space m × Space m => p.2 j) :=
    (EuclideanSpace.proj j).continuous.comp continuous_snd
  exact (h1.mul h2.continuousOn).mul h3.continuousOn

omit instRM in
private lemma gBilin_uniform_comparison {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > (0 : ℝ), ball u δ ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      ∀ y ∈ ball u δ, ∀ v : Space m,
        (1 - ε) ^ 2 * gBilin x₀ u v v ≤ gBilin x₀ y v v ∧
        gBilin x₀ y v v ≤ (1 + ε) ^ 2 * gBilin x₀ u v v := by
  let S : Set (Space m) := Metric.sphere (0 : Space m) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hpos_S : ∀ v ∈ S, 0 < gBilin x₀ u v v := fun v hv =>
    gBilin_pos hu (by intro h0; rw [h0] at hv; simp [S] at hv)
  have hcont_S : ContinuousOn (fun v : Space m => gBilin x₀ u v v) S := by
    have heq : (fun v : Space m => gBilin x₀ u v v) =
        fun v => ∑ i : Fin m, ∑ j : Fin m, gMat x₀ u i j * v i * v j := by
      funext v; exact gBilin_eq_sum x₀ u v v
    rw [heq]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((continuous_const.mul (EuclideanSpace.proj i).continuous).mul
      (EuclideanSpace.proj j).continuous).continuousOn
  have hc_exists : ∃ c > (0 : ℝ), ∀ v ∈ S, c ≤ gBilin x₀ u v v := by
    by_cases hSne : S.Nonempty
    · obtain ⟨v₀, hv₀, hmin⟩ := hS_comp.exists_isMinOn hSne hcont_S
      exact ⟨gBilin x₀ u v₀ v₀, hpos_S v₀ hv₀, hmin⟩
    · refine ⟨1, zero_lt_one, fun v hv => (hSne ⟨v, hv⟩).elim⟩
  obtain ⟨c, hc_pos, hc⟩ := hc_exists
  let η : ℝ := min ((1 + ε) ^ 2 - 1) (1 - (1 - ε) ^ 2) * c
  have hη_pos : 0 < η := by
    have h1 : 0 < (1 + ε) ^ 2 - 1 := by nlinarith
    have h2 : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
    dsimp [η]; positivity
  have hcont_mat : ∀ i j : Fin m, ContinuousAt (fun y : Space m => gMat x₀ y i j) u := fun i j =>
    (contDiffOn_gMat_entry x₀ i j).continuousOn.continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hu)
  let N : ℝ := (m : ℝ) ^ 2 + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hclose : ∀ᶠ y in 𝓝 u, y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      ∀ i j : Fin m, |gMat x₀ y i j - gMat x₀ u i j| < η / N := by
    have hall : ∀ i j : Fin m, ∀ᶠ y in 𝓝 u, |gMat x₀ y i j - gMat x₀ u i j| < η / N := fun i j =>
      Metric.tendsto_nhds.mp (hcont_mat i j) (η / N) (div_pos hη_pos hN_pos)
    have hfin_all : ∀ᶠ y in 𝓝 u, ∀ i j : Fin m, |gMat x₀ y i j - gMat x₀ u i j| < η / N := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      exact hall i
    exact Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds hu) hfin_all
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hclose
  refine ⟨δ, hδ_pos, fun y hy => (hδ hy).1, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · subst hv; rw [gBilin_eq_norm_sq, gBilin_eq_norm_sq, map_zero, map_zero, norm_zero, norm_zero]; norm_num
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Space m := ‖v‖⁻¹ • v
    have hwS : w ∈ S := by
      simp [S, w, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hdiff_w : |gBilin x₀ y w w - gBilin x₀ u w w| ≤ η := by
      rw [gBilin_eq_sum, gBilin_eq_sum, ← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin m,
          (∑ j : Fin m, gMat x₀ y i j * w i * w j) - (∑ j : Fin m, gMat x₀ u i j * w i * w j) =
          ∑ j : Fin m, (gMat x₀ y i j - gMat x₀ u i j) * w i * w j := fun i => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      have hw_coord : ∀ k : Fin m, |w k| ≤ 1 := fun k => by
        have hle := PiLp.norm_apply_le w k
        have hwn : ‖w‖ = 1 := by simpa [S, dist_zero_right] using hwS
        simpa [Real.norm_eq_abs, hwn] using hle
      calc
        |∑ i : Fin m, ∑ j : Fin m, (gMat x₀ y i j - gMat x₀ u i j) * w i * w j|
            ≤ ∑ i : Fin m, ∑ j : Fin m, |(gMat x₀ y i j - gMat x₀ u i j) * w i * w j| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (η / N) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              calc |gMat x₀ y i j - gMat x₀ u i j| * |w i| * |w j|
                  ≤ (η / N) * 1 * 1 := by
                    gcongr
                    · exact ((hδ hy).2 i j).le
                    · exact hw_coord i
                    · exact hw_coord j
                _ = η / N := by ring
        _ = (m : ℝ) ^ 2 * (η / N) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ η := by
              have hle : (m : ℝ) ^ 2 ≤ N := by dsimp [N]; linarith
              rw [mul_div_assoc', div_le_iff₀ hN_pos]
              nlinarith
    have hgu_w : c ≤ gBilin x₀ u w w := hc w hwS
    have hη_le1 : η ≤ ((1 + ε) ^ 2 - 1) * gBilin x₀ u w w :=
      mul_le_mul (min_le_left _ _) hgu_w hc_pos.le (by nlinarith)
    have hη_le2 : η ≤ (1 - (1 - ε) ^ 2) * gBilin x₀ u w w :=
      mul_le_mul (min_le_right _ _) hgu_w hc_pos.le (by nlinarith)
    have hscale : ∀ z : Space m, gBilin x₀ z v v = ‖v‖ ^ 2 * gBilin x₀ z w w := fun z => by
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hvn.ne']
      conv_lhs => rw [hv_eq]
      simp only [gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hscale y, hscale u]
    have habs := abs_le.mp hdiff_w
    constructor <;> nlinarith [sq_nonneg ‖v‖]

private lemma local_metric_comparison {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > (0 : ℝ), ball u δ ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      ∀ y ∈ ball u δ, ∀ z ∈ ball u δ,
        (1 - ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) ≤
          dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ∧
        dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ≤
          (1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_tgt, hcmp⟩ := gBilin_uniform_comparison hu hε hε1
  have : IsContinuousRiemannianBundle (Space m) (fun x : M => TangentSpace 𝓘(ℝ, Space m) x) :=
    isContinuousRiemannianBundle_of_smooth
  let x := (extChartAt 𝓘(ℝ, Space m) x₀).symm u
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source := (extChartAt 𝓘(ℝ, Space m) x₀).map_target hu
  have hV_mem : (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁ ∈ 𝓝 x := by
    have hopen : IsOpen ((extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁) := by
      have heq : (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁ =
          (extChartAt 𝓘(ℝ, Space m) x₀).source ∩ (extChartAt 𝓘(ℝ, Space m) x₀) ⁻¹' ball u δ₁ := by
        ext p
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(extChartAt 𝓘(ℝ, Space m) x₀).map_target (hδ₁_tgt hw), ?_⟩
          show extChartAt 𝓘(ℝ, Space m) x₀ ((extChartAt 𝓘(ℝ, Space m) x₀).symm w) ∈ ball u δ₁
          rw [(extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hw)]
          exact hw
        · rintro ⟨hp, hpb⟩
          exact ⟨extChartAt 𝓘(ℝ, Space m) x₀ p, hpb, (extChartAt 𝓘(ℝ, Space m) x₀).left_inv hp⟩
      rw [heq]
      exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) isOpen_ball
    exact hopen.mem_nhds ⟨u, mem_ball_self hδ₁_pos, rfl⟩
  obtain ⟨c_rad, hc_pos, hc_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds 𝓘(ℝ, Space m) hV_mem
  have hcont_symm : ContinuousAt (extChartAt 𝓘(ℝ, Space m) x₀).symm u :=
    continuousAt_extChartAt_symm'' hu
  have hsmall_dist : ∀ᶠ y in 𝓝 u, dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) x < (c_rad : ℝ) / 4 := by
    have := Metric.tendsto_nhds.mp hcont_symm ((c_rad : ℝ) / 4) (by positivity)
    exact this
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hsmall_dist
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_tgt : ball u δ ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (ball_subset_ball (min_le_left _ _)).trans hδ₁_tgt
  refine ⟨δ, hδ_pos, hδ_tgt, fun y hy z hz => ?_⟩
  have hy₁ : y ∈ ball u δ₁ := ball_subset_ball (min_le_left _ _) hy
  have hz₁ : z ∈ ball u δ₁ := ball_subset_ball (min_le_left _ _) hz
  have hup : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ≤
      (1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) := by
    let η := ContinuousAffineMap.lineMap (R := ℝ) y z
    let γ := (extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ η
    have hη_sub : Icc (0 : ℝ) 1 ⊆ η ⁻¹' ball u δ₁ := by
      rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      exact (convex_ball u δ₁).segment_subset hy₁ hz₁
    have hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) 1 η (Icc 0 1) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact η.contDiff.contDiffOn
    have hle_len : edist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ≤
        pathELength 𝓘(ℝ, Space m) γ 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
      apply riemannianEDist_le_pathELength _ _ _ zero_le_one
      · exact (contMDiffOn_extChartAt_symm x₀).comp hη_smooth (hη_sub.trans (preimage_mono hδ₁_tgt))
      · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
      · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    have hbound : pathELength 𝓘(ℝ, Space m) γ 0 1 ≤
        ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      have hconst : ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) =
          ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) := by
        simp [Real.volume_Icc]
      rw [hconst]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have hcomp : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ (Icc 0 1) t =
          (mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (η t)) ∘L
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t) := by
        apply mfderivWithin_comp
        · exact mdifferentiableWithinAt_extChartAt_symm (hδ₁_tgt (hη_sub ht))
        · exact hη_smooth.mdifferentiableOn one_ne_zero t ht
        · exact hη_sub.trans (preimage_mono (hδ₁_tgt.trans (extChartAt_target_subset_range x₀)))
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht
      have hη1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t 1 = z - y := by
        have hη_deriv : HasDerivAt (fun s : ℝ => η s) (z - y) t := by
          have heq : (fun s : ℝ => η s) = fun s : ℝ => s • (z - y) + y := by
            funext s; simp [η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module']
          rw [heq]
          simpa using ((hasDerivAt_id t).smul_const (z - y)).add_const y
        have hmf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t 1 = fderivWithin ℝ η (Icc 0 1) t 1 :=
          congrArg (fun (L : ℝ →L[ℝ] Space m) => L 1) mfderivWithin_eq_fderivWithin
        rw [hmf, fderivWithin_derivWithin]
        exact hη_deriv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
      have happ : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ (Icc 0 1) t 1 = chartDiff x₀ (η t) (z - y) := by
        have h1 := congrArg (fun f => f 1) hcomp
        change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ (Icc 0 1) t 1 =
          mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (η t)
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t 1) at h1
        rw [h1, hη1, hr, mfderivWithin_univ]
        rfl
      rw [happ, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hsq := (hcmp (η t) (hη_sub ht) (z - y)).2
      rw [gBilin_eq_norm_sq] at hsq
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)] at hrt
      exact hrt
    have hed : ENNReal.ofReal (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z)) ≤
        ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) := by
      rw [← edist_dist]
      exact hle_len.trans hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hlo : (1 - ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) ≤
      dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) := by
    have hy₂ : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) x < (c_rad : ℝ) / 4 :=
      hδ₂ (ball_subset_ball (min_le_right _ _) hy)
    have hz₂ : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) x < (c_rad : ℝ) / 4 :=
      hδ₂ (ball_subset_ball (min_le_right _ _) hz)
    have hyz_lt : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) < (c_rad : ℝ) / 2 := by
      calc dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z)
          ≤ dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) x + dist x ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) := dist_triangle _ _ _
        _ < (c_rad : ℝ) / 4 + (c_rad : ℝ) / 4 := by rw [dist_comm x]; linarith
        _ = (c_rad : ℝ) / 2 := by ring
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let Lr : ℝ := min (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) + τ) ((c_rad : ℝ) / 2)
    have hLr_gt : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) < Lr :=
      lt_min (by linarith) hyz_lt
    have hLr_pos : 0 < Lr := lt_of_le_of_lt dist_nonneg hLr_gt
    have hed_lt : riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)
        ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) < ENNReal.ofReal Lr := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hLr_pos).mpr hLr_gt
    obtain ⟨γ, hγ0, hγ1, γ_smooth, hγlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hed_lt zero_lt_one
    have hγ_in_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁ := by
      intro t ht
      apply hc_sub
      have hd1 : riemannianEDist 𝓘(ℝ, Space m) x ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) <
          ENNReal.ofReal ((c_rad : ℝ) / 4) := by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M), edist_comm, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hy₂
      have hd2 : riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) (γ t) ≤
          pathELength 𝓘(ℝ, Space m) γ 0 1 := by
        calc riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) (γ t)
            ≤ pathELength 𝓘(ℝ, Space m) γ 0 t :=
              riemannianEDist_le_pathELength γ_smooth.contMDiffOn hγ0 rfl ht.1
          _ ≤ pathELength 𝓘(ℝ, Space m) γ 0 1 := pathELength_mono le_rfl ht.2
      have hd3 : riemannianEDist 𝓘(ℝ, Space m) x (γ t) <
          ENNReal.ofReal ((c_rad : ℝ) / 4) + ENNReal.ofReal Lr := by
        calc riemannianEDist 𝓘(ℝ, Space m) x (γ t)
            ≤ riemannianEDist 𝓘(ℝ, Space m) x ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) +
              riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) (γ t) := riemannianEDist_triangle
          _ < ENNReal.ofReal ((c_rad : ℝ) / 4) + ENNReal.ofReal Lr :=
              ENNReal.add_lt_add hd1 (lt_of_le_of_lt hd2 hγlen)
      refine lt_of_lt_of_le hd3 ?_
      rw [← ENNReal.ofReal_add (by positivity) hLr_pos.le]
      have hsum_le : (c_rad : ℝ) / 4 + Lr ≤ (c_rad : ℝ) := by
        have : Lr ≤ (c_rad : ℝ) / 2 := min_le_right _ _
        linarith [hc_pos.le]
      calc ENNReal.ofReal ((c_rad : ℝ) / 4 + Lr) ≤ ENNReal.ofReal (c_rad : ℝ) :=
            ENNReal.ofReal_le_ofReal hsum_le
        _ = (c_rad : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    let γ' : ℝ → Space m := extChartAt 𝓘(ℝ, Space m) x₀ ∘ γ
    have hγ'_in : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ ball u δ₁ := fun t ht => by
      obtain ⟨w, hw, hweq⟩ := hγ_in_ball t ht
      dsimp only [γ', Function.comp_apply]
      rw [← hweq, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hw)]
      exact hw
    have hγ'_src : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source := fun t ht => by
      obtain ⟨w, hw, hweq⟩ := hγ_in_ball t ht
      rw [← hweq]
      exact (extChartAt 𝓘(ℝ, Space m) x₀).map_target (hδ₁_tgt hw)
    have hγ'_C1 : ContDiffOn ℝ 1 γ' (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact contMDiffOn_extChartAt.comp (I' := 𝓘(ℝ, Space m)) (t := (chartAt (Space m) x₀).source)
        γ_smooth.contMDiffOn (fun t ht => by simpa [extChartAt_source] using hγ'_src t ht)
    have hγ'0 : γ' 0 = y := by
      dsimp only [γ', Function.comp_apply]; rw [hγ0]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hy₁)
    have hγ'1 : γ' 1 = z := by
      dsimp only [γ', Function.comp_apply]; rw [hγ1]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hz₁)
    have heq_on : EqOn γ ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) := fun s hs => by
      dsimp only [γ', Function.comp_apply]
      exact ((extChartAt 𝓘(ℝ, Space m) x₀).left_inv (hγ'_src s hs)).symm
    let A : Space m →L[ℝ] TangentSpace 𝓘(ℝ, Space m) x := chartDiff x₀ u
    have hA_eq : ∀ w : Space m, Real.sqrt (gBilin x₀ u w w) = ‖A w‖ := fun w => by
      rw [gBilin_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hAγ_C1 : ContDiffOn ℝ 1 (A ∘ γ') (Icc 0 1) := A.contDiff.comp_contDiffOn hγ'_C1
    have hsub_le : ENNReal.ofReal (‖A (z - y)‖) ≤
        ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ := by
      have h1 : A (z - y) = (A ∘ γ') 1 - (A ∘ γ') 0 := by simp [hγ'0, hγ'1, map_sub]
      rw [h1, ofReal_norm]
      exact enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hAγ_C1 zero_le_one
    have hpt_le : ∀ t ∈ Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 - ε) * ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ ≤
          ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1‖ₑ := by
      intro t ht
      have hdγ' : HasDerivWithinAt γ' (derivWithin γ' (Icc 0 1) t) (Icc 0 1) t :=
        (hγ'_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hdA : derivWithin (A ∘ γ') (Icc 0 1) t = A (derivWithin γ' (Icc 0 1) t) :=
        (A.hasFDerivAt.comp_hasDerivWithinAt t hdγ').derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [hdA, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      have hcomp_g : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1 =
          chartDiff x₀ (γ' t) (derivWithin γ' (Icc 0 1) t) := by
        have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t =
            (mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (γ' t)) ∘L
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t) := by
          apply mfderivWithin_comp
          · exact mdifferentiableWithinAt_extChartAt_symm (hδ₁_tgt (hγ'_in t ht))
          · rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
            exact hγ'_C1.differentiableOn one_ne_zero t ht
          · exact fun s hs => extChartAt_target_subset_range x₀ (hδ₁_tgt (hγ'_in s hs))
          · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
            exact uniqueDiffOn_Icc zero_lt_one t ht
        have h1 := congrArg (fun f => f 1) hcomp2
        have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
        have hdv : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t 1 = derivWithin γ' (Icc 0 1) t := by
          have hmf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t 1 = fderivWithin ℝ γ' (Icc 0 1) t 1 :=
            congrArg (fun (L : ℝ →L[ℝ] Space m) => L 1) mfderivWithin_eq_fderivWithin
          rw [hmf, fderivWithin_derivWithin]
        change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1 =
          mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (γ' t)
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t 1) at h1
        rw [h1, hdv, hr, mfderivWithin_univ]
        rfl
      rw [hcomp_g]
      have hsq := (hcmp (γ' t) (hγ'_in t ht) (derivWithin γ' (Icc 0 1) t)).1
      rw [gBilin_eq_norm_sq, gBilin_eq_norm_sq] at hsq
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
      exact hrt
    have hint_le : ENNReal.ofReal ((1 - ε) * ‖A (z - y)‖) ≤ pathELength 𝓘(ℝ, Space m) γ 0 1 := by
      rw [ENNReal.ofReal_mul (by linarith), pathELength_congr heq_on,
        pathELength_eq_lintegral_mfderivWithin_Icc]
      calc
        ENNReal.ofReal (1 - ε) * ENNReal.ofReal ‖A (z - y)‖
            ≤ ENNReal.ofReal (1 - ε) * ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ := by gcongr
        _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - ε) * ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
              ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1‖ₑ :=
              setLIntegral_mono' measurableSet_Icc hpt_le
    have hfinal : (1 - ε) * ‖A (z - y)‖ ≤ Lr := by
      have hlt' : ENNReal.ofReal ((1 - ε) * ‖A (z - y)‖) ≤ ENNReal.ofReal Lr :=
        hint_le.trans hγlen.le
      exact (ENNReal.ofReal_le_ofReal_iff hLr_pos.le).mp hlt'
    rw [hA_eq]
    exact hfinal.trans (min_le_left _ _)
  exact ⟨hlo, hup⟩

/- Part 3: Midpoint bisection and existence of unit-speed minimizing curves -/

include instSRB instRM in
private lemma exists_midpoint [CompactSpace M] (p q : M) :
    ∃ r : M, dist p r = dist p q / 2 ∧ dist r q = dist p q / 2 := by
  let L := dist p q
  have hstep : ∀ k : ℕ, ∃ y : M, dist p y ≤ L / 2 + ((k : ℝ) + 1)⁻¹ ∧
      dist y q ≤ L / 2 + ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hlt : riemannianEDist 𝓘(ℝ, Space m) p q < ENNReal.ofReal (L + ((k : ℝ) + 1)⁻¹) := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
    obtain ⟨γ, hγ0, hγ1, γ_smooth, hγlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hlen_ne_top : pathELength 𝓘(ℝ, Space m) γ 0 1 ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hγlen ENNReal.ofReal_lt_top.le)
    let lenF : ℝ → ℝ := fun t => (pathELength 𝓘(ℝ, Space m) γ 0 t).toReal
    have hlen_le : ∀ t ∈ Icc (0 : ℝ) 1, pathELength 𝓘(ℝ, Space m) γ 0 t ≠ ⊤ := fun t ht =>
      ne_top_of_le_ne_top hlen_ne_top (pathELength_mono le_rfl ht.2)
    have hcont_norm : Continuous (fun s : ℝ => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) := by
      have : IsContinuousRiemannianBundle (Space m) (fun x : M => TangentSpace 𝓘(ℝ, Space m) x) :=
        isContinuousRiemannianBundle_of_smooth
      have htm : Continuous (fun s : ℝ =>
          (TotalSpace.mk' (Space m) (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1) : TangentBundle 𝓘(ℝ, Space m) M)) := by
        have h2 := γ_smooth.contMDiff_tangentMap (m := 0) le_rfl
        have h3 : Continuous (fun s : ℝ =>
            (TotalSpace.mk' ℝ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
          have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
              (fun s : ℝ => (TotalSpace.mk' ℝ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) :
                TangentBundle 𝓘(ℝ, ℝ) ℝ)) Set.univ := by
            have he : (Set.univ : Set ℝ) ⊆
                (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).baseSet := by
              simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
            refine ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).contMDiffOn_section_iff
              isOpen_univ he).mpr ?_
            refine (contMDiffOn_const (c := (1 : ℝ))).congr fun s _ => ?_
            change (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
              (TotalSpace.mk' ℝ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s))).2 = (1 : ℝ)
            rw [TangentBundle.trivializationAt_apply]
            rw [chartAt_self_eq, chartAt_self_eq]
            simp
          exact continuousOn_univ.mp hsec.continuousOn
        exact h2.continuous.comp h3
      have hin := htm.inner_bundle htm
      have hsq : (fun s : ℝ => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) =
          fun s => Real.sqrt (inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1)) := by
        funext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq]
      exact Real.continuous_sqrt.comp hin
    have hlen_cont : ContinuousOn lenF (Icc (0 : ℝ) 1) := by
      have h1 : ∀ t ∈ Icc (0 : ℝ) 1, lenF t = ∫ s in (0 : ℝ)..t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖ := by
        intro t ht
        dsimp only [lenF]
        rw [pathELength_eq_lintegral_mfderiv_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          intervalIntegral.integral_of_le ht.1]
        have hnn : ∀ s, 0 ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖ := fun _ => norm_nonneg _
        have hint : IntegrableOn (fun s => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) (Ioc 0 t) volume :=
          hcont_norm.integrableOn_Ioc
        rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.1]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        rw [ofReal_norm]
      have hcont_int : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) (Icc 0 1) :=
        (intervalIntegral.continuous_primitive (fun a b => hcont_norm.intervalIntegrable a b) 0).continuousOn
      exact hcont_int.congr h1
    have hlen0 : lenF 0 = 0 := by simp [lenF]
    have hmid_mem : lenF 1 / 2 ∈ Icc (lenF 0) (lenF 1) := by
      rw [hlen0]
      exact ⟨div_nonneg ENNReal.toReal_nonneg (by norm_num), half_le_self ENNReal.toReal_nonneg⟩
    obtain ⟨t, ht, hlen_t⟩ := intermediate_value_Icc zero_le_one hlen_cont hmid_mem
    refine ⟨γ t, ?_, ?_⟩
    · have h1 : dist p (γ t) ≤ lenF t := by
        have hed : edist p (γ t) ≤ pathELength 𝓘(ℝ, Space m) γ 0 t := by
          rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
          exact riemannianEDist_le_pathELength γ_smooth.contMDiffOn hγ0 rfl ht.1
        rw [edist_dist] at hed
        have := ENNReal.toReal_mono (hlen_le t ht) hed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at this
      have hlen1 : lenF 1 ≤ L + ((k : ℝ) + 1)⁻¹ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγlen.le
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    · have hadd : pathELength 𝓘(ℝ, Space m) γ 0 t + pathELength 𝓘(ℝ, Space m) γ t 1 = pathELength 𝓘(ℝ, Space m) γ 0 1 :=
        pathELength_add ht.1 ht.2
      have h2_ne_top : pathELength 𝓘(ℝ, Space m) γ t 1 ≠ ⊤ :=
        ne_top_of_le_ne_top hlen_ne_top (pathELength_mono ht.1 le_rfl)
      have hadd_real : lenF t + (pathELength 𝓘(ℝ, Space m) γ t 1).toReal = lenF 1 := by
        dsimp only [lenF]
        rw [← ENNReal.toReal_add (hlen_le t ht) h2_ne_top, hadd]
      have h2 : dist (γ t) q ≤ (pathELength 𝓘(ℝ, Space m) γ t 1).toReal := by
        have hed : edist (γ t) q ≤ pathELength 𝓘(ℝ, Space m) γ t 1 := by
          rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
          exact riemannianEDist_le_pathELength γ_smooth.contMDiffOn rfl hγ1 ht.2
        rw [edist_dist] at hed
        have := ENNReal.toReal_mono h2_ne_top hed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at this
      have hlen1 : lenF 1 ≤ L + ((k : ℝ) + 1)⁻¹ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγlen.le
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
  choose y hy1 hy2 using hstep
  obtain ⟨r, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (y k))
  have h0_lim : Tendsto (fun k : ℕ => L / 2 + (((ψ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (L / 2)) := by
    have hinv : Tendsto (fun k : ℕ => (((ψ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add hinv
  have hpr_le : dist p r ≤ L / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hψ_lim) h0_lim
      (Eventually.of_forall fun k => hy1 (ψ k))
  have hrq_le : dist r q ≤ L / 2 :=
    le_of_tendsto_of_tendsto (hψ_lim.dist tendsto_const_nhds) h0_lim
      (Eventually.of_forall fun k => hy2 (ψ k))
  have htri : L ≤ dist p r + dist r q := dist_triangle p r q
  exact ⟨r, by linarith, by linarith⟩

include instSRB instRM in
private lemma exists_minimizing_curve [CompactSpace M] (p q : M) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p q), ∀ t ∈ Icc (0 : ℝ) (dist p q), dist (γ s) (γ t) = |s - t| := by
  classical
  let L := dist p q
  by_cases hL : L = 0
  · refine ⟨fun _ => p, rfl, ?_, fun s hs t ht => ?_⟩
    · have hpq : p = q := dist_eq_zero.mp hL
      exact hpq
    · have hs0 : s = 0 := le_antisymm (hL ▸ hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (hL ▸ ht.2) ht.1
      simp [hs0, ht0]
  have hL_pos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
  let mid : M → M → M := fun a b => (exists_midpoint (m := m) a b).choose
  have hmid1 : ∀ a b : M, dist a (mid a b) = dist a b / 2 := fun a b =>
    (exists_midpoint (m := m) a b).choose_spec.1
  have hmid2 : ∀ a b : M, dist (mid a b) b = dist a b / 2 := fun a b =>
    (exists_midpoint (m := m) a b).choose_spec.2
  let f : ℕ → ℕ → M := Nat.rec
    (fun j => if j = 0 then p else q)
    (fun _ prev j => if j % 2 = 0 then prev (j / 2) else mid (prev (j / 2)) (prev (j / 2 + 1)))
  have hf_step : ∀ n j : ℕ, j < 2 ^ n →
      dist (f n j) (f n (j + 1)) = L / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [f, L]
    | succ n ih =>
      intro j hj
      by_cases he : j % 2 = 0
      · have h1 : (j + 1) % 2 = 1 := by omega
        have h2 : (j + 1) / 2 = j / 2 := by omega
        have hlt : j / 2 < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        change dist (if j % 2 = 0 then f n (j / 2) else mid (f n (j / 2)) (f n (j / 2 + 1)))
          (if (j + 1) % 2 = 0 then f n ((j + 1) / 2) else mid (f n ((j + 1) / 2)) (f n ((j + 1) / 2 + 1))) = _
        simp only [he, h1, h2, ↓reduceIte, one_ne_zero]
        rw [hmid1, ih (j / 2) hlt, pow_succ, div_div]
      · have h1 : (j + 1) % 2 = 0 := by omega
        have h2 : (j + 1) / 2 = j / 2 + 1 := by omega
        have hlt : j / 2 < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        change dist (if j % 2 = 0 then f n (j / 2) else mid (f n (j / 2)) (f n (j / 2 + 1)))
          (if (j + 1) % 2 = 0 then f n ((j + 1) / 2) else mid (f n ((j + 1) / 2)) (f n ((j + 1) / 2 + 1))) = _
        simp only [he, h1, h2, ↓reduceIte]
        rw [hmid2, ih (j / 2) hlt, pow_succ, div_div]
  have hf_zero : ∀ n : ℕ, f n 0 = p := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih => change (if 0 % 2 = 0 then f n (0 / 2) else _) = p; simpa using ih
  have hf_end : ∀ n : ℕ, f n (2 ^ n) = q := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have he : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; omega
      have hd : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
      change (if 2 ^ (n + 1) % 2 = 0 then f n (2 ^ (n + 1) / 2) else _) = q
      simp only [he, hd, ↓reduceIte]
      exact ih
  have hf_double : ∀ n j : ℕ, f (n + 1) (2 * j) = f n j := fun n j => by
    change (if (2 * j) % 2 = 0 then f n ((2 * j) / 2) else _) = f n j
    simp
  have hf_le : ∀ n i j : ℕ, i ≤ j → j ≤ 2 ^ n →
      dist (f n i) (f n j) ≤ ((j - i : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) := by
    intro n i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hf_step n (i + d) (by omega)
      have htri := dist_triangle (f n i) (f n (i + d)) (f n (i + d + 1))
      rw [show i + (d + 1) = i + d + 1 by omega, Nat.cast_succ]
      linarith
  have hf_eq : ∀ n i j : ℕ, i ≤ j → j ≤ 2 ^ n →
      dist (f n i) (f n j) = ((j - i : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) := by
    intro n i j hij hj
    have h1 := hf_le n 0 i (Nat.zero_le _) (le_trans hij hj)
    have h2 := hf_le n i j hij hj
    have h3 := hf_le n j (2 ^ n) hj le_rfl
    have htri : L ≤ dist (f n 0) (f n i) + dist (f n i) (f n j) + dist (f n j) (f n (2 ^ n)) := by
      have t1 := dist_triangle (f n 0) (f n i) (f n (2 ^ n))
      have t2 := dist_triangle (f n i) (f n j) (f n (2 ^ n))
      rw [hf_zero n, hf_end n] at t1
      rw [hf_end n] at t2
      rw [hf_zero n, hf_end n]
      dsimp only [L]
      linarith
    have hsum : ((i - 0 : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) + ((j - i : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) +
        ((2 ^ n - j : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) = L := by
      have hnat : ((i - 0 : ℕ) : ℝ) + ((j - i : ℕ) : ℝ) + ((2 ^ n - j : ℕ) : ℝ) = (2 : ℝ) ^ n := by
        have : (i - 0) + (j - i) + (2 ^ n - j) = 2 ^ n := by omega
        exact_mod_cast this
      have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
      calc _ = (((i - 0 : ℕ) : ℝ) + ((j - i : ℕ) : ℝ) + ((2 ^ n - j : ℕ) : ℝ)) * (L / (2 : ℝ) ^ n) := by ring
        _ = (2 : ℝ) ^ n * (L / (2 : ℝ) ^ n) := by rw [hnat]
        _ = L := by field_simp [hpow]
    linarith
  -- Extend from dyadic points to all t ∈ [0, L] by taking the limit along ⌊2^n * t / L⌋
  let idx (n : ℕ) (t : ℝ) : ℕ := min (2 ^ n) ⌊(2 : ℝ) ^ n * (t / L)⌋₊
  have hidx_le : ∀ n t, idx n t ≤ 2 ^ n := fun n t => min_le_left _ _
  have hidx_approx : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) L,
      |(idx n t : ℝ) * (L / (2 : ℝ) ^ n) - t| ≤ L / (2 : ℝ) ^ n := by
    intro n t ht
    have hq_nn : 0 ≤ (2 : ℝ) ^ n * (t / L) := by
      have := ht.1; positivity
    have hq_le : (2 : ℝ) ^ n * (t / L) ≤ (2 : ℝ) ^ n := by
      have : t / L ≤ 1 := (div_le_one hL_pos).mpr ht.2
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have hfl_le : ⌊(2 : ℝ) ^ n * (t / L)⌋₊ ≤ 2 ^ n :=
      Nat.floor_le_of_le (by exact_mod_cast hq_le)
    have hidx_eq : idx n t = ⌊(2 : ℝ) ^ n * (t / L)⌋₊ := min_eq_right hfl_le
    rw [hidx_eq]
    have h1 : (⌊(2 : ℝ) ^ n * (t / L)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (t / L) := Nat.floor_le hq_nn
    have h2 : (2 : ℝ) ^ n * (t / L) < (⌊(2 : ℝ) ^ n * (t / L)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hmul : (2 : ℝ) ^ n * (t / L) * (L / (2 : ℝ) ^ n) = t := by field_simp [hL_pos.ne', hpow]
    have hstep_pos : 0 ≤ L / (2 : ℝ) ^ n := by positivity
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hdist_dyadic : ∀ n m' : ℕ, ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      abs (dist (f n (idx n s)) (f m' (idx m' t)) - |s - t|) ≤
        L / (2 : ℝ) ^ n + L / (2 : ℝ) ^ m' := by
    intro n m' s hs t ht
    have hlift : ∀ a b k : ℕ, f (a + b) (2 ^ b * k) = f a k := by
      intro a b
      induction b with
      | zero => intro k; simp
      | succ b ih =>
        intro k
        rw [← Nat.add_assoc, pow_succ', mul_assoc, hf_double, ih]
    let N := max n m'
    let i := 2 ^ (N - n) * idx n s
    let j := 2 ^ (N - m') * idx m' t
    have hi_eq : f N i = f n (idx n s) := by
      have : n + (N - n) = N := Nat.add_sub_of_le (le_max_left n m')
      simpa only [this, i] using hlift n (N - n) (idx n s)
    have hj_eq : f N j = f m' (idx m' t) := by
      have : m' + (N - m') = N := Nat.add_sub_of_le (le_max_right n m')
      simpa only [this, j] using hlift m' (N - m') (idx m' t)
    have hi_le : i ≤ 2 ^ N := by
      dsimp only [i]
      calc 2 ^ (N - n) * idx n s ≤ 2 ^ (N - n) * 2 ^ n := Nat.mul_le_mul_left _ (hidx_le n s)
        _ = 2 ^ (N - n + n) := (pow_add 2 _ _).symm
        _ = 2 ^ N := by rw [Nat.sub_add_cancel (le_max_left n m')]
    have hj_le : j ≤ 2 ^ N := by
      dsimp only [j]
      calc 2 ^ (N - m') * idx m' t ≤ 2 ^ (N - m') * 2 ^ m' := Nat.mul_le_mul_left _ (hidx_le m' t)
        _ = 2 ^ (N - m' + m') := (pow_add 2 _ _).symm
        _ = 2 ^ N := by rw [Nat.sub_add_cancel (le_max_right n m')]
    have hd_ij : dist (f N i) (f N j) =
        |(i : ℝ) * (L / (2 : ℝ) ^ N) - (j : ℝ) * (L / (2 : ℝ) ^ N)| := by
      rcases le_total i j with hij | hji
      · rw [hf_eq N i j hij hj_le, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / (2 : ℝ) ^ N)]
        have hsub : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
        rw [hsub, abs_sub_comm, abs_of_nonneg (by linarith [show (i : ℝ) ≤ j by exact_mod_cast hij])]
      · rw [dist_comm, hf_eq N j i hji hi_le, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / (2 : ℝ) ^ N)]
        have hsub : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hji
        rw [hsub, abs_of_nonneg (by linarith [show (j : ℝ) ≤ i by exact_mod_cast hji])]
    have hi_val : (i : ℝ) * (L / (2 : ℝ) ^ N) = (idx n s : ℝ) * (L / (2 : ℝ) ^ n) := by
      dsimp only [i]
      have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - n) * (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left n m')]
      have hne1 : (2 : ℝ) ^ (N - n) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      push_cast
      rw [hpow]
      field_simp [hne1, hne2]
    have hj_val : (j : ℝ) * (L / (2 : ℝ) ^ N) = (idx m' t : ℝ) * (L / (2 : ℝ) ^ m') := by
      dsimp only [j]
      have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - m') * (2 : ℝ) ^ m' := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right n m')]
      have hne1 : (2 : ℝ) ^ (N - m') ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ m' ≠ 0 := by positivity
      push_cast
      rw [hpow]
      field_simp [hne1, hne2]
    rw [← hi_eq, ← hj_eq, hd_ij, hi_val, hj_val]
    have ha := hidx_approx n s hs
    have hb := hidx_approx m' t ht
    have htri : abs (|(idx n s : ℝ) * (L / (2 : ℝ) ^ n) - (idx m' t : ℝ) * (L / (2 : ℝ) ^ m')| - |s - t|) ≤
        |(idx n s : ℝ) * (L / (2 : ℝ) ^ n) - s| + |(idx m' t : ℝ) * (L / (2 : ℝ) ^ m') - t| := by
      calc _ ≤ |((idx n s : ℝ) * (L / (2 : ℝ) ^ n) - (idx m' t : ℝ) * (L / (2 : ℝ) ^ m')) - (s - t)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |((idx n s : ℝ) * (L / (2 : ℝ) ^ n) - s) - ((idx m' t : ℝ) * (L / (2 : ℝ) ^ m') - t)| := by
            congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) L, ∃ y : M, Tendsto (fun n => f n (idx n t)) atTop (𝓝 y) := by
    intro t ht
    have hcs : CauchySeq (fun n => f n (idx n t)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpow_lim : Tendsto (fun n : ℕ => 2 * (L / (2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            (by norm_num : (2 : ℝ)⁻¹ < 1)
        simpa [div_eq_mul_inv, mul_assoc] using (h1.const_mul (2 * L))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
      refine ⟨N, fun n hn m' hm' => ?_⟩
      have hd := hdist_dyadic n m' t ht t ht
      rw [sub_self, abs_zero, sub_zero, abs_of_nonneg dist_nonneg] at hd
      have hle1 : L / (2 : ℝ) ^ n ≤ L / (2 : ℝ) ^ N :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hle2 : L / (2 : ℝ) ^ m' ≤ L / (2 : ℝ) ^ N :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) hm')
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
      linarith
    exact cauchySeq_tendsto_of_complete hcs
  let γ : ℝ → M := fun t => if ht : t ∈ Icc (0 : ℝ) L then (hcauchy t ht).choose else p
  have hγ_lim : ∀ t (ht : t ∈ Icc (0 : ℝ) L), Tendsto (fun n => f n (idx n t)) atTop (𝓝 (γ t)) := by
    intro t ht
    simpa only [γ, dif_pos ht] using (hcauchy t ht).choose_spec
  have hγ0 : γ 0 = p := by
    have hlim := hγ_lim 0 ⟨le_rfl, hL_pos.le⟩
    have hconst : (fun n => f n (idx n 0)) = fun _ => p := by
      funext n; simp [idx, hf_zero]
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hγL : γ L = q := by
    have hlim := hγ_lim L ⟨hL_pos.le, le_rfl⟩
    have hconst : (fun n => f n (idx n L)) = fun _ => q := by
      funext n
      have h1 : (2 : ℝ) ^ n * (L / L) = (2 : ℝ) ^ n := by rw [div_self hL_pos.ne', mul_one]
      have h2 : ⌊(2 : ℝ) ^ n * (L / L)⌋₊ = 2 ^ n := by rw [h1]; exact_mod_cast Nat.floor_natCast (2 ^ n)
      simp [idx, h2, hf_end]
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨γ, hγ0, hγL, fun s hs t ht => ?_⟩
  have h1 : Tendsto (fun n => dist (f n (idx n s)) (f n (idx n t))) atTop (𝓝 (dist (γ s) (γ t))) :=
    (hγ_lim s hs).dist (hγ_lim t ht)
  have h2 : Tendsto (fun n => dist (f n (idx n s)) (f n (idx n t))) atTop (𝓝 |s - t|) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_lim : Tendsto (fun n : ℕ => 2 * (L / (2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) := by
      have h1' : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa [div_eq_mul_inv, mul_assoc] using (h1'.const_mul (2 * L))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hd := hdist_dyadic n n s hs t ht
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    linarith
  exact tendsto_nhds_unique h1 h2

/- Part 4: Uniqueness of initial velocity at a differentiability point of the distance function -/

omit instSRB instRM in
private lemma gBilin_coercive {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) :
    ∃ c > (0 : ℝ), ∀ v : Space m, c * ‖v‖ ^ 2 ≤ gBilin x₀ u v v := by
  let x := (extChartAt 𝓘(ℝ, Space m) x₀).symm u
  let Linv : TangentSpace 𝓘(ℝ, Space m) x →L[ℝ] Space m :=
    mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀) x
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Space m)) (x := x₀) hu
  have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ 𝓘(ℝ, Space m)
  rw [hr, mfderivWithin_univ] at hcomp
  let K : ℝ := ‖Linv‖ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨(K ^ 2)⁻¹, by positivity, fun v => ?_⟩
  have hv_le : ‖v‖ ≤ K * ‖chartDiff x₀ u v‖ := by
    have heq : Linv (chartDiff x₀ u v) = v := by
      have h1 := congrArg (fun f => f (v : TangentSpace 𝓘(ℝ, Space m) u)) hcomp
      exact h1
    calc ‖v‖ = ‖Linv (chartDiff x₀ u v)‖ := by rw [heq]
      _ ≤ ‖Linv‖ * ‖chartDiff x₀ u v‖ := Linv.le_opNorm _
      _ ≤ K * ‖chartDiff x₀ u v‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
  rw [gBilin_eq_norm_sq]
  have hsq : ‖v‖ ^ 2 ≤ K ^ 2 * ‖chartDiff x₀ u v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
    rwa [mul_pow] at this
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hK_pos)]
  exact hsq

private lemma exists_lipschitzOn_extChartAt_symm (x₀ : M) :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, 0 < C ∧
      closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x₀).symm
        (closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hu₀ : u₀ ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := mem_extChartAt_target x₀
  obtain ⟨δ, hδ_pos, hδ_tgt, hcmp⟩ :=
    local_metric_comparison hu₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_ball : closedBall u₀ r ⊆ ball u₀ δ := closedBall_subset_ball (by dsimp [r]; linarith)
  have hcb_tgt : closedBall u₀ r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_ball.trans hδ_tgt
  let C : ℝ≥0 := ⟨(3 / 2 : ℝ) * (‖chartDiff x₀ u₀‖ + 1), by positivity⟩
  have hC_pos : 0 < C := by
    change (0 : ℝ) < (3 / 2 : ℝ) * (‖chartDiff x₀ u₀‖ + 1)
    positivity
  refine ⟨r, hr_pos, C, hC_pos, hcb_tgt, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have hup := (hcmp y (hcb_ball hy) z (hcb_ball hz)).2
  rw [gBilin_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at hup
  have hop : ‖chartDiff x₀ u₀ (z - y)‖ ≤ (‖chartDiff x₀ u₀‖ + 1) * dist y z := by
    rw [dist_eq_norm, norm_sub_rev y z]
    calc ‖chartDiff x₀ u₀ (z - y)‖ ≤ ‖chartDiff x₀ u₀‖ * ‖z - y‖ := (chartDiff x₀ u₀).le_opNorm _
      _ ≤ (‖chartDiff x₀ u₀‖ + 1) * ‖z - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hC_eq : (C : ℝ) = (3 / 2 : ℝ) * (‖chartDiff x₀ u₀‖ + 1) := rfl
  rw [hC_eq]
  nlinarith

private lemma isFiniteMeasure_hausdorffMeasure [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) := by
  have hfin : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure (Space m)) := by
    simpa [hfin] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Space m))
  have hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) U < ⊤ := by
    intro x
    obtain ⟨r, hr_pos, C, _, hcb_tgt, hlip⟩ := exists_lipschitzOn_extChartAt_symm (m := m) (M := M) x
    let U : Set M := (extChartAt 𝓘(ℝ, Space m) x).symm '' ball (extChartAt 𝓘(ℝ, Space m) x x) r
    have hU_open : IsOpen U := by
      have hsub : ball (extChartAt 𝓘(ℝ, Space m) x x) r ⊆ (extChartAt 𝓘(ℝ, Space m) x).target :=
        ball_subset_closedBall.trans hcb_tgt
      have heq : U = (extChartAt 𝓘(ℝ, Space m) x).source ∩
          (extChartAt 𝓘(ℝ, Space m) x) ⁻¹' ball (extChartAt 𝓘(ℝ, Space m) x x) r := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨(extChartAt 𝓘(ℝ, Space m) x).map_target (hsub hz), ?_⟩
          show extChartAt 𝓘(ℝ, Space m) x ((extChartAt 𝓘(ℝ, Space m) x).symm z) ∈ ball (extChartAt 𝓘(ℝ, Space m) x x) r
          rw [(extChartAt 𝓘(ℝ, Space m) x).right_inv (hsub hz)]
          exact hz
        · rintro ⟨hy, hyb⟩
          exact ⟨extChartAt 𝓘(ℝ, Space m) x y, hyb, (extChartAt 𝓘(ℝ, Space m) x).left_inv hy⟩
      rw [heq]
      exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) isOpen_ball
    have hxU : x ∈ U := ⟨extChartAt 𝓘(ℝ, Space m) x x, mem_ball_self hr_pos,
      (extChartAt 𝓘(ℝ, Space m) x).left_inv (mem_extChartAt_source x)⟩
    have hU_sub : U ⊆ (extChartAt 𝓘(ℝ, Space m) x).symm '' closedBall (extChartAt 𝓘(ℝ, Space m) x x) r :=
      image_mono ball_subset_closedBall
    have hcb_lt : (μH[(m : ℝ)] : Measure (Space m)) (closedBall (extChartAt 𝓘(ℝ, Space m) x x) r) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    have himg_le := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg m)
    have hlt : (Measure.hausdorffMeasure (m : ℝ) : Measure M) U < ⊤ := by
      refine lt_of_le_of_lt ((measure_mono hU_sub).trans himg_le) ?_
      rw [ENNReal.rpow_natCast]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hcb_lt
    exact ⟨U, hU_open, hxU, hlt⟩
  choose U hU_open hxU hU_lt using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨?_⟩
  refine lt_of_le_of_lt (measure_mono ht) ?_
  refine lt_of_le_of_lt (measure_biUnion_finset_le t U) ?_
  exact ENNReal.sum_lt_top.mpr fun x _ => hU_lt x

private lemma exists_lipschitzOn_extChartAt (x₀ : M) :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, 0 < C ∧
      closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x₀)
        ((extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hu₀ : u₀ ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := mem_extChartAt_target x₀
  obtain ⟨δ, hδ_pos, hδ_tgt, hcmp⟩ :=
    local_metric_comparison hu₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨c_g, hcg_pos, hcoer⟩ := gBilin_coercive hu₀
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_ball : closedBall u₀ r ⊆ ball u₀ δ := closedBall_subset_ball (by dsimp [r]; linarith)
  have hcb_tgt : closedBall u₀ r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_ball.trans hδ_tgt
  let C : ℝ≥0 := ⟨2 / Real.sqrt c_g, by positivity⟩
  have hC_pos : 0 < C := by
    change (0 : ℝ) < 2 / Real.sqrt c_g
    positivity
  refine ⟨r, hr_pos, C, hC_pos, hcb_tgt, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro p ⟨y, hy, rfl⟩ q ⟨z, hz, rfl⟩
  have hy_tgt : y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_tgt (ball_subset_closedBall hy)
  have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_tgt (ball_subset_closedBall hz)
  rw [(extChartAt 𝓘(ℝ, Space m) x₀).right_inv hy_tgt, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hz_tgt]
  have hlo := (hcmp y (hcb_ball (ball_subset_closedBall hy)) z (hcb_ball (ball_subset_closedBall hz))).1
  have hsq : Real.sqrt c_g * dist y z ≤ Real.sqrt (gBilin x₀ u₀ (z - y) (z - y)) := by
    rw [dist_eq_norm, norm_sub_rev y z]
    have h1 := Real.sqrt_le_sqrt (hcoer (z - y))
    rwa [Real.sqrt_mul hcg_pos.le, Real.sqrt_sq (norm_nonneg _)] at h1
  have hrt_pos : 0 < Real.sqrt c_g := Real.sqrt_pos.mpr hcg_pos
  have hC_eq : (C : ℝ) = 2 / Real.sqrt c_g := rfl
  rw [hC_eq, div_mul_eq_mul_div, le_div_iff₀ hrt_pos]
  nlinarith

private lemma initial_velocity_unique {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) {a : M}
    (hL_pos : 0 < dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a)
    {lam : Space m →L[ℝ] ℝ}
    (hdiff : HasFDerivAt (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) lam u)
    {γ : ℝ → M} (hγ0 : γ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
    (hγL : γ (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a) = a)
    (hγ_iso : ∀ s ∈ Icc (0 : ℝ) (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a),
      ∀ t ∈ Icc (0 : ℝ) (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a), dist (γ s) (γ t) = |s - t|) :
    let v₀ : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm
      ((gMat x₀ u)⁻¹.mulVec fun i => -lam (eb i))
    HasDerivWithinAt (fun t : ℝ => extChartAt 𝓘(ℝ, Space m) x₀ (γ t)) v₀ (Ici 0) 0 := by
  let L := dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a
  let v₀ : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm
    ((gMat x₀ u)⁻¹.mulVec fun i => -lam (eb i))
  have hv₀_pair : ∀ w : Space m, gBilin x₀ u v₀ w = -lam w := by
    intro w
    rw [gBilin_eq_sum]
    have hmul : (gMat x₀ u).mulVec (fun j => v₀ j) = fun i => -lam (eb i) := by
      have hv_eq : (fun j => v₀ j) = (gMat x₀ u)⁻¹.mulVec (fun i => -lam (eb i)) := rfl
      rw [hv_eq, Matrix.mulVec_mulVec]
      have hunit : IsUnit (gMat x₀ u).det := isUnit_iff_ne_zero.mpr (gMat_det_ne_zero hu)
      rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ u i j * v₀ i * w j =
        ∑ j : Fin m, ((gMat x₀ u).mulVec (fun i => v₀ i) j) * w j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsym : gMat x₀ u i j = gMat x₀ u j i := gBilin_symm x₀ u (eb i) (eb j)
      rw [hsym]
    rw [hsum1, hmul]
    have hw : w = ∑ j : Fin m, w j • eb j := by
      ext k; simp [eb, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Bound gBilin x₀ u v₀ v₀ ≤ 1
  have hv₀_norm_le : gBilin x₀ u v₀ v₀ ≤ 1 := by
    have hle_sqrt : ∀ ε : ℝ, 0 < ε → ε < 1 →
        |lam v₀| ≤ (1 + ε) * Real.sqrt (gBilin x₀ u v₀ v₀) := by
      intro ε hε hε1
      obtain ⟨δ, hδ_pos, _, hcmp⟩ := local_metric_comparison hu hε hε1
      have hline : HasDerivAt (fun t : ℝ => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a) (lam v₀) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => u + t • v₀) v₀ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₀ |>.const_add u
        have hdiff0 : HasFDerivAt (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a)
            lam (u + (0 : ℝ) • v₀) := by simpa using hdiff
        have h2 := hdiff0.comp_hasDerivAt 0 h1
        simpa [Function.comp_def] using h2
      have hlim := hline.tendsto_slope_zero_right.norm
      simp only [zero_smul, add_zero, zero_add] at hlim
      have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ‖t⁻¹ • (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a -
            dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a)‖ ≤ (1 + ε) * Real.sqrt (gBilin x₀ u v₀ v₀) := by
        have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ u + t • v₀ ∈ ball u δ := by
          have hcont : ContinuousAt (fun t : ℝ => u + t • v₀) 0 := by fun_prop
          exact Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (hcont.preimage_mem_nhds
              (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x := u) hδ_pos))))
        filter_upwards [hsmall] with t ⟨ht0, htmem⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0, Real.norm_eq_abs]
        have htri : |dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a -
            dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a| ≤
            dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) :=
          abs_dist_sub_le _ _ _
        have hmet := (hcmp (u + t • v₀) htmem u (mem_ball_self hδ_pos)).2
        have hsub : u - (u + t • v₀) = (-t) • v₀ := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
        rw [hsub] at hmet
        have hsc : gBilin x₀ u ((-t) • v₀) ((-t) • v₀) = t ^ 2 * gBilin x₀ u v₀ v₀ := by
          simp only [gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hsc, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le] at hmet
        calc t⁻¹ * |dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a -
              dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a|
            ≤ t⁻¹ * ((1 + ε) * (t * Real.sqrt (gBilin x₀ u v₀ v₀))) :=
              mul_le_mul_of_nonneg_left (htri.trans hmet) (inv_nonneg.mpr ht0.le)
          _ = (1 + ε) * Real.sqrt (gBilin x₀ u v₀ v₀) := by field_simp [ht0.ne']
      have hres := le_of_tendsto hlim hle_ev
      simpa [Real.norm_eq_abs] using hres
    have hle1 : |lam v₀| ≤ Real.sqrt (gBilin x₀ u v₀ v₀) := by
      refine le_of_forall_pos_le_add fun τ hτ => ?_
      let ε := min (1 / 2) (τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := hle_sqrt ε hε_pos hε1
      have hε_le : ε * Real.sqrt (gBilin x₀ u v₀ v₀) ≤ τ := by
        have h1 : ε ≤ τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1) := min_le_right _ _
        have hden : 0 < Real.sqrt (gBilin x₀ u v₀ v₀) + 1 := by positivity
        calc ε * Real.sqrt (gBilin x₀ u v₀ v₀)
            ≤ (τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1)) * Real.sqrt (gBilin x₀ u v₀ v₀) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ ≤ (τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1)) * (Real.sqrt (gBilin x₀ u v₀ v₀) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = τ := div_mul_cancel₀ _ hden.ne'
      linarith
    have hlam : lam v₀ = -gBilin x₀ u v₀ v₀ := by linarith [hv₀_pair v₀]
    rw [hlam, abs_neg, abs_of_nonneg (gBilin_nonneg x₀ u v₀)] at hle1
    have hsq := pow_le_pow_left₀ (gBilin_nonneg x₀ u v₀) hle1 2
    rw [Real.sq_sqrt (gBilin_nonneg x₀ u v₀)] at hsq
    nlinarith [gBilin_nonneg x₀ u v₀]
  -- Show HasDerivWithinAt (extChartAt 𝓘(ℝ, Space m) x₀ ∘ γ) v₀ (Ici 0) 0
  let α : ℝ → Space m := fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ t)
  have hα0 : α 0 = u := by
    dsimp only [α]; rw [hγ0]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hu
  have hγ_cont : ContinuousWithinAt γ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min ε L, lt_min hε hL_pos, fun t ht hlt => ?_⟩
    have ht0 : 0 ≤ t := ht
    have htL : t ≤ L := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hlt
      exact le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
    rw [hγ_iso t ⟨ht0, htL⟩ 0 ⟨le_rfl, hL_pos.le⟩, sub_zero, abs_of_nonneg ht0]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hlt
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hα_cont : ContinuousWithinAt α (Ici 0) 0 := by
    have hcont_ext : ContinuousAt (extChartAt 𝓘(ℝ, Space m) x₀) (γ 0) := by
      rw [hγ0]
      exact continuousAt_extChartAt' ((extChartAt 𝓘(ℝ, Space m) x₀).map_target hu)
    exact hcont_ext.comp_continuousWithinAt hγ_cont
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope α 0 t = t⁻¹ • (α t - u) := by
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope, vsub_eq_sub, hα0]
  rw [show Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c_coer, hc_pos, hcoer⟩ := gBilin_coercive hu
  let η : ℝ := min (1 / 4) (c_coer * ε ^ 2 / 16)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨δ_met, hδ_met_pos, hδ_tgt, hcmp⟩ := local_metric_comparison hu hη_pos hη1
  have hlittleO := hdiff.isLittleO
  have hC_coer : ∀ w : Space m, ‖w‖ ≤ (Real.sqrt c_coer)⁻¹ * Real.sqrt (gBilin x₀ u w w) := by
    intro w
    have h1 := Real.sqrt_le_sqrt (hcoer w)
    rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (norm_nonneg w)] at h1
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hc_pos), mul_comm]
    exact h1
  let κ : ℝ := η * Real.sqrt c_coer / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have ho_ev : ∀ᶠ y in 𝓝 u,
      ‖dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a - L - lam (y - u)‖ ≤ κ * ‖y - u‖ :=
    hlittleO.bound hκ_pos
  have hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa [hα0] using (hα_cont.mono Ioi_subset_Ici_self).tendsto
  have hsrc_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t < L ∧ α t ∈ ball u δ_met ∧ γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source ∧
      ‖dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (α t)) a - L - lam (α t - u)‖ ≤ κ * ‖α t - u‖ := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < L := nhdsWithin_le_nhds (Iio_mem_nhds hL_pos)
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), α t ∈ ball u δ_met :=
      hα_lim.eventually (ball_mem_nhds u hδ_met_pos)
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source :=
      (hγ_cont.mono Ioi_subset_Ici_self).eventually
        ((isOpen_extChartAt_source x₀).mem_nhds (hγ0 ▸ (extChartAt 𝓘(ℝ, Space m) x₀).map_target hu))
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ‖dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (α t)) a - L - lam (α t - u)‖ ≤ κ * ‖α t - u‖ :=
      hα_lim.eventually ho_ev
    exact h1.and (h2.and (h3.and h4))
  filter_upwards [self_mem_nhdsWithin, hslope_eq, hsrc_ev] with t (ht0 : 0 < t) hse ⟨htL, hαb, hγsrc, hrem⟩
  rw [hse, dist_eq_norm]
  have hsymm_α : (extChartAt 𝓘(ℝ, Space m) x₀).symm (α t) = γ t := (extChartAt 𝓘(ℝ, Space m) x₀).left_inv hγsrc
  have hdt : dist (γ 0) (γ t) = t := by
    rw [hγ_iso 0 ⟨le_rfl, hL_pos.le⟩ t ⟨ht0.le, htL.le⟩, zero_sub, abs_neg, abs_of_pos ht0]
  have hdta : dist (γ t) a = L - t := by
    rw [← hγL, hγ_iso t ⟨ht0.le, htL.le⟩ L ⟨hL_pos.le, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr htL.le)]
  have hmet := hcmp u (mem_ball_self hδ_met_pos) (α t) hαb
  rw [← hγ0, hsymm_α, hdt] at hmet
  -- From hmet: (1 - η) * √(gBilin (α t - u)) ≤ t ≤ (1 + η) * √(gBilin (α t - u))
  let w : Space m := t⁻¹ • (α t - u)
  have hg_w_eq : Real.sqrt (gBilin x₀ u w w) = t⁻¹ * Real.sqrt (gBilin x₀ u (α t - u) (α t - u)) := by
    have hsc : gBilin x₀ u w w = (t⁻¹) ^ 2 * gBilin x₀ u (α t - u) (α t - u) := by
      simp only [w, gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht0.le)]
  have hgw_le : Real.sqrt (gBilin x₀ u w w) ≤ (1 - η)⁻¹ := by
    rw [hg_w_eq]
    have h1 := hmet.1
    rw [inv_mul_le_iff₀ ht0]
    have h2 : t * (1 - η)⁻¹ = t / (1 - η) := by ring
    rw [h2, le_div_iff₀ (by linarith)]
    linarith
  have hgw_ge : (1 + η)⁻¹ ≤ Real.sqrt (gBilin x₀ u w w) := by
    rw [hg_w_eq]
    have h1 := hmet.2
    rw [le_inv_mul_iff₀ ht0]
    have h2 : t * (1 + η)⁻¹ = t / (1 + η) := by ring
    rw [h2, div_le_iff₀ (by linarith)]
    linarith
  -- Bound gBilin x₀ u v₀ w from hrem
  rw [hsymm_α, hdta] at hrem
  have hsub_L : L - t - L = -t := by ring
  rw [hsub_L, Real.norm_eq_abs] at hrem
  have hnorm_w : ‖w‖ ≤ (Real.sqrt c_coer)⁻¹ * (1 - η)⁻¹ := by
    calc ‖w‖ ≤ (Real.sqrt c_coer)⁻¹ * Real.sqrt (gBilin x₀ u w w) := hC_coer w
      _ ≤ (Real.sqrt c_coer)⁻¹ * (1 - η)⁻¹ :=
        mul_le_mul_of_nonneg_left hgw_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hrem_w : |gBilin x₀ u v₀ w - 1| ≤ η := by
    have h1 : |-t - lam (α t - u)| = t * |gBilin x₀ u v₀ w - 1| := by
      have hlam : lam (α t - u) = -(t * gBilin x₀ u v₀ w) := by
        have hα_eq : α t - u = t • w := by simp [w, smul_smul, mul_inv_cancel₀ ht0.ne']
        rw [hα_eq, map_smul, smul_eq_mul, show lam w = -gBilin x₀ u v₀ w by linarith [hv₀_pair w]]
        ring
      rw [hlam]
      have heq : -t - -(t * gBilin x₀ u v₀ w) = t * (gBilin x₀ u v₀ w - 1) := by ring
      rw [heq, abs_mul, abs_of_pos ht0]
    have h2 : ‖α t - u‖ = t * ‖w‖ := by
      have hα_eq : α t - u = t • w := by simp [w, smul_smul, mul_inv_cancel₀ ht0.ne']
      rw [hα_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    rw [h1, h2] at hrem
    have h3 : |gBilin x₀ u v₀ w - 1| ≤ κ * ‖w‖ := by
      nlinarith
    have h4 : κ * ‖w‖ ≤ η := by
      have hsc_pos : 0 < Real.sqrt c_coer := Real.sqrt_pos.mpr hc_pos
      have hη_4 : η ≤ 1 / 4 := min_le_left _ _
      have hinv_le : (1 - η)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc κ * ‖w‖ ≤ (η * Real.sqrt c_coer / 2) * ((Real.sqrt c_coer)⁻¹ * (1 - η)⁻¹) :=
            mul_le_mul_of_nonneg_left hnorm_w hκ_pos.le
        _ = η * ((1 - η)⁻¹ / 2) := by field_simp [hsc_pos.ne']
        _ ≤ η * (2 / 2) := by gcongr
        _ = η := by ring
    exact h3.trans h4
  -- Now expand gBilin x₀ u (w - v₀) (w - v₀)
  have hexp : gBilin x₀ u (w - v₀) (w - v₀) =
      gBilin x₀ u w w - 2 * gBilin x₀ u v₀ w + gBilin x₀ u v₀ v₀ := by
    simp only [gBilin, map_sub, inner_sub_left, inner_sub_right]
    have hsym := real_inner_comm (chartDiff x₀ u w) (chartDiff x₀ u v₀)
    linarith
  have hgw_sq : gBilin x₀ u w w ≤ ((1 - η)⁻¹) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgw_le 2
    rwa [Real.sq_sqrt (gBilin_nonneg x₀ u w)] at this
  have hη_4 : η ≤ 1 / 4 := min_le_left _ _
  have hinv_sq : ((1 - η)⁻¹) ^ 2 ≤ 1 + 4 * η := by
    have hpos1 : 0 < (1 - η) ^ 2 := sq_pos_of_pos (by linarith)
    rw [inv_pow, inv_le_iff_one_le_mul₀ hpos1]
    nlinarith [sq_nonneg η]
  have hinner_ge : 1 - η ≤ gBilin x₀ u v₀ w := by linarith [(abs_le.mp hrem_w).1]
  have hdiff_g : gBilin x₀ u (w - v₀) (w - v₀) ≤ 6 * η := by
    linarith
  have hnorm_sq : c_coer * ‖w - v₀‖ ^ 2 ≤ 6 * η :=
    (hcoer (w - v₀)).trans hdiff_g
  have hη_eps : 6 * η < c_coer * ε ^ 2 := by
    have hle : η ≤ c_coer * ε ^ 2 / 16 := min_le_right _ _
    have hpos : 0 < c_coer * ε ^ 2 := mul_pos hc_pos (sq_pos_of_pos hε)
    linarith
  have hsq_lt : ‖w - v₀‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left (hnorm_sq.trans_lt hη_eps) hc_pos.le
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/- Part 5: Smooth Hamiltonian ODE satisfied by every unit-speed minimizing curve -/

private def hamVF (x₀ : M) (p : Space m × Space m) : Space m × Space m :=
  let y := p.1
  let mom := p.2
  let vel : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm ((gMat x₀ y)⁻¹.mulVec fun i => mom i)
  let dp : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm fun k =>
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k) * vel i * vel j
  (vel, dp)

omit instRM in
private lemma contDiffOn_hamVF (x₀ : M) :
    ContDiffOn ℝ 1 (hamVF x₀) ((extChartAt 𝓘(ℝ, Space m) x₀).target ×ˢ Set.univ) := by
  let U := (extChartAt 𝓘(ℝ, Space m) x₀).target
  let e : Space m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hvel : ContDiffOn ℝ 1
      (fun p : Space m × Space m => (hamVF x₀ p).1) (U ×ˢ Set.univ) := by
    have heq : (fun p : Space m × Space m => (hamVF x₀ p).1) =
        fun p => e.symm (fun i => ∑ j : Fin m, (gMat x₀ p.1)⁻¹ i j * p.2 j) := by
      funext p; rfl
    rw [heq]
    refine e.symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
    · exact ((contDiffOn_gMat_inv_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        contDiffOn_fst (fun _ hp => hp.1)
    · exact ((ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) j)).comp contDiff_snd).contDiffOn
  have hdp : ContDiffOn ℝ 1
      (fun p : Space m × Space m => (hamVF x₀ p).2) (U ×ˢ Set.univ) := by
    have heq : (fun p : Space m × Space m => (hamVF x₀ p).2) =
        fun p => e.symm (fun k => (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
          fderiv ℝ (fun z : Space m => gMat x₀ z i j) p.1 (eb k) *
            ((hamVF x₀ p).1 i) * ((hamVF x₀ p).1 j)) := by
      funext p; rfl
    rw [heq]
    refine e.symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro k
    refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
    have hdg : ContDiffOn ℝ 1
        (fun z : Space m => fderiv ℝ (fun w : Space m => gMat x₀ w i j) z (eb k)) U := by
      have h2 : ContDiffOn ℝ (1 + 1) (fun w : Space m => gMat x₀ w i j) U :=
        (contDiffOn_gMat_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd := h2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl
      exact (ContinuousLinearMap.apply ℝ ℝ (eb k)).contDiff.comp_contDiffOn hfd
    have h1 : ContDiffOn ℝ 1
        (fun p : Space m × Space m => fderiv ℝ (fun w : Space m => gMat x₀ w i j) p.1 (eb k))
        (U ×ˢ Set.univ) := hdg.comp contDiffOn_fst (fun _ hp => hp.1)
    have h2 : ContDiffOn ℝ 1 (fun p : Space m × Space m => (hamVF x₀ p).1 i) (U ×ˢ Set.univ) :=
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_contDiffOn hvel
    have h3 : ContDiffOn ℝ 1 (fun p : Space m × Space m => (hamVF x₀ p).1 j) (U ×ˢ Set.univ) :=
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) j)).comp_contDiffOn hvel
    exact (h1.mul h2).mul h3
  exact hvel.prodMk hdp

private lemma energy_minimality_local {x₀ : M} {r : ℝ} (hr_pos : 0 < r)
    (hcb_tgt : closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂) {γ : ℝ → M}
    (hdist_val : dist (γ t₁) (γ t₂) = t₂ - t₁)
    {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg : ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4), ∀ v : Space m,
      gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2)
    {d : ℝ → Space m} {Kd : ℝ≥0} (hd_lip : LipschitzWith Kd d)
    (hd_le : ∀ t, t ≤ t₁ → d t = d t₁) (hd_ge : ∀ t, t₂ ≤ t → d t = d t₂)
    (hd_start : (extChartAt 𝓘(ℝ, Space m) x₀).symm (d t₁) = γ t₁)
    (hd_end : (extChartAt 𝓘(ℝ, Space m) x₀).symm (d t₂) = γ t₂)
    (hd_in : ∀ t, d t ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4)) :
    t₂ - t₁ ≤ ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hsub_34 : closedBall u₀ (3 * r / 4) ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_tgt
  have hA_mem : ∀ (h : ℝ), 0 < h → ∀ t : ℝ,
      h⁻¹ • ∫ s in t..(t + h), d s ∈ closedBall u₀ (3 * r / 4) := by
    intro h hh t
    rw [mem_closedBall, dist_eq_norm]
    have hsub : (h⁻¹ • ∫ s in t..(t + h), d s) - u₀ = h⁻¹ • ∫ s in t..(t + h), (d s - u₀) := by
      rw [intervalIntegral.integral_sub (hd_lip.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left,
        smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * r / 4)
      (f := fun s => d s - u₀) (a := t) (b := t + h) fun s _ => by
        simpa [u₀, mem_closedBall, dist_eq_norm] using hd_in s
    rw [add_sub_cancel_left, abs_of_pos hh] at hb
    calc h⁻¹ * ‖∫ s in t..(t + h), (d s - u₀)‖ ≤ h⁻¹ * (3 * r / 4 * h) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
      _ = 3 * r / 4 := by field_simp [hh.ne']
  have hV_norm : ∀ (h : ℝ), 0 < h → ∀ t : ℝ, ‖h⁻¹ • (d (t + h) - d t)‖ ≤ Kd := by
    intro h hh t
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, ← dist_eq_norm]
    have hd := hd_lip.dist_le_mul (t + h) t
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at hd
    calc h⁻¹ * dist (d (t + h)) (d t) ≤ h⁻¹ * (Kd * h) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)
      _ = Kd := by field_simp [hh.ne']
  have hcont_AV : ∀ (h : ℝ), 0 < h →
      Continuous (fun t : ℝ => (h⁻¹ • ∫ s in t..(t + h), d s, h⁻¹ • (d (t + h) - d t))) := by
    intro h _
    have hcontA : Continuous (fun t : ℝ => h⁻¹ • ∫ s in t..(t + h), d s) := by
      have h1 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..(t + h), d s) :=
        (intervalIntegral.continuous_primitive (fun a b => hd_lip.continuous.intervalIntegrable a b) 0).comp
          (continuous_id.add continuous_const)
      have h2 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, d s) :=
        intervalIntegral.continuous_primitive (fun a b => hd_lip.continuous.intervalIntegrable a b) 0
      have heq : (fun t : ℝ => h⁻¹ • ∫ s in t..(t + h), d s) =
          fun t => h⁻¹ • ((∫ s in (0 : ℝ)..(t + h), d s) - ∫ s in (0 : ℝ)..t, d s) := by
        funext t; congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hd_lip.continuous.intervalIntegrable (μ := volume) 0 t)
          (hd_lip.continuous.intervalIntegrable (μ := volume) t (t + h))
        rw [← hadd, add_sub_cancel_left]
      rw [heq]
      exact (h1.sub h2).const_smul h⁻¹
    have hcontV : Continuous (fun t : ℝ => h⁻¹ • (d (t + h) - d t)) := by
      have h1 : Continuous (fun t : ℝ => d (t + h)) :=
        hd_lip.continuous.comp (continuous_id.add continuous_const)
      exact (h1.sub hd_lip.continuous).const_smul h⁻¹
    exact hcontA.prodMk hcontV
  have hcont_G : ∀ (h : ℝ), 0 < h →
      Continuous (fun t : ℝ => gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))) := by
    intro h hh
    change Continuous ((fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2) ∘
      fun t => (h⁻¹ • ∫ s in t..(t + h), d s, h⁻¹ • (d (t + h) - d t)))
    exact continuousOn_univ.mp
      ((gBilin_continuousOn_pair x₀).comp (hcont_AV h hh).continuousOn
        fun t _ => ⟨hsub_34 (hA_mem h hh t), mem_univ _⟩)
  have hstep_h : ∀ h : ℝ, 0 < h →
      (t₂ - t₁) ^ 2 ≤ (t₂ - t₁ + h) *
        (∫ t in (t₁ - h)..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))) := by
    intro h hh
    let A : ℝ → Space m := fun t => h⁻¹ • ∫ s in t..(t + h), d s
    have hA_deriv : ∀ t : ℝ, HasDerivAt A (h⁻¹ • (d (t + h) - d t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..(x + h), d s) (d (t + h)) t := by
        have ha := intervalIntegral.integral_hasDerivAt_right
          (hd_lip.continuous.intervalIntegrable 0 (t + h))
          (hd_lip.continuous.stronglyMeasurableAtFilter _ _) hd_lip.continuous.continuousAt
        have hadd : HasDerivAt (fun x : ℝ => x + h) 1 t := (hasDerivAt_id t).add_const h
        simpa [Function.comp_def, one_smul] using ha.scomp t hadd
      have h2 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, d s) (d t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hd_lip.continuous.intervalIntegrable 0 t)
          (hd_lip.continuous.stronglyMeasurableAtFilter _ _) hd_lip.continuous.continuousAt
      have h3 := (h1.sub h2).const_smul h⁻¹
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      change h⁻¹ • ∫ s in x..(x + h), d s = h⁻¹ • ((∫ s in (0 : ℝ)..(x + h), d s) - ∫ s in (0 : ℝ)..x, d s)
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hd_lip.continuous.intervalIntegrable (μ := volume) 0 x)
        (hd_lip.continuous.intervalIntegrable (μ := volume) x (x + h))
      rw [← hadd, add_sub_cancel_left]
    have hA_C1 : ContDiff ℝ 1 A := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hA_deriv t).differentiableAt, ?_⟩
      have heq : deriv A = fun t => h⁻¹ • (d (t + h) - d t) := funext fun t => (hA_deriv t).deriv
      rw [heq]
      exact continuous_snd.comp (hcont_AV h hh)
    have hA_in : ∀ t : ℝ, A t ∈ closedBall u₀ (3 * r / 4) := hA_mem h hh
    have hA_start : A (t₁ - h) = d t₁ := by
      dsimp only [A]
      rw [sub_add_cancel]
      have hcongr : ∫ s in (t₁ - h)..t₁, d s = ∫ _s in (t₁ - h)..t₁, d t₁ := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => hd_le s hs.2
      rw [hcongr, intervalIntegral.integral_const, sub_sub_cancel, smul_smul,
        inv_mul_cancel₀ hh.ne', one_smul]
    have hA_end : A t₂ = d t₂ := by
      dsimp only [A]
      have hcongr : ∫ s in t₂..(t₂ + h), d s = ∫ _s in t₂..(t₂ + h), d t₂ := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => hd_ge s hs.1.le
      rw [hcongr, intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hh.ne', one_smul]
    let β : ℝ → M := (extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ A
    have hβ_C1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) 1 β (Icc (t₁ - h) t₂) := by
      refine (contMDiffOn_extChartAt_symm x₀).comp ?_ (fun t _ => hsub_34 (hA_in t))
      rw [contMDiffOn_iff_contDiffOn]
      exact hA_C1.contDiffOn
    have hdist_le : edist (γ t₁) (γ t₂) ≤ pathELength 𝓘(ℝ, Space m) β (t₁ - h) t₂ := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
      refine riemannianEDist_le_pathELength hβ_C1 ?_ ?_ (by linarith)
      · dsimp only [β, Function.comp_apply]; rw [hA_start, hd_start]
      · dsimp only [β, Function.comp_apply]; rw [hA_end, hd_end]
    have hderiv_eq : ∀ t, deriv A t = h⁻¹ • (d (t + h) - d t) := fun t => (hA_deriv t).deriv
    let g : ℝ → ℝ := fun t => gBilin x₀ (A t) (deriv A t) (deriv A t)
    have hg_cont : Continuous g := by
      have heq : g = fun t => gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)) := by
        funext t; simp only [g, A, hderiv_eq]
      rw [heq]; exact hcont_G h hh
    have hrt_cont : Continuous (fun t => Real.sqrt (g t)) := Real.continuous_sqrt.comp hg_cont
    have hlen_real : t₂ - t₁ ≤ ∫ t in (t₁ - h)..t₂, Real.sqrt (g t) := by
      have hlen_eq : pathELength 𝓘(ℝ, Space m) β (t₁ - h) t₂ =
          ENNReal.ofReal (∫ t in (t₁ - h)..t₂, Real.sqrt (g t)) := by
        rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          intervalIntegral.integral_of_le (by linarith : t₁ - h ≤ t₂),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (hrt_cont.integrableOn_Ioc) (Eventually.of_forall fun _ => Real.sqrt_nonneg _),
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hmd : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) β (Icc (t₁ - h) t₂) t 1 =
            chartDiff x₀ (A t) (deriv A t) := by
          rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
          have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) β t =
              (mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (A t)) ∘L
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t) := by
            apply mfderiv_comp
            · have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
              have h1 := mdifferentiableWithinAt_extChartAt_symm (hsub_34 (hA_in t))
              rwa [hr, mdifferentiableWithinAt_univ] at h1
            · exact (hA_deriv t).differentiableAt.mdifferentiableAt
          have h1 := congrArg (fun f => f 1) hcomp
          have hdA : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t 1 = deriv A t := by
            have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t 1 = fderiv ℝ A t 1 :=
              congrArg (fun (L : ℝ →L[ℝ] Space m) => L 1) mfderiv_eq_fderiv
            rw [hmf, (hA_deriv t).hasFDerivAt.fderiv, (hA_deriv t).deriv,
              ContinuousLinearMap.toSpanSingleton_apply, one_smul]
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) β t 1 =
            chartDiff x₀ (A t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t 1) at h1
          rw [h1, hdA]
        rw [hmd, ← ofReal_norm]
        dsimp only [g]
        rw [gBilin_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [edist_dist, hdist_val, hlen_eq] at hdist_le
      exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => Real.sqrt_nonneg _)).mp hdist_le
    have hcs : (∫ t in (t₁ - h)..t₂, Real.sqrt (g t)) ^ 2 ≤
        (t₂ - t₁ + h) * ∫ t in (t₁ - h)..t₂, g t := by
      have hquad : ∀ s : ℝ, 0 ≤ ∫ t in (t₁ - h)..t₂, (Real.sqrt (g t) - s) ^ 2 := fun s =>
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      let a_q : ℝ := t₂ - t₁ + h
      let b_q : ℝ := ∫ t in (t₁ - h)..t₂, Real.sqrt (g t)
      let c_q : ℝ := ∫ t in (t₁ - h)..t₂, g t
      have hexp : ∀ s : ℝ, ∫ t in (t₁ - h)..t₂, (Real.sqrt (g t) - s) ^ 2 =
          c_q - 2 * s * b_q + a_q * s ^ 2 := by
        intro s
        have hrew : (fun t => (Real.sqrt (g t) - s) ^ 2) =
            fun t => g t - (2 * s) * Real.sqrt (g t) + s ^ 2 := by
          funext t
          have hsq : Real.sqrt (g t) ^ 2 = g t := Real.sq_sqrt (gBilin_nonneg x₀ (A t) (deriv A t))
          nlinarith
        rw [hrew, intervalIntegral.integral_add
          ((hg_cont.intervalIntegrable _ _).sub ((hrt_cont.intervalIntegrable _ _).const_mul _))
          intervalIntegrable_const,
          intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
            ((hrt_cont.intervalIntegrable _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [a_q, b_q, c_q]
        ring
      have hmin := hquad (b_q / a_q)
      rw [hexp] at hmin
      have ha_pos : 0 < a_q := by dsimp [a_q]; linarith
      have hsimp : c_q - 2 * (b_q / a_q) * b_q + a_q * (b_q / a_q) ^ 2 =
          (a_q * c_q - b_q ^ 2) / a_q := by field_simp [ha_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hsq_le : (t₂ - t₁) ^ 2 ≤ (∫ t in (t₁ - h)..t₂, Real.sqrt (g t)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlen_real 2
    have hres := hsq_le.trans hcs
    simpa only [g, A, hderiv_eq] using hres
  have htail_lim : Tendsto (fun h : ℝ =>
      ∫ t in (t₁ - h)..t₁, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hbound_tail : ∀ h : ℝ, 0 < h →
        |∫ t in (t₁ - h)..t₁, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))| ≤ (M_g * Kd ^ 2) * h := by
      intro h hh
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_g * Kd ^ 2)
        (f := fun t => gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)))
        (a := t₁ - h) (b := t₁) fun t _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gBilin_nonneg _ _ _)]
          calc gBilin x₀ _ _ _ ≤ M_g * ‖h⁻¹ • (d (t + h) - d t)‖ ^ 2 := hMg _ (hA_mem h hh t) _
            _ ≤ M_g * (Kd : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hV_norm h hh t) 2) hMg_pos.le
      simpa [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hh] using hb
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ (M_g * Kd ^ 2) * h < ε := by
      have ht : Tendsto (fun h : ℝ => (M_g * (Kd : ℝ) ^ 2) * h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul
          (M_g * (Kd : ℝ) ^ 2)
      exact Filter.inter_mem self_mem_nhdsWithin (ht.eventually (gt_mem_nhds hε))
    filter_upwards [hsmall] with h ⟨hh, hlt⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hbound_tail h hh) hlt
  have hmain_lim : Tendsto (fun h : ℝ =>
      ∫ t in t₁..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))) := by
    simp only [intervalIntegral.integral_of_le ht12.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M_g * (Kd : ℝ) ^ 2)
      ?_ ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc])) ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact (hcont_G h hh).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (gBilin_nonneg _ _ _)]
      calc gBilin x₀ _ _ _ ≤ M_g * ‖h⁻¹ • (d (t + h) - d t)‖ ^ 2 := hMg _ (hA_mem h hh t) _
        _ ≤ M_g * (Kd : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hV_norm h hh t) 2) hMg_pos.le
    · filter_upwards [ae_restrict_of_ae hd_lip.ae_differentiableAt] with t hdt
      have hA_lim : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in t..(t + h), d s) (𝓝[>] (0 : ℝ)) (𝓝 (d t)) := by
        have hder := intervalIntegral.integral_hasDerivAt_right (hd_lip.continuous.intervalIntegrable t t)
          (hd_lip.continuous.stronglyMeasurableAtFilter _ _) hd_lip.continuous.continuousAt
        simpa [intervalIntegral.integral_same, sub_zero] using hder.tendsto_slope_zero_right
      have hV_lim : Tendsto (fun h : ℝ => h⁻¹ • (d (t + h) - d t)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv d t)) := by
        simpa [slope, vsub_eq_sub] using hdt.hasDerivAt.tendsto_slope_zero_right
      have hpair_cont : ContinuousAt (fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2) (d t, deriv d t) :=
        (gBilin_continuousOn_pair x₀).continuousAt
          (((isOpen_extChartAt_target x₀).prod isOpen_univ).mem_nhds ⟨hsub_34 (hd_in t), mem_univ _⟩)
      have hcomp := hpair_cont.tendsto.comp (hA_lim.prodMk_nhds hV_lim)
      exact hcomp
  have htot_lim : Tendsto (fun h : ℝ =>
      (t₂ - t₁ + h) * (∫ t in (t₁ - h)..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((t₂ - t₁) * ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))) := by
    have hmul_lim : Tendsto (fun h : ℝ => t₂ - t₁ + h) (𝓝[>] (0 : ℝ)) (𝓝 (t₂ - t₁)) := by
      simpa using tendsto_const_nhds.add ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    have hsum_lim : Tendsto (fun h : ℝ =>
        (∫ t in (t₁ - h)..t₁, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))) +
        (∫ t in t₁..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))) := by
      simpa using htail_lim.add hmain_lim
    refine (hmul_lim.mul hsum_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    congr 1
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcont_G h hh).intervalIntegrable _ _) ((hcont_G h hh).intervalIntegrable _ _)
  have hfinal := ge_of_tendsto htot_lim (by
    filter_upwards [self_mem_nhdsWithin] with h hh using hstep_h h hh)
  have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht12
  nlinarith

omit instM instSRB instRM in
private lemma gMat_entry_le {x₀ : M} {y : Space m} {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg : ∀ v : Space m, gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2) (i j : Fin m) :
    |gMat x₀ y i j| ≤ M_g := by
  have hcs : |gBilin x₀ y (eb i) (eb j)| ≤
      Real.sqrt (gBilin x₀ y (eb i) (eb i)) * Real.sqrt (gBilin x₀ y (eb j) (eb j)) := by
    simp only [gBilin, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  have hi := hMg (eb i)
  have hj := hMg (eb j)
  have heb_norm : ∀ k : Fin m, ‖eb (m := m) k‖ = 1 := fun k => by simp [eb]
  rw [heb_norm i, one_pow, mul_one] at hi
  rw [heb_norm j, one_pow, mul_one] at hj
  calc |gMat x₀ y i j| ≤ Real.sqrt M_g * Real.sqrt M_g :=
        hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = M_g := Real.mul_self_sqrt hMg_pos.le

omit instRM in
private lemma first_variation_local {x₀ : M} {r : ℝ} (hr_pos : 0 < r)
    (hcb_tgt : closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂)
    {c : ℝ → Space m} {K_ch : ℝ≥0}
    (hc_ball : ∀ t, c t ∈ ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (r / 2))
    (hc_lip : LipschitzWith K_ch c)
    (hc_diff_ae : ∀ᵐ t : ℝ, DifferentiableAt ℝ c t)
    (hc_deriv_bdd : ∀ t, ‖deriv c t‖ ≤ K_ch)
    (hunit_speed : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), gBilin x₀ (c t) (deriv c t) (deriv c t) = 1)
    {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg : ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4), ∀ v : Space m,
      gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2)
    {M_dg : ℝ} (hMdg_pos : 0 < M_dg)
    (hMdg : ∀ (k i j : Fin m), ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4),
      |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ M_dg)
    (henergy_min : ∀ (d : ℝ → Space m) (Kd : ℝ≥0), LipschitzWith Kd d →
      (∀ t, t ≤ t₁ → d t = c t₁) → (∀ t, t₂ ≤ t → d t = c t₂) →
      (∀ t, d t ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4)) →
      t₂ - t₁ ≤ ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))
    (hc_le : ∀ t, t ≤ t₁ → c t = c t₁) (hc_ge : ∀ t, t₂ ≤ t → c t = c t₂)
    (hderiv_c_meas : ∀ j : Fin m, AEStronglyMeasurable (fun t : ℝ => deriv c t j) (volume.restrict (Icc t₁ t₂)))
    (hr_meas : ∀ k : Fin m, AEStronglyMeasurable (fun t : ℝ =>
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j)
      (volume.restrict (Icc t₁ t₂)))
    (k : Fin m) (ψ : ℝ → ℝ) (Kψ : ℝ≥0) (hψ_lip : LipschitzWith Kψ ψ)
    (hψ_le : ∀ t, t ≤ t₁ → ψ t = 0) (hψ_ge : ∀ t, t₂ ≤ t → ψ t = 0) :
    ∫ t in t₁..t₂, ((∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j) * deriv ψ t +
      ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j) * ψ t) = 0 := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hsub_34 : closedBall u₀ (3 * r / 4) ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_tgt
  let qFun (t : ℝ) : ℝ := ∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j
  let rFun (t : ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j
  let Mψ : ℝ := Kψ * (t₂ - t₁) + 1
  have hψ_bdd : ∀ t : ℝ, |ψ t| ≤ Mψ := fun t => by
    by_cases h1 : t ≤ t₁
    · rw [hψ_le t h1, abs_zero]; dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
    · by_cases h2 : t₂ ≤ t
      · rw [hψ_ge t h2, abs_zero]; dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
      · have hd := hψ_lip.dist_le_mul t t₁
        rw [hψ_le t₁ le_rfl, Real.dist_eq, sub_zero, Real.dist_eq,
          abs_of_nonneg (show 0 ≤ t - t₁ by linarith)] at hd
        have hle : t - t₁ ≤ t₂ - t₁ := by linarith
        dsimp [Mψ]
        nlinarith [Kψ.coe_nonneg]
  let ε₀ : ℝ := r / (4 * Mψ)
  have hε₀_pos : 0 < ε₀ := by
    have hMψ_pos : 0 < Mψ := by dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
    dsimp [ε₀]; positivity
  let d_eps (ε : ℝ) (t : ℝ) : Space m := c t + (ε * ψ t) • eb k
  have hd_in : ∀ ε ∈ ball (0 : ℝ) ε₀, ∀ t : ℝ, d_eps ε t ∈ closedBall u₀ (3 * r / 4) := by
    intro ε hε t
    rw [mem_ball, Real.dist_eq, sub_zero] at hε
    rw [mem_closedBall, dist_eq_norm]
    have h1 : d_eps ε t - u₀ = (c t - u₀) + (ε * ψ t) • eb k := by simp [d_eps]; abel
    rw [h1]
    have hct : ‖c t - u₀‖ < r / 2 := by simpa only [u₀, mem_ball, dist_eq_norm] using hc_ball t
    have heb1 : ‖eb (m := m) k‖ = 1 := by simp [eb]
    have h2 : ‖(ε * ψ t) • eb k‖ ≤ r / 4 := by
      rw [norm_smul, heb1, mul_one, Real.norm_eq_abs, abs_mul]
      have hMψ_pos : 0 < Mψ := by dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
      calc |ε| * |ψ t| ≤ ε₀ * Mψ := mul_le_mul hε.le (hψ_bdd t) (abs_nonneg _) hε₀_pos.le
        _ = r / 4 := by dsimp [ε₀]; field_simp [hMψ_pos.ne']
    calc ‖(c t - u₀) + (ε * ψ t) • eb k‖ ≤ ‖c t - u₀‖ + ‖(ε * ψ t) • eb k‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 4 := by linarith
      _ = 3 * r / 4 := by ring
  let F (ε : ℝ) (t : ℝ) : ℝ :=
    ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
      (deriv c t i + ε * deriv ψ t * (eb k i)) * (deriv c t j + ε * deriv ψ t * (eb k j))
  let F' (ε : ℝ) (t : ℝ) : ℝ :=
    (∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
        (deriv c t i + ε * deriv ψ t * (eb k i)) * (deriv c t j + ε * deriv ψ t * (eb k j))) +
    (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
      (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * (eb k j))) +
    (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
      (deriv c t i + ε * deriv ψ t * (eb k i)) * (deriv ψ t * eb k j))
  have hdiff_F : ∀ t ∈ Icc t₁ t₂, ∀ ε ∈ ball (0 : ℝ) ε₀, HasDerivAt (fun s => F s t) (F' ε t) ε := by
    intro t _ ε hε
    have hde_deriv : HasDerivAt (fun s => d_eps s t) (ψ t • eb k) ε := by
      have h1 : HasDerivAt (fun s => s * ψ t) (ψ t) ε := by
        simpa using (hasDerivAt_id ε).mul_const (ψ t)
      simpa [d_eps] using (h1.smul_const (eb k)).const_add (c t)
    have hterm : ∀ i j : Fin m, HasDerivAt
        (fun s => gMat x₀ (d_eps s t) i j *
          (deriv c t i + s * deriv ψ t * eb k i) * (deriv c t j + s * deriv ψ t * eb k j))
        (fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
            (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j) +
          gMat x₀ (d_eps ε t) i j * (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j) +
          gMat x₀ (d_eps ε t) i j * (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j)) ε := by
      intro i j
      have hg_diff : DifferentiableAt ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) :=
        ((contDiffOn_gMat_entry x₀ i j).differentiableOn (by simp) _
          (hsub_34 (hd_in ε hε t))).differentiableAt
          ((isOpen_extChartAt_target x₀).mem_nhds (hsub_34 (hd_in ε hε t)))
      have hg_d : HasDerivAt (fun s => gMat x₀ (d_eps s t) i j)
          (fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k)) ε := by
        simpa [Function.comp_def] using hg_diff.hasFDerivAt.comp_hasDerivAt ε hde_deriv
      have hv1 : HasDerivAt (fun s => deriv c t i + s * deriv ψ t * eb k i) (deriv ψ t * eb k i) ε := by
        have := ((hasDerivAt_id ε).mul_const (deriv ψ t)).mul_const (eb k i) |>.const_add (deriv c t i)
        simpa using this
      have hv2 : HasDerivAt (fun s => deriv c t j + s * deriv ψ t * eb k j) (deriv ψ t * eb k j) ε := by
        have := ((hasDerivAt_id ε).mul_const (deriv ψ t)).mul_const (eb k j) |>.const_add (deriv c t j)
        simpa using this
      exact ((hg_d.mul hv1).mul hv2).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    exact hsum.congr_deriv (by dsimp only [F']; simp only [Finset.sum_add_distrib])
  have hψ_deriv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ Kψ := fun t => by
    by_cases hd : DifferentiableAt ℝ ψ t
    · simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hψ_lip
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact Kψ.coe_nonneg
  have hF'_bound : ∃ C_bd : ℝ, ∀ t ∈ Icc t₁ t₂, ∀ ε ∈ ball (0 : ℝ) ε₀, ‖F' ε t‖ ≤ C_bd := by
    let V : ℝ := (K_ch : ℝ) + ε₀ * (Kψ : ℝ) + 1
    let C_bd : ℝ := (m : ℝ) ^ 2 * (M_dg * Mψ * V ^ 2 + 2 * M_g * (Kψ : ℝ) * V) + 1
    refine ⟨C_bd, fun t _ ε hε => ?_⟩
    have hε_lt : |ε| < ε₀ := by simpa [mem_ball, Real.dist_eq] using hε
    have hdv : ∀ i : Fin m, |deriv c t i + ε * deriv ψ t * eb k i| ≤ V := fun i => by
      have h1 : |deriv c t i| ≤ K_ch := by
        have := PiLp.norm_apply_le (deriv c t) i
        simpa [Real.norm_eq_abs] using this.trans (hc_deriv_bdd t)
      have h2 : |eb (m := m) k i| ≤ 1 := by
        have := PiLp.norm_apply_le (eb (m := m) k) i
        simpa [Real.norm_eq_abs, eb] using this
      calc |deriv c t i + ε * deriv ψ t * eb k i|
          ≤ |deriv c t i| + |ε| * |deriv ψ t| * |eb k i| := by
            simpa [abs_mul] using abs_add_le (deriv c t i) (ε * deriv ψ t * eb k i)
        _ ≤ K_ch + ε₀ * Kψ * 1 := by gcongr; exact hψ_deriv_bdd t
        _ ≤ V := by dsimp [V]; linarith
    have hmat_entry : ∀ i j : Fin m, |gMat x₀ (d_eps ε t) i j| ≤ M_g := fun i j =>
      gMat_entry_le hMg_pos (hMg (d_eps ε t) (hd_in ε hε t)) i j
    have hV0 : 0 ≤ V := by dsimp [V]; positivity
    have hMψ0 : 0 ≤ Mψ := by dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
    rw [Real.norm_eq_abs]
    dsimp only [F']
    have hS1 : |∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
          (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| ≤
        (m : ℝ) ^ 2 * (M_dg * Mψ * V ^ 2) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
              (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_dg * Mψ * V ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [map_smul, smul_eq_mul, abs_mul, abs_mul, abs_mul]
            have hd1 := hMdg k i j (d_eps ε t) (hd_in ε hε t)
            calc |ψ t| * |fderiv ℝ (fun z => gMat x₀ z i j) (d_eps ε t) (eb k)| *
                  |deriv c t i + ε * deriv ψ t * eb k i| * |deriv c t j + ε * deriv ψ t * eb k j|
                ≤ Mψ * M_dg * V * V := by gcongr; exact hψ_bdd t; exact hdv i; exact hdv j
              _ = M_dg * Mψ * V ^ 2 := by ring
        _ = (m : ℝ) ^ 2 * (M_dg * Mψ * V ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hS2 : |∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| ≤
        (m : ℝ) ^ 2 * (M_g * Kψ * V) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |gMat x₀ (d_eps ε t) i j * (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_g * Kψ * V) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have h2 : |eb (m := m) k i| ≤ 1 := by
              have := PiLp.norm_apply_le (eb (m := m) k) i
              simpa [Real.norm_eq_abs, eb] using this
            calc |gMat x₀ (d_eps ε t) i j| * (|deriv ψ t| * |eb k i|) * |deriv c t j + ε * deriv ψ t * eb k j|
                ≤ M_g * (Kψ * 1) * V := by gcongr; exact hmat_entry i j; exact hψ_deriv_bdd t; exact hdv j
              _ = M_g * Kψ * V := by ring
        _ = (m : ℝ) ^ 2 * (M_g * Kψ * V) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hS3 : |∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j)| ≤
        (m : ℝ) ^ 2 * (M_g * Kψ * V) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |gMat x₀ (d_eps ε t) i j * (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_g * Kψ * V) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have h2 : |eb (m := m) k j| ≤ 1 := by
              have := PiLp.norm_apply_le (eb (m := m) k) j
              simpa [Real.norm_eq_abs, eb] using this
            calc |gMat x₀ (d_eps ε t) i j| * |deriv c t i + ε * deriv ψ t * eb k i| * (|deriv ψ t| * |eb k j|)
                ≤ M_g * V * (Kψ * 1) := by gcongr; exact hmat_entry i j; exact hdv i; exact hψ_deriv_bdd t
              _ = M_g * Kψ * V := by ring
        _ = (m : ℝ) ^ 2 * (M_g * Kψ * V) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have htri := (abs_add_le
      ((∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
          (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)) +
       (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)))
      (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [C_bd]
    linarith [htri, hS1, hS2, hS3]
  obtain ⟨C_bd, hC_bd⟩ := hF'_bound
  have hF_meas : ∀ ε ∈ ball (0 : ℝ) ε₀, AEStronglyMeasurable (F ε) (volume.restrict (Icc t₁ t₂)) := by
    intro ε hε
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    have hcont_g : Continuous (fun t => gMat x₀ (d_eps ε t) i j) := by
      have hde_cont : Continuous (d_eps ε) :=
        hc_lip.continuous.add ((continuous_const.mul hψ_lip.continuous).smul continuous_const)
      exact continuousOn_univ.mp
        ((contDiffOn_gMat_entry x₀ i j).continuousOn.comp hde_cont.continuousOn
          fun t _ => hsub_34 (hd_in ε hε t))
    have hψ_dm : AEStronglyMeasurable (fun t => deriv ψ t) (volume.restrict (Icc t₁ t₂)) :=
      (measurable_deriv ψ).aestronglyMeasurable
    exact (hcont_g.aestronglyMeasurable.mul
      ((hderiv_c_meas i).add ((hψ_dm.const_mul ε).mul_const _))).mul
      ((hderiv_c_meas j).add ((hψ_dm.const_mul ε).mul_const _))
  have hF0_int : Integrable (F 0) (volume.restrict (Icc t₁ t₂)) := by
    refine Integrable.mono'
      (integrableOn_const (C := M_g * (K_ch : ℝ) ^ 2) (hs := by simp [Real.volume_Icc]))
      (hF_meas 0 (mem_ball_self hε₀_pos))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => ?_)
    have heq : F 0 t = gBilin x₀ (c t) (deriv c t) (deriv c t) := by
      simp only [F, d_eps, zero_mul, zero_smul, add_zero, gBilin_eq_sum]
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (gBilin_nonneg _ _ _)]
    exact (hMg (c t) (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))) (deriv c t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc_deriv_bdd t) 2) hMg_pos.le)
  have hF'0_eq : ∀ t, F' 0 t = 2 * (qFun t * deriv ψ t + rFun t * ψ t) := by
    intro t
    dsimp only [F', qFun, rFun, d_eps]
    simp only [zero_mul, zero_smul, add_zero, map_smul, smul_eq_mul]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (c t) i j * (deriv ψ t * eb k i) * deriv c t j =
        (∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j) * deriv ψ t := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [eb, PiLp.single_apply, ↓reduceIte]; ring
      · intro i _ hik
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [eb, hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have h2 : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (c t) i j * deriv c t i * (deriv ψ t * eb k j) =
        (∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j) * deriv ψ t := by
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : gMat x₀ (c t) i k = gMat x₀ (c t) k i := gBilin_symm x₀ (c t) (eb i) (eb k)
        simp only [eb, PiLp.single_apply, ↓reduceIte, hsym]; ring
      · intro j _ hjk
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [eb, hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have h3 : ∑ i : Fin m, ∑ j : Fin m,
        ψ t * fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j =
        (∑ i : Fin m, ∑ j : Fin m,
          fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j) * ψ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    ring
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Icc t₁ t₂)) := by
    rw [show F' 0 = fun t => 2 * (qFun t * deriv ψ t + rFun t * ψ t) from funext hF'0_eq]
    have hq_meas : AEStronglyMeasurable qFun (volume.restrict (Icc t₁ t₂)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      have hcont : Continuous (fun t => gMat x₀ (c t) k j) :=
        continuousOn_univ.mp ((contDiffOn_gMat_entry x₀ k j).continuousOn.comp
          hc_lip.continuous.continuousOn fun t _ =>
            hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))))
      exact hcont.aestronglyMeasurable.mul (hderiv_c_meas j)
    exact ((hq_meas.mul (measurable_deriv ψ).aestronglyMeasurable).add
      ((hr_meas k).mul hψ_lip.continuous.aestronglyMeasurable)).const_mul 2
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc t₁ t₂))
    (ball_mem_nhds (0 : ℝ) hε₀_pos)
    (Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) hε₀_pos) hF_meas)
    hF0_int hF'0_meas
    (ae_restrict_of_forall_mem measurableSet_Icc hC_bd)
    (integrableOn_const (hs := by simp [Real.volume_Icc]))
    (ae_restrict_of_forall_mem measurableSet_Icc hdiff_F)
  have hmin : IsLocalMin (fun ε => ∫ t in Icc t₁ t₂, F ε t) 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [ball_mem_nhds (0 : ℝ) hε₀_pos] with ε hε
    have hF0_val : ∫ t in Icc t₁ t₂, F 0 t = t₂ - t₁ := by
      have hcongr : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), F 0 t = 1 := by
        filter_upwards [hunit_speed] with t ht
        simpa [F, d_eps, gBilin_eq_sum] using ht
      rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const, Measure.real_def,
        Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht12.le),
        smul_eq_mul, mul_one]
    have hd_lip_eps : LipschitzWith (K_ch + Real.nnabs ε * Kψ) (d_eps ε) := by
      have h1 : LipschitzWith (Real.nnabs ε * Kψ) (fun t => (ε * ψ t) • eb k) := by
        refine LipschitzWith.of_dist_le_mul fun s t => ?_
        rw [dist_eq_norm, ← sub_smul, norm_smul, show ‖eb (m := m) k‖ = 1 by simp [eb], mul_one,
          Real.norm_eq_abs, ← mul_sub, abs_mul, Real.dist_eq]
        have hd := hψ_lip.dist_le_mul s t
        rw [Real.dist_eq, Real.dist_eq] at hd
        simpa [NNReal.coe_mul, Real.coe_nnabs, mul_assoc] using
          mul_le_mul_of_nonneg_left hd (abs_nonneg ε)
      exact hc_lip.add h1
    have hFeps_eq : ∫ t in Icc t₁ t₂, F ε t =
        ∫ t in t₁..t₂, gBilin x₀ (d_eps ε t) (deriv (d_eps ε) t) (deriv (d_eps ε) t) := by
      rw [intervalIntegral.integral_of_le ht12.le, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hc_diff_ae, ae_restrict_of_ae hψ_lip.ae_differentiableAt]
        with t hct hψt
      have hder : deriv (d_eps ε) t = deriv c t + (ε * deriv ψ t) • eb k := by
        have h1 : HasDerivAt (fun s => ε * ψ s) (ε * deriv ψ t) t :=
          hψt.hasDerivAt.const_mul ε
        exact (hct.hasDerivAt.add (h1.smul_const (eb k))).deriv
      rw [hder, gBilin_eq_sum]
      dsimp only [F]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hF0_val, hFeps_eq]
    exact henergy_min (d_eps ε) _ hd_lip_eps
      (fun t ht => by simp [d_eps, hψ_le t ht, hc_le t ht])
      (fun t ht => by simp [d_eps, hψ_ge t ht, hc_ge t ht])
      (hd_in ε hε)
  have hzero_der := hmin.hasDerivAt_eq_zero hparam.2
  simp_rw [hF'0_eq] at hzero_der
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le ht12.le] at hzero_der
  linarith

private lemma minimizing_curve_hamiltonian {x₀ : M} {r : ℝ} (hr_pos : 0 < r)
    (hcb_tgt : closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {K_ch : ℝ≥0}
    (hlip_ch : LipschitzOnWith K_ch (extChartAt 𝓘(ℝ, Space m) x₀)
      ((extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r))
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂) {γ : ℝ → M}
    (hγ_iso : ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, dist (γ s) (γ t) = |s - t|)
    (hγ_in : ∀ t ∈ Icc t₁ t₂, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm ''
      ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (r / 2)) :
    ∃ p : ℝ → Space m, ContinuousOn p (Icc t₁ t₂) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ k : Fin m,
        p t k = ∑ j : Fin m, gMat x₀ (extChartAt 𝓘(ℝ, Space m) x₀ (γ t)) k j *
          (derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) x₀ (γ s)) (Icc t₁ t₂) t) j) ∧
      (∀ t ∈ Ico t₁ t₂,
        HasDerivWithinAt (fun s => (extChartAt 𝓘(ℝ, Space m) x₀ (γ s), p s))
          (hamVF x₀ (extChartAt 𝓘(ℝ, Space m) x₀ (γ t), p t)) (Ici t) t) ∧
      (∀ t ∈ Icc t₁ t₂,
        HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, Space m) x₀ (γ s))
          ((hamVF x₀ (extChartAt 𝓘(ℝ, Space m) x₀ (γ t), p t)).1) (Icc t₁ t₂) t) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  let cl : ℝ → ℝ := fun t => max t₁ (min t₂ t)
  have hcl_mem : ∀ t : ℝ, cl t ∈ Icc t₁ t₂ := fun t => ⟨le_max_left _ _, max_le ht12.le (min_le_left _ _)⟩
  have hcl_eq : ∀ t ∈ Icc t₁ t₂, cl t = t := fun t ht => by simp [cl, min_eq_right ht.2, max_eq_right ht.1]
  have hcl_le : ∀ t, t ≤ t₁ → cl t = t₁ := fun t ht => by
    simp [cl, min_eq_right (ht.trans ht12.le), max_eq_left ht]
  have hcl_ge : ∀ t, t₂ ≤ t → cl t = t₂ := fun t ht => by
    simp [cl, min_eq_left ht, max_eq_right ht12.le]
  let c : ℝ → Space m := fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ (cl t))
  have hc_ball : ∀ t : ℝ, c t ∈ ball u₀ (r / 2) := fun t => by
    obtain ⟨w, hw, hweq⟩ := hγ_in (cl t) (hcl_mem t)
    have hwtgt : w ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
      hcb_tgt (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    dsimp only [c]
    rw [← hweq, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hwtgt]
    exact hw
  have hc_symm : ∀ t : ℝ, (extChartAt 𝓘(ℝ, Space m) x₀).symm (c t) = γ (cl t) := fun t => by
    obtain ⟨w, hw, hweq⟩ := hγ_in (cl t) (hcl_mem t)
    have hwtgt : w ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
      hcb_tgt (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    dsimp only [c]
    rw [← hweq, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hwtgt]
  have hc_lip : LipschitzWith K_ch c := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have hms : γ (cl s) ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u₀ r :=
      image_mono (ball_subset_ball (by linarith)) (hγ_in (cl s) (hcl_mem s))
    have hmt : γ (cl t) ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u₀ r :=
      image_mono (ball_subset_ball (by linarith)) (hγ_in (cl t) (hcl_mem t))
    calc dist (c s) (c t) ≤ K_ch * dist (γ (cl s)) (γ (cl t)) := hlip_ch.dist_le_mul _ hms _ hmt
      _ = K_ch * |cl s - cl t| := by rw [hγ_iso _ (hcl_mem s) _ (hcl_mem t)]
      _ ≤ K_ch * |s - t| := by
        have h1 := (lipschitz_clamp t₁ t₂).dist_le_mul s t
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        exact mul_le_mul_of_nonneg_left h1 K_ch.coe_nonneg
  have hc_diff_ae : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ c t := hc_lip.ae_differentiableAt
  have hc_deriv_bdd : ∀ t : ℝ, ‖deriv c t‖ ≤ K_ch := fun t => by
    by_cases hd : DifferentiableAt ℝ c t
    · exact norm_deriv_le_of_lipschitz hc_lip
    · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]; exact K_ch.coe_nonneg
  -- Step 1: gBilin x₀ (c t) (deriv c t) (deriv c t) = 1 for a.e. t ∈ Icc t₁ t₂
  have hunit_speed : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)),
      gBilin x₀ (c t) (deriv c t) (deriv c t) = 1 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hc_diff_ae, self_mem_ae_restrict measurableSet_Ioo] with t hd ht
    have hct_tgt : c t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
      hcb_tgt (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))
    suffices hrt : Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) = 1 by
      have hsq := congrArg (fun z : ℝ => z ^ 2) hrt
      simpa [Real.sq_sqrt (gBilin_nonneg x₀ (c t) (deriv c t))] using hsq
    have hnear : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (1 - ε) * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) ≤ 1 ∧
        1 ≤ (1 + ε) * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) := by
      intro ε hε hε1
      obtain ⟨δ, hδ_pos, _, hcmp⟩ := local_metric_comparison hct_tgt hε hε1
      have hslope := hd.hasDerivAt.tendsto_slope_zero_right
      have hcont_g : Continuous (fun w : Space m => Real.sqrt (gBilin x₀ (c t) w w)) := by
        have h1 : Continuous (fun w : Space m => gBilin x₀ (c t) w w) := by
          have heq : (fun w : Space m => gBilin x₀ (c t) w w) =
              fun w => ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (c t) i j * w i * w j := by
            funext w; exact gBilin_eq_sum x₀ (c t) w w
          rw [heq]
          refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul
            (EuclideanSpace.proj j).continuous
        exact Real.continuous_sqrt.comp h1
      have hlim_g : Tendsto (fun h : ℝ => Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)))) :=
        (hcont_g.tendsto _).comp (by simpa [slope, vsub_eq_sub] using hslope)
      have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
          0 < h ∧ t + h < t₂ ∧ c (t + h) ∈ ball (c t) δ := by
        have h1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), t + h < t₂ :=
          nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (by simpa using ht.2)))
        have h2 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), c (t + h) ∈ ball (c t) δ :=
          nhdsWithin_le_nhds ((hc_lip.continuous.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
            (by simpa using ball_mem_nhds (c t) hδ_pos))
        exact Filter.inter_mem self_mem_nhdsWithin (h1.and h2)
      have hbounds : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
          (1 - ε) * Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))) ≤ 1 ∧
          1 ≤ (1 + ε) * Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))) := by
        filter_upwards [hev] with h ⟨hh0, hth, hcb⟩
        have hmet := hcmp (c t) (mem_ball_self hδ_pos) (c (t + h)) hcb
        rw [hc_symm t, hc_symm (t + h), hcl_eq t ⟨ht.1.le, ht.2.le⟩,
          hcl_eq (t + h) ⟨by linarith [ht.1], hth.le⟩,
          hγ_iso t ⟨ht.1.le, ht.2.le⟩ (t + h) ⟨by linarith [ht.1], hth.le⟩] at hmet
        have habs : |t - (t + h)| = h := by
          rw [show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh0]
        rw [habs] at hmet
        have hsc : Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))) =
            h⁻¹ * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t)) := by
          have hs : gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t)) =
              (h⁻¹) ^ 2 * gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t) := by
            simp only [gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
          rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hh0.le)]
        rw [hsc]
        constructor
        · calc (1 - ε) * (h⁻¹ * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t)))
              = h⁻¹ * ((1 - ε) * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t))) := by ring
            _ ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hmet.1 (inv_nonneg.mpr hh0.le)
            _ = 1 := inv_mul_cancel₀ hh0.ne'
        · calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh0.ne').symm
            _ ≤ h⁻¹ * ((1 + ε) * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t))) :=
              mul_le_mul_of_nonneg_left hmet.2 (inv_nonneg.mpr hh0.le)
            _ = (1 + ε) * (h⁻¹ * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t))) := by ring
      exact ⟨le_of_tendsto (hlim_g.const_mul (1 - ε)) (hbounds.mono fun _ h => h.1),
        ge_of_tendsto (hlim_g.const_mul (1 + ε)) (hbounds.mono fun _ h => h.2)⟩
    have hle1 : Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) ≤ 1 := by
      by_contra! hgt
      let ε := min (1 / 2) ((Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) - 1) /
        (2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := (hnear ε hε_pos hε1).1
      have hε_le : ε ≤ (Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) - 1) /
          (2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) := min_le_right _ _
      have hden : 0 < 2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) := by linarith
      have hmul : ε * (2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) ≤
          Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) - 1 := (le_div_iff₀ hden).mp hε_le
      nlinarith
    have hge1 : 1 ≤ Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) := by
      by_contra! hlt
      let ε := min (1 / 2) ((1 - Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := (hnear ε hε_pos hε1).2
      have hε_le : ε ≤ (1 - Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) / 2 := min_le_right _ _
      nlinarith [Real.sqrt_nonneg (gBilin x₀ (c t) (deriv c t) (deriv c t))]
    exact le_antisymm hle1 hge1
  -- Step 2: Uniform bound on gMat entries on closedBall u₀ (3*r/4)
  have hcomp_34 : IsCompact (closedBall u₀ (3 * r / 4)) := isCompact_closedBall _ _
  have hsub_34 : closedBall u₀ (3 * r / 4) ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_tgt
  have hmat_bdd : ∃ M_g > (0 : ℝ), ∀ y ∈ closedBall u₀ (3 * r / 4), ∀ v : Space m,
      gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2 := by
    have h1 : ∀ i j : Fin m, ∃ B : ℝ, ∀ y ∈ closedBall u₀ (3 * r / 4), |gMat x₀ y i j| ≤ B := fun i j => by
      have hcont : ContinuousOn (fun y : Space m => |gMat x₀ y i j|) (closedBall u₀ (3 * r / 4)) :=
        continuous_abs.comp_continuousOn ((contDiffOn_gMat_entry x₀ i j).continuousOn.mono hsub_34)
      obtain ⟨B, hB⟩ := hcomp_34.exists_bound_of_continuousOn hcont
      exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs, abs_abs] using hB y hy⟩
    choose B hB using h1
    let M_g : ℝ := (∑ i : Fin m, ∑ j : Fin m, |B i j|) + 1
    refine ⟨M_g, by dsimp [M_g]; positivity, fun y hy v => ?_⟩
    rw [gBilin_eq_sum]
    calc ∑ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * v i * v j
        ≤ ∑ i : Fin m, ∑ j : Fin m, |gMat x₀ y i j * v i * v j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |B i j| * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          have hbij : |gMat x₀ y i j| ≤ |B i j| := (hB i j y hy).trans (le_abs_self _)
          calc |gMat x₀ y i j| * |v i| * |v j| ≤ |B i j| * ‖v‖ * ‖v‖ := by gcongr
            _ = |B i j| * ‖v‖ ^ 2 := by ring
      _ = (∑ i : Fin m, ∑ j : Fin m, |B i j|) * ‖v‖ ^ 2 := by
          simp_rw [← Finset.sum_mul]
      _ ≤ M_g * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [M_g]; linarith) (sq_nonneg _)
  obtain ⟨M_g, hMg_pos, hMg⟩ := hmat_bdd
  -- Step 3: Energy minimality for Lipschitz perturbations c_ε = c + ε • (ψ • eb k) via Steklov average
  have hdist_val : dist (γ t₁) (γ t₂) = t₂ - t₁ := by
    rw [hγ_iso t₁ ⟨le_rfl, ht12.le⟩ t₂ ⟨ht12.le, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht12.le)]
  have henergy_min : ∀ (d : ℝ → Space m) (Kd : ℝ≥0), LipschitzWith Kd d →
      (∀ t, t ≤ t₁ → d t = c t₁) → (∀ t, t₂ ≤ t → d t = c t₂) →
      (∀ t, d t ∈ closedBall u₀ (3 * r / 4)) →
      t₂ - t₁ ≤ ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t) := by
    intro d Kd hd_lip hd_le hd_ge hd_in
    refine energy_minimality_local hr_pos hcb_tgt ht12 hdist_val hMg_pos hMg hd_lip
      (fun t ht => (hd_le t ht).trans (hd_le t₁ le_rfl).symm)
      (fun t ht => (hd_ge t ht).trans (hd_ge t₂ le_rfl).symm) ?_ ?_ hd_in
    · rw [hd_le t₁ le_rfl, hc_symm t₁, hcl_eq t₁ ⟨le_rfl, ht12.le⟩]
    · rw [hd_ge t₂ le_rfl, hc_symm t₂, hcl_eq t₂ ⟨ht12.le, le_rfl⟩]
  -- Step 4: First variation equation for each coordinate k : Fin m
  let qFun (k : Fin m) (t : ℝ) : ℝ := ∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j
  let rFun (k : Fin m) (t : ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j
  have hderiv_c_meas : ∀ j : Fin m, AEStronglyMeasurable (fun t : ℝ => deriv c t j) (volume.restrict (Icc t₁ t₂)) := by
    intro j
    have hmeas : Measurable (fun t : ℝ => deriv c t) := measurable_deriv c
    exact ((EuclideanSpace.proj j).continuous.measurable.comp hmeas).aestronglyMeasurable
  have hr_meas : ∀ k : Fin m, AEStronglyMeasurable (rFun k) (volume.restrict (Icc t₁ t₂)) := by
    intro k
    refine AEStronglyMeasurable.const_mul (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_) _
    have hdg_cont : Continuous (fun t => fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k)) := by
      have h2 : ContDiffOn ℝ (1 + 1) (fun w : Space m => gMat x₀ w i j) (extChartAt 𝓘(ℝ, Space m) x₀).target :=
        (contDiffOn_gMat_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd := (h2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl).continuousOn
      have hcont := (ContinuousLinearMap.apply ℝ ℝ (eb k)).continuous.comp_continuousOn hfd
      exact continuousOn_univ.mp
        (hcont.comp hc_lip.continuous.continuousOn fun t _ =>
          hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))))
    exact (hdg_cont.aestronglyMeasurable.mul (hderiv_c_meas i)).mul (hderiv_c_meas j)
  have hdg_bdd : ∃ M_dg > (0 : ℝ), ∀ (k i j : Fin m), ∀ y ∈ closedBall u₀ (3 * r / 4),
      |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ M_dg := by
    have h1 : ∀ (k i j : Fin m), ∃ B : ℝ, ∀ y ∈ closedBall u₀ (3 * r / 4),
        |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ B := fun k i j => by
      have h2 : ContDiffOn ℝ (1 + 1) (fun w : Space m => gMat x₀ w i j) (extChartAt 𝓘(ℝ, Space m) x₀).target :=
        (contDiffOn_gMat_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd := (h2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl).continuousOn
      have hcont := (continuous_abs.comp (ContinuousLinearMap.apply ℝ ℝ (eb k)).continuous).comp_continuousOn
        (hfd.mono hsub_34)
      obtain ⟨B, hB⟩ := hcomp_34.exists_bound_of_continuousOn hcont
      exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs, abs_abs] using hB y hy⟩
    choose B hB using h1
    let M_dg : ℝ := (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, |B k i j|) + 1
    refine ⟨M_dg, by dsimp [M_dg]; positivity, fun k i j y hy => ?_⟩
    have hle1 : |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ |B k i j| :=
      (hB k i j y hy).trans (le_abs_self _)
    have hle2 : |B k i j| ≤ ∑ k' : Fin m, ∑ i' : Fin m, ∑ j' : Fin m, |B k' i' j'| := by
      have h1' : |B k i j| ≤ ∑ j' : Fin m, |B k i j'| :=
        Finset.single_le_sum (f := fun j' => |B k i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2' : ∑ j' : Fin m, |B k i j'| ≤ ∑ i' : Fin m, ∑ j' : Fin m, |B k i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin m, |B k i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3' : ∑ i' : Fin m, ∑ j' : Fin m, |B k i' j'| ≤
          ∑ k' : Fin m, ∑ i' : Fin m, ∑ j' : Fin m, |B k' i' j'| :=
        Finset.single_le_sum (f := fun k' => ∑ i' : Fin m, ∑ j' : Fin m, |B k' i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      linarith
    linarith
  obtain ⟨M_dg, hMdg_pos, hMdg⟩ := hdg_bdd
  have hfirst_var : ∀ (k : Fin m) (ψ : ℝ → ℝ) (Kψ : ℝ≥0), LipschitzWith Kψ ψ →
      (∀ t, t ≤ t₁ → ψ t = 0) → (∀ t, t₂ ≤ t → ψ t = 0) →
      ∫ t in t₁..t₂, (qFun k t * deriv ψ t + rFun k t * ψ t) = 0 := by
    intro k ψ Kψ hψ_lip hψ_le hψ_ge
    exact first_variation_local hr_pos hcb_tgt ht12 hc_ball hc_lip hc_diff_ae hc_deriv_bdd
      hunit_speed hMg_pos hMg hMdg_pos hMdg henergy_min
      (fun t ht => by simp [c, hcl_le t ht, hcl_le t₁ le_rfl])
      (fun t ht => by simp [c, hcl_ge t ht, hcl_ge t₂ le_rfl])
      hderiv_c_meas hr_meas k ψ Kψ hψ_lip hψ_le hψ_ge
  -- Step 5: Integrate by parts + du Bois-Reymond to get continuous momentum p
  have hr_bdd : ∀ k : Fin m, ∀ t : ℝ, |rFun k t| ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2 := by
    intro k t
    dsimp only [rFun]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j| ≤
        (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2 := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_dg * (K_ch : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have hci : |deriv c t i| ≤ K_ch := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (deriv c t) i).trans (hc_deriv_bdd t)
            have hcj : |deriv c t j| ≤ K_ch := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (deriv c t) j).trans (hc_deriv_bdd t)
            have hd1 := hMdg k i j (c t) (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))
            calc _ ≤ M_dg * K_ch * K_ch := by gcongr
              _ = M_dg * (K_ch : ℝ) ^ 2 := by ring
        _ = (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  let Kr : ℝ≥0 := ⟨(1 / 2 : ℝ) * (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2, by positivity⟩
  let rCut (k : Fin m) (t : ℝ) : ℝ := if t ∈ Icc t₁ t₂ then rFun k t else 0
  have hrCut_int : ∀ k : Fin m, ∀ a b : ℝ, IntervalIntegrable (rCut k) volume a b := by
    intro k a b
    have hint_all : Integrable (rCut k) volume := by
      have h1 : IntegrableOn (rFun k) (Icc t₁ t₂) volume :=
        Integrable.mono' (integrableOn_const (C := (Kr : ℝ)) (hs := by simp [Real.volume_Icc]))
          (hr_meas k)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => by
            rw [Real.norm_eq_abs]; exact hr_bdd k t)
      have heq : rCut k = (Icc t₁ t₂).indicator (rFun k) := by
        funext t; simp [rCut, Set.indicator_apply]
      rw [heq]
      exact h1.integrable_indicator measurableSet_Icc
    exact hint_all.intervalIntegrable
  let P (k : Fin m) (t : ℝ) : ℝ := ∫ s in t₁..t, rCut k s
  have hP_lip : ∀ k : Fin m, LipschitzWith Kr (P k) := fun k => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [P]
    have hsub : (∫ s in t₁..x, rCut k s) - (∫ s in t₁..y, rCut k s) = ∫ s in y..x, rCut k s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hrCut_int k t₁ y) (hrCut_int k y x)
      linarith
    rw [hsub]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Kr : ℝ))
      (f := rCut k) (a := y) (b := x) fun s _ => by
        dsimp only [rCut]
        split_ifs
        · rw [Real.norm_eq_abs]; exact hr_bdd k s
        · rw [norm_zero]; exact Kr.coe_nonneg
    simpa [Real.norm_eq_abs, abs_sub_comm] using hb
  have hP_deriv_ae : ∀ k : Fin m, ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), deriv (P k) t = rFun k t := by
    intro k
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae (hrCut_int k t₁ t₂).ae_hasDerivAt_integral,
      self_mem_ae_restrict measurableSet_Ioo] with t ht htoo
    have hd := (ht ⟨min_le_of_left_le htoo.1.le, le_max_of_le_right htoo.2.le⟩ t₁ left_mem_uIcc).deriv
    simpa [P, rCut, htoo.1.le, htoo.2.le] using hd
  have hq_meas : ∀ k : Fin m, AEStronglyMeasurable (qFun k) (volume.restrict (Icc t₁ t₂)) := fun k => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    have hcont : Continuous (fun t => gMat x₀ (c t) k j) :=
      continuousOn_univ.mp ((contDiffOn_gMat_entry x₀ k j).continuousOn.comp
        hc_lip.continuous.continuousOn fun t _ =>
          hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))))
    exact hcont.aestronglyMeasurable.mul (hderiv_c_meas j)
  have hq_bdd : ∀ k : Fin m, ∀ t : ℝ, |qFun k t| ≤ (m : ℝ) * M_g * K_ch := fun k t => by
    dsimp only [qFun]
    calc |∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j|
        ≤ ∑ j : Fin m, |gMat x₀ (c t) k j * deriv c t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (M_g * K_ch) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hcj : |deriv c t j| ≤ K_ch := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (deriv c t) j).trans (hc_deriv_bdd t)
          have hme : |gMat x₀ (c t) k j| ≤ M_g :=
            gMat_entry_le hMg_pos (hMg (c t) (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))) k j
          exact mul_le_mul hme hcj (abs_nonneg _) hMg_pos.le
      _ = (m : ℝ) * M_g * K_ch := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let wbar : Fin m → ℝ := fun k => (t₂ - t₁)⁻¹ * ∫ s in t₁..t₂, (qFun k s - P k s)
  have hq_eq_ae : ∀ k : Fin m, ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)),
      qFun k t = P k t + wbar k := by
    intro k
    have hqm : AEStronglyMeasurable (fun t => qFun k t - P k t) (volume.restrict (Icc t₁ t₂)) :=
      (hq_meas k).sub (hP_lip k).continuous.aestronglyMeasurable
    have hqb : ∃ C : ℝ, ∀ t ∈ Icc t₁ t₂, |qFun k t - P k t| ≤ C := by
      refine ⟨(m : ℝ) * M_g * K_ch + (Kr : ℝ) * (t₂ - t₁), fun t ht => ?_⟩
      have hP_le : |P k t| ≤ (Kr : ℝ) * (t₂ - t₁) := by
        have hd := (hP_lip k).dist_le_mul t t₁
        simp only [P, intervalIntegral.integral_same, Real.dist_eq, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₁) Kr.coe_nonneg)
      exact (abs_sub _ _).trans (add_le_add (hq_bdd k t) hP_le)
    have hdb := du_bois_reymond ht12 hqm hqb fun φ ⟨Kφ, hφ_lip⟩ hφ_le hφ_ge => by
      have hv := hfirst_var k φ Kφ hφ_lip hφ_le hφ_ge
      have hibp := lipschitz_ibp_zero (hP_lip k) hφ_lip ht12.le (hφ_le t₁ le_rfl) (hφ_ge t₂ le_rfl)
      have hcongr : ∫ t in t₁..t₂, (deriv (P k) t * φ t + P k t * deriv φ t) =
          ∫ t in t₁..t₂, (rFun k t * φ t + P k t * deriv φ t) := by
        rw [intervalIntegral.integral_of_le ht12.le, intervalIntegral.integral_of_le ht12.le,
          MeasureTheory.restrict_Ioc_eq_restrict_Icc]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hP_deriv_ae k] with t ht
        rw [ht]
      rw [hcongr] at hibp
      have hφd_bdd : ∀ t : ℝ, |deriv φ t| ≤ Kφ := fun t => by
        by_cases hd : DifferentiableAt ℝ φ t
        · simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hφ_lip
        · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact Kφ.coe_nonneg
      have hr_int : IntegrableOn (fun t => rFun k t * φ t) (Icc t₁ t₂) volume := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hφ_lip.continuous.continuousOn
        refine Integrable.mono'
          (integrableOn_const (C := (Kr : ℝ) * |B|) (hs := by simp [Real.volume_Icc]))
          ((hr_meas k).mul hφ_lip.continuous.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hBt : |φ t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
        exact mul_le_mul (hr_bdd k t) (hBt.trans (le_abs_self _))
          (abs_nonneg _) Kr.coe_nonneg
      have hq_int : IntegrableOn (fun t => qFun k t * deriv φ t) (Icc t₁ t₂) volume := by
        refine Integrable.mono'
          (integrableOn_const (C := ((m : ℝ) * M_g * K_ch) * Kφ) (hs := by simp [Real.volume_Icc]))
          ((hq_meas k).mul (measurable_deriv φ).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hq_bdd k t) (hφd_bdd t) (abs_nonneg _) (by positivity)
      have hP_int : IntegrableOn (fun t => P k t * deriv φ t) (Icc t₁ t₂) volume := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) (hP_lip k).continuous.continuousOn
        refine Integrable.mono'
          (integrableOn_const (C := |B| * Kφ) (hs := by simp [Real.volume_Icc]))
          ((hP_lip k).continuous.aestronglyMeasurable.mul (measurable_deriv φ).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hBt : |P k t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
        exact mul_le_mul (hBt.trans (le_abs_self _))
          (hφd_bdd t) (abs_nonneg _) (abs_nonneg _)
      have h1 : IntervalIntegrable (fun t => qFun k t * deriv φ t + rFun k t * φ t) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht12.le).mpr (hq_int.add hr_int)
      have h2 : IntervalIntegrable (fun t => rFun k t * φ t + P k t * deriv φ t) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht12.le).mpr (hr_int.add hP_int)
      have hsub_eq : ∫ t in t₁..t₂, (qFun k t - P k t) * deriv φ t =
          (∫ t in t₁..t₂, (qFun k t * deriv φ t + rFun k t * φ t)) -
          (∫ t in t₁..t₂, (rFun k t * φ t + P k t * deriv φ t)) := by
        rw [← intervalIntegral.integral_sub h1 h2]
        congr 1; funext t; ring
      rw [hsub_eq, hv, hibp, sub_self]
    filter_upwards [hdb] with t ht
    linarith
  -- Step 6: Bootstrap to C¹ and verify the Hamiltonian ODE
  let p : ℝ → Space m := fun t => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun k => P k t + wbar k)
  have hp_cont : Continuous p := by
    refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    exact (hP_lip k).continuous.add continuous_const
  let vel : ℝ → Space m := fun t => (hamVF x₀ (c t, p t)).1
  have hham_cont : Continuous (fun t => hamVF x₀ (c t, p t)) := by
    have h1 : ContinuousOn (fun t => hamVF x₀ (c t, p t)) Set.univ :=
      (contDiffOn_hamVF x₀).continuousOn.comp
        (hc_lip.continuous.prodMk hp_cont).continuousOn fun t _ =>
          ⟨hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))), mem_univ _⟩
    exact continuousOn_univ.mp h1
  have hvel_cont : Continuous vel := continuous_fst.comp hham_cont
  have hdp_cont : Continuous (fun s => (hamVF x₀ (c s, p s)).2) := continuous_snd.comp hham_cont
  have hderiv_c_eq_vel : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), deriv c t = vel t := by
    filter_upwards [ae_all_iff.mpr hq_eq_ae] with t hqt
    have hmul : (gMat x₀ (c t)).mulVec (fun j => deriv c t j) = fun k => p t k := by
      funext k
      exact hqt k
    have hunit : IsUnit (gMat x₀ (c t)).det :=
      isUnit_iff_ne_zero.mpr (gMat_det_ne_zero
        (hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))))
    have hinv := congrArg ((gMat x₀ (c t))⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hinv
    ext j
    exact congrFun hinv j
  have hc_int_eq : ∀ t ∈ Icc t₁ t₂, c t = c t₁ + ∫ s in t₁..t, vel s := by
    intro t ht
    have hftc := lipschitz_ftc hc_lip ht.1
    have hcongr : ∫ s in t₁..t, deriv c s = ∫ s in t₁..t, vel s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      refine MeasureTheory.integral_congr_ae ?_
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_c_eq_vel
    rw [hcongr] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  have hc_hasDeriv_Icc : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt c (vel t) (Icc t₁ t₂) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => c t₁ + ∫ τ in t₁..s, vel τ) (vel t) t := by
      have h2 := intervalIntegral.integral_hasDerivAt_right
        (hvel_cont.intervalIntegrable t₁ t)
        (hvel_cont.stronglyMeasurableAtFilter _ _) hvel_cont.continuousAt
      simpa using h2.const_add (c t₁)
    exact h1.hasDerivWithinAt.congr hc_int_eq (hc_int_eq t ht)
  -- Now rFun k agrees a.e. on Icc t₁ t₂ with the continuous function (hamVF x₀ (c t, p t)).2 k
  have hp_int_eq : ∀ t ∈ Icc t₁ t₂, p t = p t₁ + ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 := by
    intro t ht
    ext k
    rw [PiLp.add_apply, show (∫ s in t₁..t, (hamVF x₀ (c s, p s)).2) k =
        ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 k from
      ((EuclideanSpace.proj k).intervalIntegral_comp_comm (hdp_cont.intervalIntegrable t₁ t)).symm]
    have hcongr : ∫ s in t₁..t, rCut k s = ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 k := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_c_eq_vel,
        self_mem_ae_restrict measurableSet_Icc] with s hs hsm
      have hsm12 : s ∈ Icc t₁ t₂ := ⟨hsm.1, hsm.2.trans ht.2⟩
      simp only [rCut, hsm12, ↓reduceIte]
      dsimp only [rFun]
      rw [hs]
      rfl
    change P k t + wbar k = (P k t₁ + wbar k) + ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 k
    simp only [P, intervalIntegral.integral_same, zero_add]
    rw [hcongr]
    ring
  have hp_hasDeriv_Icc : ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt p ((hamVF x₀ (c t, p t)).2) (Icc t₁ t₂) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => p t₁ + ∫ τ in t₁..s, (hamVF x₀ (c τ, p τ)).2)
        ((hamVF x₀ (c t, p t)).2) t := by
      have h2 := intervalIntegral.integral_hasDerivAt_right
        (hdp_cont.intervalIntegrable t₁ t)
        (hdp_cont.stronglyMeasurableAtFilter _ _) hdp_cont.continuousAt
      simpa using h2.const_add (p t₁)
    exact h1.hasDerivWithinAt.congr hp_int_eq (hp_int_eq t ht)
  -- Transfer from c to (extChartAt 𝓘(ℝ, Space m) x₀ ∘ γ) on Icc t₁ t₂
  have hce : ∀ s ∈ Icc t₁ t₂, extChartAt 𝓘(ℝ, Space m) x₀ (γ s) = c s := fun s hs => by
    simp [c, hcl_eq s hs]
  refine ⟨p, hp_cont.continuousOn, ?_, ?_, ?_⟩
  · intro t ht k
    have hd_eq : derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) x₀ (γ s)) (Icc t₁ t₂) t = vel t :=
      ((hc_hasDeriv_Icc t ht).congr hce (hce t ht)).derivWithin (uniqueDiffOn_Icc ht12 t ht)
    rw [hd_eq]
    have hunit : IsUnit (gMat x₀ (c t)).det :=
      isUnit_iff_ne_zero.mpr (gMat_det_ne_zero
        (hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))))
    have h1 : (gMat x₀ (c t)).mulVec (fun j => vel t j) = fun i => p t i := by
      change (gMat x₀ (c t)).mulVec ((gMat x₀ (c t))⁻¹.mulVec fun i => p t i) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have h2 := congrFun h1 k
    rw [hce t ht]
    simpa [Matrix.mulVec, dotProduct] using h2.symm
  · intro t ht
    have hpair : HasDerivWithinAt (fun s => (extChartAt 𝓘(ℝ, Space m) x₀ (γ s), p s))
        (hamVF x₀ (c t, p t)) (Icc t₁ t₂) t :=
      ((hc_hasDeriv_Icc t ⟨ht.1, ht.2.le⟩).congr hce (hce t ⟨ht.1, ht.2.le⟩)).prodMk
        (hp_hasDeriv_Icc t ⟨ht.1, ht.2.le⟩)
    have hIci : Icc t₁ t₂ ∈ 𝓝[Ici t] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio t₂, Iio_mem_nhds ht.2, fun s hs => ⟨ht.1.trans hs.2, hs.1.le⟩⟩
    rw [hce t ⟨ht.1, ht.2.le⟩]
    exact hpair.mono_of_mem_nhdsWithin hIci
  · intro t ht
    rw [hce t ht]
    exact (hc_hasDeriv_Icc t ht).congr hce (hce t ht)

/- Part 6: ODE uniqueness, connectedness along [0, L], and nullity of bisectors -/

private lemma minimizing_curves_eq_of_same_init_vel [CompactSpace M]
    {x₀ : M} {u : Space m} (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {L : ℝ} (hL_pos : 0 < L) {γ₁ γ₂ : ℝ → M}
    (hγ₁_iso : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, dist (γ₁ s) (γ₁ t) = |s - t|)
    (hγ₂_iso : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, dist (γ₂ s) (γ₂ t) = |s - t|)
    (hγ₁_0 : γ₁ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
    (hγ₂_0 : γ₂ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
    {v₀ : Space m}
    (hv₁ : HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ₁ t)) v₀ (Ici 0) 0)
    (hv₂ : HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ₂ t)) v₀ (Ici 0) 0) :
    ∀ t ∈ Icc (0 : ℝ) L, γ₁ t = γ₂ t := by
  have hcont₁ : ContinuousOn γ₁ (Icc 0 L) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε, hε, fun s hs hst => ?_⟩
    rw [hγ₁_iso s hs t ht]; simpa [Real.dist_eq] using hst
  have hcont₂ : ContinuousOn γ₂ (Icc 0 L) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε, hε, fun s hs hst => ?_⟩
    rw [hγ₂_iso s hs t ht]; simpa [Real.dist_eq] using hst
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) L | ∀ s ∈ Icc (0 : ℝ) t, γ₁ s = γ₂ s}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, hL_pos.le⟩, fun s hs => by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hγ₁_0, hγ₂_0]⟩
  have hSbdd : BddAbove S := ⟨L, fun _ ht => ht.1.2⟩
  let tstar := sSup S
  have htstar_mem_Icc : tstar ∈ Icc (0 : ℝ) L :=
    ⟨le_csSup hSbdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2⟩
  have htstar_eq : ∀ s ∈ Icc (0 : ℝ) tstar, γ₁ s = γ₂ s := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hslt
    · -- Continuity at tstar from the left
      by_cases ht0 : tstar = 0
      · rw [ht0, hγ₁_0, hγ₂_0]
      have ht_pos : 0 < tstar := lt_of_le_of_ne htstar_mem_Icc.1 (Ne.symm ht0)
      have hseq : ∀ n : ℕ, ∃ s' ∈ Icc (0 : ℝ) tstar, tstar - ((n : ℝ) + 1)⁻¹ < s' ∧ γ₁ s' = γ₂ s' := by
        intro n
        obtain ⟨u', hu'S, hu'gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
          (show tstar - ((n : ℝ) + 1)⁻¹ < tstar by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])
        exact ⟨u', ⟨hu'S.1.1, le_csSup hSbdd hu'S⟩, hu'gt, hu'S.2 u' ⟨hu'S.1.1, le_rfl⟩⟩
      choose sn hsn_mem hsn_gt hsn_eq using hseq
      have hsn_lim : Tendsto sn atTop (𝓝[Icc 0 L] tstar) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => ⟨(hsn_mem n).1, (hsn_mem n).2.trans htstar_mem_Icc.2⟩⟩
        have hlo : Tendsto (fun n : ℕ => tstar - ((n : ℝ) + 1)⁻¹) atTop (𝓝 tstar) := by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun n => (hsn_gt n).le) (fun n => (hsn_mem n).2)
      have h1 : Tendsto (fun n => γ₁ (sn n)) atTop (𝓝 (γ₁ tstar)) :=
        (hcont₁ tstar htstar_mem_Icc).tendsto.comp hsn_lim
      have h2 : Tendsto (fun n => γ₁ (sn n)) atTop (𝓝 (γ₂ tstar)) := by
        simp_rw [hsn_eq]
        exact (hcont₂ tstar htstar_mem_Icc).tendsto.comp hsn_lim
      exact tendsto_nhds_unique h1 h2
    · obtain ⟨u', hu'S, hu'gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hslt
      exact hu'S.2 s ⟨hs.1, hu'gt.le⟩
  suffices hfull : tstar = L by
    intro t ht
    exact htstar_eq t ⟨ht.1, hfull ▸ ht.2⟩
  by_contra hneL
  have htstar_lt : tstar < L := lt_of_le_of_ne htstar_mem_Icc.2 hneL
  -- Work in a bi-Lipschitz chart around p₀ = γ₁ tstar = γ₂ tstar
  let p₀ := γ₁ tstar
  have hp₀_eq : γ₂ tstar = p₀ := (htstar_eq tstar ⟨htstar_mem_Icc.1, le_rfl⟩).symm
  obtain ⟨r, hr_pos, K_ch, _, hcb_tgt, hlip_ch⟩ := exists_lipschitzOn_extChartAt (m := m) (M := M) p₀
  let u_p := extChartAt 𝓘(ℝ, Space m) p₀ p₀
  have hopen_half : IsOpen ((extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2)) := by
    have hsub : ball u_p (r / 2) ⊆ (extChartAt 𝓘(ℝ, Space m) p₀).target :=
      (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt)
    have heq : (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) =
        (extChartAt 𝓘(ℝ, Space m) p₀).source ∩ (extChartAt 𝓘(ℝ, Space m) p₀) ⁻¹' ball u_p (r / 2) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(extChartAt 𝓘(ℝ, Space m) p₀).map_target (hsub hw), ?_⟩
        show extChartAt 𝓘(ℝ, Space m) p₀ ((extChartAt 𝓘(ℝ, Space m) p₀).symm w) ∈ ball u_p (r / 2)
        rw [(extChartAt 𝓘(ℝ, Space m) p₀).right_inv (hsub hw)]
        exact hw
      · rintro ⟨hy, hyb⟩
        exact ⟨extChartAt 𝓘(ℝ, Space m) p₀ y, hyb, (extChartAt 𝓘(ℝ, Space m) p₀).left_inv hy⟩
    rw [heq]
    exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) p₀).isOpen_inter_preimage
      (isOpen_extChartAt_source p₀) isOpen_ball
  have hp₀_in : p₀ ∈ (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) :=
    ⟨u_p, mem_ball_self (by linarith), (extChartAt 𝓘(ℝ, Space m) p₀).left_inv (mem_extChartAt_source p₀)⟩
  -- Pick δ > 0 small enough that both γ₁, γ₂ stay inside the (r/2)-ball on [t₁, t₂]
  have hmem_nhds₁ : γ₁ ⁻¹' ((extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2)) ∈ 𝓝[Icc 0 L] tstar :=
    hcont₁ tstar htstar_mem_Icc (hopen_half.mem_nhds hp₀_in)
  have hmem_nhds₂ : γ₂ ⁻¹' ((extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2)) ∈ 𝓝[Icc 0 L] tstar :=
    hcont₂ tstar htstar_mem_Icc (hp₀_eq.symm ▸ hopen_half.mem_nhds hp₀_in)
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hmem_nhds₁ hmem_nhds₂)
  let δ := min (δ_b / 2) ((L - tstar) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ_b_pos) (half_pos (sub_pos.mpr htstar_lt))
  let t₁ : ℝ := max 0 (tstar - δ)
  let t₂ : ℝ := tstar + δ
  have ht1_le : t₁ ≤ tstar := max_le htstar_mem_Icc.1 (by linarith)
  have ht2_le : t₂ ≤ L := by dsimp [t₂, δ]; linarith [min_le_right (δ_b / 2) ((L - tstar) / 2)]
  have ht12 : t₁ < t₂ := lt_of_le_of_lt ht1_le (by dsimp [t₂]; linarith)
  have hsub_Icc : Icc t₁ t₂ ⊆ Icc (0 : ℝ) L := fun t ht =>
    ⟨(le_max_left 0 (tstar - δ)).trans ht.1, ht.2.trans ht2_le⟩
  have hsub_ball : ∀ t ∈ Icc t₁ t₂, t ∈ ball tstar δ_b ∩ Icc (0 : ℝ) L := fun t ht => by
    refine ⟨?_, hsub_Icc ht⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : tstar - δ ≤ t₁ := le_max_right _ _
    have h2 : δ ≤ δ_b / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hγ₁_in : ∀ t ∈ Icc t₁ t₂, γ₁ t ∈ (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) :=
    fun t ht => (hδ_b (hsub_ball t ht)).1
  have hγ₂_in : ∀ t ∈ Icc t₁ t₂, γ₂ t ∈ (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) :=
    fun t ht => (hδ_b (hsub_ball t ht)).2
  obtain ⟨p₁, hp₁_cont, hp₁_mom, hp₁_ode, hp₁_vel⟩ := minimizing_curve_hamiltonian hr_pos hcb_tgt hlip_ch
    ht12 (fun s hs t ht => hγ₁_iso s (hsub_Icc hs) t (hsub_Icc ht)) hγ₁_in
  obtain ⟨p₂, hp₂_cont, hp₂_mom, hp₂_ode, hp₂_vel⟩ := minimizing_curve_hamiltonian hr_pos hcb_tgt hlip_ch
    ht12 (fun s hs t ht => hγ₂_iso s (hsub_Icc hs) t (hsub_Icc ht)) hγ₂_in
  -- Show that p₁ tstar = p₂ tstar (from equal velocity at tstar)
  have hvel_eq_tstar : derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s)) (Icc t₁ t₂) tstar =
      derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s)) (Icc t₁ t₂) tstar := by
    by_cases ht0 : tstar = 0
    · -- Case tstar = 0: transfer hv₁, hv₂ from chart x₀ to chart p₀
      have ht1_zero : t₁ = 0 := by simp [t₁, ht0, hδ_pos.le]
      have hp₀_eq0 : p₀ = γ₁ 0 := by simp [p₀, ht0]
      have htrans : ∀ (γ : ℝ → M) (hγ0 : γ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
          (hγ_cont : ContinuousWithinAt γ (Icc 0 L) 0)
          (hv : HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ t)) v₀ (Ici 0) 0),
          HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) p₀ (γ t))
            (fderiv ℝ (extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) u v₀) (Ici 0) 0 := by
        intro γ hγ0 hγ_cont hv
        have hch_diff : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) u := by
          have h1 : MDifferentiableAt 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) p₀)
              ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) :=
            mdifferentiableAt_extChartAt (by
              rw [← hγ₁_0, ← hp₀_eq0]; exact mem_chart_source (Space m) p₀)
          have h2 : MDifferentiableAt 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm u := by
            have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
            have h3 := mdifferentiableWithinAt_extChartAt_symm hu
            rwa [hr, mdifferentiableWithinAt_univ] at h3
          exact (h1.comp u h2).differentiableAt
        have h0 : extChartAt 𝓘(ℝ, Space m) x₀ (γ 0) = u := by
          rw [hγ0]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hu
        have hcomp : HasDerivWithinAt
            ((extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) ∘
              fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ t))
            (fderiv ℝ (extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) u v₀) (Ici 0) 0 := by
          have hf := hch_diff.hasFDerivAt
          rw [← h0] at hf
          have h1 := hf.comp_hasDerivWithinAt 0 hv
          rwa [h0] at h1
        have hγ_src : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source := by
          have hc : ContinuousWithinAt γ (Ici 0) 0 := by
            have hI : Icc (0 : ℝ) L ∈ 𝓝[Ici (0 : ℝ)] 0 := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Iio L, Iio_mem_nhds hL_pos, fun s hs => ⟨hs.2, hs.1.le⟩⟩
            exact hγ_cont.mono_of_mem_nhdsWithin hI
          exact hc.eventually ((isOpen_extChartAt_source x₀).mem_nhds (hγ0 ▸ (extChartAt 𝓘(ℝ, Space m) x₀).map_target hu))
        refine hcomp.congr_of_eventuallyEq ?_ (by
          dsimp only [Function.comp_apply]
          rw [hγ0, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hu])
        filter_upwards [hγ_src] with t ht
        dsimp only [Function.comp_apply]
        rw [(extChartAt 𝓘(ℝ, Space m) x₀).left_inv ht]
      have hIcc_sub : Icc t₁ t₂ ⊆ Ici (0 : ℝ) := fun s hs => by
        have h1 := hs.1
        rw [ht1_zero] at h1
        exact h1
      have h1 := (htrans γ₁ hγ₁_0 (hcont₁ 0 ⟨le_rfl, hL_pos.le⟩) hv₁).mono hIcc_sub
      have h2 := (htrans γ₂ hγ₂_0 (hcont₂ 0 ⟨le_rfl, hL_pos.le⟩) hv₂).mono hIcc_sub
      rw [ht0, h1.derivWithin (uniqueDiffOn_Icc ht12 0 ⟨ht0 ▸ ht1_le, by linarith⟩),
        h2.derivWithin (uniqueDiffOn_Icc ht12 0 ⟨ht0 ▸ ht1_le, by linarith⟩)]
    · -- Case tstar > 0: γ₁ and γ₂ agree on [t₁, tstar], so left derivatives coincide!
      have ht1_lt : t₁ < tstar := max_lt (lt_of_le_of_ne htstar_mem_Icc.1 (Ne.symm ht0)) (by linarith)
      have heq_left : EqOn (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s)) (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s))
          (Icc t₁ tstar) := fun s hs => by
        dsimp only
        rw [htstar_eq s ⟨(le_max_left 0 (tstar - δ)).trans hs.1, hs.2⟩]
      have hd1 := (hp₁_vel tstar ⟨ht1_le, by linarith⟩).mono (Icc_subset_Icc_right (by linarith : tstar ≤ t₂))
      have hd2 := (hp₂_vel tstar ⟨ht1_le, by linarith⟩).mono (Icc_subset_Icc_right (by linarith : tstar ≤ t₂))
      have hd2' := hd2.congr heq_left (heq_left ⟨ht1_lt.le, le_rfl⟩)
      have hsame : (hamVF p₀ (extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ tstar), p₁ tstar)).1 =
          (hamVF p₀ (extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ tstar), p₂ tstar)).1 := by
        have h1 := hd1.derivWithin (uniqueDiffOn_Icc ht1_lt tstar ⟨ht1_lt.le, le_rfl⟩)
        have h2 := hd2'.derivWithin (uniqueDiffOn_Icc ht1_lt tstar ⟨ht1_lt.le, le_rfl⟩)
        exact h1.symm.trans h2
      rw [(hp₁_vel tstar ⟨ht1_le, by linarith⟩).derivWithin (uniqueDiffOn_Icc ht12 tstar ⟨ht1_le, by linarith⟩),
        (hp₂_vel tstar ⟨ht1_le, by linarith⟩).derivWithin (uniqueDiffOn_Icc ht12 tstar ⟨ht1_le, by linarith⟩),
        hsame]
  have hp_eq_tstar : p₁ tstar = p₂ tstar := by
    ext k
    rw [hp₁_mom tstar ⟨ht1_le, by linarith⟩ k, hp₂_mom tstar ⟨ht1_le, by linarith⟩ k,
      hp₀_eq, hvel_eq_tstar]
  -- Apply Grönwall uniqueness on [tstar, t₂]
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₁_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₂_cont
  let R : ℝ := max (max |R₁| |R₂|) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Kbox : Set (Space m × Space m) := closedBall u_p (3 * r / 4) ×ˢ closedBall 0 R
  have hKbox_conv : Convex ℝ Kbox := (convex_closedBall u_p (3 * r / 4)).prod (convex_closedBall 0 R)
  have hKbox_comp : IsCompact Kbox := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKbox_sub : Kbox ⊆ (extChartAt 𝓘(ℝ, Space m) p₀).target ×ˢ Set.univ := fun z hz =>
    ⟨(closedBall_subset_closedBall (by linarith)).trans hcb_tgt hz.1, mem_univ _⟩
  have hham_lip : ∃ L_F : ℝ≥0, LipschitzOnWith L_F (hamVF p₀) Kbox := by
    have hfd_cont : ContinuousOn (fderiv ℝ (hamVF p₀)) Kbox := by
      have h1 : ContDiffOn ℝ 0 (fderiv ℝ (hamVF (m := m) p₀))
          ((extChartAt 𝓘(ℝ, Space m) p₀).target ×ˢ Set.univ) :=
        (contDiffOn_hamVF (m := m) p₀).fderiv_of_isOpen
          ((isOpen_extChartAt_target p₀).prod isOpen_univ) (by simp)
      exact h1.continuousOn.mono hKbox_sub
    obtain ⟨B, hB⟩ := hKbox_comp.exists_bound_of_continuousOn hfd_cont
    let L_F : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
    have hdiff_at : ∀ z ∈ Kbox, DifferentiableAt ℝ (hamVF p₀) z := fun z hz =>
      ((contDiffOn_hamVF (m := m) p₀).differentiableOn one_ne_zero z (hKbox_sub hz)).differentiableAt
        (((isOpen_extChartAt_target p₀).prod isOpen_univ).mem_nhds (hKbox_sub hz))
    refine ⟨L_F, hKbox_conv.lipschitzOnWith_of_nnnorm_fderiv_le hdiff_at fun z hz => ?_⟩
    rw [← NNReal.coe_le_coe]
    exact (hB z hz).trans (le_max_left B 0)
  obtain ⟨L_F, hLF⟩ := hham_lip
  let Y₁ : ℝ → Space m × Space m := fun s => (extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s), p₁ s)
  let Y₂ : ℝ → Space m × Space m := fun s => (extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s), p₂ s)
  have hY₁_cont : ContinuousOn Y₁ (Icc tstar t₂) := by
    have hc1 : ContinuousOn (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s)) (Icc tstar t₂) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) p₀).comp
        (hcont₁.mono (fun s hs => hsub_Icc ⟨ht1_le.trans hs.1, hs.2⟩))
        fun s hs => by
          obtain ⟨w, hw, hweq⟩ := hγ₁_in s ⟨ht1_le.trans hs.1, hs.2⟩
          rw [← hweq]
          exact (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw)
    exact hc1.prodMk (hp₁_cont.mono (Icc_subset_Icc_left ht1_le))
  have hY₂_cont : ContinuousOn Y₂ (Icc tstar t₂) := by
    have hc2 : ContinuousOn (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s)) (Icc tstar t₂) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) p₀).comp
        (hcont₂.mono (fun s hs => hsub_Icc ⟨ht1_le.trans hs.1, hs.2⟩))
        fun s hs => by
          obtain ⟨w, hw, hweq⟩ := hγ₂_in s ⟨ht1_le.trans hs.1, hs.2⟩
          rw [← hweq]
          exact (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw)
    exact hc2.prodMk (hp₂_cont.mono (Icc_subset_Icc_left ht1_le))
  have hY₁_mem : ∀ s ∈ Ico tstar t₂, Y₁ s ∈ Kbox := fun s hs => by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, hweq⟩ := hγ₁_in s ⟨ht1_le.trans hs.1, hs.2.le⟩
      have hwtgt := (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw
      rw [show (Y₁ s).1 = w by dsimp only [Y₁]; rw [← hweq, (extChartAt 𝓘(ℝ, Space m) p₀).right_inv hwtgt]]
      exact ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    · rw [mem_closedBall, dist_zero_right]
      exact ((hR₁ s ⟨ht1_le.trans hs.1, hs.2.le⟩).trans (le_abs_self _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  have hY₂_mem : ∀ s ∈ Ico tstar t₂, Y₂ s ∈ Kbox := fun s hs => by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, hweq⟩ := hγ₂_in s ⟨ht1_le.trans hs.1, hs.2.le⟩
      have hwtgt := (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw
      rw [show (Y₂ s).1 = w by dsimp only [Y₂]; rw [← hweq, (extChartAt 𝓘(ℝ, Space m) p₀).right_inv hwtgt]]
      exact ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    · rw [mem_closedBall, dist_zero_right]
      exact ((hR₂ s ⟨ht1_le.trans hs.1, hs.2.le⟩).trans (le_abs_self _)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  have hY_init : dist (Y₁ tstar) (Y₂ tstar) ≤ 0 := by
    have heq : Y₁ tstar = Y₂ tstar := Prod.ext (by dsimp only [Y₁, Y₂]; rw [hp₀_eq]) hp_eq_tstar
    rw [heq, dist_self]
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ => hamVF p₀) (s := fun _ => Kbox)
    (fun _ _ => hLF) hY₁_cont (fun t ht => hp₁_ode t ⟨ht1_le.trans ht.1, ht.2⟩) hY₁_mem
    hY₂_cont (fun t ht => hp₂_ode t ⟨ht1_le.trans ht.1, ht.2⟩) hY₂_mem hY_init
  have ht2_in_S : t₂ ∈ S := by
    refine ⟨⟨htstar_mem_Icc.1.trans (by dsimp [t₂]; linarith), ht2_le⟩, fun s hs => ?_⟩
    by_cases hle : s ≤ tstar
    · exact htstar_eq s ⟨hs.1, hle⟩
    · have hs_mem : s ∈ Icc tstar t₂ := ⟨by linarith, hs.2⟩
      have hd0 : dist (Y₁ s) (Y₂ s) = 0 := le_antisymm (by simpa using hgron s hs_mem) dist_nonneg
      have hYeq : extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s) = extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s) :=
        congrArg Prod.fst (dist_eq_zero.mp hd0)
      obtain ⟨w₁, hw₁, hweq₁⟩ := hγ₁_in s ⟨ht1_le.trans hs_mem.1, hs_mem.2⟩
      obtain ⟨w₂, hw₂, hweq₂⟩ := hγ₂_in s ⟨ht1_le.trans hs_mem.1, hs_mem.2⟩
      have hsrc₁ : γ₁ s ∈ (extChartAt 𝓘(ℝ, Space m) p₀).source :=
        hweq₁ ▸ (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw₁)
      have hsrc₂ : γ₂ s ∈ (extChartAt 𝓘(ℝ, Space m) p₀).source :=
        hweq₂ ▸ (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw₂)
      rw [← (extChartAt 𝓘(ℝ, Space m) p₀).left_inv hsrc₁, ← (extChartAt 𝓘(ℝ, Space m) p₀).left_inv hsrc₂, hYeq]
  have hle_sup : t₂ ≤ tstar := le_csSup hSbdd ht2_in_S
  dsimp [t₂] at hle_sup
  linarith

private lemma no_equal_dist_and_fderiv [CompactSpace M]
    {x₀ : M} {u : Space m} (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {a b : M} (hab : a ≠ b)
    (heq : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b)
    (hdiff_a : DifferentiableAt ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u)
    (hdiff_b : DifferentiableAt ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u)
    (hfd_eq : fderiv ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u =
      fderiv ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u) : False := by
  let x := (extChartAt 𝓘(ℝ, Space m) x₀).symm u
  have hL_pos : 0 < dist x a := by
    by_contra! hle
    have hxa : x = a := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
    have hxb : x = b := dist_eq_zero.mp (by
      have heq' : dist x a = dist x b := heq
      rw [← heq', hxa, dist_self])
    exact hab (hxa.symm.trans hxb)
  obtain ⟨γ_a, hγa0, hγaL, hγa_iso⟩ := exists_minimizing_curve (m := m) x a
  obtain ⟨γ_b, hγb0, hγbL, hγb_iso⟩ := exists_minimizing_curve (m := m) x b
  have hv_a := initial_velocity_unique hu hL_pos hdiff_a.hasFDerivAt hγa0 hγaL hγa_iso
  have hv_b := initial_velocity_unique hu (heq ▸ hL_pos) hdiff_b.hasFDerivAt hγb0 hγbL hγb_iso
  rw [← hfd_eq] at hv_b
  have hγb_iso' : ∀ s ∈ Icc (0 : ℝ) (dist x a), ∀ t ∈ Icc (0 : ℝ) (dist x a),
      dist (γ_b s) (γ_b t) = |s - t| := by
    have heq' : dist x a = dist x b := heq
    rw [heq']; exact hγb_iso
  have hsame := minimizing_curves_eq_of_same_init_vel hu hL_pos hγa_iso hγb_iso' hγa0 hγb0 hv_a hv_b
    (dist x a) ⟨hL_pos.le, le_rfl⟩
  rw [hγaL, heq, hγbL] at hsame
  exact hab hsame

private lemma ae_dist_ne_bisector [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (_hm : 2 ≤ m) {a b : M} (hab : a ≠ b) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (m : ℝ) : Measure M), dist x a ≠ dist x b := by
  have hfin : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure (Space m)) := by
    simpa [hfin] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Space m))
  let E : Set M := {x : M | dist x a = dist x b}
  change (Measure.hausdorffMeasure (m : ℝ) : Measure M) {x : M | ¬ dist x a ≠ dist x b} = 0
  have hE_eq : {x : M | ¬ dist x a ≠ dist x b} = E := by ext x; simp [E]
  rw [hE_eq]
  -- Cover M by finitely many open balls on which extChartAt.symm is Lipschitz
  have hloc : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) (U ∩ E) = 0 := by
    intro x₀
    obtain ⟨r, hr_pos, C, _, hcb_tgt, hlip_symm⟩ := exists_lipschitzOn_extChartAt_symm (m := m) (M := M) x₀
    let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
    let B : Set (Space m) := ball u₀ r
    let U : Set M := (extChartAt 𝓘(ℝ, Space m) x₀).symm '' B
    have hB_tgt : B ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target := ball_subset_closedBall.trans hcb_tgt
    have hU_open : IsOpen U := by
      have heq : U = (extChartAt 𝓘(ℝ, Space m) x₀).source ∩ (extChartAt 𝓘(ℝ, Space m) x₀) ⁻¹' B := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(extChartAt 𝓘(ℝ, Space m) x₀).map_target (hB_tgt hw), ?_⟩
          show extChartAt 𝓘(ℝ, Space m) x₀ ((extChartAt 𝓘(ℝ, Space m) x₀).symm w) ∈ B
          rw [(extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hB_tgt hw)]
          exact hw
        · rintro ⟨hy, hyb⟩
          exact ⟨extChartAt 𝓘(ℝ, Space m) x₀ y, hyb, (extChartAt 𝓘(ℝ, Space m) x₀).left_inv hy⟩
      rw [heq]
      exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) isOpen_ball
    have hx₀U : x₀ ∈ U := ⟨u₀, mem_ball_self hr_pos,
      (extChartAt 𝓘(ℝ, Space m) x₀).left_inv (mem_extChartAt_source x₀)⟩
    let S : Set (Space m) :=
      {u ∈ B | dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b}
    have hUE_sub : U ∩ E ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' S := by
      rintro x ⟨⟨u, hu, rfl⟩, hxE⟩
      exact ⟨u, ⟨hu, hxE⟩, rfl⟩
    have hfa_lip : LipschitzOnWith C (fun u : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a) (closedBall u₀ r) := by
      have h1 : LipschitzWith 1 (fun x : M => dist x a) := LipschitzWith.dist_left a
      have h2 := h1.comp_lipschitzOnWith hlip_symm
      rw [one_mul] at h2
      exact h2
    have hfb_lip : LipschitzOnWith C (fun u : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b) (closedBall u₀ r) := by
      have h1 : LipschitzWith 1 (fun x : M => dist x b) := LipschitzWith.dist_left b
      have h2 := h1.comp_lipschitzOnWith hlip_symm
      rw [one_mul] at h2
      exact h2
    obtain ⟨ga, hga_lip, hga_eq⟩ := hfa_lip.extend_real
    obtain ⟨gb, hgb_lip, hgb_eq⟩ := hfb_lip.extend_real
    let hdiff_fn : Space m → ℝ := fun u => ga u - gb u
    have hh_lip : LipschitzWith (C + C) hdiff_fn := hga_lip.sub hgb_lip
    have hSm : MeasurableSet S := by
      have h1 : S = B ∩ {u : Space m | ga u = gb u} := by
        ext u
        constructor
        · rintro ⟨huB, heq⟩
          refine ⟨huB, ?_⟩
          have ha' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = ga u := hga_eq (ball_subset_closedBall huB)
          have hb' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b = gb u := hgb_eq (ball_subset_closedBall huB)
          change ga u = gb u
          rw [← ha', ← hb']
          exact heq
        · rintro ⟨huB, heq⟩
          refine ⟨huB, ?_⟩
          have ha' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = ga u := hga_eq (ball_subset_closedBall huB)
          have hb' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b = gb u := hgb_eq (ball_subset_closedBall huB)
          rw [ha', hb']
          exact heq
      rw [h1]
      exact isOpen_ball.measurableSet.inter (isClosed_eq hga_lip.continuous hgb_lip.continuous).measurableSet
    have hh_zero : ∀ u ∈ S, hdiff_fn u = 0 := fun u hu => by
      have ha' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = ga u := hga_eq (ball_subset_closedBall hu.1)
      have hb' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b = gb u := hgb_eq (ball_subset_closedBall hu.1)
      dsimp only [hdiff_fn]
      rw [← ha', ← hb', hu.2, sub_self]
    have hae_zero := ae_fderiv_zero_on_zero_set hSm hh_lip hh_zero
    have hS_null : (μH[(m : ℝ)] : Measure (Space m)) S = 0 := by
      have hae_not : ∀ᵐ u ∂(μH[(m : ℝ)] : Measure (Space m)), u ∉ S := by
        filter_upwards [hae_zero, hga_lip.ae_differentiableAt, hgb_lip.ae_differentiableAt]
          with u hzu hda hdb huS
        have hBnhds : B ∈ 𝓝 u := isOpen_ball.mem_nhds huS.1
        have hev_a : (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) =ᶠ[𝓝 u] ga :=
          Filter.eventually_of_mem hBnhds fun y hy => hga_eq (ball_subset_closedBall hy)
        have hev_b : (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) =ᶠ[𝓝 u] gb :=
          Filter.eventually_of_mem hBnhds fun y hy => hgb_eq (ball_subset_closedBall hy)
        have hda' : DifferentiableAt ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u :=
          hev_a.differentiableAt_iff.mpr hda
        have hdb' : DifferentiableAt ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u :=
          hev_b.differentiableAt_iff.mpr hdb
        have hfd_sub : fderiv ℝ hdiff_fn u = fderiv ℝ ga u - fderiv ℝ gb u :=
          (hda.hasFDerivAt.sub hdb.hasFDerivAt).fderiv
        have hfd_eq : fderiv ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u =
            fderiv ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u := by
          rw [hev_a.fderiv_eq, hev_b.fderiv_eq]
          exact sub_eq_zero.mp (hfd_sub.symm.trans (hzu huS).2)
        exact no_equal_dist_and_fderiv (hB_tgt huS.1) hab huS.2 hda' hdb' hfd_eq
      simpa [ae_iff] using hae_not
    have hUE_null : (Measure.hausdorffMeasure (m : ℝ) : Measure M) (U ∩ E) = 0 := by
      have hlip_S : LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x₀).symm S :=
        hlip_symm.mono (fun u hu => ball_subset_closedBall hu.1)
      have hle := (measure_mono hUE_sub).trans (hlip_S.hausdorffMeasure_image_le (Nat.cast_nonneg m))
      rw [hS_null, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    exact ⟨U, hU_open, hx₀U, hUE_null⟩
  choose U hU_open hxU hU_null using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hE_sub : E ⊆ ⋃ x ∈ t, (U x ∩ E) := fun y hy => by
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hxt, hyU, hy⟩
  have hle : (Measure.hausdorffMeasure (m : ℝ) : Measure M) E ≤
      ∑ x ∈ t, (Measure.hausdorffMeasure (m : ℝ) : Measure M) (U x ∩ E) :=
    (measure_mono hE_sub).trans (measure_biUnion_finset_le t fun x => U x ∩ E)
  simp only [hU_null, Finset.sum_const_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

end ManifoldSetup

end

end OMA.Mo437584H2

theorem OMA.solution : OMA.R_mo_437584_R1.H2 := by
  intro m M _ _ _ _ _ _ _ _ _ _ hm
  exact ⟨OMA.Mo437584H2.isFiniteMeasure_hausdorffMeasure,
    fun _ _ hab => OMA.Mo437584H2.ae_dist_ne_bisector hm hab⟩

