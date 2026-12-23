import OMAStatements.S_mo_160733

open MeasureTheory Set Filter OMA.S_mo_160733
open scoped Topology ENNReal Convolution
namespace OMA
variable {V H E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
noncomputable def pd (i : V →L[ℝ] H) : H →L[ℝ] StrongDual ℝ V :=
  LinearMap.mkContinuous
    ({ toFun := pivotDual i
       map_add' := by intro x y; ext v; simp [pivotDual]
       map_smul' := by intro r x; ext v; simp [pivotDual] } : H →ₗ[ℝ] StrongDual ℝ V)
    ‖i‖ (by
    intro h
    change ‖pivotDual i h‖ ≤ ‖i‖ * ‖h‖
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    change ‖inner ℝ h (i v)‖ ≤ _
    calc
      _ ≤ ‖h‖ * ‖i v‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖i‖ * ‖v‖) := mul_le_mul_of_nonneg_left (i.le_opNorm v) (norm_nonneg _)
      _ = _ := by ring)

instance finiteTime (T : ℝ) : IsFiniteMeasure (timeMeasure T) := by
  unfold timeMeasure
  infer_instance

abbrev TT (T : ℝ) := TestFunction (⟨Ioo 0 T, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤

noncomputable def dtest {T : ℝ} (η : TT T) : TT T where
  toFun := deriv (η : ℝ → ℝ)
  contDiff' := ContDiff.deriv' (by simpa using η.contDiff)
  hasCompactSupport' := η.hasCompactSupport.deriv
  tsupport_subset' := Subset.trans tsupport_deriv_subset η.tsupport_subset

theorem test_smul_int {T : ℝ} (η : TT T) {f : ℝ → E}
    (hf : Integrable f (timeMeasure T)) :
    Integrable (fun t => η t • f t) (timeMeasure T) := by
  obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  exact (ContinuousLinearMap.lsmul ℝ ℝ).integrable_of_bilin_of_bdd_left C
    η.continuous.aestronglyMeasurable (ae_of_all _ hC) hf

theorem wd_map {T : ℝ} {f g : ℝ → E} (L : E →L[ℝ] F)
    (hf : Integrable f (timeMeasure T)) (hg : Integrable g (timeMeasure T))
    (hw : HasWeakTimeDerivative T f g) :
    HasWeakTimeDerivative T (fun t => L (f t)) (fun t => L (g t)) := by
  intro η
  have z := congrArg L (hw η)
  have hd : Integrable (fun t => deriv (η : ℝ → ℝ) t • f t) (timeMeasure T) := test_smul_int (dtest η) hf
  rw [map_neg, ← L.integral_comp_comm (test_smul_int η hg), ← L.integral_comp_comm hd] at z
  simpa only [map_smul] using z

theorem timeEq {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) :
    (∫ t in 0..T, f t) = ∫ t, f t ∂timeMeasure T := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  rfl

theorem scalarTest {T : ℝ} (hT : 0 ≤ T) {η η' : ℝ → ℝ} (he : ∀ t, HasDerivAt η (η' t) t)
    (hc : Continuous η') : HasWeakTimeDerivative T η η' := by
  intro ζ
  have hη : Continuous η := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have hh (t : ℝ) : HasDerivAt (fun x => ζ x * η x)
      (deriv (ζ : ℝ → ℝ) t * η t + ζ t * η' t) t :=
    ((ζ.contDiff.differentiable (by simp) t).hasDerivAt).mul (he t)
  have hz (t : ℝ) (ht : t ∉ Ioo 0 T) : ζ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => ht (ζ.tsupport_subset hh))
  have hc1 : Continuous (fun t => deriv (ζ : ℝ → ℝ) t * η t) := (dtest ζ).continuous.mul hη
  have hc2 : Continuous (fun t => ζ t * η' t) := ζ.continuous.mul hc
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hh t) ((hc1.add hc2).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
    timeEq hT, timeEq hT, hz 0 (by simp), hz T (by simp), zero_mul, zero_mul, sub_self] at hf
  change (∫ t, ζ t * η' t ∂timeMeasure T) = -∫ t, deriv (ζ : ℝ → ℝ) t * η t ∂timeMeasure T
  linarith

theorem weakConst {T : ℝ} (hT : 0 ≤ T) (v : E) :
    HasWeakTimeDerivative T (fun _ => v) (fun _ => 0) := by
  intro η
  have he := scalarTest hT (η := fun _ => (1 : ℝ)) (η' := fun _ => 0)
    (fun t => hasDerivAt_const t 1) continuous_const η
  have h0 : (∫ t, deriv (η : ℝ → ℝ) t ∂timeMeasure T) = 0 := by
    simpa [smul_eq_mul, eq_comm] using he
  simp [integral_smul_const, h0]

theorem ae_weak_zero {T : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure T))
    (h : ∀ η : TT T, (∫ t, η t • f t ∂timeMeasure T) = 0) : f =ᵐ[timeMeasure T] 0 := by
  have hh := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := timeMeasure T)
    (hf.locallyIntegrable.locallyIntegrableOn (Ioo 0 T)) (fun g hcd hcs hs => h ⟨g, hcd, hcs, hs⟩)
  filter_upwards [hh, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht ht'
  exact ht ht'

theorem scalarUse {T : ℝ} (hT : 0 ≤ T) (i : V →L[ℝ] H) (a : V →L[ℝ] StrongDual ℝ V)
    (u₀ : H) (u : ℝ → V) (uH : ℝ → H)
    (h : ∀ (φ : ℝ → V) (dφ φH : ℝ → H), MemLp φ 2 (timeMeasure T) → MemLp dφ 2 (timeMeasure T) →
      HasWeakTimeDerivative T (fun t => i (φ t)) dφ → IsPivotRepresentative T i φ φH →
      inner ℝ (uH T) (φH T) - (∫ t, inner ℝ (dφ t) (i (u t)) ∂timeMeasure T) +
        (∫ t, a (u t) (φ t) ∂timeMeasure T) = inner ℝ u₀ (φH 0))
    (v : V) {η η' : ℝ → ℝ} (he : ∀ t, HasDerivAt η (η' t) t)
    (hc : Continuous η') (hη : MemLp η 2 (timeMeasure T)) (hη' : MemLp η' 2 (timeMeasure T)) :
    inner ℝ (uH T) (η T • i v) - (∫ t, η' t * inner ℝ (i (u t)) (i v) ∂timeMeasure T) +
        (∫ t, η t * a (u t) v ∂timeMeasure T) = inner ℝ u₀ (η 0 • i v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let M := ContinuousLinearMap.toSpanSingleton ℝ (i v)
  have hw := wd_map M (hη.integrable (by norm_num)) (hη'.integrable (by norm_num)) (scalarTest hT he hc)
  have hrep : IsPivotRepresentative T i (fun t => L (η t)) (fun t => η t • i v) := by
    refine ⟨(continuous_iff_continuousAt.mpr (fun t => (he t).continuousAt)).continuousOn.smul continuousOn_const, ?_⟩
    apply ae_of_all
    intro t
    change i (η t • v) = _
    simp
  have hu := h _ _ _ (L.comp_memLp' hη) (M.comp_memLp' hη') (by
    convert hw using 1
    · funext t
      change i (η t • v) = η t • i v
      simp
    · rfl) hrep
  change inner ℝ (uH T) (η T • i v) - (∫ t, inner ℝ (η' t • i v) (i (u t)) ∂timeMeasure T) +
      (∫ t, a (u t) (η t • v) ∂timeMeasure T) = _ at hu
  simpa only [real_inner_smul_left, map_smul, smul_eq_mul, real_inner_comm (i v)] using hu

theorem odeFromWeak {T : ℝ} (hT : 0 ≤ T) (i : V →L[ℝ] H) (a : V →L[ℝ] StrongDual ℝ V)
    (u₀ : H) (u : ℝ → V) (du : ℝ → StrongDual ℝ V) (uH : ℝ → H)
    (hu : MemLp u 2 (timeMeasure T)) (hdu : MemLp du 2 (timeMeasure T))
    (hw : HasWeakTimeDerivative T (fun t => pivotDual i (i (u t))) du)
    (h : ∀ (φ : ℝ → V) (dφ φH : ℝ → H), MemLp φ 2 (timeMeasure T) → MemLp dφ 2 (timeMeasure T) →
      HasWeakTimeDerivative T (fun t => i (φ t)) dφ → IsPivotRepresentative T i φ φH →
      inner ℝ (uH T) (φH T) - (∫ t, inner ℝ (dφ t) (i (u t)) ∂timeMeasure T) +
        (∫ t, a (u t) (φ t) ∂timeMeasure T) = inner ℝ u₀ (φH 0)) :
    du =ᵐ[timeMeasure T] fun t => -a (u t) := by
  have ha : Integrable (fun t => a (u t)) (timeMeasure T) := (a.comp_memLp' hu).integrable (by norm_num)
  have hd := hdu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz : (fun t => du t + a (u t)) =ᵐ[timeMeasure T] 0 := by
    apply ae_weak_zero (hd.add ha)
    intro η
    ext v
    have hm (ζ : TT T) : MemLp (ζ : ℝ → ℝ) 2 (timeMeasure T) :=
      (ζ.continuous.memLp_of_hasCompactSupport ζ.hasCompactSupport (μ := volume)).mono_measure Measure.restrict_le_self
    have htest := scalarUse hT i a u₀ u uH h v
      (fun t => (η.contDiff.differentiable (by simp) t).hasDerivAt) (dtest η).continuous (hm η) (hm (dtest η))
    have hηzero (t : ℝ) (ht : t ∉ Ioo 0 T) : η t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => ht (η.tsupport_subset hh))
    simp only [hηzero 0 (by simp), hηzero T (by simp), zero_smul, inner_zero_right] at htest
    have hw' := congrArg (fun L : StrongDual ℝ V => L v) (hw η)
    change (∫ t, η t • du t ∂timeMeasure T) v =
      (-(∫ t, deriv (η : ℝ → ℝ) t • pivotDual i (i (u t)) ∂timeMeasure T)) v at hw'
    have hj : Integrable (fun t => pivotDual i (i (u t))) (timeMeasure T) :=
      ((pd i).comp i).integrable_comp (hu.integrable (by norm_num))
    have hηj : Integrable (fun t => deriv (η : ℝ → ℝ) t • pivotDual i (i (u t))) (timeMeasure T) :=
      test_smul_int (dtest η) hj
    have h₁ := test_smul_int η hd
    have h₂ := test_smul_int η ha
    rw [neg_apply, ContinuousLinearMap.integral_apply h₁, ContinuousLinearMap.integral_apply hηj] at hw'
    simp only [smul_apply, smul_eq_mul] at hw'
    change (∫ t, η t * du t v ∂timeMeasure T) = -(∫ t, deriv (η : ℝ → ℝ) t *
      inner ℝ (i (u t)) (i v) ∂timeMeasure T) at hw'
    change (∫ t, η t • (du t + a (u t)) ∂timeMeasure T) v = 0
    simp only [smul_add]
    rw [integral_add h₁ h₂, add_apply, ContinuousLinearMap.integral_apply h₁, ContinuousLinearMap.integral_apply h₂]
    simp only [smul_apply, smul_eq_mul]
    linarith
  filter_upwards [hz] with t ht
  exact eq_neg_of_add_eq_zero_left ht

noncomputable def sh (s : ℝ) : C(ℝ, ℝ) := ⟨fun t => t - s, continuous_id.sub continuous_const⟩

theorem sh_pres (s : ℝ) : MeasurePreserving (sh s) volume volume := by
  simpa [sh, sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-s)

theorem sh_cont : Continuous sh := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.sub continuous_fst

noncomputable def shLp (f : Lp E 2 (volume : Measure ℝ)) (s : ℝ) : Lp E 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (sh s) (sh_pres s) f

theorem shLp_cont (f : Lp E 2 (volume : Measure ℝ)) : Continuous (shLp f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ContinuousAt.compMeasurePreservingLp continuousAt_const (sh_cont.continuousAt) sh_pres (by norm_num)

theorem shLp_ae {f : ℝ → E} (hf : MemLp f 2 volume) (s : ℝ) :
    (shLp (hf.toLp f) s : ℝ → E) =ᵐ[volume] fun t => f (t - s) := by
  exact (Lp.coeFn_compMeasurePreserving (hf.toLp f) (sh_pres s)).trans ((sh_pres s).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

noncomputable def intS (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] [q.HolderConjugate p]
    {s : Set ℝ} (hs : MeasurableSet s) (hm : volume s ≠ ⊤) : Lp E p (volume : Measure ℝ) →L[ℝ] E :=
  (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing (volume : Measure ℝ) q p)
    (indicatorConstLp q hs hm (1 : ℝ)))

theorem intS_apply {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] [q.HolderConjugate p]
    {s : Set ℝ} (hs : MeasurableSet s) (hm : volume s ≠ ⊤)
    (f : Lp E p (volume : Measure ℝ)) : intS E q p hs hm f = ∫ t in s, f t := by
  rw [intS, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hm) (c := (1 : ℝ))] with t ht
  simp only [ht, ContinuousLinearMap.lsmul_apply]
  by_cases h : t ∈ s <;> simp [h]

noncomputable def avgLp (κ : ℝ → ℝ) (f : Lp E 2 (volume : Measure ℝ)) : Lp E 2 (volume : Measure ℝ) :=
  ∫ s, κ s • shLp f s

theorem avgLp_ae {κ : ℝ → ℝ} (hc : Continuous κ) (hk : HasCompactSupport κ)
    {f : ℝ → E} (hf : MemLp f 2 volume) (hfi : Integrable f) :
    (avgLp κ (hf.toLp f) : ℝ → E) =ᵐ[volume]
      (convolution κ f (ContinuousLinearMap.lsmul ℝ ℝ) volume) := by
  let c := avgLp κ (hf.toLp f)
  have hki : Integrable κ := hc.integrable_of_hasCompactSupport hk
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hm
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict s) := ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hm⟩
    exact ((Lp.memLp c).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  · exact fun s _ _ => (hki.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfi).integrableOn
  intro s hs hm
  have havg : Integrable (fun r => κ r • shLp (hf.toLp f) r) :=
    ((hc.smul (shLp_cont _)).integrable_of_hasCompactSupport hk.smul_right)
  rw [← intS_apply (q := 2) hs hm.ne, avgLp, ← (intS E 2 2 hs hm.ne).integral_comp_comm havg]
  have hprod : Integrable (fun z : ℝ × ℝ => κ z.1 • f (z.2 - z.1))
      ((volume : Measure ℝ).prod volume) := by
    have h := hki.smul_prod hfi
    have h' := ((measurePreserving_prod_neg_add (volume : Measure ℝ) volume).integrable_comp h.aestronglyMeasurable).2 h
    simpa [Function.comp_def, sub_eq_neg_add] using h'
  have hprod' : Integrable (fun z : ℝ × ℝ => κ z.1 • f (z.2 - z.1))
      ((volume : Measure ℝ).prod (volume.restrict s)) :=
    hprod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  change (∫ r, intS E 2 2 hs hm.ne (κ r • shLp (hf.toLp f) r)) = ∫ t in s, ∫ r, κ r • f (t - r)
  rw [← integral_integral_swap hprod']
  apply integral_congr_ae
  apply ae_of_all
  intro r
  change intS E 2 2 hs hm.ne (κ r • shLp (hf.toLp f) r) = ∫ t in s, κ r • f (t - r)
  rw [map_smul, intS_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (shLp_ae hf r)] with t ht
  rw [ht]

noncomputable def bm (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / 2) * (1 / ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
                    linarith

theorem bm_lim : Tendsto (fun n => (bm n).rOut) atTop (𝓝 0) := by
  simpa [bm, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

theorem avgLp_lim (f : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (fun n => avgLp ((bm n).normed volume) f) atTop (𝓝 f) := by
  have hh := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure ℝ)) bm_lim
    ((shLp_cont f).comp continuous_neg) (0 : ℝ)
  have hzero : shLp f 0 = f := by
    apply Lp.ext
    simpa [shLp, sh, Function.comp_def] using Lp.coeFn_compMeasurePreserving f (sh_pres 0)
  simpa [avgLp, convolution, hzero, Function.comp_def] using hh

theorem avgPair_lim {f : ℝ → E} {g : ℝ → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfi : Integrable f) (hgi : Integrable g) (B : E →L[ℝ] F →L[ℝ] ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) (hm : volume s ≠ ⊤) :
    Tendsto (fun n => ∫ t in s, B (convolution ((bm n).normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume t)
      (convolution ((bm n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume t)) atTop
      (𝓝 (∫ t in s, B (f t) (g t))) := by
  let L := B.holderL (volume : Measure ℝ) 2 2 1
  let I := intS ℝ ⊤ 1 hs hm
  have hc : Continuous (fun z : Lp E 2 (volume : Measure ℝ) × Lp F 2 (volume : Measure ℝ) => I (L z.1 z.2)) :=
    I.continuous.comp ((L.continuous.comp continuous_fst).clm_apply continuous_snd)
  have z := hc.continuousAt.tendsto.comp ((avgLp_lim (hf.toLp f)).prodMk_nhds (avgLp_lim (hg.toLp g)))
  have eqn (x : Lp E 2 (volume : Measure ℝ)) (y : Lp F 2 (volume : Measure ℝ)) :
      I (L x y) = ∫ t in s, B (x t) (y t) := by
    change intS ℝ ⊤ 1 hs hm (L x y) = _
    rw [intS_apply, show L x y = B.holder 1 x y by exact B.holderL_apply_apply volume 2 2 1 x y]
    exact integral_congr_ae (ae_restrict_of_ae (B.coeFn_holder (r := 1) x y))
  change Tendsto (fun n => I (L (avgLp ((bm n).normed volume) (hf.toLp f))
    (avgLp ((bm n).normed volume) (hg.toLp g)))) atTop (𝓝 (I (L (hf.toLp f) (hg.toLp g)))) at z
  convert z using 1
  · funext n
    rw [eqn]
    have hk := (bm n).hasCompactSupport_normed (μ := (volume : Measure ℝ))
    have hc := (bm n).continuous_normed (μ := (volume : Measure ℝ))
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (avgLp_ae hc hk hf hfi),
      ae_restrict_of_ae (avgLp_ae hc hk hg hgi)] with t ht ht'
    rw [ht, ht']
  · congr 1
    rw [eqn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf.coeFn_toLp, ae_restrict_of_ae hg.coeFn_toLp] with t ht ht'
    rw [ht, ht']

noncomputable def cv (κ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t, κ (x - t) • f t

theorem cv_eq_conv (κ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    cv κ f x = convolution κ f (ContinuousLinearMap.lsmul ℝ ℝ) volume x :=
  (convolution_lsmul_swap (f := κ) (g := f)).symm

theorem cv_deriv {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hk : HasCompactSupport κ)
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) :
    HasDerivAt (cv κ f) (cv (deriv κ) f x) x := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hh := hk.hasFDerivAt_convolution_right L hf.locallyIntegrable hκ x
  have hh' := hh.hasDerivAt
  change HasDerivAt (cv κ f) _ x at hh'
  convert hh' using 1
  change _ = (∫ t, (ContinuousLinearMap.precompR ℝ L (f t)) (fderiv ℝ κ (x - t))) 1
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · have hc : HasCompactSupport (fderiv ℝ κ) := HasCompactSupport.fderiv ℝ hk
    exact hc.convolutionExists_right (ContinuousLinearMap.precompR ℝ L) hf.locallyIntegrable
      (hκ.continuous_fderiv (by simp)) x

theorem cv_integrand {κ : ℝ → ℝ} (hk : HasCompactSupport κ) (hc : Continuous κ)
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) : Integrable (fun t => κ (x - t) • f t) :=
  hk.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hf.locallyIntegrable hc x

theorem cv_cont {κ : ℝ → ℝ} (hk : HasCompactSupport κ) (hc : Continuous κ)
    {f : ℝ → E} (hf : Integrable f) : Continuous (cv κ f) :=
  hk.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hf.locallyIntegrable hc

noncomputable def extT (T : ℝ) (f : ℝ → E) : ℝ → E := (Ioo 0 T).indicator f

theorem ext_int {T : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure T)) : Integrable (extT T f) :=
  IntegrableOn.integrable_indicator hf measurableSet_Ioo

theorem ext_lp {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure T)) : MemLp (extT T f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo).2 hf

theorem cv_ext {T : ℝ} (κ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    cv κ (extT T f) x = ∫ t, κ (x - t) • f t ∂timeMeasure T := by
  rw [cv, timeMeasure, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases h : t ∈ Ioo 0 T <;> simp [extT, h]

theorem cv_clm {κ : ℝ → ℝ} (hk : HasCompactSupport κ) (hc : Continuous κ)
    {f : ℝ → E} (hf : Integrable f) (L : E →L[ℝ] F) (x : ℝ) :
    L (cv κ f x) = cv κ (fun t => L (f t)) x := by
  simp only [cv, ← L.integral_comp_comm (cv_integrand hk hc hf x), map_smul]

theorem cv_clm_ext {κ : ℝ → ℝ} (hk : HasCompactSupport κ) (hc : Continuous κ)
    {T : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure T)) (L : E →L[ℝ] F) (x : ℝ) :
    L (cv κ (extT T f) x) = cv κ (extT T (fun t => L (f t))) x := by
  rw [cv_clm hk hc (ext_int hf)]
  congr 1
  funext t
  by_cases h : t ∈ Ioo 0 T <;> simp [extT, h]

theorem cv_weak {T : ℝ} {f g : ℝ → E} (hw : HasWeakTimeDerivative T f g)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) κ) (hk : HasCompactSupport κ)
    {x : ℝ} (hx : tsupport (fun t => κ (x - t)) ⊆ Ioo 0 T) :
    cv (deriv κ) (extT T f) x = cv κ (extT T g) x := by
  let η : TT T :=
    ⟨fun t => κ (x - t), hκ.comp (contDiff_const.sub contDiff_id),
      hk.comp_homeomorph (Homeomorph.subLeft x), hx⟩
  have hd (t : ℝ) : deriv (η : ℝ → ℝ) t = -deriv κ (x - t) := by
    have ht := ((hκ.differentiable (by simp) (x - t)).hasDerivAt).comp t
      ((hasDerivAt_const t x).sub (hasDerivAt_id t))
    change deriv (κ ∘ fun s => x - s) t = _
    simpa only [id, zero_sub, mul_neg, mul_one] using ht.deriv
  have z := hw η
  rw [cv_ext, cv_ext]
  have hη (t : ℝ) : η t = κ (x - t) := rfl
  simpa only [hd, neg_smul, integral_neg, neg_neg, hη] using z.symm

theorem ext_eq {T : ℝ} {f g : ℝ → E} (h : f =ᵐ[timeMeasure T] g) :
    extT T f =ᵐ[volume] extT T g := by
  have h' := (ae_restrict_iff' measurableSet_Ioo).mp h
  filter_upwards [h'] with t ht
  by_cases hh : t ∈ Ioo 0 T <;> simp [extT, hh, ht]

theorem cv_ext_eq {T : ℝ} {f g : ℝ → E} (h : f =ᵐ[timeMeasure T] g) (κ : ℝ → ℝ) (x : ℝ) :
    cv κ (extT T f) x = cv κ (extT T g) x := by
  rw [cv_ext, cv_ext]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

theorem cv_at_lim {f : ℝ → E} (hf : AEStronglyMeasurable f volume) {x : ℝ} (hx : ContinuousAt f x) :
    Tendsto (fun n => cv ((bm n).normed volume) f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (by positivity)
  filter_upwards [bm_lim.eventually (gt_mem_nhds hd)] with n hn
  rw [cv_eq_conv]
  refine lt_of_le_of_lt (ContDiffBump.dist_normed_convolution_le (φ := bm n) (ε := ε / 2) hf ?_) (by linarith)
  intro y hy
  exact (hh (lt_trans (Metric.mem_ball.mp hy) hn)).le

theorem cv_rep_lim {T : ℝ} (i : V →L[ℝ] H) {u : ℝ → V} {uH : ℝ → H}
    (hu : Integrable u (timeMeasure T)) (hp : IsPivotRepresentative T i u uH)
    {x : ℝ} (hx : x ∈ Ioo 0 T) :
    Tendsto (fun n => i (cv ((bm n).normed volume) (extT T u) x)) atTop (𝓝 (uH x)) := by
  have he : (extT T uH) =ᶠ[𝓝 x] uH := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    simp [extT, ht]
  have hc : ContinuousAt uH x := (hp.1.mono (fun _ h => ⟨h.1.le, h.2.le⟩) x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hc' : ContinuousAt (extT T uH) x := hc.congr he.symm
  have hm : AEStronglyMeasurable (extT T uH) volume :=
    (ext_int (i.integrable_comp hu)).aestronglyMeasurable.congr (ext_eq hp.2)
  have ht := cv_at_lim hm hc'
  rw [show extT T uH x = uH x by simp [extT, hx]] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [cv_clm_ext (bm n).hasCompactSupport_normed (bm n).continuous_normed hu i, cv_ext_eq hp.2]

noncomputable def ev (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
  (NormedSpace.inclusionInDoubleDual ℝ V).flip

theorem ev_apply (f : StrongDual ℝ V) (v : V) : ev V f v = f v := rfl

theorem pairInt {μ : Measure ℝ} {f : ℝ → StrongDual ℝ V} {g : ℝ → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun t => f t (g t)) μ :=
  memLp_one_iff_integrable.mp ((ev V).memLp_of_bilin 1 hf hg)

theorem bm_support {n : ℕ} {t T : ℝ} (h0 : (bm n).rOut < t) (hT : (bm n).rOut < T - t) :
    tsupport (fun s => (bm n).normed volume (t - s)) ⊆ Ioo 0 T := by
  have hs : Function.support (fun s => (bm n).normed volume (t - s)) ⊆ Icc (t - (bm n).rOut) (t + (bm n).rOut) := by
    intro s hs
    have hx : t - s ∈ tsupport ((bm n).normed volume) := subset_tsupport _ hs
    rw [(bm n).tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact (closure_minimal hs isClosed_Icc).trans (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)

set_option maxHeartbeats 3000000 in
theorem localIBP {T : ℝ} (i : V →L[ℝ] H) {u v : ℝ → V} {du dv : ℝ → StrongDual ℝ V} {uH vH : ℝ → H}
    (hu : MemLp u 2 (timeMeasure T)) (hv : MemLp v 2 (timeMeasure T))
    (hdu : MemLp du 2 (timeMeasure T)) (hdv : MemLp dv 2 (timeMeasure T))
    (wu : HasWeakTimeDerivative T (fun t => pivotDual i (i (u t))) du)
    (wv : HasWeakTimeDerivative T (fun t => pivotDual i (i (v t))) dv)
    (ru : IsPivotRepresentative T i u uH) (rv : IsPivotRepresentative T i v vH)
    {x y : ℝ} (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 T) (hxy : x ≤ y) :
    (∫ t in x..y, extT T du t (extT T v t)) + (∫ t in x..y, extT T dv t (extT T u t)) =
      inner ℝ (uH y) (vH y) - inner ℝ (uH x) (vH x) := by
  have hiu := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hiv := hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hiD := ext_int (hdu.integrable (by norm_num))
  have hiE := ext_int (hdv.integrable (by norm_num))
  let κ (n : ℕ) := (bm n).normed (volume : Measure ℝ)
  let U (n : ℕ) := cv (κ n) (extT T u)
  let W (n : ℕ) := cv (κ n) (extT T v)
  let D (n : ℕ) := cv (κ n) (extT T du)
  let G (n : ℕ) := cv (κ n) (extT T dv)
  let p := (pd i).comp i
  have hsm : ∀ᶠ n in atTop, (bm n).rOut < min x (T - y) :=
    bm_lim.eventually (gt_mem_nhds (lt_min hx.1 (sub_pos.mpr hy.2)))
  have heq : (fun n => (∫ t in x..y, D n t (W n t)) + (∫ t in x..y, G n t (U n t))) =ᶠ[atTop]
      (fun n => inner ℝ (i (U n y)) (i (W n y)) - inner ℝ (i (U n x)) (i (W n x))) := by
    filter_upwards [hsm] with n hn
    have hc := (bm n).continuous_normed (μ := (volume : Measure ℝ))
    have hk := (bm n).hasCompactSupport_normed (μ := (volume : Measure ℝ))
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (κ n) := (bm n).contDiff_normed
    have hc' : Continuous (deriv (κ n)) := hs.continuous_deriv (by simp)
    have hl (t : ℝ) (ht : t ∈ uIcc x y) := by
      have ht' : t ∈ Icc x y := by simpa [uIcc_of_le hxy] using ht
      exact bm_support (lt_of_lt_of_le (lt_of_lt_of_le hn (min_le_left _ _)) ht'.1)
        (lt_of_lt_of_le (lt_of_lt_of_le hn (min_le_right _ _)) (sub_le_sub_left ht'.2 _))
    have hder (t : ℝ) (ht : t ∈ uIcc x y) :
        HasDerivAt (fun s => inner ℝ (i (U n s)) (i (W n s)))
          (D n t (W n t) + G n t (U n t)) t := by
      have h₁ := p.hasFDerivAt.comp_hasDerivAt t (cv_deriv (hs.of_le (by simp) : ContDiff ℝ 1 (κ n)) hk (ext_int hiu) t)
      have h₂ := cv_deriv (hs.of_le (by simp) : ContDiff ℝ 1 (κ n)) hk (ext_int hiv) t
      have h := h₁.clm_apply h₂
      change HasDerivAt (fun s => inner ℝ (i (U n s)) (i (W n s)))
        (p (cv (deriv (κ n)) (extT T u) t) (W n t) + p (U n t) (cv (deriv (κ n)) (extT T v) t)) t at h
      have hsym (a b : V) : p a b = p b a := real_inner_comm _ _
      have eu : p (cv (deriv (κ n)) (extT T u) t) = D n t :=
        (cv_clm_ext hk.deriv hc' hiu p t).trans (cv_weak wu hs hk (hl t ht))
      have ev' : p (cv (deriv (κ n)) (extT T v) t) = G n t :=
        (cv_clm_ext hk.deriv hc' hiv p t).trans (cv_weak wv hs hk (hl t ht))
      rw [hsym (U n t), eu, ev'] at h
      exact h
    have h₁ : Continuous (fun t => D n t (W n t)) := (cv_cont hk hc hiD).clm_apply (cv_cont hk hc (ext_int hiv))
    have h₂ : Continuous (fun t => G n t (U n t)) := (cv_cont hk hc hiE).clm_apply (cv_cont hk hc (ext_int hiu))
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((h₁.add h₂).intervalIntegrable x y)
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable x y) (h₂.intervalIntegrable x y)] at z
    exact z
  have hm : volume (Ioc x y) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hleft₁ : Tendsto (fun n => ∫ t in x..y, D n t (W n t)) atTop
      (𝓝 (∫ t in x..y, extT T du t (extT T v t))) := by
    simp only [intervalIntegral.integral_of_le hxy]
    simpa only [D, W, κ, cv_eq_conv, ev_apply] using
      avgPair_lim (ext_lp hdu) (ext_lp hv) hiD (ext_int hiv) (ev V) measurableSet_Ioc hm
  have hleft₂ : Tendsto (fun n => ∫ t in x..y, G n t (U n t)) atTop
      (𝓝 (∫ t in x..y, extT T dv t (extT T u t))) := by
    simp only [intervalIntegral.integral_of_le hxy]
    simpa only [G, U, κ, cv_eq_conv, ev_apply] using
      avgPair_lim (ext_lp hdv) (ext_lp hu) hiE (ext_int hiu) (ev V) measurableSet_Ioc hm
  have hcon : Continuous (fun z : H × H => inner ℝ z.1 z.2) :=
    ((innerSL ℝ).continuous.comp continuous_fst).clm_apply continuous_snd
  have hp (t : ℝ) (ht : t ∈ Ioo 0 T) : Tendsto (fun n => inner ℝ (i (U n t)) (i (W n t))) atTop
      (𝓝 (inner ℝ (uH t) (vH t))) :=
    (hcon.tendsto _).comp ((cv_rep_lim i hiu ru ht).prodMk_nhds (cv_rep_lim i hiv rv ht))
  exact tendsto_nhds_unique_of_eventuallyEq (hleft₁.add hleft₂) ((hp y hy).sub (hp x hx)) heq

set_option maxHeartbeats 1500000 in
theorem pivotIBP {T : ℝ} (hT : 0 < T) (i : V →L[ℝ] H) {u v : ℝ → V} {du dv : ℝ → StrongDual ℝ V} {uH vH : ℝ → H}
    (hu : MemLp u 2 (timeMeasure T)) (hv : MemLp v 2 (timeMeasure T))
    (hdu : MemLp du 2 (timeMeasure T)) (hdv : MemLp dv 2 (timeMeasure T))
    (wu : HasWeakTimeDerivative T (fun t => pivotDual i (i (u t))) du)
    (wv : HasWeakTimeDerivative T (fun t => pivotDual i (i (v t))) dv)
    (ru : IsPivotRepresentative T i u uH) (rv : IsPivotRepresentative T i v vH) :
    inner ℝ (uH T) (vH T) - inner ℝ (uH 0) (vH 0) =
      (∫ t, du t (v t) ∂timeMeasure T) + (∫ t, dv t (u t) ∂timeMeasure T) := by
  let f (t : ℝ) := extT T du t (extT T v t)
  let g (t : ℝ) := extT T dv t (extT T u t)
  have hf : Integrable f := pairInt (ext_lp hdu) (ext_lp hv)
  have hg : Integrable g := pairInt (ext_lp hdv) (ext_lp hu)
  let h (t : ℝ) := inner ℝ (uH t) (vH t)
  let A (t : ℝ) := ∫ s in 0..t, f s + g s
  have hA : Continuous A := (hf.add hg).continuous_primitive 0
  have hh : ContinuousOn h (Icc 0 T) := ((innerSL ℝ).continuous.comp_continuousOn ru.1).clm_apply rv.1
  have chain (x y : ℝ) (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 T) (hxy : x ≤ y) :
      h x - A x = h y - A y := by
    have hl := localIBP i hu hv hdu hdv wu wv ru rv hx hy hxy
    have hfg : Integrable (fun t => f t + g t) := hf.add hg
    have ha : IntervalIntegrable (fun t => f t + g t) volume 0 x := hfg.intervalIntegrable
    have hb : IntervalIntegrable (fun t => f t + g t) volume x y := hfg.intervalIntegrable
    have he := intervalIntegral.integral_add_adjacent_intervals ha hb
    rw [intervalIntegral.integral_add (hf.intervalIntegrable (a := x) (b := y)) hg.intervalIntegrable] at he
    change A x + ((∫ s in x..y, f s) + (∫ s in x..y, g s)) = A y at he
    change (∫ s in x..y, f s) + (∫ s in x..y, g s) = h y - h x at hl
    linarith
  let m : ℝ := T / 2
  have hm : m ∈ Ioo 0 T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have eq : EqOn (fun t => h t - A t) (fun _ => h m - A m) (Ioo 0 T) := by
    intro t ht
    rcases le_total t m with hh | hh
    · exact chain t m ht hm hh
    · exact (chain m t hm ht hh).symm
  have eq' := eq.of_subset_closure (hh.sub hA.continuousOn) continuousOn_const
    (fun _ ht => ⟨ht.1.le, ht.2.le⟩) (by rw [closure_Ioo hT.ne])
  have e := (eq' (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)).trans
    (eq' (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)).symm
  change h T - A T = h 0 - A 0 at e
  have hz : A 0 = 0 := intervalIntegral.integral_same
  have hint : A T = (∫ t, du t (v t) ∂timeMeasure T) + (∫ t, dv t (u t) ∂timeMeasure T) := by
    unfold A
    rw [timeEq hT.le, ← integral_add (pairInt hdu hv) (pairInt hdv hu)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo : MeasurableSet (Ioo 0 T))] with t ht
    simp [f, g, extT, ht]
  change h T - h 0 = _
  linarith
end OMA

open OMA
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_160733.main := by
  intro V H _ _ _ _ _ _ T hT i hi hd hr a u₀ u du uH hu hdu hweak hrep
  constructor
  · intro h φ dφ φH hφ hdφ hw hp
    exact h φ (fun t => pd i (dφ t)) φH hφ ((pd i).comp_memLp' hdφ)
      (wd_map (pd i) (by exact ((i.comp_memLp' hφ).integrable (by norm_num))) (hdφ.integrable (by norm_num)) hw) hp
  · intro h
    have hode := odeFromWeak hT.le i a u₀ u du uH hu hdu hweak h
    have canc (v : ℝ → V) : (∫ t, du t (v t) ∂timeMeasure T) = -(∫ t, a (u t) (v t) ∂timeMeasure T) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hode] with t ht
      rw [ht, neg_apply]
    have hinit : uH 0 = u₀ := by
      have hv (v : V) : inner ℝ (uH 0) (i v) = inner ℝ u₀ (i v) := by
        have z := h (fun _ => v) (fun _ => 0) (fun _ => i v) (memLp_const v) (memLp_const 0)
          (weakConst hT.le (i v)) ⟨continuousOn_const, EventuallyEq.rfl⟩
        have q := pivotIBP hT i hu (memLp_const v) hdu (memLp_const 0) hweak
          (weakConst hT.le (pivotDual i (i v))) hrep ⟨continuousOn_const, EventuallyEq.rfl⟩
        simp only [inner_zero_left, integral_zero, sub_zero] at z
        simp only [zero_apply, integral_zero, add_zero, canc] at q
        linarith
      have e : (fun w => inner ℝ (uH 0) w) = fun w => inner ℝ u₀ w :=
        Continuous.ext_on hd (innerSL ℝ (uH 0)).continuous (innerSL ℝ u₀).continuous (by
          rintro _ ⟨v, rfl⟩
          exact hv v)
      have hz := congrFun e (uH 0 - u₀)
      have hn : inner ℝ (uH 0 - u₀) (uH 0 - u₀) = 0 := by
        rw [inner_sub_left, hz, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)
    intro φ dφ φH hφ hdφ hw hp
    have z := pivotIBP hT i hu hφ hdu hdφ hweak hw hrep hp
    rw [hinit, canc] at z
    linarith
