import OMAStatements.S_mo_410472

/-
Crux. Let G be the complex affine group, H = L²(ℂ, volume), and v the
L² class of z ↦ exp(-‖z - 1‖² / 2). For every group homomorphism
ρ : G →* (H ≃ₗᵢ[ℂ] H) such that for every g = (a, b) in G and f in H,
  (ρ(g)f)(z) = ‖a‖ exp(I Re(bz)) f(az) for almost every z,
and for all X = (u, b), Y = (s, d) in the tangent space at (1, 0),
let D(X) and D(Y) be the orbit derivatives in those directions with
their complex orthogonal projections onto ℂv subtracted. Then
  Im ⟪D(X), D(Y)⟫ = (‖v‖² / 2) * (Re(b*s) - Re(d*u)).
-/

noncomputable section


open scoped Manifold ContDiff InnerProductSpace ENNReal
open MeasureTheory MeasureTheory.Measure Topology Filter
open OMA.S_mo_410472

namespace AffineCounterexample

universe uModel uGroup uHilbert

structure Affine : Type uGroup where
  a : ℂˣ
  b : ℂ
  deriving Inhabited

private lemma Affine.ext' {g h : Affine} (ha : g.a = h.a) (hb : g.b = h.b) : g = h := by
  cases g
  cases h
  cases ha
  cases hb
  rfl

instance : Group Affine where
  one := ⟨1, 0⟩
  mul g h := ⟨g.a * h.a, g.b + (g.a : ℂ) * h.b⟩
  inv g := ⟨g.a⁻¹, -(↑g.a⁻¹ * g.b)⟩
  mul_assoc g h k := Affine.ext' (mul_assoc _ _ _) (by
    change g.b + (g.a : ℂ) * h.b + (↑(g.a * h.a) : ℂ) * k.b =
      g.b + (g.a : ℂ) * (h.b + (h.a : ℂ) * k.b)
    rw [Units.val_mul]
    ring)
  one_mul g := Affine.ext' (one_mul _) (by change 0 + (1 : ℂ) * g.b = g.b; simp)
  mul_one g := Affine.ext' (mul_one _) (by change g.b + (g.a : ℂ) * 0 = g.b; simp)
  inv_mul_cancel g := Affine.ext' (inv_mul_cancel _) (by
    change -(↑g.a⁻¹ * g.b) + ↑g.a⁻¹ * g.b = 0
    simp)

private def coords : Affine ≃ ℂˣ × ℂ where
  toFun g := (g.a, g.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance : TopologicalSpace Affine := TopologicalSpace.induced coords inferInstance

private def coordsHomeomorph : Affine ≃ₜ ℂˣ × ℂ :=
  coords.toHomeomorphOfIsInducing ⟨rfl⟩

private def chart (g : Affine) : ℂ × ℂ := (g.a, g.b)

private lemma open_chart : IsOpenEmbedding chart :=
  (Units.isOpenEmbedding_val.prodMap IsOpenEmbedding.id).comp
    coordsHomeomorph.isOpenEmbedding

instance : T2Space Affine := open_chart.isEmbedding.t2Space
instance : SecondCountableTopology Affine := open_chart.isEmbedding.secondCountableTopology
instance : ChartedSpace (ℂ × ℂ) Affine := open_chart.singletonChartedSpace
instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ Affine := open_chart.isManifold_singleton
instance : ConnectedSpace Affine :=
  coordsHomeomorph.symm.surjective.connectedSpace coordsHomeomorph.symm.continuous
instance : LocallyPathConnectedSpace Affine := open_chart.locallyPathConnectedSpace

private lemma smooth_chart : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ chart :=
  contMDiff_isOpenEmbedding open_chart

instance : LieGroup 𝓘(ℝ, ℂ × ℂ) ∞ Affine where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding open_chart
    have hs : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ × ℂ))
        𝓘(ℝ, (ℂ × ℂ) × (ℂ × ℂ)) ∞
        (fun p : Affine × Affine => (chart p.1, chart p.2)) :=
      (smooth_chart.comp contMDiff_fst).prodMk_space (smooth_chart.comp contMDiff_snd)
    have ht : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) =>
        (p.1.1 * p.2.1, p.1.2 + p.1.1 * p.2.2)) := by fun_prop
    exact ht.contMDiff.comp hs
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding open_chart
    intro g
    have hi : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Ring.inverse p.1) (chart g) :=
      (contDiffAt_ringInverse ℝ g.a).comp (chart g) contDiffAt_fst
    have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
        (Ring.inverse p.1, -(Ring.inverse p.1 * p.2))) (chart g) :=
      hi.prodMk (hi.mul contDiffAt_snd).neg
    have he : chart ∘ (fun g : Affine => g⁻¹) =
        (fun p : ℂ × ℂ => (Ring.inverse p.1, -(Ring.inverse p.1 * p.2))) ∘ chart := by
      funext x
      change ((↑x.a⁻¹ : ℂ), -(↑x.a⁻¹ * x.b)) =
        (Ring.inverse (x.a : ℂ), -(Ring.inverse (x.a : ℂ) * x.b))
      rw [Ring.inverse_unit]
    rw [he]
    exact hs.contMDiffAt.comp g (smooth_chart g)

private lemma notSimplyConnectedAffine : ¬ SimplyConnectedSpace Affine := by
  intro h
  let p : ℂ → { z : ℂ // z ≠ 0 } := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let cov : IsCoveringMap p := Complex.isCoveringMap_exp
  let f : C(Affine, { z : ℂ // z ≠ 0 }) :=
    ⟨fun g => ⟨g.a, g.a.ne_zero⟩, (smooth_chart.continuous.fst).subtype_mk _⟩
  let e : C(ℂ, Affine) :=
    ⟨fun z => ⟨Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z), 0⟩,
      open_chart.isEmbedding.continuous_iff.mpr (Complex.continuous_exp.prodMk continuous_const)⟩
  obtain ⟨F, hF, _⟩ := cov.existsUnique_continuousMap_lifts f (e 0) 0 rfl
  obtain ⟨L, _, hL⟩ := cov.existsUnique_continuousMap_lifts
    (⟨p, cov.continuous⟩ : C(ℂ, { z : ℂ // z ≠ 0 })) 0 0 rfl
  have hFe : F.comp e = L := hL _ ⟨hF.1, funext fun z => congrFun hF.2 (e z)⟩
  have hid : ContinuousMap.id ℂ = L := hL _ ⟨rfl, rfl⟩
  have hinj : Function.Injective e := fun x y hxy => by
    have hh : F.comp e = ContinuousMap.id ℂ := hFe.trans hid.symm
    exact (congrArg (fun k : C(ℂ, ℂ) => k x) hh).symm.trans
      ((congrArg F hxy).trans (congrArg (fun k : C(ℂ, ℂ) => k y) hh))
  have hperiod : e (2 * Real.pi * Complex.I) = e 0 := by
    refine Affine.ext' ?_ (by rfl)
    apply Units.ext
    change Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0
    simp [Complex.exp_two_pi_mul_I]
  have hz := hinj hperiod
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero) hz

private abbrev Hilbert := Lp ℂ 2 (volume : Measure ℂ)

private def weight (g : Affine) (z : ℂ) : ℂ :=
  ‖(g.a : ℂ)‖ * Complex.exp (↑(g.b * z).re * Complex.I)

private def transformed (g : Affine) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  weight g z * f ((g.a : ℂ) * z)

private lemma map_dilation (a : ℂ) (ha : a ≠ 0) :
    Measure.map (a * ·) volume =
      ENNReal.ofReal ((‖a‖ ^ 2)⁻¹) • (volume : Measure ℂ) := by
  let c : ℂ := a / (‖a‖ : ℂ)
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hc : ‖c‖ = 1 := by simp [c, norm_div, hn]
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { (Units.mk0 c (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))).mulLeftLinearEquiv ℝ ℂ with
      norm_map' := fun z => by change ‖c * z‖ = ‖z‖; simp [norm_mul, hc] }
  have he : (a * ·) = (‖a‖ • ·) ∘ rot := by
    funext z
    change a * z = (‖a‖ : ℂ) * (a / (‖a‖ : ℂ) * z)
    field_simp [Complex.ofReal_ne_zero.mpr hn]
  rw [he, ← Measure.map_map (measurable_const_smul ‖a‖) rot.continuous.measurable,
    rot.measurePreserving.map_eq, Measure.map_addHaar_smul volume hn]
  rw [Complex.finrank_real_complex, abs_of_nonneg (by positivity)]

private lemma qmp_dilation (a : ℂ) (ha : a ≠ 0) :
    QuasiMeasurePreserving (a * ·) (volume : Measure ℂ) volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [map_dilation a ha]
  exact Measure.smul_absolutelyContinuous

private lemma norm_weight (g : Affine) (z : ℂ) : ‖weight g z‖ = ‖(g.a : ℂ)‖ := by
  simp [weight, norm_mul, Complex.norm_exp, Complex.mul_re]

private lemma memLp_transformed (g : Affine) (f : Hilbert) :
    MemLp (transformed g f) 2 volume := by
  have hm := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (qmp_dilation _ g.a.ne_zero)
  have hd : Integrable (fun z : ℂ => ‖f z‖ ^ 2)
      (Measure.map ((g.a : ℂ) * ·) volume) := by
    rw [map_dilation _ g.a.ne_zero, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr
      (inv_pos.mpr (pow_pos (norm_pos_iff.mpr g.a.ne_zero) _))) ENNReal.ofReal_ne_top]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hc := hd.comp_aemeasurable ((qmp_dilation _ g.a.ne_zero).measurable.aemeasurable)
  have hm' : AEStronglyMeasurable (transformed g f) volume :=
    (show Continuous (weight g) by unfold weight; fun_prop).aestronglyMeasurable.mul hm
  rw [memLp_two_iff_integrable_sq_norm hm']
  simpa only [transformed, norm_mul, norm_weight, mul_pow, Function.comp_def, smul_eq_mul]
    using hc.const_mul (‖(g.a : ℂ)‖ ^ 2)

private def act (g : Affine) (f : Hilbert) : Hilbert :=
  (memLp_transformed g f).toLp (transformed g f)

private lemma coe_act (g : Affine) (f : Hilbert) :
    (act g f : ℂ → ℂ) =ᵐ[volume] transformed g f :=
  (memLp_transformed g f).coeFn_toLp

private lemma act_one (f : Hilbert) : act 1 f = f := by
  apply Lp.ext
  exact (coe_act 1 f).trans (Filter.Eventually.of_forall (fun z => by
    simp [transformed, weight, show (1 : Affine).a = 1 from rfl,
      show (1 : Affine).b = 0 from rfl]))

private lemma act_mul (g h : Affine) (f : Hilbert) : act (g * h) f = act g (act h f) := by
  apply Lp.ext
  filter_upwards [coe_act (g * h) f, coe_act g (act h f),
    (qmp_dilation _ g.a.ne_zero).ae (coe_act h f)] with z hgh hg hh
  change act h f ((g.a : ℂ) * z) = transformed h f ((g.a : ℂ) * z) at hh
  rw [hgh, hg]
  simp only [transformed, hh, weight]
  change ‖(g.a : ℂ) * (h.a : ℂ)‖ *
      Complex.exp (↑((g.b + (g.a : ℂ) * h.b) * z).re * Complex.I) *
        f ((g.a : ℂ) * (h.a : ℂ) * z) =
    (‖(g.a : ℂ)‖ : ℂ) * Complex.exp (↑(g.b * z).re * Complex.I) *
      ((‖(h.a : ℂ)‖ : ℂ) * Complex.exp (↑(h.b * ((g.a : ℂ) * z)).re * Complex.I) *
        f ((h.a : ℂ) * ((g.a : ℂ) * z)))
  rw [norm_mul, Complex.ofReal_mul, add_mul, Complex.add_re, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_assoc (g.a : ℂ) (h.a : ℂ), mul_left_comm (g.a : ℂ) (h.a : ℂ)]
  ring

private lemma lp_norm_sq (f : Hilbert) : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [inner_self_eq_norm_sq_to_K]
  change ((↑‖f z‖ : ℂ) ^ 2).re = _
  simp [sq, Complex.mul_re]

private lemma norm_act (g : Affine) (f : Hilbert) : ‖act g f‖ = ‖f‖ := by
  have ha : ‖(g.a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr g.a.ne_zero
  have hs : ‖act g f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_norm_sq, lp_norm_sq]
    calc
      (∫ z, ‖act g f z‖ ^ 2) = ∫ z, ‖(g.a : ℂ)‖ ^ 2 * ‖f ((g.a : ℂ) * z)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [coe_act g f] with z hz
        rw [hz, transformed, norm_mul, norm_weight, mul_pow]
      _ = ‖(g.a : ℂ)‖ ^ 2 * ∫ z, ‖f z‖ ^ 2 ∂(Measure.map ((g.a : ℂ) * ·) volume) := by
        rw [integral_const_mul, integral_map (by fun_prop)]
        exact ((Lp.stronglyMeasurable f).norm.pow 2).aestronglyMeasurable
      _ = _ := by
        rw [map_dilation _ g.a.ne_zero, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private def linearAct (g : Affine) : Hilbert →ₗ[ℂ] Hilbert where
  toFun := act g
  map_add' f h := by
    apply Lp.ext
    filter_upwards [coe_act g (f + h), coe_act g f, coe_act g h,
      Lp.coeFn_add (act g f) (act g h), (qmp_dilation _ g.a.ne_zero).ae (Lp.coeFn_add f h)]
      with z h1 h2 h3 h4 h5
    change (f + h) ((g.a : ℂ) * z) = _ at h5
    simp only [h1, h4, Pi.add_apply, h2, h3, transformed, h5, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coe_act g (c • f), coe_act g f,
      Lp.coeFn_smul c (act g f), (qmp_dilation _ g.a.ne_zero).ae (Lp.coeFn_smul c f)]
      with z h1 h2 h3 h4
    change (c • f) ((g.a : ℂ) * z) = _ at h4
    simp only [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, transformed, h4, smul_eq_mul]
    ring

private def isoAct (g : Affine) : Hilbert ≃ₗᵢ[ℂ] Hilbert :=
  { toLinearEquiv :=
      { linearAct g with
        invFun := act g⁻¹
        left_inv := fun f => by
          change act g⁻¹ (act g f) = f
          rw [← act_mul, inv_mul_cancel, act_one]
        right_inv := fun f => by
          change act g (act g⁻¹ f) = f
          rw [← act_mul, mul_inv_cancel, act_one] }
    norm_map' := norm_act g }

private def representation : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) where
  toFun := isoAct
  map_one' := LinearIsometryEquiv.ext act_one
  map_mul' g h := LinearIsometryEquiv.ext (act_mul g h)

private lemma affineRepresentation :
    ∃ ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert),
      ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f :=
  ⟨representation, coe_act⟩

private def gaussian (z : ℂ) : ℂ := Real.exp (-‖z - 1‖ ^ 2 / 2)

private lemma gaussian_memLp : MemLp gaussian 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by unfold gaussian; fun_prop)]
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := 1) (by norm_num) 0 0
  have hr : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
    convert hg.re using 1
    ext z
    simp [Complex.exp_re, sq, Complex.mul_re, Complex.mul_im]
  have ht := (measurePreserving_add_right volume (-1 : ℂ)).integrable_comp_of_integrable hr
  convert ht using 1
  ext z
  change ‖(Real.exp (-‖z - 1‖ ^ 2 / 2) : ℂ)‖ ^ 2 = Real.exp (-‖z + -1‖ ^ 2)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1 <;> simp [sub_eq_add_neg] <;> ring

private def v : Hilbert := gaussian_memLp.toLp gaussian

private lemma v_ne_zero : v ≠ 0 := by
  intro h
  have hg : gaussian =ᵐ[volume] (0 : ℂ → ℂ) :=
    gaussian_memLp.coeFn_toLp.symm.trans (show (v : ℂ → ℂ) =ᵐ[volume] 0 by
      rw [h]
      exact Lp.coeFn_zero ℂ 2 volume)
  have he := (Continuous.ae_eq_iff_eq (μ := (volume : Measure ℂ))
    (by unfold gaussian; fun_prop) continuous_const).mp hg
  have hz := congrFun he 1
  have hz' : gaussian 1 = (0 : ℂ) := hz
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne' hz'

private lemma notSimplyConnectedQuotientBot :
    ¬ SimplyConnectedSpace (Affine ⧸ (⊥ : Subgroup Affine)) := by
  intro h
  let e : Affine ⧸ (⊥ : Subgroup Affine) ≃ₜ Affine :=
    { QuotientGroup.quotientBot.toEquiv with
      continuous_toFun := by
        apply (QuotientGroup.isQuotientMap_mk (⊥ : Subgroup Affine)).continuous_iff.mpr
        exact continuous_id
      continuous_invFun := QuotientGroup.continuous_mk }
  exact notSimplyConnectedAffine e.symm.toHomotopyEquiv.simplyConnectedSpace

private lemma infinite : ¬ FiniteDimensional ℂ Hilbert := by
  intro h
  let B (n : ℕ) : Set ℂ := Metric.ball (n : ℂ) (1 / 3)
  have hBm (n : ℕ) : MeasurableSet (B n) := Metric.isOpen_ball.measurableSet
  have hBf (n : ℕ) : volume (B n) ≠ (⊤ : ℝ≥0∞) := Metric.isBounded_ball.measure_lt_top.ne
  have hBp (n : ℕ) : volume (B n) ≠ 0 := (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  let w (n : ℕ) : Hilbert := indicatorConstLp 2 (hBm n) (hBf n) (1 : ℂ)
  have hwn (n : ℕ) : w n ≠ 0 := by
    have hp : 0 < ‖w n‖ := by
      rw [show w n = indicatorConstLp 2 (hBm n) (hBf n) (1 : ℂ) by rfl,
        norm_indicatorConstLp' two_ne_zero (hBp n), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hBp n) (hBf n)) _
    exact norm_pos_iff.mp hp
  have hd {n m : ℕ} (hnm : n ≠ m) : Disjoint (B n) (B m) := by
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (n : ℝ) ≤ m by exact_mod_cast hlt.le))]
      have ht : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (m : ℝ) ≤ n by exact_mod_cast hgt.le))]
      have ht : (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
      linarith
  have hw (n : ℕ) : (w n : ℂ → ℂ) =ᵐ[volume] (B n).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hli : LinearIndependent ℂ w := linearIndependent_of_ne_zero_of_inner_eq_zero hwn
    (fun n m hnm => by
      change ⟪w n, w m⟫_ℂ = 0
      rw [L2.inner_def]
      suffices ht : (fun z => ⟪w n z, w m z⟫_ℂ) =ᵐ[volume] (0 : ℂ → ℂ) by
        simpa only [integral_congr_ae ht, Pi.zero_apply, integral_zero]
      filter_upwards [hw n, hw m] with z hn hm
      by_cases hz : z ∈ B n
      · rw [hm, Set.indicator_of_notMem (fun hm' => Set.disjoint_left.mp (hd hnm) hz hm'),
          inner_zero_right, Pi.zero_apply]
      · rw [hn, Set.indicator_of_notMem hz, inner_zero_left, Pi.zero_apply])
  exact @not_finite ℕ inferInstance hli.finite

private def phase (b z : ℂ) : ℂ := Complex.exp (↑(b * z).re * Complex.I)

private lemma norm_phase (b z : ℂ) : ‖phase b z‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private lemma phase_neg (b z : ℂ) : star (phase (-b) z) = phase b z := by
  simp [phase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  ring

private lemma real_fourier_unique (F : ℂ → ℝ) (hF : Integrable F)
    (h : ∀ b, ∫ z, phase b z * (F z : ℂ) = 0) :
    F =ᵐ[volume] 0 := by
  let P (z : ℂ) := max (F z) 0
  let N (z : ℂ) := max (-F z) 0
  let μ : Measure ℂ := volume
  have hP : Integrable P μ := hF.pos_part
  have hN : Integrable N μ := hF.neg_part
  have hP0 (z : ℂ) : 0 ≤ P z := le_max_right _ _
  have hN0 (z : ℂ) : 0 ≤ N z := le_max_right _ _
  let p (z : ℂ) := ENNReal.ofReal (P z)
  let n (z : ℂ) := ENNReal.ofReal (N z)
  have hpm : AEMeasurable p μ := hP.aemeasurable.ennreal_ofReal
  have hnm : AEMeasurable n μ := hN.aemeasurable.ennreal_ofReal
  letI : IsFiniteMeasure (μ.withDensity p) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hP.aestronglyMeasurable
      (Eventually.of_forall hP0)).mpr hP)
  letI : IsFiniteMeasure (μ.withDensity n) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hN.aestronglyMeasurable
      (Eventually.of_forall hN0)).mpr hN)
  have hm : μ.withDensity p = μ.withDensity n := by
    apply Measure.ext_of_charFun
    funext t
    simp only [charFun_apply]
    have he (z : ℂ) : Complex.exp (↑⟪z, t⟫_ℝ * Complex.I) = phase (star t) z := by
      simp [phase, Complex.inner, Complex.star_def, Complex.mul_re, mul_comm]
    simp_rw [he]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hpm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hnm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [p, n, ENNReal.toReal_ofReal, hP0, hN0, Complex.real_smul]
    apply sub_eq_zero.mp
    have hb : AEStronglyMeasurable (phase (star t)) μ :=
      (show Continuous (phase (star t)) by unfold phase; fun_prop).aestronglyMeasurable
    have hb1 : ∀ᵐ z ∂μ, ‖phase (star t) z‖ ≤ 1 := Eventually.of_forall fun z => (norm_phase _ z).le
    have hs := (integral_sub (hP.ofReal.mul_bdd hb hb1) (hN.ofReal.mul_bdd hb hb1)).symm
    refine hs.trans ?_
    have heq : (fun z => (P z : ℂ) * phase (star t) z - (N z : ℂ) * phase (star t) z) =
        fun z => phase (star t) z * (F z : ℂ) := by
      funext z
      have hPN : P z - N z = F z := by
        change max (F z) 0 - max (-F z) 0 = F z
        rcases le_total 0 (F z) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
        · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
      calc
        (P z : ℂ) * phase (star t) z - (N z : ℂ) * phase (star t) z =
            phase (star t) z * ((P z : ℂ) - (N z : ℂ)) := by ring
        _ = _ := by rw [← Complex.ofReal_sub, hPN]
    refine (integral_congr_ae (Eventually.of_forall fun z => congrFun heq z)).trans ?_
    exact h (star t)
  have hae := (withDensity_eq_iff_of_sigmaFinite hpm hnm).mp hm
  filter_upwards [hae] with z hz
  have he := congrArg ENNReal.toReal hz
  simp only [p, n, ENNReal.toReal_ofReal, hP0, hN0] at he
  change max (F z) 0 = max (-F z) 0 at he
  change F z = 0
  rcases le_total 0 (F z) with h0 | h0
  · simpa [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)] using he
  · have hh : 0 = -F z := by simpa [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)] using he
    linarith

private lemma complex_fourier_unique (F : ℂ → ℂ) (hF : Integrable F)
    (h : ∀ b, ∫ z, phase b z * F z = 0) :
    F =ᵐ[volume] 0 := by
  have hbar (b : ℂ) : ∫ z, phase b z * (starRingEnd ℂ) (F z) = 0 := by
    have hh := congrArg (star : ℂ → ℂ) (h (-b))
    change (starRingEnd ℂ) (∫ z, phase (-b) z * F z) = (starRingEnd ℂ) 0 at hh
    rw [← integral_conj] at hh
    simp only [map_mul, map_zero] at hh
    simpa only [show ∀ z : ℂ, (starRingEnd ℂ) (phase (-b) z) = phase b z from phase_neg b] using hh
  have hm (b : ℂ) : AEStronglyMeasurable (phase b) (volume : Measure ℂ) :=
    (show Continuous (phase b) by unfold phase; fun_prop).aestronglyMeasurable
  have hb (b : ℂ) : ∀ᵐ z ∂(volume : Measure ℂ), ‖phase b z‖ ≤ 1 :=
    Eventually.of_forall fun z => (norm_phase b z).le
  have hstar : Integrable (fun z => (starRingEnd ℂ) (F z)) := (Complex.conjCLE.integrable_comp_iff).mpr hF
  have hr := real_fourier_unique (fun z => (F z).re) hF.re (fun b => by
    simp only [Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
    rw [integral_div, integral_add (hF.bdd_mul (hm b) (hb b)) (hstar.bdd_mul (hm b) (hb b)),
      h, hbar, add_zero, zero_div])
  have hi := real_fourier_unique (fun z => (F z).im) hF.im (fun b => by
    simp only [Complex.im_eq_sub_conj, ← mul_div_assoc, mul_sub]
    rw [integral_div, integral_sub (hF.bdd_mul (hm b) (hb b)) (hstar.bdd_mul (hm b) (hb b)),
      h, hbar, sub_zero, zero_div])
  filter_upwards [hr, hi] with z hz hw
  exact Complex.ext hz hw

private lemma irreducible (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f) :
    IsIrreducible ρ := by
  intro W hW hinv
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hf, hf0⟩ := W.ne_bot_iff.mp hbot
  letI : CompleteSpace W := hW.completeSpace_coe
  apply (Submodule.orthogonal_eq_bot_iff (K := W)).mp
  apply (Wᗮ).eq_bot_iff.mpr
  intro w hw
  have hvanish (a : ℂ) (ha : a ≠ 0) : ∀ᵐ z ∂(volume : Measure ℂ), w z = 0 ∨ f (a * z) = 0 := by
    let zf (z : ℂ) := star (w z) * f (a * z)
    let g (b : ℂ) : Affine := ⟨Units.mk0 a ha, b⟩
    have hz (b : ℂ) : (fun z => ⟪w z, ρ (g b) f z⟫_ℂ) =ᵐ[volume]
        (fun z => (‖a‖ : ℂ) * (phase b z * zf z)) := by
      filter_upwards [hρ (g b) f] with z h
      rw [h]
      rw [RCLike.inner_apply]
      unfold transformed weight phase zf
      change (‖a‖ : ℂ) * Complex.exp (↑(b * z).re * Complex.I) * f (a * z) * star (w z) = _
      ring
    have hzI : Integrable zf := by
      have ht := (L2.integrable_inner (𝕜 := ℂ) w (ρ (g 0) f)).congr (hz 0)
      have he : (fun z => (‖a‖ : ℂ) * (phase 0 z * zf z)) = fun z => (‖a‖ : ℂ) * zf z := by
        funext z
        simp [phase]
      rw [he] at ht
      exact (integrable_const_mul_iff
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)).isUnit zf).mp ht
    have hFour (b : ℂ) : ∫ z, phase b z * zf z = 0 := by
      have hh := W.inner_left_of_mem_orthogonal (hinv (g b) f hf) hw
      rw [L2.inner_def, integral_congr_ae (hz b), integral_const_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
    filter_upwards [complex_fourier_unique zf hzI hFour] with z hz
    have hp : star (w z) * f (a * z) = 0 := hz
    simpa only [mul_eq_zero, star_eq_zero] using hp
  have ha0 : ∀ᵐ a : ℂ ∂volume, a ≠ 0 := by
    exact ae_iff.mpr (by simpa using (measure_singleton (0 : ℂ) : (volume : Measure ℂ) {0} = 0))
  have hflip : ∀ᵐ z : ℂ ∂volume, ∀ᵐ a : ℂ ∂volume, w z = 0 ∨ f (a * z) = 0 := by
    apply (Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
      (p := fun a z : ℂ => w z = 0 ∨ f (a * z) = 0) ?_).mp
    · exact ha0.mono hvanish
    · apply MeasurableSet.union
      · exact measurableSet_eq_fun ((Lp.stronglyMeasurable w).measurable.comp measurable_snd) measurable_const
      · exact measurableSet_eq_fun ((Lp.stronglyMeasurable f).measurable.comp (measurable_fst.mul measurable_snd))
          measurable_const
  apply Lp.ext
  filter_upwards [hflip, ha0, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz hz0 h0
  rw [h0, Pi.zero_apply]
  by_contra hwz
  have ha := hz.mono (fun a h => h.resolve_left hwz)
  have he : ∀ᵐ a ∂Measure.map (z * ·) (volume : Measure ℂ), f a = 0 :=
    (ae_map_iff (measurable_const.mul measurable_id).aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable measurable_const)).mpr
      (ha.mono fun a h => by
        change f (z * a) = 0
        rw [mul_comm]
        exact h)
  have hc : ENNReal.ofReal (‖z‖ ^ 2)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hz0) _))
  rw [map_dilation z hz0, ae_ennreal_smul_measure_iff hc] at he
  apply hf0
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with x hx hx'
  exact hx.trans hx'.symm

private lemma stronglyContinuous (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f)
    (hvSmooth : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert) ∞ (fun g => ρ g v)) :
    ∀ w : Hilbert, Continuous fun g => ρ g w := by
  let W : Submodule ℂ Hilbert :=
    { carrier := {w | Continuous fun g => ρ g w}
      zero_mem' := by simpa using (continuous_const : Continuous fun _ : Affine => (0 : Hilbert))
      add_mem' := fun {x y} hx hy => by
        change Continuous (fun g => ρ g (x + y))
        rw [show (fun g => ρ g (x + y)) = (fun g => ρ g x) + (fun g => ρ g y) by
          funext g; exact map_add (ρ g) x y]
        exact hx.add hy
      smul_mem' := fun c x hx => by
        change Continuous (fun g => ρ g (c • x))
        rw [show (fun g => ρ g (c • x)) = (fun _ : Affine => c) • (fun g => ρ g x) by
          funext g; exact map_smul (ρ g) c x]
        exact continuous_const.smul hx }
  have hc : IsClosed (W : Set Hilbert) := by
    apply isClosed_of_closure_subset
    intro w hw
    apply continuous_of_uniform_approx_of_continuous
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hw ε hε
    refine ⟨fun g => ρ g x, hx, fun g => hεU ?_⟩
    simpa only [LinearIsometryEquiv.dist_map] using hdist
  have hi (g : Affine) (w : Hilbert) (hw : w ∈ W) : ρ g w ∈ W := by
    have hmul : Continuous (fun x : Affine => x * g) :=
      open_chart.isEmbedding.continuous_iff.mpr (by
        change Continuous (fun x : Affine => ((x.a : ℂ) * (g.a : ℂ), x.b + (x.a : ℂ) * g.b))
        exact (smooth_chart.continuous.fst.mul continuous_const).prodMk
          (smooth_chart.continuous.snd.add (smooth_chart.continuous.fst.mul continuous_const)))
    have ht : Continuous (fun x : Affine => ρ (x * g) w) :=
      (show Continuous (fun x => ρ x w) from hw).comp hmul
    change Continuous (fun x => ρ x (ρ g w))
    convert ht using 1
    funext x
    rw [map_mul]
    rfl
  rcases irreducible ρ hρ W hc hi with hbot | htop
  · have hvW : v ∈ W := hvSmooth.continuous
    rw [hbot] at hvW
    exact (v_ne_zero (by simpa using hvW)).elim
  · intro w
    change w ∈ W
    rw [htop]
    exact Submodule.mem_top

open scoped Nat BigOperators NNReal

namespace AnalyticGaussian

abbrev Param := ℂ × ℂ × ℂ
abbrev Space := Lp ℂ 2 (volume : Measure ℂ)

def exponent (p : Param) (z : ℂ) : ℂ :=
  -(p.1 * (‖z‖ ^ 2 : ℝ)) + p.2.1 * (z.re : ℂ) + p.2.2 * (z.im : ℂ)

def radial (z : ℂ) : ℝ := ‖z‖ ^ 2 + 2 * ‖z‖

lemma exponent_add (p q : Param) (z : ℂ) :
    exponent (p + q) z = exponent p z + exponent q z := by
  change -((p.1 + q.1) * ((‖z‖ ^ 2 : ℝ) : ℂ)) +
    (p.2.1 + q.2.1) * (z.re : ℂ) + (p.2.2 + q.2.2) * (z.im : ℂ) = _
  unfold exponent
  ring

lemma exponent_bound (p : Param) (z : ℂ) : ‖exponent p z‖ ≤ ‖p‖ * radial z := by
  have hp₁ : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hp₂ : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have hp₃ : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
  have hz₁ : ‖(z.re : ℂ)‖ ≤ ‖z‖ := by simpa [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hz₂ : ‖(z.im : ℂ)‖ ≤ ‖z‖ := by simpa [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  calc
    ‖exponent p z‖ ≤ ‖-(p.1 * (‖z‖ ^ 2 : ℝ))‖ + ‖p.2.1 * (z.re : ℂ)‖ + ‖p.2.2 * (z.im : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖p‖ * ‖z‖ ^ 2 + ‖p‖ * ‖z‖ + ‖p‖ * ‖z‖ := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
    _ = _ := by unfold radial; ring

lemma envelope_memLp (A B : ℝ) (hA : 0 < A) :
    MemLp (fun z : ℂ => (Real.exp (-A * ‖z‖ ^ 2 + B * ‖z‖) : ℂ)) 2 volume := by
  have hg : MemLp (fun z : ℂ => (Real.exp (-(A / 2) * ‖z‖ ^ 2) : ℂ)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := A)
      (by simpa using hA) 0 0
    convert h.re using 1
    funext z
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    simp [← Complex.ofReal_pow, Complex.exp_re, Complex.mul_re, Complex.mul_im]
    ring
  refine (hg.const_smul (Real.exp (B ^ 2 / (2 * A)) : ℂ)).of_le (by fun_prop)
    (Eventually.of_forall fun z => ?_)
  change ‖(Real.exp (-A * ‖z‖ ^ 2 + B * ‖z‖) : ℂ)‖ ≤
    ‖(Real.exp (B ^ 2 / (2 * A)) : ℂ) • (Real.exp (-(A / 2) * ‖z‖ ^ 2) : ℂ)‖
  rw [norm_smul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  suffices -(A / 2) * ‖z‖ ^ 2 + B * ‖z‖ ≤ B ^ 2 / (2 * A) by linarith
  apply (le_div_iff₀ (show 0 < 2 * A by positivity)).mpr
  nlinarith [sq_nonneg (A * ‖z‖ - B)]

def exponentLinear (z : ℂ) : Param →ₗ[ℂ] ℂ where
  toFun p := exponent p z
  map_add' p q := exponent_add p q z
  map_smul' c p := by
    change -(c * p.1 * (‖z‖ ^ 2 : ℝ)) + c * p.2.1 * (z.re : ℂ) +
      c * p.2.2 * (z.im : ℂ) = c * exponent p z
    unfold exponent
    ring

lemma radial_nonneg (z : ℂ) : 0 ≤ radial z := by unfold radial; positivity

lemma exponent_re_bound (p : Param) (z : ℂ) :
    (exponent p z).re ≤ -p.1.re * ‖z‖ ^ 2 + (‖p.2.1‖ + ‖p.2.2‖) * ‖z‖ := by
  have h (x : ℂ) (c : ℝ) (hc : |c| ≤ ‖z‖) : (x * (c : ℂ)).re ≤ ‖x‖ * ‖z‖ := by
    calc
      _ ≤ ‖x * (c : ℂ)‖ := Complex.re_le_norm _
      _ ≤ _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have h1 := h p.2.1 z.re (Complex.abs_re_le_norm z)
  have h2 := h p.2.2 z.im (Complex.abs_im_le_norm z)
  simp only [exponent, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h1 h2 ⊢
  linarith

def envelope (p : Param) (δ : ℝ) (z : ℂ) : ℂ :=
  Real.exp ((exponent p z).re + δ * radial z)

lemma envelope_mem (p : Param) (δ : ℝ) (hδ : δ < p.1.re) :
    MemLp (envelope p δ) 2 volume := by
  refine (envelope_memLp (p.1.re - δ) (‖p.2.1‖ + ‖p.2.2‖ + 2 * δ)
      (sub_pos.mpr hδ)).of_le (by unfold envelope exponent radial; fun_prop)
      (Eventually.of_forall fun z => ?_)
  rw [envelope, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have h := exponent_re_bound p z
  unfold radial
  linarith

lemma exp_mem (p : Param) (hp : 0 < p.1.re) :
    MemLp (fun z => Complex.exp (exponent p z)) 2 volume := by
  refine (envelope_mem p 0 hp).of_le (by unfold exponent; fun_prop)
    (Eventually.of_forall fun z => ?_)
  simp [envelope, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

def exponentialLp (p : Param) : Space :=
  if hp : 0 < p.1.re then (exp_mem p hp).toLp _ else 0

lemma exponentialLp_ae (p : Param) (hp : 0 < p.1.re) :
    (exponentialLp p : ℂ → ℂ) =ᵐ[volume] fun z => Complex.exp (exponent p z) := by
  rw [exponentialLp, dif_pos hp]
  exact MemLp.coeFn_toLp _

def coeff (p : Param) (n : ℕ) (z : ℂ) : MultilinearMap ℂ (fun _ : Fin n => Param) ℂ :=
  (Complex.exp (exponent p z) / (n ! : ℂ)) •
    (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun _ => exponentLinear z)

lemma coeff_apply (p : Param) (n : ℕ) (z : ℂ) (m : Fin n → Param) :
    coeff p n z m = Complex.exp (exponent p z) / (n ! : ℂ) * ∏ i, exponent (m i) z := rfl

lemma coeff_bound (p : Param) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (z : ℂ) (m : Fin n → Param) :
    ‖coeff p n z m‖ ≤ (δ ^ n)⁻¹ * (∏ i, ‖m i‖) * ‖envelope p δ z‖ := by
  have hprod : ‖∏ i, exponent (m i) z‖ ≤ (∏ i, ‖m i‖) * radial z ^ n := by
    calc
      _ ≤ ∏ i, ‖exponent (m i) z‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ i, ‖m i‖ * radial z := Finset.prod_le_prod
        (fun i _ => norm_nonneg _) (fun i _ => exponent_bound (m i) z)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hfact : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpow : radial z ^ n / (n ! : ℝ) ≤ (δ ^ n)⁻¹ * Real.exp (δ * radial z) := by
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hδ n), div_mul_eq_mul_div, ← mul_pow, mul_comm (radial z)]
    exact Real.pow_div_factorial_le_exp _ (mul_nonneg hδ.le (radial_nonneg z)) n
  rw [coeff_apply, norm_mul, norm_div, Complex.norm_exp,
    ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg hfact.le]
  calc
    _ ≤ (Real.exp (exponent p z).re / (n ! : ℝ)) * ((∏ i, ‖m i‖) * radial z ^ n) := by gcongr
    _ = Real.exp (exponent p z).re * (∏ i, ‖m i‖) * (radial z ^ n / (n ! : ℝ)) := by ring
    _ ≤ Real.exp (exponent p z).re * (∏ i, ‖m i‖) *
        ((δ ^ n)⁻¹ * Real.exp (δ * radial z)) := by gcongr
    _ = _ := by
      rw [envelope, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
      ring

lemma coeff_mem (p : Param) (δ : ℝ) (hδ : 0 < δ) (hp : δ < p.1.re) (n : ℕ)
    (m : Fin n → Param) : MemLp (fun z => coeff p n z m) 2 volume := by
  let C : ℝ := (δ ^ n)⁻¹ * ∏ i, ‖m i‖
  refine ((envelope_mem p δ hp).const_smul (C : ℂ)).of_le ?_ (Eventually.of_forall fun z => ?_)
  · simp only [coeff_apply, exponent]
    fun_prop
  · change ‖coeff p n z m‖ ≤ ‖(C : ℂ) • envelope p δ z‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by unfold C; positivity)]
    exact coeff_bound p δ hδ n z m

def coeffLp (p : Param) (δ : ℝ) (hδ : 0 < δ) (hp : δ < p.1.re) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => Param) Space where
  toFun m := (coeff_mem p δ hδ hp n m).toLp _
  map_update_add' m i x y := by
    apply Lp.ext
    filter_upwards [(coeff_mem p δ hδ hp n (Function.update m i (x + y))).coeFn_toLp,
      Lp.coeFn_add ((coeff_mem p δ hδ hp n (Function.update m i x)).toLp _)
        ((coeff_mem p δ hδ hp n (Function.update m i y)).toLp _),
      (coeff_mem p δ hδ hp n (Function.update m i x)).coeFn_toLp,
      (coeff_mem p δ hδ hp n (Function.update m i y)).coeFn_toLp] with z hxy h hx hy
    exact hxy.trans (((coeff p n z).map_update_add m i x y).trans
      (by rw [h, Pi.add_apply, hx, hy]))
  map_update_smul' m i c x := by
    apply Lp.ext
    filter_upwards [(coeff_mem p δ hδ hp n (Function.update m i (c • x))).coeFn_toLp,
      Lp.coeFn_smul c ((coeff_mem p δ hδ hp n (Function.update m i x)).toLp _),
      (coeff_mem p δ hδ hp n (Function.update m i x)).coeFn_toLp] with z hcx h hx
    exact hcx.trans (((coeff p n z).map_update_smul m i c x).trans
      (by rw [h, Pi.smul_apply, hx]))

lemma coeffLp_bound (p : Param) (δ : ℝ) (hδ : 0 < δ) (hp : δ < p.1.re) (n : ℕ)
    (m : Fin n → Param) :
    ‖coeffLp p δ hδ hp n m‖ ≤ ‖(envelope_mem p δ hp).toLp _‖ * (δ ^ n)⁻¹ * ∏ i, ‖m i‖ := by
  let E : Space := (envelope_mem p δ hp).toLp _
  let C : ℝ := (δ ^ n)⁻¹ * ∏ i, ‖m i‖
  have h : ‖coeffLp p δ hδ hp n m‖ ≤ ‖(C : ℂ) • E‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(coeff_mem p δ hδ hp n m).coeFn_toLp,
      Lp.coeFn_smul (C : ℂ) E, (envelope_mem p δ hp).coeFn_toLp] with z h1 h2 h3
    change ‖((coeff_mem p δ hδ hp n m).toLp _) z‖ ≤ ‖((C : ℂ) • E : Space) z‖
    rw [h1, h2, Pi.smul_apply, show E z = envelope p δ z from h3, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by unfold C; positivity)]
    exact coeff_bound p δ hδ n z m
  refine h.trans_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by unfold C; positivity)]
  change (δ ^ n)⁻¹ * (∏ i, ‖m i‖) * ‖E‖ = ‖E‖ * (δ ^ n)⁻¹ * ∏ i, ‖m i‖
  ring

def exponentialSeries (p : Param) (δ : ℝ) (hδ : 0 < δ) (hp : δ < p.1.re) :
    FormalMultilinearSeries ℂ Param Space :=
  fun n => (coeffLp p δ hδ hp n).mkContinuous _ (coeffLp_bound p δ hδ hp n)

lemma exponentialSeries_ae (p : Param) (δ : ℝ) (hδ : 0 < δ) (hp : δ < p.1.re) (n : ℕ)
    (m : Fin n → Param) :
    (exponentialSeries p δ hδ hp n m : ℂ → ℂ) =ᵐ[volume] fun z => coeff p n z m :=
  (coeff_mem p δ hδ hp n m).coeFn_toLp

lemma exponential_hasSeries (p : Param) (δ : ℝ≥0) (hδ : 0 < (δ : ℝ)) (hp : (δ : ℝ) < p.1.re) :
    HasFPowerSeriesOnBall exponentialLp (exponentialSeries p δ hδ hp) p δ := by
  let S := exponentialSeries p δ hδ hp
  have hr : (δ : ℝ≥0∞) ≤ S.radius := by
    apply S.le_radius_of_bound ‖(envelope_mem p δ hp).toLp _‖
    intro n
    have h := (coeffLp p δ hδ hp n).mkContinuous_norm_le
      (C := ‖(envelope_mem p δ hp).toLp _‖ * ((δ : ℝ) ^ n)⁻¹) (by positivity) (coeffLp_bound p δ hδ hp n)
    change ‖S n‖ ≤ ‖(envelope_mem p δ hp).toLp _‖ * ((δ : ℝ) ^ n)⁻¹ at h
    calc
      _ ≤ (‖(envelope_mem p δ hp).toLp _‖ * ((δ : ℝ) ^ n)⁻¹) * (δ : ℝ) ^ n := by gcongr
      _ = _ := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
  refine ⟨hr, by exact_mod_cast hδ, ?_⟩
  intro y hy
  have hy' : ‖y‖ₑ < (δ : ℝ≥0∞) := by
    rwa [Metric.mem_eball, edist_zero_right] at hy
  have hyn : ‖y‖ < (δ : ℝ) := by exact_mod_cast hy'
  have hpos : 0 < (p + y).1.re := by
    change 0 < p.1.re + y.1.re
    have := (Complex.abs_re_le_norm y.1).trans (norm_fst_le y)
    linarith [neg_abs_le y.1.re]
  have hs := S.summable_norm_apply (x := y) (by simpa [Metric.mem_eball, edist_zero_right] using hy'.trans_le hr)
  have hsum := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have heq : (∑' n, S n fun _ => y) = exponentialLp (p + y) := by
    apply Lp.ext
    have hcoeff : ∀ᵐ z ∂(volume : Measure ℂ), ∀ n,
        S n (fun _ => y) z = coeff p n z (fun _ => y) :=
      ae_all_iff.mpr (fun n => exponentialSeries_ae p δ hδ hp n _)
    filter_upwards [hsum, hcoeff, exponentialLp_ae (p + y) hpos] with z hz hcoeff hz'
    rw [hz', exponent_add, Complex.exp_add]
    apply hz.unique
    have hexp : HasSum (fun n : ℕ => exponent y z ^ n / (n ! : ℂ))
        (Complex.exp (exponent y z)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hterm : (fun n => S n (fun _ => y) z) =
        fun n : ℕ => Complex.exp (exponent p z) * (exponent y z ^ n / (n ! : ℂ)) := by
      funext n
      rw [hcoeff n, coeff_apply]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hterm]
    exact hexp.mul_left _
  rw [← heq]
  exact hs.of_norm.hasSum

end AnalyticGaussian

open AnalyticGaussian

private def orbitParam (p : ℂ × ℂ) : Param :=
  (((‖p.1‖ ^ 2 / 2 : ℝ) : ℂ), (p.1.re : ℂ) + p.2.re * Complex.I,
    -(p.1.im : ℂ) - p.2.im * Complex.I)

private def orbitCoordinates (p : ℂ × ℂ) : Hilbert :=
  ((‖p.1‖ * Real.exp (-1 / 2) : ℝ) : ℂ) • exponentialLp (orbitParam p)

private lemma orbitCoordinates_smooth (p : ℂ × ℂ) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ orbitCoordinates p := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiffAt_fst
  have hreal : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hre : ContDiff ℝ ∞ (fun z : ℂ => (z.re : ℂ)) := hreal.comp Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => (z.im : ℂ)) := hreal.comp Complex.imCLM.contDiff
  have hparam : ContDiffAt ℝ ∞ orbitParam p := by
    have hnorm : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖ ^ 2 / 2) p := by fun_prop
    have h0 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((‖q.1‖ ^ 2 / 2 : ℝ) : ℂ)) p :=
      hreal.contDiffAt.comp p hnorm
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (q.1.re : ℂ)) p := hre.contDiffAt.comp p contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (q.2.re : ℂ)) p := hre.contDiffAt.comp p contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (q.1.im : ℂ)) p := him.contDiffAt.comp p contDiffAt_fst
    have h4 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (q.2.im : ℂ)) p := him.contDiffAt.comp p contDiffAt_snd
    exact h0.prodMk ((h1.add (h2.mul contDiffAt_const)).prodMk (h3.neg.sub (h4.mul contDiffAt_const)))
  have hpos : 0 < (orbitParam p).1.re := by
    change 0 < (((‖p.1‖ ^ 2 / 2 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    positivity
  let δ : ℝ≥0 := ⟨(orbitParam p).1.re / 2, by positivity⟩
  have hδ : 0 < (δ : ℝ) := half_pos hpos
  have hδ' : (δ : ℝ) < (orbitParam p).1.re := half_lt_self hpos
  have ha := (exponential_hasSeries (orbitParam p) δ hδ hδ').analyticAt
  have he : ContDiffAt ℝ ∞ exponentialLp (orbitParam p) :=
    (ha.restrictScalars (𝕜 := ℝ)).contDiffAt
  unfold orbitCoordinates
  have hs : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
      ((‖q.1‖ * Real.exp (-1 / 2) : ℝ) : ℂ)) p := by
    change ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => Complex.ofRealCLM (‖q.1‖ * Real.exp (-1 / 2))) p
    fun_prop
  exact hs.smul (he.comp p hparam)

private lemma orbit_exponent (a b z : ℂ) :
    ((-1 / 2 : ℝ) : ℂ) + exponent (orbitParam (a, b)) z =
      (↑(b * z).re : ℂ) * Complex.I + ((-‖a * z - 1‖ ^ 2 / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [exponent, orbitParam, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

private lemma orbitCoordinates_eq (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f)
    (g : Affine) : orbitCoordinates (chart g) = ρ g v := by
  have hpos : 0 < (orbitParam (chart g)).1.re := by
    change 0 < (((‖(g.a : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact div_pos (pow_pos (norm_pos_iff.mpr g.a.ne_zero) _) two_pos
  apply Lp.ext
  have hv := (qmp_dilation _ g.a.ne_zero).ae gaussian_memLp.coeFn_toLp
  filter_upwards [hρ g v, hv, exponentialLp_ae _ hpos,
    Lp.coeFn_smul (((‖(chart g).1‖ * Real.exp (-1 / 2) : ℝ) : ℂ))
      (exponentialLp (orbitParam (chart g)))] with z h1 h2 h3 h4
  change v ((g.a : ℂ) * z) = gaussian ((g.a : ℂ) * z) at h2
  unfold orbitCoordinates
  rw [h4, h1, Pi.smul_apply, smul_eq_mul, h3]
  unfold transformed weight
  rw [h2]
  unfold gaussian
  simp only [chart, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [mul_assoc, ← Complex.exp_add, orbit_exponent, Complex.exp_add, mul_assoc]

private lemma smoothOrbit (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert) ∞ (fun g => ρ g v) := by
  have hEq : (fun g => ρ g v) = orbitCoordinates ∘ chart :=
    funext fun g => (orbitCoordinates_eq ρ hρ g).symm
  rw [hEq]
  intro g
  exact (orbitCoordinates_smooth (chart g) g.a.ne_zero).contMDiffAt.comp g (smooth_chart g)

private lemma orbitCoordinates_one (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f) :
    orbitCoordinates (1, 0) = v := by
  calc
    orbitCoordinates (1, 0) = ρ 1 v := orbitCoordinates_eq ρ hρ 1
    _ = v := by rw [map_one]; rfl

private lemma orbit_mfderiv (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f)
    (X : TangentSpace 𝓘(ℝ, ℂ × ℂ) (1 : Affine)) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert) (fun g => ρ g v) 1 X : Hilbert) =
      fderiv ℝ orbitCoordinates (1, 0) (X : ℂ × ℂ) := by
  have hEq : (fun g => ρ g v) = orbitCoordinates ∘ chart :=
    funext fun g => (orbitCoordinates_eq ρ hρ g).symm
  have hChart : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) chart (1 : Affine) =
      ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    have hFun : chart = ⇑(extChartAt 𝓘(ℝ, ℂ × ℂ) (1 : Affine)) := rfl
    rw [hFun]
    exact mfderiv_extChartAt_self
  have hF : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert)
      orbitCoordinates (chart (1 : Affine)) :=
    ((orbitCoordinates_smooth (1, 0) one_ne_zero).differentiableAt (by simp)).mdifferentiableAt
  have hChartDiff := (smooth_chart (1 : Affine)).mdifferentiableAt (by simp)
  rw [hEq, mfderiv_comp _ hF hChartDiff, hChart]
  change ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert) orbitCoordinates (1, 0)) :
    (ℂ × ℂ) →L[ℝ] Hilbert) (X : ℂ × ℂ) = _
  exact congrArg (fun D : (ℂ × ℂ) →L[ℝ] Hilbert => D (X : ℂ × ℂ)) mfderiv_eq_fderiv

private lemma orbit_translation_ae (b : ℂ) :
    (fderiv ℝ orbitCoordinates (1, 0) (0, b) : Hilbert) =ᵐ[volume]
      (fun z => ((↑(b * z).re : ℂ) * Complex.I) * gaussian z) := by
  let p : Param := orbitParam (1, 0)
  let q : Param := (0, ↑b.re * Complex.I, -(↑b.im * Complex.I))
  let δ : ℝ≥0 := 1 / 4
  have hδ : 0 < (δ : ℝ) := by norm_num [δ]
  have hp : (δ : ℝ) < p.1.re := by norm_num [δ, p, orbitParam]
  let S := exponentialSeries p δ hδ hp
  let D := continuousMultilinearCurryFin1 ℂ Param Hilbert (S 1)
  have hd₁ := (exponential_hasSeries p δ hδ hp).hasFPowerSeriesAt.hasFDerivAt
  have hd₂ : HasFDerivAt exponentialLp (D.restrictScalars ℝ) p := HasFDerivAt.restrictScalars ℝ hd₁
  have hpq : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have hd₃ : HasDerivAt (fun t : ℝ => exponentialLp (p + t • q)) (D q) 0 :=
    hd₂.comp_hasDerivAt_of_eq 0 hpq (by simp)
  let c : ℂ := Real.exp (-1 / 2)
  have hd₄ := hd₃.const_smul c
  have hparam (t : ℝ) : orbitParam (1, t • b) = p + t • q := by
    simp only [orbitParam, p, q]
    apply Prod.ext
    · simp
    · apply Prod.ext <;> apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im] <;> ring
  have hd₅ : HasDerivAt (fun t : ℝ => orbitCoordinates (1, t • b)) (c • D q) 0 := by
    have heq : (fun t : ℝ => orbitCoordinates (1, t • b)) =
        c • (fun t : ℝ => exponentialLp (p + t • q)) := by
      funext t
      rw [orbitCoordinates, hparam, Pi.smul_apply]
      simp [c]
    rw [heq]
    exact hd₄
  have hc : HasDerivAt (fun t : ℝ => ((1 : ℂ), t • b)) ((0 : ℂ), b) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℂ)).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const b)
  have hd₆ := (orbitCoordinates_smooth (1, 0) one_ne_zero).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have he : fderiv ℝ orbitCoordinates (1, 0) (0, b) = c • D q :=
    (hd₆.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)).unique hd₅
  rw [he]
  have hq (z : ℂ) : exponent q z = (↑(b * z).re : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [exponent, q, Complex.mul_re, Complex.mul_im] <;> ring
  have hg (z : ℂ) : c * Complex.exp (exponent p z) = gaussian z := by
    rw [show c = Complex.exp ((-1 / 2 : ℝ) : ℂ) from Complex.ofReal_exp _,
      ← Complex.exp_add, show p = orbitParam (1, 0) from rfl, orbit_exponent]
    simpa [gaussian] using (Complex.ofReal_exp (-‖z - 1‖ ^ 2 / 2)).symm
  have hD : (D q : ℂ → ℂ) =ᵐ[volume] fun z => coeff p 1 z (fun _ => q) := by
    have hf : Fin.snoc (0 : Fin 0 → Param) q = fun _ => q := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      rw [hi]
      rfl
    simpa only [D, S, continuousMultilinearCurryFin1_apply, hf] using
      exponentialSeries_ae p δ hδ hp 1 (fun _ => q)
  filter_upwards [Lp.coeFn_smul c (D q), hD] with z hz hz'
  rw [hz, Pi.smul_apply, smul_eq_mul, hz', coeff_apply]
  simp only [Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, div_one, hq]
  rw [← mul_assoc, hg, mul_comm]

private abbrev P := ℂ × ℂ

private def field (X p : P) : P := (p.1 * X.1, p.1 * X.2)

private def fieldCLM (X : P) : P →L[ℝ] P :=
  (((ContinuousLinearMap.mul ℝ ℂ).flip X.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (((ContinuousLinearMap.mul ℝ ℂ).flip X.2).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

private lemma field_identity (X : P) : field X (1, 0) = X := by
  ext <;> simp [field]

/- The pairing of orbit derivatives is determined by the translation bracket.
The hypothesis is local constancy of the Maurer-Cartan coefficients. -/
private lemma bracket_identity {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (F : P → K) (hF : ContDiffAt ℝ 2 F (1, 0))
    (hconstant : ∀ Y : P,
      (fun p => ⟪F p, fderiv ℝ F p (field Y p)⟫_ℂ)
        =ᶠ[𝓝 (1, 0)] (fun _ => ⟪F (1, 0), fderiv ℝ F (1, 0) Y⟫_ℂ))
    (X Y : P) :
    (⟪fderiv ℝ F (1, 0) X, fderiv ℝ F (1, 0) Y⟫_ℂ -
      ⟪fderiv ℝ F (1, 0) Y, fderiv ℝ F (1, 0) X⟫_ℂ) =
      ⟪F (1, 0), fderiv ℝ F (1, 0) (0, Y.1 * X.2 - X.1 * Y.2)⟫_ℂ := by
  let p : P := (1, 0)
  let D := fderiv ℝ F p
  let D₂ := fderiv ℝ (fderiv ℝ F) p
  have hd := hF.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs (U W : P) : D₂ U W = D₂ W U := hF.isSymmSndFDerivAt (by norm_num) U W
  have he (U W : P) :
      ⟪F p, D₂ U W + D (field W U)⟫_ℂ + ⟪D U, D W⟫_ℂ = 0 := by
    have hfield : DifferentiableAt ℝ (field W) p := (fieldCLM W).differentiableAt
    have hfield' : fderiv ℝ (field W) p = fieldCLM W := (fieldCLM W).fderiv
    have hder (Z : P) :
        fderiv ℝ (fun r => fderiv ℝ F r (field W r)) p Z =
          D₂ Z W + D (field W Z) := by
      rw [fderiv_clm_apply hdd hfield, hfield']
      change D (field W Z) + D₂ Z (field W p) = _
      rw [show field W p = W from field_identity W, add_comm]
    have hzero : fderiv ℝ (fun r => ⟪F r, fderiv ℝ F r (field W r)⟫_ℂ) p = 0 :=
      ((hconstant W).fderiv_eq).trans (by
        change fderiv ℝ (Function.const P ⟪F p, D W⟫_ℂ) p = 0
        simp)
    have hdiff := fderiv_inner_apply (𝕜 := ℂ) hd (hdd.clm_apply hfield) U
    rw [hzero, ContinuousLinearMap.zero_apply, hder, field_identity] at hdiff
    exact hdiff.symm
  have hx := he X Y
  have hy := he Y X
  rw [inner_add_right] at hx hy
  rw [hs X Y] at hx
  have hB : field X Y - field Y X = (0, Y.1 * X.2 - X.1 * Y.2) := by
    apply Prod.ext
    · change Y.1 * X.1 - X.1 * Y.1 = 0
      ring
    · rfl
  change ⟪D X, D Y⟫_ℂ - ⟪D Y, D X⟫_ℂ = _
  rw [← hB, map_sub, inner_sub_right]
  linear_combination hx - hy

private lemma chart_range_near_one :
    ∀ᶠ p in 𝓝 ((1, 0) : P), p ∈ Set.range (chart : Affine.{uGroup} → P) :=
  open_chart.isOpen_range.mem_nhds ⟨1, rfl⟩

private lemma orbit_inner_constant (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f)
    (Y : P) :
    (fun p => ⟪orbitCoordinates p, fderiv ℝ orbitCoordinates p (field Y p)⟫_ℂ)
      =ᶠ[𝓝 (1, 0)]
      (fun _ => ⟪orbitCoordinates (1, 0), fderiv ℝ orbitCoordinates (1, 0) Y⟫_ℂ) := by
  filter_upwards [chart_range_near_one.{uGroup}] with p hp
  obtain ⟨g, rfl⟩ := hp
  let L : P →L[ℝ] P := (ContinuousLinearMap.mul ℝ ℂ (chart g).1).prodMap
    (ContinuousLinearMap.mul ℝ ℂ (chart g).1)
  let left : P → P := fun q => L q + (0, (chart g).2)
  let U : Hilbert →L[ℝ] Hilbert := ((ρ g).toContinuousLinearEquiv :
    Hilbert ≃L[ℂ] Hilbert).toContinuousLinearMap.restrictScalars ℝ
  have hleft : left (1, 0) = chart g := by
    apply Prod.ext
    · change (g.a : ℂ) * 1 + 0 = g.a
      simp
    · change (g.a : ℂ) * 0 + g.b = g.b
      simp
  have hfun : (orbitCoordinates ∘ left) =ᶠ[𝓝 (1, 0)] (U ∘ orbitCoordinates) := by
    filter_upwards [chart_range_near_one.{uGroup}] with q hq
    obtain ⟨h, rfl⟩ := hq
    have he : left (chart h) = chart (g * h) := by
      apply Prod.ext
      · change (g.a : ℂ) * (h.a : ℂ) + 0 = ↑(g.a * h.a)
        simp
      · change (g.a : ℂ) * h.b + g.b = g.b + (g.a : ℂ) * h.b
        exact add_comm _ _
    change orbitCoordinates (left (chart h)) = U (orbitCoordinates (chart h))
    rw [he, orbitCoordinates_eq ρ hρ, orbitCoordinates_eq ρ hρ, map_mul]
    rfl
  have hdg : DifferentiableAt ℝ orbitCoordinates (chart g) :=
    (orbitCoordinates_smooth _ g.a.ne_zero).differentiableAt (by simp)
  have hd₁ : DifferentiableAt ℝ orbitCoordinates (1, 0) :=
    (orbitCoordinates_smooth (1, 0) one_ne_zero).differentiableAt (by simp)
  have hdleft : HasFDerivAt left L (1, 0) := L.hasFDerivAt.add_const _
  have hdl : HasFDerivAt (orbitCoordinates ∘ left)
      ((fderiv ℝ orbitCoordinates (chart g)).comp L) (1, 0) := by
    have hdg' : HasFDerivAt orbitCoordinates (fderiv ℝ orbitCoordinates (chart g))
        (left (1, 0)) := by rw [hleft]; exact hdg.hasFDerivAt
    exact hdg'.comp _ hdleft
  have hdr : HasFDerivAt (U ∘ orbitCoordinates)
      (U.comp (fderiv ℝ orbitCoordinates (1, 0))) (1, 0) :=
    U.hasFDerivAt.comp _ hd₁.hasFDerivAt
  have hd := DFunLike.congr_fun
    (hdl.fderiv.symm.trans (hfun.fderiv_eq.trans hdr.fderiv)) Y
  change fderiv ℝ orbitCoordinates (chart g) (field Y (chart g)) =
    ρ g (fderiv ℝ orbitCoordinates (1, 0) Y) at hd
  change ⟪orbitCoordinates (chart g), fderiv ℝ orbitCoordinates (chart g)
    (field Y (chart g))⟫_ℂ = _
  rw [orbitCoordinates_eq ρ hρ g, hd,
    show v = orbitCoordinates (1, 0) from (orbitCoordinates_one ρ hρ).symm]
  exact (ρ g).inner_map_map _ _

private lemma orbit_inner_re_zero (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f)
    (X : P) : (⟪v, fderiv ℝ orbitCoordinates (1, 0) X⟫_ℂ).re = 0 := by
  have hc : (fun p : P => ⟪orbitCoordinates p, orbitCoordinates p⟫_ℂ) =ᶠ[𝓝 (1, 0)]
      (fun _ => ⟪v, v⟫_ℂ) := by
    filter_upwards [chart_range_near_one.{uGroup}] with p hp
    obtain ⟨g, rfl⟩ := hp
    simp [orbitCoordinates_eq ρ hρ g, LinearIsometryEquiv.inner_map_map]
  have hd : DifferentiableAt ℝ orbitCoordinates (1, 0) :=
    (orbitCoordinates_smooth (1, 0) one_ne_zero).differentiableAt (by simp)
  have he := fderiv_inner_apply (𝕜 := ℂ) hd hd X
  have hzero : fderiv ℝ (fun p : P => ⟪orbitCoordinates p, orbitCoordinates p⟫_ℂ) (1, 0) = 0 :=
    hc.fderiv_eq.trans (by
      change fderiv ℝ (Function.const P ⟪v, v⟫_ℂ) (1, 0) = 0
      simp)
  rw [hzero, ContinuousLinearMap.zero_apply, orbitCoordinates_one ρ hρ] at he
  have he' := congrArg Complex.re he
  rw [Complex.zero_re, Complex.add_re] at he'
  change 0 = (⟪v, fderiv ℝ orbitCoordinates (1, 0) X⟫_ℂ).re +
    (⟪fderiv ℝ orbitCoordinates (1, 0) X, v⟫_ℂ).re at he'
  have hs :
      (⟪fderiv ℝ orbitCoordinates (1, 0) X, v⟫_ℂ).re =
        (⟪v, fderiv ℝ orbitCoordinates (1, 0) X⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  linarith

private lemma translation_moment (b : ℂ) :
    ⟪v, fderiv ℝ orbitCoordinates (1, 0) (0, b)⟫_ℂ =
      (↑b.re : ℂ) * Complex.I * ⟪v, v⟫_ℂ := by
  let d := fderiv ℝ orbitCoordinates (1, 0) (0, b)
  let c : ℂ := ↑b.re * Complex.I
  let k (z : ℂ) : ℂ := (↑(b * (z - 1)).re : ℂ) * Complex.I * gaussian z * gaussian z
  have hOdd : ∫ z, k z = 0 := by
    let f (z : ℂ) := k (z + 1)
    have ht : ∫ z, f z = ∫ z, k z := integral_add_right_eq_self k 1
    have hf (z : ℂ) : f (-z) = -f z := by
      have hg : gaussian (-z + 1) = gaussian (z + 1) := by
        simp [gaussian]
      simp [f, k, hg] <;> ring
    have hneg : (∫ z, f z) = -(∫ z, f z) := calc
      _ = ∫ z, f (-z) := (integral_neg_eq_self f (volume : Measure ℂ)).symm
      _ = ∫ z, -f z := integral_congr_ae (Eventually.of_forall hf)
      _ = _ := integral_neg _
    have hzero : (∫ z, f z) = 0 := by linear_combination (1 / 2 : ℂ) * hneg
    exact ht ▸ hzero
  have hae : (fun z => ⟪v z, d z⟫_ℂ - c * ⟪v z, v z⟫_ℂ) =ᵐ[volume] k := by
    filter_upwards [orbit_translation_ae b, gaussian_memLp.coeFn_toLp] with z hd hv
    change v z = gaussian z at hv
    change d z = ((↑(b * z).re : ℂ) * Complex.I) * gaussian z at hd
    rw [hd, hv]
    simp only [RCLike.inner_apply, gaussian, Complex.star_def, Complex.conj_ofReal]
    simp only [k, c, mul_sub, mul_one, Complex.sub_re, Complex.ofReal_sub, gaussian]
    ring
  have hz := (integral_congr_ae hae).trans hOdd
  rw [integral_sub (L2.integrable_inner (𝕜 := ℂ) v d)
    ((L2.integrable_inner (𝕜 := ℂ) v v).const_mul c), integral_const_mul,
    ← L2.inner_def, ← L2.inner_def] at hz
  exact sub_eq_zero.mp hz

private lemma inner_v_self : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) :=
  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).trans (Complex.ofReal_pow _ _).symm

private lemma horizontal_pairing_im (w z : Hilbert)
    (hw : (⟪v, w⟫_ℂ).re = 0) (hz : (⟪v, z⟫_ℂ).re = 0) :
    (⟪w - (⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ) • v,
      z - (⟪v, z⟫_ℂ / ⟪v, v⟫_ℂ) • v⟫_ℂ).im = (⟪w, z⟫_ℂ).im := by
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v_ne_zero))
  have h0 : ⟪v, z - (⟪v, z⟫_ℂ / ⟪v, v⟫_ℂ) • v⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]
  have hre : (⟪v, z⟫_ℂ / ⟪v, v⟫_ℂ).re = 0 := by
    rw [inner_v_self, Complex.div_ofReal_re, hz, zero_div]
  have hw' : (⟪w, v⟫_ℂ).re = 0 := (inner_re_symm (𝕜 := ℂ) w v).trans hw
  rw [inner_sub_left, inner_smul_left, h0, mul_zero, sub_zero, inner_sub_right,
    inner_smul_right, Complex.sub_im, Complex.mul_im, hre, hw', zero_mul, mul_zero, add_zero, sub_zero]

private lemma gaussian_pairing (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f)
    (X Y : TangentSpace 𝓘(ℝ, ℂ × ℂ) (1 : Affine)) :
    (⟪horizontalDerivative ρ v X, horizontalDerivative ρ v Y⟫_ℂ).im =
      (‖v‖ ^ 2 / 2) *
        (((X : ℂ × ℂ).2 * (Y : ℂ × ℂ).1).re - ((Y : ℂ × ℂ).2 * (X : ℂ × ℂ).1).re) := by
  have hs : ContDiffAt ℝ 2 orbitCoordinates (1, 0) :=
    (orbitCoordinates_smooth (1, 0) one_ne_zero).of_le (WithTop.coe_le_coe.mpr le_top)
  let D := fderiv ℝ orbitCoordinates (1, 0)
  let b : ℂ := (Y : P).1 * (X : P).2 - (X : P).1 * (Y : P).2
  have h := bracket_identity orbitCoordinates hs (orbit_inner_constant ρ hρ) (X : P) (Y : P)
  change (⟪D (X : P), D (Y : P)⟫_ℂ - ⟪D (Y : P), D (X : P)⟫_ℂ) =
    ⟪orbitCoordinates (1, 0), D (0, b)⟫_ℂ at h
  rw [orbitCoordinates_one ρ hρ, translation_moment b] at h
  have hi := congrArg Complex.im h
  have hsym : (⟪D (Y : P), D (X : P)⟫_ℂ).im = -(⟪D (X : P), D (Y : P)⟫_ℂ).im :=
    inner_im_symm (𝕜 := ℂ) _ _
  rw [Complex.sub_im, hsym, inner_v_self] at hi
  have hi' : (⟪D (X : P), D (Y : P)⟫_ℂ).im - -(⟪D (X : P), D (Y : P)⟫_ℂ).im =
      b.re * ‖v‖ ^ 2 := by
    simpa only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero] using hi
  let hor (w : Hilbert) : Hilbert := w - (⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ) • v
  have hh (Z : TangentSpace 𝓘(ℝ, ℂ × ℂ) (1 : Affine.{uGroup})) :
      horizontalDerivative ρ v Z = hor (D (Z : P)) :=
    congrArg hor (orbit_mfderiv.{uGroup, 0} ρ hρ Z)
  have him : (⟪hor (D (X : P)), hor (D (Y : P))⟫_ℂ).im = (⟪D (X : P), D (Y : P)⟫_ℂ).im :=
    horizontal_pairing_im _ _ (orbit_inner_re_zero ρ hρ X) (orbit_inner_re_zero ρ hρ Y)
  rw [hh X, hh Y, him]
  have hb : b.re = ((X : P).2 * (Y : P).1).re - ((Y : P).2 * (X : P).1).re := by
    rw [show b = _ from rfl, Complex.sub_re, mul_comm (Y : P).1, mul_comm (X : P).1]
  rw [← hb]
  linear_combination (1 / 2 : ℝ) * hi'

private lemma symplectic (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f) :
    IsSymplecticOrbit (E := ℂ × ℂ) ρ v := by
  intro X hX
  change ℂ × ℂ at X
  have hnorm : ‖v‖ ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr v_ne_zero)) two_ne_zero
  have hpair (Y : ℂ × ℂ) := (gaussian_pairing ρ hρ X Y).symm.trans (hX Y)
  have hfirst : X.1 = 0 := by
    have hh := (mul_eq_zero.mp (hpair (0, star X.1))).resolve_left hnorm
    have hh' : -((star X.1 * X.1).re) = 0 := by
      simpa only [mul_zero, Complex.zero_re, zero_sub] using hh
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, neg_eq_zero] at hh'
    exact Complex.normSq_eq_zero.mp hh'
  have hsecond : X.2 = 0 := by
    have hh := (mul_eq_zero.mp (hpair (star X.2, 0))).resolve_left hnorm
    have hh' : (X.2 * star X.2).re = 0 := by simpa only [zero_mul, Complex.zero_re, sub_zero] using hh
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hh'
    exact Complex.normSq_eq_zero.mp hh'
  have hx : X = 0 := Prod.ext hfirst hsecond
  have hz : horizontalDerivative ρ v (0 : TangentSpace 𝓘(ℝ, ℂ × ℂ) (1 : Affine)) = 0 := by
    simp only [horizontalDerivative, map_zero]
    change (0 : Hilbert) - (⟪v, (0 : Hilbert)⟫_ℂ / ⟪v, v⟫_ℂ) • v = 0
    rw [inner_zero_right, zero_div, zero_smul, sub_zero]
  exact hx ▸ hz

private lemma trivialStabilizer (ρ : Affine →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hρ : ∀ g f, (ρ g f : ℂ → ℂ) =ᵐ[volume] transformed g f) :
    lineStabilizer ρ v v_ne_zero = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  have he : LinearMap.GeneralLinearGroup.ofLinearEquiv (ρ g).toLinearEquiv •
      Projectivization.mk ℂ v v_ne_zero = Projectivization.mk ℂ v v_ne_zero := hg
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at he
  obtain ⟨c, hc⟩ := he
  change (c : ℂ) • v = ρ g v at hc
  have hae : transformed g gaussian =ᵐ[volume] (fun z => (c : ℂ) * gaussian z) := by
    have hg' := (qmp_dilation _ g.a.ne_zero).ae gaussian_memLp.coeFn_toLp
    filter_upwards [hρ g v, hg', Lp.coeFn_smul (c : ℂ) v, gaussian_memLp.coeFn_toLp]
      with z ht hv' hs hv''
    change v ((g.a : ℂ) * z) = gaussian ((g.a : ℂ) * z) at hv'
    change v z = gaussian z at hv''
    rw [← hc] at ht
    change (↑((c : ℂ) • v) : ℂ → ℂ) z = weight g z * v ((g.a : ℂ) * z) at ht
    change weight g z * gaussian ((g.a : ℂ) * z) = _
    rw [← hv', ← ht, hs, Pi.smul_apply, smul_eq_mul, hv'']
  have hpt := (Continuous.ae_eq_iff_eq (volume : Measure ℂ)
    (by unfold transformed weight gaussian; fun_prop) (by unfold gaussian; fun_prop)).mp hae
  have hn (z : ℂ) : ‖(g.a : ℂ)‖ * Real.exp (-‖(g.a : ℂ) * z - 1‖ ^ 2 / 2) =
      ‖(c : ℂ)‖ * Real.exp (-‖z - 1‖ ^ 2 / 2) := by
    simpa only [transformed, gaussian, norm_mul, norm_weight, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] using congrArg norm (congrFun hpt z)
  have hcNorm : ‖(g.a : ℂ)‖ = ‖(c : ℂ)‖ := by
    have hz := hn 0
    simp only [mul_zero] at hz
    exact mul_right_cancel₀ (Real.exp_pos _).ne' hz
  have ha : g.a = 1 := by
    apply Units.ext
    have hz := hn 1
    rw [← hcNorm] at hz
    have hh := Real.exp_injective (mul_left_cancel₀ (norm_ne_zero_iff.mpr g.a.ne_zero) hz)
    simp only [mul_one, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div] at hh
    have hzero : ‖(g.a : ℂ) - 1‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hcOne : (c : ℂ) = 1 := by
    have hz := congrFun hpt 0
    simp only [transformed, weight, ha, Units.val_one, norm_one, mul_zero, Complex.zero_re,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hz
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (hz.symm.trans (one_mul _).symm)
  have hb : g.b = 0 := by
    by_contra hb
    let z : ℂ := (Real.pi : ℂ) / g.b
    have hz := congrFun hpt z
    have hbz : g.b * z = (Real.pi : ℂ) := by dsimp [z]; field_simp
    simp only [transformed, weight, ha, hcOne, Units.val_one, norm_one, Complex.ofReal_one,
      one_mul, hbz, Complex.ofReal_re, Complex.exp_pi_mul_I] at hz
    have hz0 : gaussian z = 0 := by
      apply (mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0))
      linear_combination -hz
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne' hz0
  exact Subgroup.mem_bot.mpr (Affine.ext' ha hb)

private abbrev ModelLift := ULift.{uModel} (ℂ × ℂ)
private abbrev HilbertLift := ULift.{uHilbert} Hilbert

private instance : InnerProductSpace ℂ HilbertLift.{uHilbert} where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := inner_add_left _ _ _
  smul_left x y c := inner_smul_left _ _ _

private def chartLift (g : Affine.{uGroup}) : ModelLift.{uModel} := ⟨chart g⟩

private lemma open_chartLift : IsOpenEmbedding (chartLift : Affine.{uGroup} → ModelLift.{uModel}) :=
  Homeomorph.ulift.symm.isOpenEmbedding.comp open_chart

private instance : ChartedSpace ModelLift.{uModel} Affine.{uGroup} := open_chartLift.singletonChartedSpace

private lemma smooth_chartLift :
    ContMDiff 𝓘(ℝ, ModelLift.{uModel}) 𝓘(ℝ, ModelLift.{uModel}) ∞ (chartLift : Affine.{uGroup} → ModelLift.{uModel}) :=
  contMDiff_isOpenEmbedding (I := 𝓘(ℝ, ModelLift.{uModel})) open_chartLift

private lemma smooth_base :
    ContMDiff 𝓘(ℝ, ModelLift.{uModel}) 𝓘(ℝ, ℂ × ℂ) ∞ (@id Affine.{uGroup}) :=
  ContMDiff.of_comp_isOpenEmbedding open_chart
    ((ContinuousLinearEquiv.ulift : ModelLift.{uModel} ≃L[ℝ] ℂ × ℂ).contDiff.contMDiff.comp smooth_chartLift)

private lemma smooth_lift :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ModelLift.{uModel}) ∞ (@id Affine.{uGroup}) :=
  ContMDiff.of_comp_isOpenEmbedding open_chartLift
    ((ContinuousLinearEquiv.ulift : ModelLift.{uModel} ≃L[ℝ] ℂ × ℂ).symm.contDiff.contMDiff.comp smooth_chart)

private instance : IsManifold 𝓘(ℝ, ModelLift.{uModel}) ∞ Affine.{uGroup} :=
  open_chartLift.isManifold_singleton

private instance : LieGroup 𝓘(ℝ, ModelLift.{uModel}) ∞ Affine.{uGroup} where
  contMDiff_mul := by
    have hm : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p : Affine.{uGroup} × Affine.{uGroup} => p.1 * p.2) :=
      contMDiff_mul 𝓘(ℝ, ℂ × ℂ) ∞
    exact smooth_lift.comp (hm.comp (smooth_base.prodMap smooth_base))
  contMDiff_inv := by
    have hi : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun g : Affine.{uGroup} => g⁻¹) :=
      contMDiff_inv 𝓘(ℝ, ℂ × ℂ) ∞
    exact smooth_lift.comp (hi.comp smooth_base)

private def hilbertDown : HilbertLift.{uHilbert} ≃ₗᵢ[ℂ] Hilbert :=
  LinearIsometryEquiv.ulift ℂ Hilbert

private def isoLift (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert)) :
    Affine.{uGroup} →* (HilbertLift.{uHilbert} ≃ₗᵢ[ℂ] HilbertLift.{uHilbert}) where
  toFun g := hilbertDown.trans ((ρ g).trans hilbertDown.symm)
  map_one' := by rw [map_one]; ext x; rfl
  map_mul' g h := by rw [map_mul]; ext x; rfl

private lemma liftIrreducible (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert)) (hirr : IsIrreducible ρ) :
    IsIrreducible (isoLift ρ : Affine.{uGroup} →* (HilbertLift.{uHilbert} ≃ₗᵢ[ℂ] HilbertLift.{uHilbert})) := by
  intro W hW hinv
  let e : HilbertLift.{uHilbert} ≃ₗᵢ[ℂ] Hilbert := hilbertDown
  let S := W.comap e.symm.toLinearMap
  have hclosed : IsClosed (S : Set Hilbert) := hW.preimage e.symm.continuous
  have hstable (g : Affine.{uGroup}) (w : Hilbert) (hw : w ∈ S) : ρ g w ∈ S :=
    hinv g (e.symm w) hw
  have hmem (w : HilbertLift.{uHilbert}) : w ∈ W ↔ e w ∈ S := by
    change w ∈ W ↔ e.symm (e w) ∈ W
    rw [e.symm_apply_apply]
  rcases hirr S hclosed hstable with h | h
  · left
    apply W.eq_bot_iff.mpr
    intro w hw
    have hh := S.eq_bot_iff.mp h (e w) ((hmem w).mp hw)
    exact e.injective (hh.trans e.map_zero.symm)
  · right
    ext w
    rw [hmem, h]
    exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩

private lemma liftSmooth (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hs : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert) ∞ (fun g => ρ g v)) :
    ContMDiff 𝓘(ℝ, ModelLift.{uModel}) 𝓘(ℝ, HilbertLift.{uHilbert}) ∞ (fun g => isoLift ρ g ⟨v⟩) :=
  (ContinuousLinearEquiv.ulift : HilbertLift.{uHilbert} ≃L[ℝ] Hilbert).symm.contDiff.contMDiff.comp
    (hs.comp smooth_base)

private lemma liftSymplectic (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (ho : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Hilbert) ∞ (fun g => ρ g v))
    (hs : IsSymplecticOrbit (E := ℂ × ℂ) ρ v) :
    IsSymplecticOrbit (E := ModelLift.{uModel}) (isoLift ρ) (⟨v⟩ : HilbertLift.{uHilbert}) := by
  let I := 𝓘(ℝ, ℂ × ℂ)
  let J := 𝓘(ℝ, ModelLift.{uModel})
  let A := mfderiv J I (@id Affine.{uGroup}) (1 : Affine.{uGroup})
  let B := mfderiv I J (@id Affine.{uGroup}) (1 : Affine.{uGroup})
  have hab : A.comp B = ContinuousLinearMap.id ℝ (TangentSpace I (1 : Affine.{uGroup})) := by
    have hcomp := mfderiv_comp (I := I) (I' := J) (I'' := I) (1 : Affine.{uGroup})
      ((smooth_base (1 : Affine.{uGroup})).mdifferentiableAt (by simp))
      ((smooth_lift (1 : Affine.{uGroup})).mdifferentiableAt (by simp))
    exact hcomp.symm.trans mfderiv_id
  have hAB (x : TangentSpace I (1 : Affine.{uGroup})) : A (B x) = x :=
    DFunLike.congr_fun hab x
  let e : HilbertLift.{uHilbert} ≃L[ℝ] Hilbert := ContinuousLinearEquiv.ulift
  have hdiff (x : TangentSpace J (1 : Affine.{uGroup})) :
      e (mfderiv J 𝓘(ℝ, HilbertLift.{uHilbert}) (fun g => isoLift ρ g (⟨v⟩ : HilbertLift.{uHilbert})) 1 x) =
        mfderiv I 𝓘(ℝ, Hilbert) (fun g => ρ g v) 1 (A x) := by
    let F : Affine.{uGroup} → Hilbert := fun g => ρ g v
    let F' : Affine.{uGroup} → Hilbert := F ∘ id
    have h₁ := mfderiv_comp_apply (I := J) (I' := 𝓘(ℝ, Hilbert))
      (I'' := 𝓘(ℝ, HilbertLift.{uHilbert})) (1 : Affine.{uGroup})
      (f := F') (g := e.symm)
      e.symm.differentiableAt.mdifferentiableAt
      (((ho.comp smooth_base) _).mdifferentiableAt (by simp)) x
    have h₂ := mfderiv_comp_apply (I := J) (I' := I) (I'' := 𝓘(ℝ, Hilbert))
      (1 : Affine.{uGroup}) (f := id) (g := F)
      ((ho _).mdifferentiableAt (by simp)) ((smooth_base _).mdifferentiableAt (by simp)) x
    have h₃ : mfderiv 𝓘(ℝ, Hilbert) 𝓘(ℝ, HilbertLift.{uHilbert})
        e.symm (F' 1) = e.symm.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv, e.symm.fderiv]
    have h₄ := congrArg (fun L : Hilbert →L[ℝ] HilbertLift.{uHilbert} =>
      e (L (mfderiv J 𝓘(ℝ, Hilbert) F' 1 x))) h₃
    have h₅ := e.apply_symm_apply (mfderiv J 𝓘(ℝ, Hilbert) F' 1 x)
    exact (congrArg (fun z : HilbertLift.{uHilbert} => e z) h₁).trans
      (h₄.trans (h₅.trans h₂))
  have hhoriz (x : TangentSpace J (1 : Affine.{uGroup})) :
      (horizontalDerivative (isoLift ρ) (⟨v⟩ : HilbertLift.{uHilbert}) x).down =
        horizontalDerivative ρ v (A x) := by
    unfold horizontalDerivative
    dsimp only
    change (mfderiv J 𝓘(ℝ, HilbertLift.{uHilbert}) (fun g => isoLift ρ g (⟨v⟩ : HilbertLift.{uHilbert})) 1 x).down -
      (⟪v, (mfderiv J 𝓘(ℝ, HilbertLift.{uHilbert}) (fun g => isoLift ρ g (⟨v⟩ : HilbertLift.{uHilbert})) 1 x).down⟫_ℂ /
        ⟪v, v⟫_ℂ) • v = _
    exact congrArg (fun w : Hilbert => w - (⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ) • v) (hdiff x)
  intro x hx
  apply ULift.down_injective
  rw [hhoriz]
  apply hs (A x)
  intro y
  have hy := hx (B y)
  change (⟪(horizontalDerivative (isoLift ρ) (⟨v⟩ : HilbertLift.{uHilbert}) x).down,
    (horizontalDerivative (isoLift ρ) (⟨v⟩ : HilbertLift.{uHilbert}) (B y)).down⟫_ℂ).im = 0 at hy
  rwa [hhoriz, hhoriz, hAB] at hy

private lemma liftStabilizer (ρ : Affine.{uGroup} →* (Hilbert ≃ₗᵢ[ℂ] Hilbert))
    (hv : (⟨v⟩ : HilbertLift.{uHilbert}) ≠ 0) :
    lineStabilizer (isoLift ρ) (⟨v⟩ : HilbertLift.{uHilbert}) hv = lineStabilizer ρ v v_ne_zero := by
  ext g
  change (LinearMap.GeneralLinearGroup.ofLinearEquiv (isoLift ρ g).toLinearEquiv •
    Projectivization.mk ℂ (⟨v⟩ : HilbertLift.{uHilbert}) hv = Projectivization.mk ℂ (⟨v⟩ : HilbertLift.{uHilbert}) hv) ↔
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (ρ g).toLinearEquiv •
      Projectivization.mk ℂ v v_ne_zero = Projectivization.mk ℂ v v_ne_zero)
  simp only [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
  exact exists_congr fun c => ⟨congrArg ULift.down, congrArg ULift.up⟩

theorem disproof : ¬ (type_of% @OMA.S_mo_410472.main.{uGroup, uModel, uHilbert}) := by
  intro h
  obtain ⟨ρ, hρ⟩ := affineRepresentation.{uGroup}
  have hvSmooth := smoothOrbit ρ hρ
  have hv : (⟨v⟩ : HilbertLift.{uHilbert}) ≠ 0 := fun he => v_ne_zero (congrArg ULift.down he)
  letI : FiniteDimensional ℝ ModelLift.{uModel} :=
    FiniteDimensional.of_injective (ULift.moduleEquiv : ModelLift.{uModel} ≃ₗ[ℝ] ℂ × ℂ).toLinearMap
      ULift.moduleEquiv.injective
  have hInf : ¬ FiniteDimensional ℂ HilbertLift.{uHilbert} := fun _ =>
    infinite (FiniteDimensional.of_injective
      (ULift.moduleEquiv.symm : Hilbert ≃ₗ[ℂ] HilbertLift.{uHilbert}).toLinearMap ULift.moduleEquiv.symm.injective)
  have hs : SimplyConnectedSpace (Affine.{uGroup} ⧸ lineStabilizer (isoLift ρ) _ hv) :=
    h (G := Affine.{uGroup}) (E := ModelLift.{uModel}) (H := HilbertLift.{uHilbert}) hInf (isoLift ρ)
      (fun w => continuous_uliftUp.comp (stronglyContinuous ρ hρ hvSmooth w.down))
      (liftIrreducible ρ (irreducible ρ hρ)) ⟨v⟩ hv (liftSmooth ρ hvSmooth)
      (liftSymplectic ρ hvSmooth (symplectic ρ hρ))
  rw [liftStabilizer ρ hv, trivialStabilizer ρ hρ] at hs
  exact notSimplyConnectedQuotientBot hs

end AffineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410472.main) :=
  AffineCounterexample.disproof
