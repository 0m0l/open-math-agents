import OMAStatements.S_mo_183196

open MeasureTheory OMA.S_mo_183196
open scoped Topology

namespace MO183196Proof

/-! ### Part 1: Sphere measure, `O(3)`-invariance, rotation generators `L_k`, Casimir identity,
and Poincaré compactification decomposition -/

private lemma sphere_norm (p : S2) : ‖p.1‖ = 1 := by
  have h := p.2
  simp only [Metric.mem_sphere, dist_zero_right] at h
  exact h

private lemma sphere_ne_zero (p : S2) : p.1 ≠ 0 := by
  intro h; have := sphere_norm p; simp [h] at this

private lemma e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sphere_coord_sq (p : S2) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have h := e3_norm_sq p.1
  rw [sphere_norm p, one_pow] at h
  linarith

private lemma radialProj_of_ne_zero {x : E3} (hx : x ≠ 0) :
    (radialProj x).1 = ‖x‖⁻¹ • x := by
  simp [radialProj, hx]

private lemma radialProj_sphere (p : S2) : radialProj p.1 = p := by
  ext1
  rw [radialProj_of_ne_zero (sphere_ne_zero p), sphere_norm p, inv_one, one_smul]

private lemma radialProj_smul_pos {x : E3} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    radialProj (t • x) = radialProj x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  ext1
  rw [radialProj_of_ne_zero htx, radialProj_of_ne_zero hx, norm_smul, Real.norm_of_nonneg ht.le,
    smul_smul]
  congr 1
  field_simp [ht.ne', norm_ne_zero_iff.mpr hx]

private lemma radialExt_eq_of_ne_zero {E : Type*} [Zero E] (f : S2 → E) {x : E3} (hx : x ≠ 0) :
    radialExt f x = f (radialProj x) := by
  simp [radialExt, hx]

private lemma radialExt_sphere {E : Type*} [Zero E] (f : S2 → E) (p : S2) :
    radialExt f p.1 = f p := by
  rw [radialExt_eq_of_ne_zero f (sphere_ne_zero p), radialProj_sphere]

private lemma radialExt_smul_pos {E : Type*} [Zero E] (f : S2 → E) {x : E3} (hx : x ≠ 0)
    {t : ℝ} (ht : 0 < t) : radialExt f (t • x) = radialExt f x := by
  rw [radialExt_eq_of_ne_zero f (smul_ne_zero ht.ne' hx), radialExt_eq_of_ne_zero f hx,
    radialProj_smul_pos hx ht]

private lemma continuousOn_radialProj : ContinuousOn radialProj {x : E3 | x ≠ 0} := by
  have hcont : ContinuousOn (fun x : E3 => (‖x‖⁻¹ • x : E3)) {x : E3 | x ≠ 0} :=
    (continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr hx).smul continuousOn_id
  have hval : ContinuousOn (fun x : E3 => (radialProj x).1) {x : E3 | x ≠ 0} :=
    hcont.congr fun x hx => radialProj_of_ne_zero hx
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hval) _)

private lemma measurable_radialProj : Measurable radialProj := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hsplit : radialProj ⁻¹' U =
      (if basePt ∈ U then ({0} : Set E3) else ∅) ∪ ({x : E3 | x ≠ 0} ∩ radialProj ⁻¹' U) := by
    ext x
    by_cases hx : x = 0
    · subst hx
      by_cases hmem : basePt ∈ U <;> simp [radialProj, hmem]
    · simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_singleton 0
    · exact MeasurableSet.empty
  · exact (continuousOn_radialProj.isOpen_inter_preimage isOpen_ne hU).measurableSet

private instance instIsFiniteMeasureSphere : IsFiniteMeasure sphereMeasure where
  measure_univ_lt_top := by
    rw [sphereMeasure, Measure.map_apply measurable_radialProj MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top

private instance instIsOpenPosMeasureSphere : Measure.IsOpenPosMeasure sphereMeasure where
  open_pos U hU hne := by
    obtain ⟨p, hp⟩ := hne
    have hVopen : IsOpen ((Metric.ball (0 : E3) 1 \ {0}) ∩ radialProj ⁻¹' U) := by
      have h1 : IsOpen (Metric.ball (0 : E3) 1 \ {0}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hsub : Metric.ball (0 : E3) 1 \ {0} ⊆ {x : E3 | x ≠ 0} := fun x hx => hx.2
      exact (continuousOn_radialProj.mono hsub).isOpen_inter_preimage h1 hU
    have hVne : ((Metric.ball (0 : E3) 1 \ {0}) ∩ radialProj ⁻¹' U).Nonempty := by
      refine ⟨(1 / 2 : ℝ) • p.1, ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
          sphere_norm p, mul_one]
        norm_num
      · exact smul_ne_zero (by norm_num) (sphere_ne_zero p)
      · show radialProj ((1 / 2 : ℝ) • p.1) ∈ U
        rw [radialProj_smul_pos (sphere_ne_zero p) (by norm_num), radialProj_sphere]
        exact hp
    have hpos : 0 < volume ((Metric.ball (0 : E3) 1 \ {0}) ∩ radialProj ⁻¹' U) :=
      hVopen.measure_pos volume hVne
    have hle : volume ((Metric.ball (0 : E3) 1 \ {0}) ∩ radialProj ⁻¹' U) ≤ sphereMeasure U := by
      rw [sphereMeasure, Measure.map_apply measurable_radialProj hU.measurableSet,
        Measure.restrict_apply (measurable_radialProj hU.measurableSet)]
      exact measure_mono fun x hx => ⟨hx.2, hx.1.1⟩
    exact ne_of_gt (lt_of_lt_of_le hpos hle)

private lemma sphereMeasure_univ_pos : 0 < sphereMeasure Set.univ := by
  have h := Measure.IsOpenPosMeasure.open_pos (μ := sphereMeasure) Set.univ isOpen_univ ⟨basePt, trivial⟩
  exact pos_iff_ne_zero.mpr h

private noncomputable def sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) (p : S2) : S2 :=
  ⟨R p.1, by rw [Metric.mem_sphere, dist_zero_right, R.norm_map, sphere_norm p]⟩

private lemma continuous_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) : Continuous (sphereMap R) :=
  Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _

private lemma measurePreserving_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereMap R) sphereMeasure sphereMeasure := by
  refine ⟨(continuous_sphereMap R).measurable, ?_⟩
  rw [sphereMeasure, Measure.map_map (continuous_sphereMap R).measurable measurable_radialProj]
  have hae : sphereMap R ∘ radialProj =ᵐ[volume.restrict (Metric.ball (0 : E3) 1)]
      radialProj ∘ R := by
    have hzero : volume.restrict (Metric.ball (0 : E3) 1) ({0} : Set E3) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton (0 : E3))]
      exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : E3))
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    have hx0 : x ≠ 0 := hx
    have hRx0 : R x ≠ 0 := fun h => hx0 (R.injective (by simpa using h))
    simp only [Function.comp_apply]
    ext1
    change R (radialProj x).1 = (radialProj (R x)).1
    rw [radialProj_of_ne_zero hx0, radialProj_of_ne_zero hRx0, R.norm_map, map_smul]
  rw [Measure.map_congr hae, ← Measure.map_map measurable_radialProj R.continuous.measurable]
  congr 1
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hpre : R ⁻¹' Metric.ball (0 : E3) 1 = Metric.ball (0 : E3) 1 := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  ext s hs
  rw [Measure.map_apply R.continuous.measurable hs, Measure.restrict_apply (R.continuous.measurable hs),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
    hmp.measure_preimage (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet, hpre]

/-! Basic `L²(S²)` helpers (`mkL2`, inner products, injectivity on continuous functions) -/

private lemma exists_bound_on_S2 {g : S2 → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, ∀ p : S2, ‖g p‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun p => hC p (Set.mem_univ p)⟩

private lemma memLp_of_continuous {g : S2 → ℝ} (hg : Continuous g) :
    MemLp g 2 sphereMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_on_S2 hg
  have htop : MemLp g ⊤ sphereMeasure :=
    memLp_top_of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact htop.mono_exponent le_top

private lemma mkL2_eq_toLp {g : S2 → ℝ} (hg : MemLp g 2 sphereMeasure) :
    mkL2 g = hg.toLp g := by
  unfold mkL2; exact dif_pos hg

private lemma mkL2_coeFn_ae {g : S2 → ℝ} (hg : MemLp g 2 sphereMeasure) :
    (mkL2 g : S2 → ℝ) =ᵐ[sphereMeasure] g := by
  rw [mkL2_eq_toLp hg]; exact hg.coeFn_toLp

private lemma inner_mkL2_eq_integral (u : L2S2) {g : S2 → ℝ} (hg : MemLp g 2 sphereMeasure) :
    @inner ℝ L2S2 _ u (mkL2 g) = ∫ p, u p * g p ∂sphereMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mkL2_coeFn_ae hg] with p hp
  simp [hp, mul_comm]

private lemma inner_mkL2_mkL2 {f g : S2 → ℝ} (hf : MemLp f 2 sphereMeasure)
    (hg : MemLp g 2 sphereMeasure) :
    @inner ℝ L2S2 _ (mkL2 f) (mkL2 g) = ∫ p, f p * g p ∂sphereMeasure := by
  rw [inner_mkL2_eq_integral _ hg]
  refine integral_congr_ae ?_
  filter_upwards [mkL2_coeFn_ae hf] with p hp
  rw [hp]

private lemma mkL2_add {f g : S2 → ℝ} (hf : MemLp f 2 sphereMeasure)
    (hg : MemLp g 2 sphereMeasure) :
    mkL2 (fun p => f p + g p) = mkL2 f + mkL2 g := by
  change mkL2 (f + g) = mkL2 f + mkL2 g
  rw [mkL2_eq_toLp (hf.add hg), mkL2_eq_toLp hf, mkL2_eq_toLp hg]
  exact MemLp.toLp_add hf hg

private lemma mkL2_sub {f g : S2 → ℝ} (hf : MemLp f 2 sphereMeasure)
    (hg : MemLp g 2 sphereMeasure) :
    mkL2 (fun p => f p - g p) = mkL2 f - mkL2 g := by
  change mkL2 (f - g) = mkL2 f - mkL2 g
  rw [mkL2_eq_toLp (hf.sub hg), mkL2_eq_toLp hf, mkL2_eq_toLp hg]
  exact MemLp.toLp_sub hf hg

private lemma mkL2_smul (c : ℝ) {f : S2 → ℝ} (hf : MemLp f 2 sphereMeasure) :
    mkL2 (fun p => c * f p) = c • mkL2 f := by
  change mkL2 (c • f) = c • mkL2 f
  rw [mkL2_eq_toLp (hf.const_smul c), mkL2_eq_toLp hf]
  exact MemLp.toLp_const_smul c hf

private lemma mkL2_zero : mkL2 (fun _ : S2 => (0 : ℝ)) = 0 := by
  have h0 : MemLp (0 : S2 → ℝ) 2 sphereMeasure := MemLp.zero
  change mkL2 (0 : S2 → ℝ) = 0
  rw [mkL2_eq_toLp h0]
  exact MemLp.toLp_zero h0

private lemma continuous_eq_of_mkL2_eq {f g : S2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : mkL2 f = mkL2 g) : f = g := by
  have hae : f =ᵐ[sphereMeasure] g := by
    have h1 := mkL2_coeFn_ae (memLp_of_continuous hf)
    have h2 := mkL2_coeFn_ae (memLp_of_continuous hg)
    rw [h] at h1
    exact h1.symm.trans h2
  ext p
  by_contra hne
  have hopen : IsOpen {q : S2 | f q ≠ g q} := isOpen_ne_fun hf hg
  have hpos : sphereMeasure {q : S2 | f q ≠ g q} ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos _ hopen ⟨p, hne⟩
  exact hpos (ae_iff.mp hae)

/-! Explicit rotation groups `rotMap k θ` and infinitesimal generators `rotVec k`, `rotDeriv k` -/

private noncomputable def e3Mk (a b c : ℝ) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => match i.1 with | 0 => a | 1 => b | _ => c)

private lemma e3Mk_apply_zero (a b c : ℝ) : e3Mk a b c 0 = a := rfl
private lemma e3Mk_apply_one (a b c : ℝ) : e3Mk a b c 1 = b := rfl
private lemma e3Mk_apply_two (a b c : ℝ) : e3Mk a b c 2 = c := rfl

private noncomputable def rotVecLinear (k : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun x := match k.1 with
    | 0 => e3Mk 0 (-x 2) (x 1)
    | 1 => e3Mk (x 2) 0 (-x 0)
    | _ => e3Mk (-x 1) (x 0) 0
  map_add' x y := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk] <;> ring
  map_smul' c x := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk]

private noncomputable def rotVec (k : Fin 3) : E3 →L[ℝ] E3 :=
  (rotVecLinear k).toContinuousLinearMap

private lemma rotVec_apply_0 (x : E3) : rotVec 0 x = e3Mk 0 (-x 2) (x 1) := rfl
private lemma rotVec_apply_1 (x : E3) : rotVec 1 x = e3Mk (x 2) 0 (-x 0) := rfl
private lemma rotVec_apply_2 (x : E3) : rotVec 2 x = e3Mk (-x 1) (x 0) 0 := rfl

private lemma inner_self_rotVec (k : Fin 3) (x : E3) : @inner ℝ E3 _ x (rotVec k x) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases k <;> simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring

private noncomputable def rotLinear (k : Fin 3) (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := match k.1 with
    | 0 => e3Mk (x 0) (Real.cos θ * x 1 - Real.sin θ * x 2) (Real.sin θ * x 1 + Real.cos θ * x 2)
    | 1 => e3Mk (Real.cos θ * x 0 + Real.sin θ * x 2) (x 1) (-Real.sin θ * x 0 + Real.cos θ * x 2)
    | _ => e3Mk (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1) (x 2)
  map_add' x y := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk] <;> ring
  map_smul' c x := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [e3Mk] <;> ring

private lemma rotLinear_norm (k : Fin 3) (θ : ℝ) (x : E3) : ‖rotLinear k θ x‖ = ‖x‖ := by
  have hsq : ‖rotLinear k θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [e3_norm_sq, e3_norm_sq]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    fin_cases k
    · simp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk_apply_zero, e3Mk_apply_one,
        e3Mk_apply_two]
      linear_combination (x 1 ^ 2 + x 2 ^ 2) * hsc
    · simp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk_apply_zero, e3Mk_apply_one,
        e3Mk_apply_two]
      linear_combination (x 0 ^ 2 + x 2 ^ 2) * hsc
    · simp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk_apply_zero, e3Mk_apply_one,
        e3Mk_apply_two]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsc
  nlinarith [norm_nonneg (rotLinear k θ x), norm_nonneg x]

private lemma rotLinear_comp_neg (k : Fin 3) (θ : ℝ) (x : E3) :
    rotLinear k (-θ) (rotLinear k θ x) = x := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp only [h0, h1, h2, rotLinear, LinearMap.coe_mk, AddHom.coe_mk, e3Mk, WithLp.ofLp_toLp,
      Fin.val_zero, Fin.val_one, Fin.val_two, Real.cos_neg, Real.sin_neg]
  · linear_combination x 1 * hsc
  · linear_combination x 2 * hsc
  · linear_combination x 0 * hsc
  · linear_combination x 2 * hsc
  · linear_combination x 0 * hsc
  · linear_combination x 1 * hsc

private noncomputable def rotMap (k : Fin 3) (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (rotLinear k θ) (rotLinear k (-θ))
      (by ext x : 1; simp only [LinearMap.comp_apply, LinearMap.id_apply]; simpa using rotLinear_comp_neg k (-θ) x)
      (by ext x : 1; simp only [LinearMap.comp_apply, LinearMap.id_apply]; exact rotLinear_comp_neg k θ x)
    norm_map' := rotLinear_norm k θ }

private lemma rotMap_apply (k : Fin 3) (θ : ℝ) (x : E3) :
    rotMap k θ x = rotLinear k θ x := rfl

private lemma rotMap_zero (k : Fin 3) (x : E3) : rotMap k 0 x = x := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [rotMap_apply, rotLinear, e3Mk]

private lemma hasDerivAt_rotMap (k : Fin 3) (x : E3) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => rotMap k t x) (rotVec k (rotMap k θ x)) θ := by
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => rotMap k t x i) (rotVec k (rotMap k θ x) i) θ := by
    intro i
    fin_cases k <;> fin_cases i <;>
      simp only [h0, h1, h2, rotMap_apply, rotLinear, rotVec, rotVecLinear,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        e3Mk, WithLp.ofLp_toLp, Fin.val_zero, Fin.val_one, Fin.val_two]
    · exact hasDerivAt_const θ (x 0)
    · exact (((Real.hasDerivAt_cos θ).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin θ).mul_const (x 2))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin θ).mul_const (x 1)).add
        ((Real.hasDerivAt_cos θ).mul_const (x 2))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_cos θ).mul_const (x 0)).add
        ((Real.hasDerivAt_sin θ).mul_const (x 2))).congr_deriv (by ring)
    · exact hasDerivAt_const θ (x 1)
    · exact ((((Real.hasDerivAt_sin θ).neg).mul_const (x 0)).add
        ((Real.hasDerivAt_cos θ).mul_const (x 2))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_cos θ).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin θ).mul_const (x 1))).congr_deriv (by ring)
    · exact (((Real.hasDerivAt_sin θ).mul_const (x 0)).add
        ((Real.hasDerivAt_cos θ).mul_const (x 1))).congr_deriv (by ring)
    · exact hasDerivAt_const θ (x 2)
  have hpi : HasDerivAt (fun t : ℝ => (WithLp.ofLp (rotMap k t x) : Fin 3 → ℝ))
      (WithLp.ofLp (rotVec k (rotMap k θ x))) θ :=
    hasDerivAt_pi.mpr hcoord
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi)

/-- The angular momentum derivative `L_k u(p) = D_{e_k × p} u(p)` on `S²`. -/
private noncomputable def rotDeriv (k : Fin 3) (u : S2 → ℝ) (p : S2) : ℝ :=
  fderiv ℝ (radialExt u) p.1 (rotVec k p.1)

private lemma hasDerivAt_comp_rotMap {u : S2 → ℝ} (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0})
    (k : Fin 3) (p : S2) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => u (sphereMap (rotMap k t) p))
      (rotDeriv k u (sphereMap (rotMap k θ) p)) θ := by
  have hfun : (fun t : ℝ => u (sphereMap (rotMap k t) p)) =
      fun t : ℝ => radialExt u (rotMap k t p.1) := by
    ext t; exact (radialExt_sphere u (sphereMap (rotMap k t) p)).symm
  rw [hfun]
  have hne : rotMap k θ p.1 ≠ 0 := sphere_ne_zero (sphereMap (rotMap k θ) p)
  have hdiff : DifferentiableAt ℝ (radialExt u) (rotMap k θ p.1) :=
    (hu.contDiffAt (isOpen_ne.mem_nhds hne)).differentiableAt (by norm_num)
  exact hdiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_rotMap k p.1 θ)

private lemma continuous_of_contDiffOn_radialExt {u : S2 → ℝ} {m : WithTop ℕ∞}
    (hu : ContDiffOn ℝ m (radialExt u) {x : E3 | x ≠ 0}) : Continuous u := by
  have hfun : u = fun p : S2 => radialExt u p.1 := by ext p; exact (radialExt_sphere u p).symm
  rw [hfun]
  exact hu.continuousOn.comp_continuous continuous_subtype_val (fun p => sphere_ne_zero p)

private lemma radialExt_rotDeriv_eq {u : S2 → ℝ}
    (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0}) (k : Fin 3) {x : E3} (hx : x ≠ 0) :
    radialExt (rotDeriv k u) x = fderiv ℝ (radialExt u) x (rotVec k x) := by
  rw [radialExt_eq_of_ne_zero _ hx, rotDeriv]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set p : S2 := radialProj x
  have hpx : p.1 = ‖x‖⁻¹ • x := radialProj_of_ne_zero hx
  have hev : (fun y : E3 => radialExt u (‖x‖⁻¹ • y)) =ᶠ[𝓝 x] radialExt u := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact radialExt_smul_pos u hy (inv_pos.mpr hnx)
  have hdiff_p : DifferentiableAt ℝ (radialExt u) p.1 :=
    (hu.contDiffAt (isOpen_ne.mem_nhds (sphere_ne_zero p))).differentiableAt (by norm_num)
  have hdiff_p' : HasFDerivAt (radialExt u) (fderiv ℝ (radialExt u) p.1) (‖x‖⁻¹ • x) :=
    hpx ▸ hdiff_p.hasFDerivAt
  have hsmul : HasFDerivAt (fun y : E3 => ‖x‖⁻¹ • y)
      ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul ‖x‖⁻¹
  have hcomp : HasFDerivAt (fun y : E3 => radialExt u (‖x‖⁻¹ • y))
      ((fderiv ℝ (radialExt u) p.1).comp ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E3)) x :=
    hdiff_p'.comp x hsmul
  have hfderiv_eq := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  have hlin := congrArg (fun L : E3 →L[ℝ] ℝ => L (rotVec k x)) hfderiv_eq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] at hlin
  rw [hlin, ← map_smul, ← hpx]

private lemma contDiffOn_rotDeriv {u : S2 → ℝ} {m : ℕ}
    (hu : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (radialExt u) {x : E3 | x ≠ 0}) (k : Fin 3) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (radialExt (rotDeriv k u)) {x : E3 | x ≠ 0} := by
  have hu1 : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0} :=
    hu.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have heq : Set.EqOn (radialExt (rotDeriv k u))
      (fun x : E3 => fderiv ℝ (radialExt u) x (rotVec k x)) {x : E3 | x ≠ 0} :=
    fun _ hx => radialExt_rotDeriv_eq hu1 k hx
  refine ContDiffOn.congr ?_ heq
  have hfderiv : ContDiffOn ℝ (m : WithTop ℕ∞) (fderiv ℝ (radialExt u)) {x : E3 | x ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by simp)
  exact hfderiv.clm_apply (rotVec k).contDiff.contDiffOn

private lemma rotDeriv_isSmoothOnS2 {u : S2 → ℝ} (hu : IsSmoothOnS2 u) (k : Fin 3) :
    IsSmoothOnS2 (rotDeriv k u) := by
  rw [IsSmoothOnS2, contDiffOn_infty]
  intro m
  exact contDiffOn_rotDeriv (hu.of_le (by exact_mod_cast le_top)) k

/-- Skew-adjointness of `L_k = rotDeriv k` on `S²`. -/
private lemma integral_rotDeriv_mul {u v : S2 → ℝ}
    (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0})
    (hv : ContDiffOn ℝ 1 (radialExt v) {x : E3 | x ≠ 0}) (k : Fin 3) :
    ∫ p, rotDeriv k u p * v p ∂sphereMeasure =
      - ∫ p, u p * rotDeriv k v p ∂sphereMeasure := by
  let F : ℝ → S2 → ℝ := fun θ p => u (sphereMap (rotMap k θ) p) * v (sphereMap (rotMap k θ) p)
  let F' : ℝ → S2 → ℝ := fun θ p =>
    rotDeriv k u (sphereMap (rotMap k θ) p) * v (sphereMap (rotMap k θ) p) +
    u (sphereMap (rotMap k θ) p) * rotDeriv k v (sphereMap (rotMap k θ) p)
  have hconst : ∀ θ : ℝ, ∫ p, F θ p ∂sphereMeasure = ∫ p, F 0 p ∂sphereMeasure := by
    intro θ
    have hmp := measurePreserving_sphereMap (rotMap k θ)
    have h0 : ∀ p, F 0 p = u p * v p := fun p => by
      simp [F, sphereMap, rotMap_zero]
    simp_rw [h0]
    let hme : MeasurableEquiv S2 S2 :=
      (Homeomorph.mk
        { toFun := sphereMap (rotMap k θ)
          invFun := sphereMap (rotMap k (-θ))
          left_inv := fun p => by
            ext1; change rotLinear k (-θ) (rotLinear k θ p.1) = p.1
            exact rotLinear_comp_neg k θ p.1
          right_inv := fun p => by
            ext1; change rotLinear k θ (rotLinear k (-θ) p.1) = p.1
            simpa using rotLinear_comp_neg k (-θ) p.1 }
        (continuous_sphereMap _) (continuous_sphereMap _)).toMeasurableEquiv
    have hmp_me : MeasurePreserving hme sphereMeasure sphereMeasure := hmp
    exact hmp_me.integral_comp' (g := fun p => u p * v p)
  have hu_cont : Continuous u := continuous_of_contDiffOn_radialExt hu
  have hv_cont : Continuous v := continuous_of_contDiffOn_radialExt hv
  have hdu_cont : Continuous (rotDeriv k u) :=
    continuous_of_contDiffOn_radialExt (contDiffOn_rotDeriv (m := 0) (by simpa using hu) k)
  have hdv_cont : Continuous (rotDeriv k v) :=
    continuous_of_contDiffOn_radialExt (contDiffOn_rotDeriv (m := 0) (by simpa using hv) k)
  obtain ⟨Mu, hMu⟩ := exists_bound_on_S2 hu_cont
  obtain ⟨Mv, hMv⟩ := exists_bound_on_S2 hv_cont
  obtain ⟨Mdu, hMdu⟩ := exists_bound_on_S2 hdu_cont
  obtain ⟨Mdv, hMdv⟩ := exists_bound_on_S2 hdv_cont
  let B : ℝ := max Mdu 0 * max Mv 0 + max Mu 0 * max Mdv 0
  have hF'_bound : ∀ θ p, ‖F' θ p‖ ≤ B := by
    intro θ p
    set q := sphereMap (rotMap k θ) p
    have h1 : ‖rotDeriv k u q * v q‖ ≤ max Mdu 0 * max Mv 0 := by
      rw [norm_mul]
      exact mul_le_mul ((hMdu q).trans (le_max_left _ _))
        ((hMv q).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have h2 : ‖u q * rotDeriv k v q‖ ≤ max Mu 0 * max Mdv 0 := by
      rw [norm_mul]
      exact mul_le_mul ((hMu q).trans (le_max_left _ _))
        ((hMdv q).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hderiv : HasDerivAt (fun θ => ∫ p, F θ p ∂sphereMeasure) (∫ p, F' 0 p ∂sphereMeasure) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      (bound := fun _ : S2 => B) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun θ =>
        ((hu_cont.comp (continuous_sphereMap (rotMap k θ))).mul
          (hv_cont.comp (continuous_sphereMap (rotMap k θ)))).aestronglyMeasurable
    · exact ((hu_cont.comp (continuous_sphereMap (rotMap k 0))).mul
        (hv_cont.comp (continuous_sphereMap (rotMap k 0)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · exact (((hdu_cont.comp (continuous_sphereMap (rotMap k 0))).mul
          (hv_cont.comp (continuous_sphereMap (rotMap k 0)))).add
        ((hu_cont.comp (continuous_sphereMap (rotMap k 0))).mul
          (hdv_cont.comp (continuous_sphereMap (rotMap k 0))))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p θ _ => hF'_bound θ p
    · exact integrable_const B
    · exact Filter.Eventually.of_forall fun p θ _ =>
        (hasDerivAt_comp_rotMap hu k p θ).mul (hasDerivAt_comp_rotMap hv k p θ)
  have hderiv0 : HasDerivAt (fun θ => ∫ p, F θ p ∂sphereMeasure) 0 0 := by
    have hfun : (fun θ => ∫ p, F θ p ∂sphereMeasure) = fun _ => ∫ p, F 0 p ∂sphereMeasure :=
      funext hconst
    rw [hfun]
    exact hasDerivAt_const 0 _
  have hzero : ∫ p, F' 0 p ∂sphereMeasure = 0 := hderiv.unique hderiv0
  have hF'0 : ∀ p, F' 0 p = rotDeriv k u p * v p + u p * rotDeriv k v p := fun p => by
    simp [F', sphereMap, rotMap_zero]
  simp_rw [hF'0] at hzero
  have hint1 : Integrable (fun p => rotDeriv k u p * v p) sphereMeasure :=
    (hdu_cont.mul hv_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p => u p * rotDeriv k v p) sphereMeasure :=
    (hu_cont.mul hdv_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2] at hzero
  linarith

/-! Euler degree-0 identities and Casimir identity `Δ_{S²} u = L₀² u + L₁² u + L₂² u` -/

private lemma euler_deg0_first {u : S2 → ℝ} (hu : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0})
    {x : E3} (hx : x ≠ 0) : fderiv ℝ (radialExt u) x x = 0 := by
  have hev : (fun t : ℝ => radialExt u (t • x)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => radialExt u x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact radialExt_smul_pos u hx ht
  have hdiff : DifferentiableAt ℝ (radialExt u) x :=
    (hu.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by norm_num)
  have hdiff' : HasFDerivAt (radialExt u) (fderiv ℝ (radialExt u) x) ((1 : ℝ) • x) := by
    simpa [one_smul] using hdiff.hasFDerivAt
  have hsmul : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hd1 : HasDerivAt (fun t : ℝ => radialExt u (t • x)) (fderiv ℝ (radialExt u) x x) 1 := by
    simpa [Function.comp_def] using hdiff'.comp_hasDerivAt 1 hsmul
  have hd2 : HasDerivAt (fun t : ℝ => radialExt u (t • x)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (radialExt u x)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

private lemma euler_deg0_second {u : S2 → ℝ} (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0})
    {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (radialExt u) y x) x x = 0 := by
  have hu1 : ContDiffOn ℝ 1 (radialExt u) {y : E3 | y ≠ 0} := hu.of_le (by norm_num)
  have hev : (fun t : ℝ => fderiv ℝ (radialExt u) (t • x) x) =ᶠ[𝓝 (1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have htpos : 0 < t := ht
    have h := euler_deg0_first hu1 (smul_ne_zero htpos.ne' hx)
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left htpos.ne'
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (radialExt u)) {y : E3 | y ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by norm_num)
  have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ (radialExt u) y x) x :=
    ((hfderiv_c1.clm_apply contDiffOn_const).contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hdiff' : HasFDerivAt (fun y => fderiv ℝ (radialExt u) y x)
      (fderiv ℝ (fun y => fderiv ℝ (radialExt u) y x) x) ((1 : ℝ) • x) := by
    simpa [one_smul] using hdiff.hasFDerivAt
  have hsmul : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ (radialExt u) (t • x) x)
      (fderiv ℝ (fun y => fderiv ℝ (radialExt u) y x) x x) 1 := by
    simpa [Function.comp_def] using hdiff'.comp_hasDerivAt 1 hsmul
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ (radialExt u) (t • x) x) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

private lemma e3_eq_sum_single (v : E3) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Fin.sum_univ_three]
  fin_cases j <;> simp

private lemma casimir_identity {u : S2 → ℝ} (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0})
    (p : S2) :
    laplacianS2 u p = ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p := by
  have hp0 : p.1 ≠ 0 := sphere_ne_zero p
  have hu1 : ContDiffOn ℝ 1 (radialExt u) {x : E3 | x ≠ 0} := hu.of_le (by norm_num)
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (radialExt u)) {x : E3 | x ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (radialExt u)) p.1 :=
    (hfderiv_c1.contDiffAt (isOpen_ne.mem_nhds hp0)).differentiableAt (by norm_num)
  set H : E3 →L[ℝ] E3 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (radialExt u)) p.1
  have hH_apply : ∀ v w : E3,
      fderiv ℝ (fun x => fderiv ℝ (radialExt u) x v) p.1 w = H w v := by
    intro v w
    have h := (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v p.1)).fderiv
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L w) h
    simpa [H] using h'
  have hrot_term : ∀ k : Fin 3,
      rotDeriv k (rotDeriv k u) p =
        H (rotVec k p.1) (rotVec k p.1) + fderiv ℝ (radialExt u) p.1 (rotVec k (rotVec k p.1)) := by
    intro k
    have hev : radialExt (rotDeriv k u) =ᶠ[𝓝 p.1]
        fun x : E3 => fderiv ℝ (radialExt u) x (rotVec k x) := by
      filter_upwards [isOpen_ne.mem_nhds hp0] with x hx
      exact radialExt_rotDeriv_eq hu1 k hx
    rw [rotDeriv, hev.fderiv_eq]
    have hprod := hfderiv_diff.hasFDerivAt.clm_apply (rotVec k).hasFDerivAt
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L (rotVec k p.1)) hprod.fderiv
    have h'' : fderiv ℝ (fun y => fderiv ℝ (radialExt u) y (rotVec k y)) p.1 (rotVec k p.1) =
        fderiv ℝ (radialExt u) p.1 (rotVec k (rotVec k p.1)) +
          H (rotVec k p.1) (rotVec k p.1) := by simpa [H] using h'
    linarith
  simp_rw [hrot_term]
  rw [Finset.sum_add_distrib]
  have hsum2 : ∑ k : Fin 3, fderiv ℝ (radialExt u) p.1 (rotVec k (rotVec k p.1)) = 0 := by
    rw [← map_sum]
    have hvec : ∑ k : Fin 3, rotVec k (rotVec k p.1) = (-2 : ℝ) • p.1 := by
      ext i
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring
    rw [hvec, map_smul, euler_deg0_first hu1 hp0, smul_zero]
  rw [hsum2, add_zero]
  have hbilin : ∀ v w : E3,
      H v w = ∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro v w
    conv_lhs => rw [e3_eq_sum_single v, e3_eq_sum_single w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have heuler2 : H p.1 p.1 = 0 := by
    rw [← hH_apply p.1 p.1]
    exact euler_deg0_second hu hp0
  have hlap : laplacianS2 u p = ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    unfold laplacianS2
    refine Finset.sum_congr rfl fun i _ => hH_apply _ _
  rw [hlap]
  have hcoord_id : ∀ i j : Fin 3,
      ∑ k : Fin 3, rotVec k p.1 i * rotVec k p.1 j = (if i = j then 1 else 0) - p.1 i * p.1 j := by
    intro i j
    have hsq := sphere_coord_sq p
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> linarith
  have hdiag_sum : ∑ i : Fin 3, ∑ j : Fin 3,
      (if i = j then (1 : ℝ) else 0) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji.symm, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, one_mul]
  have hp_sum : ∑ i : Fin 3, ∑ j : Fin 3,
      (p.1 i * p.1 j) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
    rw [← hbilin p.1 p.1, heuler2]
  calc ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      = ∑ i : Fin 3, ∑ j : Fin 3, ((if i = j then (1 : ℝ) else 0) - p.1 i * p.1 j) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            rw [hdiag_sum, hp_sum, sub_zero]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, rotVec k p.1 i * rotVec k p.1 j) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
            simp_rw [hcoord_id]
    _ = ∑ k : Fin 3, H (rotVec k p.1) (rotVec k p.1) := by
            have hstep : ∑ k : Fin 3, H (rotVec k p.1) (rotVec k p.1) =
                ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                  (rotVec k p.1 i * rotVec k p.1 j) *
                    H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
              Finset.sum_congr rfl fun k _ => hbilin _ _
            rw [hstep]
            simp_rw [Finset.sum_mul]
            calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                    rotVec k p.1 i * rotVec k p.1 j *
                      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
                = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
                    rotVec k p.1 i * rotVec k p.1 j *
                      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                    rotVec k p.1 i * rotVec k p.1 j *
                      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
                    Finset.sum_comm

private lemma laplacianS2_isSmoothOnS2 {u : S2 → ℝ} (hu : IsSmoothOnS2 u) :
    IsSmoothOnS2 (laplacianS2 u) := by
  have hfun : laplacianS2 u = fun p => ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p := by
    ext p; exact casimir_identity (hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p
  rw [hfun]
  have heq : Set.EqOn (radialExt (fun p => ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p))
      (fun x => ∑ k : Fin 3, radialExt (rotDeriv k (rotDeriv k u)) x) {x : E3 | x ≠ 0} := by
    intro x hx
    have hx' : x ≠ 0 := hx
    simp [radialExt, hx']
  refine ContDiffOn.congr ?_ heq
  exact ContDiffOn.sum fun k _ => rotDeriv_isSmoothOnS2 (rotDeriv_isSmoothOnS2 hu k) k

private lemma integral_laplacianS2_mul {u v : S2 → ℝ} (hu : IsSmoothOnS2 u) (hv : IsSmoothOnS2 v) :
    ∫ p, laplacianS2 u p * v p ∂sphereMeasure =
      - ∑ k : Fin 3, ∫ p, rotDeriv k u p * rotDeriv k v p ∂sphereMeasure := by
  have hfun : ∀ p, laplacianS2 u p * v p = ∑ k : Fin 3, rotDeriv k (rotDeriv k u) p * v p := by
    intro p; rw [casimir_identity (hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p, Finset.sum_mul]
  simp_rw [hfun]
  rw [integral_finsetSum]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_rotDeriv_mul ((rotDeriv_isSmoothOnS2 hu k).of_le (by exact_mod_cast le_top))
      (hv.of_le (by exact_mod_cast le_top)) k
  · intro k _
    exact ((continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 (rotDeriv_isSmoothOnS2 hu k) k)).mul
      (continuous_of_contDiffOn_radialExt hv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private lemma integral_laplacianS2_symm {u v : S2 → ℝ} (hu : IsSmoothOnS2 u) (hv : IsSmoothOnS2 v) :
    ∫ p, laplacianS2 u p * v p ∂sphereMeasure = ∫ p, u p * laplacianS2 v p ∂sphereMeasure := by
  rw [integral_laplacianS2_mul hu hv]
  have h2 := integral_laplacianS2_mul hv hu
  have hswap : ∫ p, laplacianS2 v p * u p ∂sphereMeasure = ∫ p, u p * laplacianS2 v p ∂sphereMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)
  rw [hswap] at h2
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)

/-! Poincaré compactification decomposition `X = ∑ k, q_k • rotVec k` and `L_X` integration by parts -/

private noncomputable def homPoly (n : ℕ) (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ d ∈ P.support,
    MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
      MvPolynomial.X 2 ^ (n - (d 0 + d 1))

private lemma eval_homPoly (n : ℕ) (P : MvPolynomial (Fin 2) ℝ) (x : E3) :
    MvPolynomial.eval x (homPoly n P) = homogenize n P (x 0) (x 1) (x 2) := by
  simp [homPoly, homogenize, map_sum, map_mul, map_pow]

private lemma totalDegree_X_pow (i : Fin 3) (k : ℕ) :
    (MvPolynomial.X i ^ k : MvPolynomial (Fin 3) ℝ).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) k).trans
    (by simp [MvPolynomial.totalDegree_X])

private lemma totalDegree_homPoly_le {n : ℕ} {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ n) :
    (homPoly n P).totalDegree ≤ n := by
  unfold homPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  have hdeg : d 0 + d 1 ≤ n := by
    have h1 : d.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    have h2 : d.sum (fun _ k => k) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact (h2 ▸ h1).trans hP
  have ha : (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 3) ^ d 0).totalDegree ≤ d 0 := by
    calc _ ≤ (MvPolynomial.C (P.coeff d) : MvPolynomial (Fin 3) ℝ).totalDegree +
              (MvPolynomial.X (0 : Fin 3) ^ d 0 : MvPolynomial (Fin 3) ℝ).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + d 0 := add_le_add (MvPolynomial.totalDegree_C _).le (totalDegree_X_pow 0 (d 0))
      _ = d 0 := zero_add _
  have hb : (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 3) ^ d 0 *
      MvPolynomial.X (1 : Fin 3) ^ d 1).totalDegree ≤ d 0 + d 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ha (totalDegree_X_pow 1 (d 1)))
  calc _ ≤ (MvPolynomial.C (P.coeff d) * MvPolynomial.X (0 : Fin 3) ^ d 0 *
            MvPolynomial.X (1 : Fin 3) ^ d 1).totalDegree +
            (MvPolynomial.X (2 : Fin 3) ^ (n - (d 0 + d 1)) : MvPolynomial (Fin 3) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
    _ ≤ (d 0 + d 1) + (n - (d 0 + d 1)) := add_le_add hb (totalDegree_X_pow 2 _)
    _ = n := Nat.add_sub_of_le hdeg

private noncomputable def qPoly (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (k : Fin 3) :
    MvPolynomial (Fin 3) ℝ :=
  match k.1 with
  | 0 => -(MvPolynomial.X 2 * homPoly n Q)
  | 1 => MvPolynomial.X 2 * homPoly n P
  | _ => MvPolynomial.X 0 * homPoly n Q - MvPolynomial.X 1 * homPoly n P

private lemma totalDegree_qPoly_le {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) (k : Fin 3) :
    (qPoly n P Q k).totalDegree ≤ n + 1 := by
  have h1 := totalDegree_homPoly_le hP
  have h2 := totalDegree_homPoly_le hQ
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).totalDegree = 1 :=
    fun i => MvPolynomial.totalDegree_X i
  fin_cases k
  · simp only [qPoly, MvPolynomial.totalDegree_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hX]; omega)
  · simp only [qPoly]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hX]; omega)
  · simp only [qPoly]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hX]; omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hX]; omega)

private lemma poincare_eq_sum_rotVec (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : S2) :
    poincareCompactification n P Q p =
      ∑ k : Fin 3, MvPolynomial.eval p.1 (qPoly n P Q k) • rotVec k p.1 := by
  have hsq := sphere_coord_sq p
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;>
    simp only [poincareCompactification, qPoly, eval_homPoly, rotVec_apply_0, rotVec_apply_1,
      rotVec_apply_2, e3Mk, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_neg, map_sub, map_mul, MvPolynomial.eval_X, Fin.val_zero, Fin.val_one,
      Fin.val_two]
  · linear_combination (homogenize n P (p.1 0) (p.1 1) (p.1 2)) * (-hsq)
  · linear_combination (homogenize n Q (p.1 0) (p.1 1) (p.1 2)) * (-hsq)
  · ring

private lemma poly_eval_contDiff (R : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => MvPolynomial.eval x R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    have hfun : (fun x : E3 => MvPolynomial.eval x (p + q)) =
        fun x : E3 => MvPolynomial.eval x p + MvPolynomial.eval x q := by ext x; simp
    rw [hfun]; exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun x : E3 => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x : E3 => MvPolynomial.eval x p * EuclideanSpace.proj i x := by ext x; simp
    rw [hfun]
    have hproj : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
    exact hp.mul hproj

private lemma poly_isSmoothOnS2 (R : MvPolynomial (Fin 3) ℝ) :
    IsSmoothOnS2 (fun p : S2 => MvPolynomial.eval p.1 R) := by
  have heq : Set.EqOn (radialExt (fun p : S2 => MvPolynomial.eval p.1 R))
      (fun x : E3 => MvPolynomial.eval (‖x‖⁻¹ • x) R) {x : E3 | x ≠ 0} := by
    intro x hx
    have hx' : x ≠ 0 := hx
    simp [radialExt, hx', radialProj_of_ne_zero hx']
  refine ContDiffOn.congr ?_ heq
  have hnorm_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => ‖x‖) {x : E3 | x ≠ 0} :=
    contDiffOn_id.norm ℝ fun x hx => hx
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => ‖x‖⁻¹ • x) {x : E3 | x ≠ 0} :=
    (hnorm_c.inv fun x hx => norm_ne_zero_iff.mpr hx).smul contDiffOn_id
  exact (poly_eval_contDiff R).contDiffOn.comp hnorm (Set.mapsTo_univ _ _)

private lemma dirDeriv_poincare (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (u : S2 → ℝ) (p : S2) :
    dirDeriv (poincareCompactification n P Q) u p =
      ∑ k : Fin 3, MvPolynomial.eval p.1 (qPoly n P Q k) * rotDeriv k u p := by
  rw [dirDeriv, poincare_eq_sum_rotVec, map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, rotDeriv]

private lemma hasFDerivAt_inv_norm_sphere (p : S2) :
    HasFDerivAt (fun x : E3 => ‖x‖⁻¹) ((-1 : ℝ) • innerSL ℝ p.1) p.1 := by
  have hp1 : ‖p.1‖ = 1 := sphere_norm p
  have hsq : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ p.1) p.1 := by
    have h := (hasFDerivAt_id p.1).inner ℝ (hasFDerivAt_id p.1)
    have hfun : (fun t : E3 => @inner ℝ E3 _ (id t) (id t)) = fun x : E3 => ‖x‖ ^ 2 := by
      ext x; exact real_inner_self_eq_norm_sq x
    rw [hfun] at h
    have hderiv : fderivInnerCLM ℝ (id p.1, id p.1) ∘L
        (ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3) = (2 : ℝ) • innerSL ℝ p.1 := by
      ext v; simp [real_inner_comm]; ring
    exact hderiv ▸ h
  have hsqrt : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹) (-(1 / 2 : ℝ)) (‖p.1‖ ^ 2) := by
    have h1 : HasDerivAt Real.sqrt (1 / 2) 1 := by
      have := Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)
      exact this.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹) (-(1 / 2 : ℝ)) 1 :=
      (h1.inv (by norm_num)).congr_deriv (by norm_num)
    have hp1sq : ‖p.1‖ ^ 2 = 1 := by rw [hp1]; norm_num
    exact hp1sq.symm ▸ h2
  have hcomp := hsqrt.comp_hasFDerivAt p.1 hsq
  have hfun : ((fun t : ℝ => (Real.sqrt t)⁻¹) ∘ fun x : E3 => ‖x‖ ^ 2) = fun x : E3 => ‖x‖⁻¹ := by
    ext x; simp [Real.sqrt_sq (norm_nonneg x)]
  have hlin : (-(1 / 2 : ℝ)) • ((2 : ℝ) • innerSL ℝ p.1) = (-1 : ℝ) • innerSL ℝ p.1 := by
    ext v; simp
  rw [hfun, hlin] at hcomp
  exact hcomp

private lemma divS2_poincare (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (p : S2) :
    divS2 (poincareCompactification n P Q) p =
      ∑ k : Fin 3, rotDeriv k (fun q : S2 => MvPolynomial.eval q.1 (qPoly n P Q k)) p := by
  have hp0 : p.1 ≠ 0 := sphere_ne_zero p
  have hp1 : ‖p.1‖ = 1 := sphere_norm p
  set q : Fin 3 → S2 → ℝ := fun k r => MvPolynomial.eval r.1 (qPoly n P Q k)
  have hq_smooth : ∀ k, IsSmoothOnS2 (q k) := fun k => poly_isSmoothOnS2 (qPoly n P Q k)
  have hev : ∀ i : Fin 3,
      (fun x : E3 => radialExt (poincareCompactification n P Q) x i) =ᶠ[𝓝 p.1]
        fun x : E3 => ∑ k : Fin 3, ‖x‖⁻¹ * radialExt (q k) x * (rotVec k x i) := by
    intro i
    filter_upwards [isOpen_ne.mem_nhds hp0] with x hx
    rw [radialExt_eq_of_ne_zero _ hx, poincare_eq_sum_rotVec]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrv : rotVec k (radialProj x).1 i = ‖x‖⁻¹ * rotVec k x i := by
      rw [radialProj_of_ne_zero hx, map_smul]; rfl
    rw [radialExt_eq_of_ne_zero _ hx, hrv]
    change q k (radialProj x) * (‖x‖⁻¹ * rotVec k x i) = ‖x‖⁻¹ * q k (radialProj x) * rotVec k x i
    ring
  have hnorm_inv := hasFDerivAt_inv_norm_sphere p
  have hterm : ∀ k i : Fin 3,
      HasFDerivAt (fun x : E3 => ‖x‖⁻¹ * radialExt (q k) x * (rotVec k x i))
        (((‖p.1‖⁻¹ * radialExt (q k) p.1) • ((EuclideanSpace.proj i).comp (rotVec k))) +
          (rotVec k p.1 i) •
            ((‖p.1‖⁻¹ • fderiv ℝ (radialExt (q k)) p.1) +
              (radialExt (q k) p.1) • ((-1 : ℝ) • innerSL ℝ p.1))) p.1 := by
    intro k i
    have hq_diff : HasFDerivAt (radialExt (q k)) (fderiv ℝ (radialExt (q k)) p.1) p.1 :=
      ((hq_smooth k).contDiffAt (isOpen_ne.mem_nhds hp0)).differentiableAt (by norm_num) |>.hasFDerivAt
    have h1 := hnorm_inv.mul hq_diff
    have h2 : HasFDerivAt (fun x : E3 => rotVec k x i) ((EuclideanSpace.proj i).comp (rotVec k)) p.1 :=
      ((EuclideanSpace.proj i).comp (rotVec k)).hasFDerivAt
    exact h1.mul h2
  have hdiag : ∀ k i : Fin 3, rotVec k (EuclideanSpace.single i 1) i = 0 := by
    intro k i; fin_cases k <;> fin_cases i <;>
      simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk]
  unfold divS2
  have hi_eq : ∀ i : Fin 3,
      fderiv ℝ (fun x => radialExt (poincareCompactification n P Q) x i) p.1
        (EuclideanSpace.single i 1) =
      ∑ k : Fin 3, rotVec k p.1 i *
        (fderiv ℝ (radialExt (q k)) p.1 (EuclideanSpace.single i 1) - q k p * p.1 i) := by
    intro i
    rw [(hev i).fderiv_eq]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k i
    rw [hsum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, neg_apply, hp1, inv_one, one_smul, radialExt_sphere,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, neg_one_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd : (EuclideanSpace.proj i) ((rotVec k) (EuclideanSpace.single i (1 : ℝ))) = 0 :=
      hdiag k i
    rw [hd, smul_zero, zero_add]
    ring
  simp_rw [hi_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rotDeriv]
  have hlin : fderiv ℝ (radialExt (q k)) p.1 (rotVec k p.1) =
      ∑ i : Fin 3, rotVec k p.1 i * fderiv ℝ (radialExt (q k)) p.1 (EuclideanSpace.single i 1) := by
    conv_lhs => rw [e3_eq_sum_single (rotVec k p.1)]
    simp [map_sum, map_smul, smul_eq_mul]
  have horth : ∑ i : Fin 3, rotVec k p.1 i * p.1 i = 0 := by
    have h := inner_self_rotVec k p.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    rw [Fin.sum_univ_three]
    simpa [mul_comm] using h
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← hlin]
  have h0 : ∑ i : Fin 3, rotVec k p.1 i * (q k p * p.1 i) = 0 := by
    calc ∑ i : Fin 3, rotVec k p.1 i * (q k p * p.1 i)
        = q k p * ∑ i : Fin 3, rotVec k p.1 i * p.1 i := by rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = 0 := by rw [horth, mul_zero]
  linarith

private lemma adjOp_poincare_isSmoothOnS2 (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ)
    {φ : S2 → ℝ} (hφ : IsSmoothOnS2 φ) :
    IsSmoothOnS2 (adjOp (poincareCompactification n P Q) φ) := by
  have hfun : adjOp (poincareCompactification n P Q) φ = fun p =>
      laplacianS2 φ p -
        (∑ k : Fin 3, MvPolynomial.eval p.1 (qPoly n P Q k) * rotDeriv k φ p) -
        (∑ k : Fin 3, rotDeriv k (fun q => MvPolynomial.eval q.1 (qPoly n P Q k)) p) * φ p := by
    ext p; simp [adjOp, dirDeriv_poincare, divS2_poincare]
  rw [hfun]
  have heq : Set.EqOn
      (radialExt (fun p => laplacianS2 φ p -
        (∑ k : Fin 3, MvPolynomial.eval p.1 (qPoly n P Q k) * rotDeriv k φ p) -
        (∑ k : Fin 3, rotDeriv k (fun q => MvPolynomial.eval q.1 (qPoly n P Q k)) p) * φ p))
      (fun x => radialExt (laplacianS2 φ) x -
        (∑ k : Fin 3, radialExt (fun q => MvPolynomial.eval q.1 (qPoly n P Q k)) x *
          radialExt (rotDeriv k φ) x) -
        (∑ k : Fin 3, radialExt (rotDeriv k (fun q => MvPolynomial.eval q.1 (qPoly n P Q k))) x) *
          radialExt φ x)
      {x : E3 | x ≠ 0} := by
    intro x hx
    have hx' : x ≠ 0 := hx
    simp [radialExt, hx']
  refine ContDiffOn.congr ?_ heq
  refine ((laplacianS2_isSmoothOnS2 hφ).sub ?_).sub ?_
  · exact ContDiffOn.sum fun k _ => (poly_isSmoothOnS2 _).mul (rotDeriv_isSmoothOnS2 hφ k)
  · exact (ContDiffOn.sum fun k _ => rotDeriv_isSmoothOnS2 (poly_isSmoothOnS2 _) k).mul hφ

private lemma integral_op_poincare_eq_adj (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ)
    {u φ : S2 → ℝ} (hu : IsSmoothOnS2 u) (hφ : IsSmoothOnS2 φ) :
    ∫ p, (dirDeriv (poincareCompactification n P Q) u p + laplacianS2 u p) * φ p ∂sphereMeasure =
      ∫ p, u p * adjOp (poincareCompactification n P Q) φ p ∂sphereMeasure := by
  set X := poincareCompactification n P Q
  set q : Fin 3 → S2 → ℝ := fun k r => MvPolynomial.eval r.1 (qPoly n P Q k)
  have hq : ∀ k, IsSmoothOnS2 (q k) := fun k => poly_isSmoothOnS2 (qPoly n P Q k)
  have hprod_smooth : ∀ k, IsSmoothOnS2 (fun p => q k p * φ p) := fun k => by
    have heq : Set.EqOn (radialExt (fun p => q k p * φ p))
        (fun x => radialExt (q k) x * radialExt φ x) {x : E3 | x ≠ 0} := by
      intro x hx
      have hx' : x ≠ 0 := hx
      simp [radialExt, hx']
    exact ((hq k).mul hφ).congr heq
  have hleibniz : ∀ k p,
      rotDeriv k (fun r => q k r * φ r) p = rotDeriv k (q k) p * φ p + q k p * rotDeriv k φ p := by
    intro k p
    have hev : radialExt (fun r => q k r * φ r) =ᶠ[𝓝 p.1]
        (radialExt (q k) * radialExt φ) := by
      filter_upwards [isOpen_ne.mem_nhds (sphere_ne_zero p)] with x hx
      have hx' : x ≠ 0 := hx
      simp [radialExt, hx']
    rw [rotDeriv, hev.fderiv_eq]
    have h1 := ((hq k).contDiffAt (isOpen_ne.mem_nhds (sphere_ne_zero p))).differentiableAt (by norm_num) |>.hasFDerivAt
    have h2 := (hφ.contDiffAt (isOpen_ne.mem_nhds (sphere_ne_zero p))).differentiableAt (by norm_num) |>.hasFDerivAt
    rw [(h1.mul h2).fderiv]
    simp [rotDeriv, radialExt_sphere, mul_comm]
    ring
  have hdir : ∫ p, dirDeriv X u p * φ p ∂sphereMeasure =
      - ∫ p, u p * (dirDeriv X φ p + divS2 X p * φ p) ∂sphereMeasure := by
    have hlhs : ∀ p, dirDeriv X u p * φ p = ∑ k : Fin 3, rotDeriv k u p * (q k p * φ p) := by
      intro p
      rw [dirDeriv_poincare, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hrhs : ∀ p, u p * (dirDeriv X φ p + divS2 X p * φ p) =
        ∑ k : Fin 3, u p * rotDeriv k (fun r => q k r * φ r) p := by
      intro p
      rw [dirDeriv_poincare, divS2_poincare, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hleibniz k p]; ring
    simp_rw [hlhs, hrhs]
    rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact integral_rotDeriv_mul (hu.of_le (by exact_mod_cast le_top))
        ((hprod_smooth k).of_le (by exact_mod_cast le_top)) k
    · intro k _
      exact ((continuous_of_contDiffOn_radialExt hu).mul
        (continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 (hprod_smooth k) k))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro k _
      exact ((continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 hu k)).mul
        (continuous_of_contDiffOn_radialExt (hprod_smooth k))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have hint_a : Integrable (fun p => dirDeriv X u p * φ p) sphereMeasure := by
    have hcont : Continuous (fun p => dirDeriv X u p * φ p) := by
      have : (fun p => dirDeriv X u p * φ p) =
          fun p => (∑ k : Fin 3, q k p * rotDeriv k u p) * φ p := by
        ext p; rw [show dirDeriv X u p = ∑ k : Fin 3, q k p * rotDeriv k u p from dirDeriv_poincare n P Q u p]
      rw [this]
      exact (continuous_finsetSum _ fun k _ =>
        (continuous_of_contDiffOn_radialExt (hq k)).mul
          (continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 hu k))).mul
        (continuous_of_contDiffOn_radialExt hφ)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun p => laplacianS2 u p * φ p) sphereMeasure :=
    ((continuous_of_contDiffOn_radialExt (laplacianS2_isSmoothOnS2 hu)).mul
      (continuous_of_contDiffOn_radialExt hφ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun p => u p * laplacianS2 φ p) sphereMeasure :=
    ((continuous_of_contDiffOn_radialExt hu).mul
      (continuous_of_contDiffOn_radialExt (laplacianS2_isSmoothOnS2 hφ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_d : Integrable (fun p => u p * (dirDeriv X φ p + divS2 X p * φ p)) sphereMeasure := by
    have hcont : Continuous (fun p => u p * (dirDeriv X φ p + divS2 X p * φ p)) := by
      have : (fun p => u p * (dirDeriv X φ p + divS2 X p * φ p)) =
          fun p => u p * ((∑ k : Fin 3, q k p * rotDeriv k φ p) +
            (∑ k : Fin 3, rotDeriv k (q k) p) * φ p) := by
        ext p
        rw [show dirDeriv X φ p = ∑ k : Fin 3, q k p * rotDeriv k φ p from dirDeriv_poincare n P Q φ p,
          show divS2 X p = ∑ k : Fin 3, rotDeriv k (q k) p from divS2_poincare n P Q p]
      rw [this]
      exact (continuous_of_contDiffOn_radialExt hu).mul
        ((continuous_finsetSum _ fun k _ =>
          (continuous_of_contDiffOn_radialExt (hq k)).mul
            (continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 hφ k))).add
          ((continuous_finsetSum _ fun k _ =>
            continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 (hq k) k)).mul
            (continuous_of_contDiffOn_radialExt hφ)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (fun p => (dirDeriv X u p + laplacianS2 u p) * φ p) =
      fun p => dirDeriv X u p * φ p + laplacianS2 u p * φ p := by ext p; ring
  have h2 : (fun p => u p * adjOp X φ p) =
      fun p => u p * laplacianS2 φ p - u p * (dirDeriv X φ p + divS2 X p * φ p) := by
    ext p; unfold adjOp; ring
  rw [h1, h2, integral_add hint_a hint_b, integral_sub hint_c hint_d, hdir,
    integral_laplacianS2_symm hu hφ]
  ring

/-! ### Part 2: Harmonic polynomials, Fischer decomposition, Stone–Weierstrass density,
and orthogonal projections onto spherical harmonics -/

private abbrev P3 : Type := MvPolynomial (Fin 3) ℝ

private noncomputable def evalS2 (P : P3) (p : S2) : ℝ := MvPolynomial.eval p.1 P

private noncomputable def evalL2 (P : P3) : L2S2 := mkL2 (evalS2 P)

private lemma evalS2_continuous (P : P3) : Continuous (evalS2 P) :=
  continuous_of_contDiffOn_radialExt (poly_isSmoothOnS2 P)

private lemma evalS2_memLp (P : P3) : MemLp (evalS2 P) 2 sphereMeasure :=
  memLp_of_continuous (evalS2_continuous P)

private noncomputable def evalL2Lin : P3 →ₗ[ℝ] L2S2 where
  toFun := evalL2
  map_add' P Q := by
    have hfun : evalS2 (P + Q) = fun p => evalS2 P p + evalS2 Q p := by
      ext p; simp [evalS2]
    rw [evalL2, hfun, mkL2_add (evalS2_memLp P) (evalS2_memLp Q)]; rfl
  map_smul' c P := by
    have hfun : evalS2 (c • P) = fun p => c * evalS2 P p := by
      ext p; simp [evalS2]
    rw [evalL2, hfun, mkL2_smul c (evalS2_memLp P)]; rfl

private noncomputable def rSqPoly : P3 :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

private lemma evalS2_rSqPoly (p : S2) : evalS2 rSqPoly p = 1 := by
  simp only [evalS2, rSqPoly, map_add, map_pow, MvPolynomial.eval_X]
  exact sphere_coord_sq p

private lemma evalS2_rSqPoly_mul (P : P3) (p : S2) : evalS2 (rSqPoly * P) p = evalS2 P p := by
  simp only [evalS2, map_mul]
  change evalS2 rSqPoly p * evalS2 P p = evalS2 P p
  rw [evalS2_rSqPoly p, one_mul]

private noncomputable def polyLap : P3 →ₗ[ℝ] P3 :=
  (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 0).toLinearMap +
  (MvPolynomial.pderiv 1).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap +
  (MvPolynomial.pderiv 2).toLinearMap.comp (MvPolynomial.pderiv 2).toLinearMap

private noncomputable def polyRot (k : Fin 3) : P3 →ₗ[ℝ] P3 :=
  match k.1 with
  | 0 => (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 2).toLinearMap -
         (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 1).toLinearMap
  | 1 => (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 0).toLinearMap -
         (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 2).toLinearMap
  | _ => (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 1).toLinearMap -
         (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 0).toLinearMap

private noncomputable def eulerOp : P3 →ₗ[ℝ] P3 :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 0).toLinearMap +
  (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 1).toLinearMap +
  (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 2).toLinearMap

private lemma polyLap_apply (P : P3) :
    polyLap P = MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) +
      MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 P) := rfl

private lemma polyRot_apply_0 (P : P3) :
    polyRot 0 P = MvPolynomial.X 1 * MvPolynomial.pderiv 2 P - MvPolynomial.X 2 * MvPolynomial.pderiv 1 P := rfl
private lemma polyRot_apply_1 (P : P3) :
    polyRot 1 P = MvPolynomial.X 2 * MvPolynomial.pderiv 0 P - MvPolynomial.X 0 * MvPolynomial.pderiv 2 P := rfl
private lemma polyRot_apply_2 (P : P3) :
    polyRot 2 P = MvPolynomial.X 0 * MvPolynomial.pderiv 1 P - MvPolynomial.X 1 * MvPolynomial.pderiv 0 P := rfl

private lemma eulerOp_apply (P : P3) :
    eulerOp P = MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 P +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 P := rfl

private lemma fderiv_eval_poly (P : P3) (x v : E3) :
    fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) x v =
      ∑ i : Fin 3, v i * MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun y : E3 => MvPolynomial.eval y (MvPolynomial.C a : P3)) = fun _ => a := by
      ext y; simp
    rw [hfun]
    simp
  | add p q hp hq =>
    have hfun : (fun y : E3 => MvPolynomial.eval y (p + q)) =
        (fun y : E3 => MvPolynomial.eval y p) + (fun y : E3 => MvPolynomial.eval y q) := by
      ext y; simp
    have hdp : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y p) x :=
      (poly_eval_contDiff p).contDiffAt.differentiableAt (by simp)
    have hdq : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y q) x :=
      (poly_eval_contDiff q).contDiffAt.differentiableAt (by simp)
    rw [hfun, (hdp.hasFDerivAt.add hdq.hasFDerivAt).fderiv]
    simp only [add_apply, hp, hq, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hfun : (fun y : E3 => MvPolynomial.eval y (p * MvPolynomial.X j)) =
        (fun y : E3 => MvPolynomial.eval y p) * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) := by
      ext y; simp
    have hdp : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y p) x :=
      (poly_eval_contDiff p).contDiffAt.differentiableAt (by simp)
    have hdj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt
    rw [hfun, (hdp.hasFDerivAt.mul hdj).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp, Fin.sum_univ_three,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X]
    fin_cases j <;> simp <;> ring

private lemma rotDeriv_evalS2 (k : Fin 3) (P : P3) (p : S2) :
    rotDeriv k (evalS2 P) p = evalS2 (polyRot k P) p := by
  have hd1 := hasDerivAt_comp_rotMap ((poly_isSmoothOnS2 P).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) k p 0
  have hfun : (fun t : ℝ => evalS2 P (sphereMap (rotMap k t) p)) =
      fun t : ℝ => MvPolynomial.eval (rotMap k t p.1) P := by
    ext t; rfl
  have hdiff : DifferentiableAt ℝ (fun y : E3 => MvPolynomial.eval y P) p.1 :=
    (poly_eval_contDiff P).contDiffAt.differentiableAt (by simp)
  have hrot0 : HasDerivAt (fun t : ℝ => rotMap k t p.1) (rotVec k p.1) 0 := by
    simpa [rotMap_zero] using hasDerivAt_rotMap k p.1 0
  have hdiff' : HasFDerivAt (fun y : E3 => MvPolynomial.eval y P)
      (fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) p.1) (rotMap k 0 p.1) := by
    simpa [rotMap_zero] using hdiff.hasFDerivAt
  have hd2 : HasDerivAt (fun t : ℝ => evalS2 P (sphereMap (rotMap k t) p))
      (fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) p.1 (rotVec k p.1)) 0 := by
    rw [hfun]
    exact hdiff'.comp_hasDerivAt 0 hrot0
  have heq : rotDeriv k (evalS2 P) (sphereMap (rotMap k 0) p) =
      fderiv ℝ (fun y : E3 => MvPolynomial.eval y P) p.1 (rotVec k p.1) := hd1.unique hd2
  have hsp0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
  rw [hsp0, fderiv_eval_poly, Fin.sum_univ_three] at heq
  rw [heq]
  fin_cases k <;>
    simp [evalS2, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2,
      rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring

private lemma polyRot_mul_X (k j : Fin 3) (P : P3) :
    polyRot k (P * MvPolynomial.X j) = polyRot k P * MvPolynomial.X j + P * polyRot k (MvPolynomial.X j) := by
  fin_cases k <;> fin_cases j <;>
    simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2, MvPolynomial.pderiv_X] <;> ring

private lemma eulerOp_mul_X (j : Fin 3) (P : P3) :
    eulerOp (P * MvPolynomial.X j) = eulerOp P * MvPolynomial.X j + P * MvPolynomial.X j := by
  fin_cases j <;> simp [eulerOp_apply, MvPolynomial.pderiv_X] <;> ring

private lemma polyLap_mul_X (j : Fin 3) (P : P3) :
    polyLap (P * MvPolynomial.X j) = polyLap P * MvPolynomial.X j + 2 * MvPolynomial.pderiv j P := by
  fin_cases j <;>
    simp [polyLap_apply, MvPolynomial.pderiv_X] <;> ring

private lemma pderiv_comm_P3 (i j : Fin 3) (P : P3) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  ext d
  simp only [MvPolynomial.coeff_pderiv, add_right_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]; ring

private lemma polyRot_comm_polyLap (k : Fin 3) (P : P3) :
    polyLap (polyRot k P) = polyRot k (polyLap P) := by
  have hk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  induction P using MvPolynomial.induction_on with
  | C a =>
    fin_cases k <;> simp [hk0, hk1, hk2, polyLap_apply, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j ih =>
    have h01 := pderiv_comm_P3 0 1 p
    have h02 := pderiv_comm_P3 0 2 p
    have h12 := pderiv_comm_P3 1 2 p
    have h010 := pderiv_comm_P3 0 1 (MvPolynomial.pderiv 0 p)
    have h020 := pderiv_comm_P3 0 2 (MvPolynomial.pderiv 0 p)
    have h121 := pderiv_comm_P3 1 2 (MvPolynomial.pderiv 1 p)
    have h011 := pderiv_comm_P3 0 1 (MvPolynomial.pderiv 1 p)
    have h022 := pderiv_comm_P3 0 2 (MvPolynomial.pderiv 2 p)
    have h122 := pderiv_comm_P3 1 2 (MvPolynomial.pderiv 2 p)
    have hp2 : ∀ i : Fin 3, MvPolynomial.pderiv i (2 : P3) = 0 := fun i => by
      rw [show (2 : P3) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
      exact MvPolynomial.pderiv_C
    rw [polyRot_mul_X, map_add, polyLap_mul_X, polyLap_mul_X, map_add, polyRot_mul_X, ih]
    fin_cases k <;> fin_cases j <;>
      simp [hk0, hk1, hk2, hp2, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2,
        polyLap_apply, MvPolynomial.pderiv_X,
        h01, h02, h12, h011, h022, h122] <;>
      ring

private lemma poly_casimir (P : P3) :
    ∑ k : Fin 3, polyRot k (polyRot k P) = rSqPoly * polyLap P - eulerOp (eulerOp P) - eulerOp P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [Fin.sum_univ_three]
    simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2, polyLap_apply, eulerOp_apply]
  | add p q hp hq =>
    simp only [map_add, Finset.sum_add_distrib, hp, hq, mul_add]
    ring
  | mul_X p j ih =>
    have hstep_rot : ∀ k : Fin 3,
        polyRot k (polyRot k (p * MvPolynomial.X j)) =
          polyRot k (polyRot k p) * MvPolynomial.X j +
          2 * polyRot k p * polyRot k (MvPolynomial.X j) +
          p * polyRot k (polyRot k (MvPolynomial.X j)) := by
      intro k
      have h1 := polyRot_mul_X k j p
      rw [h1, map_add, polyRot_mul_X]
      have hleib : ∀ a b : P3, polyRot k (a * b) = polyRot k a * b + a * polyRot k b := by
        intro a b
        fin_cases k <;> simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2] <;> ring
      rw [hleib p (polyRot k (MvPolynomial.X j))]
      ring
    simp_rw [hstep_rot, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [ih, polyLap_mul_X, eulerOp_mul_X, map_add, eulerOp_mul_X, eulerOp_mul_X]
    have hrem : (∑ k : Fin 3, 2 * polyRot k p * polyRot k (MvPolynomial.X j)) +
        p * (∑ k : Fin 3, polyRot k (polyRot k (MvPolynomial.X j))) =
        2 * rSqPoly * MvPolynomial.pderiv j p - 2 * eulerOp p * MvPolynomial.X j - 2 * p * MvPolynomial.X j := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases j <;>
        simp [polyRot_apply_0, polyRot_apply_1, polyRot_apply_2, rSqPoly, eulerOp_apply,
          MvPolynomial.pderiv_X] <;> ring
    linear_combination hrem

private lemma eulerOp_of_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) :
    eulerOp P = (ℓ : ℝ) • P := by
  have hmon : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 = ℓ →
      eulerOp (MvPolynomial.monomial d (1 : ℝ)) = (ℓ : ℝ) • MvPolynomial.monomial d (1 : ℝ) := by
    intro d hd
    have hpd : ∀ i : Fin 3,
        MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d (1 : ℝ)) =
          (d i : ℝ) • MvPolynomial.monomial d (1 : ℝ) := by
      intro i
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
          ext j; by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
        rw [hadd, MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
    rw [eulerOp_apply, hpd 0, hpd 1, hpd 2, ← add_smul, ← add_smul]
    congr 1; exact_mod_cast hd
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = ℓ := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    simpa using h1
  have hsm : MvPolynomial.monomial d (P.coeff d) = P.coeff d • MvPolynomial.monomial d (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, hmon d hdeg, smul_comm]

private lemma pderiv_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) (i : Fin 3) :
    (MvPolynomial.pderiv i P).IsHomogeneous (ℓ - 1) := by
  intro d hd
  have hcoeff : (MvPolynomial.pderiv i P).coeff d = P.coeff (d + Finsupp.single i 1) * ((d i + 1 : ℕ) : ℝ) := by
    rw [MvPolynomial.coeff_pderiv]; push_cast; ring
  rw [hcoeff] at hd
  have hPne : P.coeff (d + Finsupp.single i 1) ≠ 0 := fun h => hd (by simp [h])
  have h1 := hP hPne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1 ⊢
  fin_cases i <;> simp at h1 ⊢ <;> omega

private lemma polyRot_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) (k : Fin 3) :
    (polyRot k P).IsHomogeneous ℓ := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have h0 : ∀ i : Fin 3, MvPolynomial.pderiv i P = 0 := by
      intro i; ext d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have hne : P.coeff (d + Finsupp.single i 1) = 0 := by
        by_contra h
        have h1 := hP h
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
        fin_cases i <;> simp at h1
      simp [hne]
    have hk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases k <;> simp only [hk0, hk1, hk2, polyRot_apply_0, polyRot_apply_1, polyRot_apply_2,
      h0, mul_zero, sub_self] <;> exact MvPolynomial.isHomogeneous_zero (Fin 3) ℝ 0
  · have hX : ∀ i : Fin 3, (MvPolynomial.X i : P3).IsHomogeneous 1 := fun i =>
      MvPolynomial.isHomogeneous_X ℝ i
    have hadd : 1 + (ℓ - 1) = ℓ := by omega
    have hterm : ∀ i j : Fin 3, (MvPolynomial.X i * MvPolynomial.pderiv j P).IsHomogeneous ℓ :=
      fun i j => hadd ▸ (hX i).mul (pderiv_isHomogeneous hP j)
    fin_cases k
    · exact (hterm 1 2).sub (hterm 2 1)
    · exact (hterm 2 0).sub (hterm 0 2)
    · exact (hterm 0 1).sub (hterm 1 0)

private lemma polyLap_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) :
    (polyLap P).IsHomogeneous (ℓ - 2) := by
  rw [polyLap_apply]
  have hsub : ∀ i : Fin 3, (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)).IsHomogeneous (ℓ - 2) := by
    intro i
    have h1 := pderiv_isHomogeneous (pderiv_isHomogeneous hP i) i
    simpa [Nat.sub_sub] using h1
  exact ((hsub 0).add (hsub 1)).add (hsub 2)

private lemma polyLap_eq_zero_of_lt_two {ℓ : ℕ} (hℓ : ℓ < 2) {P : P3} (hP : P.IsHomogeneous ℓ) :
    polyLap P = 0 := by
  rw [polyLap_apply]
  have h0 : ∀ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0 := by
    intro i; ext d
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    have hne : P.coeff (d + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
      by_contra h
      have h1 := hP h
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      fin_cases i <;> simp at h1 <;> omega
    simp [hne]
  simp [h0]

private lemma rSqPoly_isHomogeneous : rSqPoly.IsHomogeneous 2 := by
  unfold rSqPoly
  have h : ∀ i : Fin 3, (MvPolynomial.X i ^ 2 : P3).IsHomogeneous 2 := fun i => by
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
  exact ((h 0).add (h 1)).add (h 2)

private lemma rSqPoly_ne_zero : rSqPoly ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℝ))) h
  simp [rSqPoly] at this
  norm_num at this

/-! Fischer inner product and harmonic decomposition `V_ℓ = H_ℓ ⊕ r² V_{ℓ - 2}` -/

private noncomputable def factProd (d : Fin 3 →₀ ℕ) : ℝ :=
  ((Nat.factorial (d 0) * Nat.factorial (d 1) * Nat.factorial (d 2) : ℕ) : ℝ)

private lemma factProd_pos (d : Fin 3 →₀ ℕ) : 0 < factProd d := by
  unfold factProd
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)

private noncomputable def fischer (P Q : P3) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * Q.coeff d * factProd d

private lemma fischer_eq_sum_of_subset (P Q : P3) {s : Finset (Fin 3 →₀ ℕ)}
    (hs : P.support ⊆ s) :
    fischer P Q = ∑ d ∈ s, P.coeff d * Q.coeff d * factProd d := by
  unfold fischer
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul, zero_mul]

private lemma fischer_symm (P Q : P3) : fischer P Q = fischer Q P := by
  rw [fischer_eq_sum_of_subset P Q Finset.subset_union_left,
    fischer_eq_sum_of_subset Q P Finset.subset_union_right]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma fischer_add_left (P₁ P₂ Q : P3) :
    fischer (P₁ + P₂) Q = fischer P₁ Q + fischer P₂ Q := by
  let s := P₁.support ∪ P₂.support
  have h12 : (P₁ + P₂).support ⊆ s := MvPolynomial.support_add
  rw [fischer_eq_sum_of_subset (P₁ + P₂) Q h12,
    fischer_eq_sum_of_subset P₁ Q Finset.subset_union_left,
    fischer_eq_sum_of_subset P₂ Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by simp only [MvPolynomial.coeff_add]; ring

private lemma fischer_add_right (P Q₁ Q₂ : P3) :
    fischer P (Q₁ + Q₂) = fischer P Q₁ + fischer P Q₂ := by
  rw [fischer_symm, fischer_add_left, fischer_symm Q₁ P, fischer_symm Q₂ P]

private lemma fischer_smul_left (c : ℝ) (P Q : P3) :
    fischer (c • P) Q = c * fischer P Q := by
  rw [fischer_eq_sum_of_subset (c • P) Q MvPolynomial.support_smul, fischer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by simp only [MvPolynomial.coeff_smul, smul_eq_mul]; ring

private lemma fischer_smul_right (c : ℝ) (P Q : P3) :
    fischer P (c • Q) = c * fischer P Q := by
  rw [fischer_symm, fischer_smul_left, fischer_symm]

private lemma fischer_zero_left (Q : P3) : fischer 0 Q = 0 := by simp [fischer]
private lemma fischer_zero_right (P : P3) : fischer P 0 = 0 := by rw [fischer_symm, fischer_zero_left]

private lemma fischer_self_eq_zero {P : P3} (h : fischer P P = 0) : P = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hd : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hnn : ∀ e ∈ P.support, 0 ≤ P.coeff e * P.coeff e * factProd e := fun e _ =>
    mul_nonneg (mul_self_nonneg _) (factProd_pos e).le
  have hle : P.coeff d * P.coeff d * factProd d ≤ fischer P P :=
    Finset.single_le_sum hnn hd
  have hpos : 0 < P.coeff d * P.coeff d * factProd d :=
    mul_pos (mul_self_pos.mpr hne) (factProd_pos d)
  linarith

private lemma fischer_monomial_monomial (d e : Fin 3 →₀ ℕ) :
    fischer (MvPolynomial.monomial d (1 : ℝ)) (MvPolynomial.monomial e (1 : ℝ)) =
      if d = e then factProd d else 0 := by
  rw [fischer, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_mul, MvPolynomial.coeff_monomial]
  by_cases h : e = d
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma fischer_X_mul (i : Fin 3) (P Q : P3) :
    fischer (MvPolynomial.X i * P) Q = fischer P (MvPolynomial.pderiv i Q) := by
  have hmon : ∀ d e : Fin 3 →₀ ℕ,
      fischer (MvPolynomial.X i * MvPolynomial.monomial d (1 : ℝ)) (MvPolynomial.monomial e (1 : ℝ)) =
        fischer (MvPolynomial.monomial d (1 : ℝ)) (MvPolynomial.pderiv i (MvPolynomial.monomial e (1 : ℝ))) := by
    intro d e
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, fischer_monomial_monomial,
      MvPolynomial.pderiv_monomial, one_mul]
    have hsm : MvPolynomial.monomial (e - Finsupp.single i 1) ((e i : ℕ) : ℝ) =
        ((e i : ℕ) : ℝ) • MvPolynomial.monomial (e - Finsupp.single i 1) (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, fischer_smul_right, fischer_monomial_monomial]
    by_cases hei : e i = 0
    · have hne : Finsupp.single i 1 + d ≠ e := by
        intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h; simp [hei] at this
      simp [hei, hne]
    · have hiff : Finsupp.single i 1 + d = e ↔ d = e - Finsupp.single i 1 := by
        constructor
        · intro h; subst h; ext j; by_cases hji : j = i
          · subst hji; simp
          · simp
        · intro h; subst h; ext j; by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
      by_cases h : Finsupp.single i 1 + d = e
      · rw [if_pos h, if_pos (hiff.mp h), ← h]
        unfold factProd
        have hfac : ∀ n : ℕ, (1 + n).factorial = (n + 1) * n.factorial := fun n => by
          rw [add_comm]; exact Nat.factorial_succ n
        fin_cases i <;>
          simp [Finsupp.add_apply, hfac] <;>
          ring
      · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), mul_zero]
  have hsum_left : ∀ (f : P3 → ℝ), (∀ a b, f (a + b) = f a + f b) → (∀ c a, f (c • a) = c * f a) →
      f 0 = 0 → ∀ R : P3, f R = ∑ d ∈ R.support, R.coeff d * f (MvPolynomial.monomial d 1) := by
    intro f hadd hsmul h0 R
    conv_lhs => rw [R.as_sum]
    have hsum : ∀ s : Finset (Fin 3 →₀ ℕ), ∀ g : (Fin 3 →₀ ℕ) → P3,
        f (∑ d ∈ s, g d) = ∑ d ∈ s, f (g d) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : MvPolynomial.monomial d (R.coeff d) = R.coeff d • MvPolynomial.monomial d (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, hsmul]
  rw [hsum_left (fun R => fischer (MvPolynomial.X i * R) Q)
        (fun a b => by rw [mul_add, fischer_add_left])
        (fun c a => by rw [mul_smul_comm, fischer_smul_left])
        (by rw [mul_zero, fischer_zero_left]) P,
      hsum_left (fun R => fischer R (MvPolynomial.pderiv i Q))
        (fun a b => fischer_add_left a b _)
        (fun c a => fischer_smul_left c a _)
        (fischer_zero_left _) P]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [hsum_left (fun S => fischer (MvPolynomial.X i * MvPolynomial.monomial d 1) S)
        (fun a b => fischer_add_right _ a b)
        (fun c a => fischer_smul_right c _ a)
        (fischer_zero_right _) Q,
      hsum_left (fun S => fischer (MvPolynomial.monomial d 1) (MvPolynomial.pderiv i S))
        (fun a b => by rw [map_add, fischer_add_right])
        (fun c a => by rw [Derivation.map_smul, fischer_smul_right])
        (by rw [map_zero, fischer_zero_right]) Q]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hmon d e]

private lemma fischer_rSqPoly_mul (P Q : P3) :
    fischer (rSqPoly * P) Q = fischer P (polyLap Q) := by
  have hsq : ∀ i : Fin 3,
      fischer (MvPolynomial.X i ^ 2 * P) Q = fischer P (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) := by
    intro i
    rw [sq, mul_assoc, fischer_X_mul, fischer_X_mul]
  rw [rSqPoly, add_mul, add_mul, fischer_add_left, fischer_add_left, hsq 0, hsq 1, hsq 2,
    polyLap_apply, fischer_add_right, fischer_add_right]

/-- Homogeneous degree-`ℓ` polynomials in `ℝ[x, y, z]`. -/
private abbrev HomSub (ℓ : ℕ) : Submodule ℝ P3 :=
  MvPolynomial.homogeneousSubmodule (Fin 3) ℝ ℓ

private lemma finiteDimensional_HomSub (ℓ : ℕ) :
    FiniteDimensional ℝ (HomSub ℓ) ∧ Module.finrank ℝ (HomSub ℓ) ≤ (ℓ + 1) ^ 2 := by
  let idx : Fin (ℓ + 1) × Fin (ℓ + 1) → (Fin 3 →₀ ℕ) := fun ab =>
    Finsupp.single 0 ab.1.1 + Finsupp.single 1 ab.2.1 + Finsupp.single 2 (ℓ - (ab.1.1 + ab.2.1))
  let S : Finset (HomSub ℓ) := Finset.univ.image fun ab : Fin (ℓ + 1) × Fin (ℓ + 1) =>
    if h : ab.1.1 + ab.2.1 ≤ ℓ then
      ⟨MvPolynomial.monomial (idx ab) (1 : ℝ), by
        change (MvPolynomial.monomial (idx ab) (1 : ℝ)).IsHomogeneous ℓ
        intro d hd
        have heq : d = idx ab := by
          by_contra hne
          exact hd (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
        subst heq
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
        simp only [idx, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add, smul_eq_mul, Pi.one_apply, mul_one]
        exact Nat.add_sub_of_le h⟩
    else 0
  have hspan : Submodule.span ℝ (S : Set (HomSub ℓ)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨P, hP⟩ _
    have hsum : (⟨P, hP⟩ : HomSub ℓ) =
        ∑ d ∈ P.support.attach, P.coeff d.1 • (⟨MvPolynomial.monomial d.1 (1 : ℝ), by
          change (MvPolynomial.monomial d.1 (1 : ℝ)).IsHomogeneous ℓ
          intro e he
          have hed : e = d.1 := by
            by_contra hne; exact he (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
          subst hed; exact hP (MvPolynomial.mem_support_iff.mp d.2)⟩ : HomSub ℓ) := by
      ext1; simp only [Submodule.coe_sum, SetLike.val_smul]
      conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hdeg : d.1 0 + d.1 1 + d.1 2 = ℓ := by
      have h1 := hP (MvPolynomial.mem_support_iff.mp d.2)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      simpa using h1
    have h0 : d.1 0 < ℓ + 1 := by omega
    have h1 : d.1 1 < ℓ + 1 := by omega
    have hle : d.1 0 + d.1 1 ≤ ℓ := by omega
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(⟨d.1 0, h0⟩, ⟨d.1 1, h1⟩), Finset.mem_univ _, ?_⟩
    rw [dif_pos hle]
    ext1
    change MvPolynomial.monomial (idx (⟨d.1 0, h0⟩, ⟨d.1 1, h1⟩)) 1 = MvPolynomial.monomial d.1 1
    refine congrArg (fun m => MvPolynomial.monomial m (1 : ℝ)) ?_
    ext i
    dsimp only [idx]
    fin_cases i <;> (simp [Finsupp.add_apply]; try omega)
  have hfg : (⊤ : Submodule ℝ (HomSub ℓ)).FG := ⟨S, hspan⟩
  have hfd : FiniteDimensional ℝ (HomSub ℓ) := Module.finite_def.mpr hfg
  have hrank : Module.finrank ℝ (HomSub ℓ) ≤ (ℓ + 1) ^ 2 := by
    calc Module.finrank ℝ (HomSub ℓ)
        = Module.finrank ℝ (Submodule.span ℝ (S : Set (HomSub ℓ))) := by
            rw [hspan, finrank_top]
      _ ≤ S.card := by simpa using finrank_span_le_card (S : Set (HomSub ℓ))
      _ ≤ (Finset.univ : Finset (Fin (ℓ + 1) × Fin (ℓ + 1))).card := Finset.card_image_le
      _ = (ℓ + 1) ^ 2 := by simp [sq]
  exact ⟨hfd, hrank⟩

private lemma exists_harm_decomp (ℓ : ℕ) (P : P3) (hP : P.IsHomogeneous ℓ) :
    ∃ H : P3, H.IsHomogeneous ℓ ∧ polyLap H = 0 ∧
      (∀ p : S2, evalS2 P p = evalS2 H p + (if 2 ≤ ℓ then 1 else 0) * 0 ∨ True) ∧
      (2 ≤ ℓ → ∃ Q : P3, Q.IsHomogeneous (ℓ - 2) ∧ P = H + rSqPoly * Q) := by
  by_cases hℓ : 2 ≤ ℓ
  · have : FiniteDimensional ℝ (HomSub (ℓ - 2)) := (finiteDimensional_HomSub (ℓ - 2)).1
    let T : HomSub (ℓ - 2) →ₗ[ℝ] HomSub (ℓ - 2) := {
      toFun := fun Q => ⟨polyLap (rSqPoly * Q.1), by
        have h1 : (rSqPoly * Q.1).IsHomogeneous (2 + (ℓ - 2)) :=
          rSqPoly_isHomogeneous.mul Q.2
        have h2 := polyLap_isHomogeneous h1
        have heq : 2 + (ℓ - 2) - 2 = ℓ - 2 := by omega
        exact show (polyLap (rSqPoly * Q.1)).IsHomogeneous (ℓ - 2) by rwa [heq] at h2⟩
      map_add' := fun a b => by ext1; simp [mul_add, map_add]
      map_smul' := fun c a => by ext1; simp [map_smul] }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨Q, hQ⟩ hTQ
      have h0 : polyLap (rSqPoly * Q) = 0 := congrArg Subtype.val hTQ
      have hf : fischer (rSqPoly * Q) (rSqPoly * Q) = 0 := by
        rw [fischer_rSqPoly_mul, h0, fischer_zero_right]
      have hmul0 : rSqPoly * Q = 0 := fischer_self_eq_zero hf
      have hQ0 : Q = 0 := (mul_eq_zero.mp hmul0).resolve_left rSqPoly_ne_zero
      ext1; exact hQ0
    have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
    obtain ⟨⟨Q, hQ⟩, hTQ⟩ := hT_surj ⟨polyLap P, polyLap_isHomogeneous hP⟩
    have hlapQ : polyLap (rSqPoly * Q) = polyLap P := congrArg Subtype.val hTQ
    refine ⟨P - rSqPoly * Q, ?_, ?_, fun _ => Or.inr trivial, fun _ => ⟨Q, hQ, by ring⟩⟩
    · have h2 : (rSqPoly * Q).IsHomogeneous ℓ := by
        have h := rSqPoly_isHomogeneous.mul hQ
        have heq : 2 + (ℓ - 2) = ℓ := by omega
        exact heq ▸ h
      exact hP.sub h2
    · rw [map_sub, hlapQ, sub_self]
  · refine ⟨P, hP, polyLap_eq_zero_of_lt_two (by omega) hP, fun _ => Or.inr trivial, fun h => absurd h hℓ⟩

/-- Space of homogeneous harmonic polynomials of degree `ℓ`. -/
private noncomputable def HarmPolySub (ℓ : ℕ) : Submodule ℝ P3 :=
  (HomSub ℓ) ⊓ LinearMap.ker polyLap

/-- Space of degree-`ℓ` spherical harmonics as a finite-dimensional subspace of `L²(S²)`. -/
private noncomputable def harmSub (ℓ : ℕ) : Submodule ℝ L2S2 :=
  Submodule.map evalL2Lin (HarmPolySub ℓ)

private lemma finiteDimensional_harmSub (ℓ : ℕ) :
    FiniteDimensional ℝ (harmSub ℓ) ∧ Module.finrank ℝ (harmSub ℓ) ≤ (ℓ + 1) ^ 2 := by
  have : FiniteDimensional ℝ (HomSub ℓ) := (finiteDimensional_HomSub ℓ).1
  have hle : HarmPolySub ℓ ≤ HomSub ℓ := inf_le_left
  have : FiniteDimensional ℝ (HarmPolySub ℓ) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hrank_H : Module.finrank ℝ (HarmPolySub ℓ) ≤ (ℓ + 1) ^ 2 :=
    (Submodule.finrank_mono hle).trans (finiteDimensional_HomSub ℓ).2
  have hrange : harmSub ℓ = LinearMap.range (evalL2Lin.comp (HarmPolySub ℓ).subtype) := by
    ext x; simp [harmSub]
  have hmap : FiniteDimensional ℝ (harmSub ℓ) := by
    rw [hrange]; exact Module.Finite.range _
  have hrank_map : Module.finrank ℝ (harmSub ℓ) ≤ Module.finrank ℝ (HarmPolySub ℓ) := by
    rw [hrange]
    exact LinearMap.finrank_range_le _
  exact ⟨hmap, hrank_map.trans hrank_H⟩

private lemma mem_biSup_harmSub {s : Finset ℕ} {m : ℕ} (hm : m ∈ s) {u : L2S2} (hu : u ∈ harmSub m) :
    u ∈ ⨆ k ∈ s, harmSub k :=
  (le_iSup₂ (f := fun k (_ : k ∈ s) => harmSub k) m hm) hu

private lemma biSup_harmSub_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    (⨆ m ∈ s, harmSub m) ≤ ⨆ m ∈ t, harmSub m :=
  iSup₂_le fun m hm => le_iSup₂ (f := fun k (_ : k ∈ t) => harmSub k) m (hst hm)

private lemma evalL2_mem_iSup_harmSub_of_isHomogeneous {ℓ : ℕ} {P : P3} (hP : P.IsHomogeneous ℓ) :
    evalL2 P ∈ ⨆ m ∈ Finset.range (ℓ + 1), harmSub m := by
  induction ℓ using Nat.strong_induction_on generalizing P with
  | h ℓ ih =>
    by_cases h2 : 2 ≤ ℓ
    · obtain ⟨H, hH, hHlap, _, hQex⟩ := exists_harm_decomp ℓ P hP
      have hHmem : evalL2 H ∈ ⨆ m ∈ Finset.range (ℓ + 1), harmSub m :=
        mem_biSup_harmSub (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) ⟨H, ⟨hH, hHlap⟩, rfl⟩
      obtain ⟨Q, hQ, rfl⟩ := hQex h2
      have hQmem : evalL2 Q ∈ ⨆ m ∈ Finset.range (ℓ - 2 + 1), harmSub m :=
        ih (ℓ - 2) (by omega) hQ
      have hQmem' : evalL2 Q ∈ ⨆ m ∈ Finset.range (ℓ + 1), harmSub m :=
        biSup_harmSub_mono (Finset.range_mono (by omega)) hQmem
      have heq : evalL2 (H + rSqPoly * Q) = evalL2 H + evalL2 Q := by
        rw [show evalL2 (H + rSqPoly * Q) = evalL2Lin (H + rSqPoly * Q) from rfl, map_add]
        congr 1
        unfold evalL2Lin; dsimp [evalL2]
        have hfun : evalS2 (rSqPoly * Q) = evalS2 Q := funext (evalS2_rSqPoly_mul Q)
        rw [hfun]
      rw [heq]
      exact Submodule.add_mem _ hHmem hQmem'
    · exact mem_biSup_harmSub (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
        ⟨P, ⟨hP, polyLap_eq_zero_of_lt_two (by omega) hP⟩, rfl⟩

private lemma evalL2_mem_iSup_harmSub_of_totalDegree_le {d : ℕ} {P : P3} (hP : P.totalDegree ≤ d) :
    evalL2 P ∈ ⨆ m ∈ Finset.range (d + 1), harmSub m := by
  have hsum : P = ∑ ℓ ∈ Finset.range (d + 1), P.homogeneousComponent ℓ := by
    have h0 : ∑ ℓ ∈ Finset.range (P.totalDegree + 1), P.homogeneousComponent ℓ = P :=
      MvPolynomial.sum_homogeneousComponent P
    exact h0.symm.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP)) fun ℓ _ hℓ =>
      MvPolynomial.homogeneousComponent_eq_zero ℓ P (by simp only [Finset.mem_range, not_lt] at hℓ; omega))
  rw [hsum, show evalL2 (∑ ℓ ∈ Finset.range (d + 1), P.homogeneousComponent ℓ) =
      evalL2Lin (∑ ℓ ∈ Finset.range (d + 1), P.homogeneousComponent ℓ) from rfl, map_sum]
  refine Submodule.sum_mem _ fun ℓ hℓ => ?_
  have hmem := evalL2_mem_iSup_harmSub_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous ℓ P)
  exact biSup_harmSub_mono (Finset.range_mono (by simp only [Finset.mem_range] at hℓ; omega)) hmem

/-- Eigenvalue equation `Δ_{S²} (evalS2 H) = -ℓ(ℓ + 1) * evalS2 H` for `H ∈ HarmPolySub ℓ`. -/
private lemma laplacianS2_harmPoly {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) (p : S2) :
    laplacianS2 (evalS2 H) p = -((ℓ * (ℓ + 1) : ℕ) : ℝ) * evalS2 H p := by
  have hhom : H.IsHomogeneous ℓ := hH.1
  have hlap : polyLap H = 0 := hH.2
  have hsm : IsSmoothOnS2 (evalS2 H) := poly_isSmoothOnS2 H
  rw [casimir_identity (hsm.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p]
  have hrot2 : ∀ k : Fin 3, rotDeriv k (rotDeriv k (evalS2 H)) p = evalS2 (polyRot k (polyRot k H)) p := by
    intro k
    have h1 : rotDeriv k (evalS2 H) = evalS2 (polyRot k H) := funext (rotDeriv_evalS2 k H)
    rw [h1, rotDeriv_evalS2]
  simp_rw [hrot2]
  have hsum : ∑ k : Fin 3, evalS2 (polyRot k (polyRot k H)) p =
      evalS2 (∑ k : Fin 3, polyRot k (polyRot k H)) p := by
    simp only [evalS2, map_sum]
  rw [hsum, poly_casimir, hlap, mul_zero, zero_sub, eulerOp_of_isHomogeneous hhom,
    map_smul, eulerOp_of_isHomogeneous hhom]
  have heval_smul : ∀ (c : ℝ) (Q : P3), evalS2 (c • Q) p = c * evalS2 Q p := fun c Q => by
    simp [evalS2, MvPolynomial.smul_eq_C_mul]
  simp only [evalS2, map_sub, map_neg]
  change -(evalS2 ((ℓ : ℝ) • (ℓ : ℝ) • H) p) - evalS2 ((ℓ : ℝ) • H) p = -((ℓ * (ℓ + 1) : ℕ) : ℝ) * evalS2 H p
  rw [heval_smul, heval_smul]
  push_cast
  ring

/-- Distinct spherical harmonic eigenspaces are orthogonal in `L²(S²)`. -/
private lemma harmSub_orthogonal {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    ∀ u ∈ harmSub ℓ₁, ∀ v ∈ harmSub ℓ₂, @inner ℝ L2S2 _ u v = 0 := by
  rintro _ ⟨H₁, hH₁, rfl⟩ _ ⟨H₂, hH₂, rfl⟩
  change @inner ℝ L2S2 _ (evalL2 H₁) (evalL2 H₂) = 0
  rw [evalL2, evalL2, inner_mkL2_mkL2 (evalS2_memLp H₁) (evalS2_memLp H₂)]
  have hsymm : ∫ p, laplacianS2 (evalS2 H₁) p * evalS2 H₂ p ∂sphereMeasure =
      ∫ p, evalS2 H₁ p * laplacianS2 (evalS2 H₂) p ∂sphereMeasure :=
    integral_laplacianS2_symm (poly_isSmoothOnS2 H₁) (poly_isSmoothOnS2 H₂)
  simp_rw [laplacianS2_harmPoly hH₁, laplacianS2_harmPoly hH₂] at hsymm
  have h1 : (fun p => -((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) * evalS2 H₁ p * evalS2 H₂ p) =
      fun p => -((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) * (evalS2 H₁ p * evalS2 H₂ p) := by ext p; ring
  have h2 : (fun p => evalS2 H₁ p * (-((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) * evalS2 H₂ p)) =
      fun p => -((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) * (evalS2 H₁ p * evalS2 H₂ p) := by ext p; ring
  rw [h1, h2, integral_const_mul, integral_const_mul] at hsymm
  have hlam_ne : ((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) ≠ ((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) := by
    intro heq
    have hnat : ℓ₁ * (ℓ₁ + 1) = ℓ₂ * (ℓ₂ + 1) := Nat.cast_injective heq
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · have : ℓ₁ * (ℓ₁ + 1) < ℓ₂ * (ℓ₂ + 1) := by nlinarith
      omega
    · exact hne rfl
    · have : ℓ₂ * (ℓ₂ + 1) < ℓ₁ * (ℓ₁ + 1) := by nlinarith
      omega
  have hdiff : (((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) - ((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ)) *
      (∫ p, evalS2 H₁ p * evalS2 H₂ p ∂sphereMeasure) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne.symm)

/-- Stone–Weierstrass + `C(S²) ⊂ L²(S²)` density: `⨆ ℓ, harmSub ℓ` is dense in `L²(S²)`. -/
private lemma dense_iSup_harmSub : (⨆ ℓ : ℕ, harmSub ℓ).topologicalClosure = ⊤ := by
  -- Step 1: Polynomial restrictions form a dense subalgebra of `C(S², ℝ)` by Stone–Weierstrass.
  let polyAlg : Subalgebra ℝ C(S2, ℝ) := {
    carrier := {f : C(S2, ℝ) | ∃ P : P3, ∀ p : S2, f p = evalS2 P p}
    mul_mem' := by
      rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
      exact ⟨P * Q, fun p => by simp [evalS2, hP p, hQ p]⟩
    one_mem' := ⟨1, fun p => by simp [evalS2]⟩
    add_mem' := by
      rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
      exact ⟨P + Q, fun p => by simp [evalS2, hP p, hQ p]⟩
    zero_mem' := ⟨0, fun p => by simp [evalS2]⟩
    algebraMap_mem' := fun c => ⟨MvPolynomial.C c, fun p => by simp [evalS2]⟩ }
  have hsep : polyAlg.SeparatesPoints := by
    intro p q hpq
    have hne : ∃ i : Fin 3, p.1 i ≠ q.1 i := by
      by_contra hall
      apply hpq; ext1; ext i
      by_contra h; exact hall ⟨i, h⟩
    obtain ⟨i, hi⟩ := hne
    refine ⟨evalS2 (MvPolynomial.X i), ⟨⟨evalS2 (MvPolynomial.X i), evalS2_continuous _⟩,
      ⟨MvPolynomial.X i, fun _ => rfl⟩, rfl⟩, ?_⟩
    simpa [evalS2] using hi
  have hSW : polyAlg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints polyAlg hsep
  -- Step 2: `ContinuousMap.toLp 2 sphereMeasure ℝ` has dense range in `L²(S²)`.
  have htoLp_dense : DenseRange (ContinuousMap.toLp 2 sphereMeasure ℝ : C(S2, ℝ) →L[ℝ] L2S2) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sphereMeasure) (𝕜 := ℝ) (by norm_num)
  have hpoly_in : ∀ f ∈ polyAlg, ContinuousMap.toLp 2 sphereMeasure ℝ f ∈ ⨆ ℓ : ℕ, harmSub ℓ := by
    rintro f ⟨P, hP⟩
    have heq : ContinuousMap.toLp 2 sphereMeasure ℝ f = evalL2 P := by
      rw [evalL2, mkL2_eq_toLp (evalS2_memLp P)]
      apply Lp.ext
      have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℝ) f
      have h2 := (evalS2_memLp P).coeFn_toLp
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, hp2, hP p]
    rw [heq]
    have hmem := evalL2_mem_iSup_harmSub_of_totalDegree_le (le_refl P.totalDegree)
    exact (iSup₂_le fun m _ => le_iSup harmSub m) hmem
  rw [eq_top_iff]
  intro u _
  change u ∈ closure ((⨆ ℓ : ℕ, harmSub ℓ : Submodule ℝ L2S2) : Set L2S2)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp (htoLp_dense u) (ε / 2) (half_pos hε)
  let T : C(S2, ℝ) →L[ℝ] L2S2 := ContinuousMap.toLp 2 sphereMeasure ℝ
  have hT_cont : Continuous T := T.continuous
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp (hT_cont.continuousAt (x := g)) (ε / 2) (half_pos hε)
  have hg_cl : g ∈ (polyAlg.topologicalClosure : Set C(S2, ℝ)) := by rw [hSW]; trivial
  obtain ⟨f, hf_poly, hfg⟩ := Metric.mem_closure_iff.mp hg_cl δ hδ
  refine ⟨T f, hpoly_in f hf_poly, ?_⟩
  have h1 : dist (T g) (T f) < ε / 2 := by
    rw [dist_comm]
    exact hδ_map (by rwa [dist_comm])
  have h2 : dist u (T g) < ε / 2 := by simpa [T] using hg
  calc dist u (T f) ≤ dist u (T g) + dist (T g) (T f) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-! Orthogonal projections `projH ℓ : L²(S²) →L[ℝ] L²(S²)` and Parseval expansion -/

private noncomputable def projH (ℓ : ℕ) : L2S2 →L[ℝ] L2S2 := by
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  exact (harmSub ℓ).subtypeL.comp (harmSub ℓ).orthogonalProjectionOnto

private lemma projH_mem (ℓ : ℕ) (u : L2S2) : projH ℓ u ∈ harmSub ℓ := by
  unfold projH; exact Submodule.coe_mem _

private lemma projH_eq_self_of_mem {ℓ : ℕ} {u : L2S2} (hu : u ∈ harmSub ℓ) : projH ℓ u = u := by
  unfold projH
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩]

private lemma projH_sub_mem_orthogonal (ℓ : ℕ) (u : L2S2) : u - projH ℓ u ∈ (harmSub ℓ)ᗮ := by
  unfold projH
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  exact Submodule.sub_starProjection_mem_orthogonal u

private lemma inner_projH_eq (ℓ : ℕ) (u : L2S2) {v : L2S2} (hv : v ∈ harmSub ℓ) :
    @inner ℝ L2S2 _ (projH ℓ u) v = @inner ℝ L2S2 _ u v := by
  have h := (Submodule.mem_orthogonal (harmSub ℓ) (u - projH ℓ u)).mp (projH_sub_mem_orthogonal ℓ u) v hv
  rw [real_inner_comm, inner_sub_left] at h
  linarith

private lemma inner_projH_comm (ℓ : ℕ) (u v : L2S2) :
    @inner ℝ L2S2 _ (projH ℓ u) v = @inner ℝ L2S2 _ u (projH ℓ v) := by
  have h1 := inner_projH_eq ℓ u (projH_mem ℓ v)
  have h2 := inner_projH_eq ℓ v (projH_mem ℓ u)
  rw [real_inner_comm (projH ℓ u) (projH ℓ v), real_inner_comm (projH ℓ u) v] at h2
  rw [← h2, h1]

private lemma projH_projH_eq_zero {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) (u : L2S2) :
    projH ℓ₁ (projH ℓ₂ u) = 0 := by
  have hmem := projH_mem ℓ₁ (projH ℓ₂ u)
  have hself : @inner ℝ L2S2 _ (projH ℓ₁ (projH ℓ₂ u)) (projH ℓ₁ (projH ℓ₂ u)) = 0 := by
    rw [inner_projH_eq ℓ₁ (projH ℓ₂ u) hmem]
    exact harmSub_orthogonal hne.symm (projH ℓ₂ u) (projH_mem ℓ₂ u) _ hmem
  exact inner_self_eq_zero.mp hself

private lemma norm_projH_le (ℓ : ℕ) (u : L2S2) : ‖projH ℓ u‖ ≤ ‖u‖ := by
  unfold projH
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  have : CompleteSpace (harmSub ℓ) := FiniteDimensional.complete ℝ (harmSub ℓ)
  simpa using Submodule.norm_starProjection_apply_le (harmSub ℓ) u

private lemma pythagoras_harm (s : Finset ℕ) (a : ℕ → L2S2) (ha : ∀ ℓ ∈ s, a ℓ ∈ harmSub ℓ) :
    ‖∑ ℓ ∈ s, a ℓ‖ ^ 2 = ∑ ℓ ∈ s, ‖a ℓ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [inner_sum, Finset.sum_eq_single ℓ]
  · exact real_inner_self_eq_norm_sq (a ℓ)
  · intro m hm hml
    exact harmSub_orthogonal hml.symm (a ℓ) (ha ℓ hℓ) (a m) (ha m hm)
  · intro h; exact absurd hℓ h

private lemma norm_sub_sum_projH_le (N : ℕ) (u w : L2S2)
    (hw : w ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ) :
    ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ≤ ‖u - w‖ := by
  let K : Submodule ℝ L2S2 := {
    carrier := {z | @inner ℝ L2S2 _ (u - ∑ ℓ ∈ Finset.range N, projH ℓ u) z = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [inner_add_right, hx, hy, add_zero]
    smul_mem' := fun c _ hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [inner_smul_right, hx, mul_zero] }
  have horth : (⨆ ℓ ∈ Finset.range N, harmSub ℓ) ≤ K := by
    refine iSup₂_le fun ℓ hℓ z hz => ?_
    change @inner ℝ L2S2 _ (u - ∑ m ∈ Finset.range N, projH m u) z = 0
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single ℓ]
    · rw [inner_projH_eq ℓ u hz, sub_self]
    · intro m _ hm; exact harmSub_orthogonal hm (projH m u) (projH_mem m u) z hz
    · intro h; exact absurd hℓ h
  have hsum_mem : ∑ ℓ ∈ Finset.range N, projH ℓ u ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ :=
    Submodule.sum_mem _ fun ℓ hℓ => mem_biSup_harmSub hℓ (projH_mem ℓ u)
  have hdiff_mem : (∑ ℓ ∈ Finset.range N, projH ℓ u) - w ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ :=
    Submodule.sub_mem _ hsum_mem hw
  have hsq : ‖u - w‖ ^ 2 = ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ^ 2 +
      ‖(∑ ℓ ∈ Finset.range N, projH ℓ u) - w‖ ^ 2 := by
    have hsplit : u - w = (u - ∑ ℓ ∈ Finset.range N, projH ℓ u) +
        ((∑ ℓ ∈ Finset.range N, projH ℓ u) - w) := by abel
    have hz : @inner ℝ L2S2 _ (u - ∑ ℓ ∈ Finset.range N, projH ℓ u)
        ((∑ ℓ ∈ Finset.range N, projH ℓ u) - w) = 0 := horth hdiff_mem
    rw [hsplit, norm_add_sq_real, hz]
    ring
  have hle : ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    linarith [sq_nonneg ‖(∑ ℓ ∈ Finset.range N, projH ℓ u) - w‖]
  nlinarith [norm_nonneg (u - ∑ ℓ ∈ Finset.range N, projH ℓ u), norm_nonneg (u - w)]

private lemma tendsto_sum_projH (u : L2S2) :
    Filter.Tendsto (fun N : ℕ => ∑ ℓ ∈ Finset.range N, projH ℓ u) Filter.atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu_cl : u ∈ (⨆ ℓ : ℕ, harmSub ℓ).topologicalClosure := by
    rw [dense_iSup_harmSub]; trivial
  obtain ⟨w, hw, huw⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
  let D : Submodule ℝ L2S2 := {
    carrier := {x | ∃ N : ℕ, x ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ}
    zero_mem' := ⟨0, Submodule.zero_mem _⟩
    add_mem' := by
      rintro x y ⟨N₁, hx⟩ ⟨N₂, hy⟩
      exact ⟨max N₁ N₂, Submodule.add_mem _
        (biSup_harmSub_mono (Finset.range_mono (le_max_left _ _)) hx)
        (biSup_harmSub_mono (Finset.range_mono (le_max_right _ _)) hy)⟩
    smul_mem' := by
      rintro c x ⟨N, hx⟩
      exact ⟨N, Submodule.smul_mem _ c hx⟩ }
  have hleD : (⨆ ℓ : ℕ, harmSub ℓ) ≤ D :=
    iSup_le fun ℓ x hx => ⟨ℓ + 1, mem_biSup_harmSub (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) hx⟩
  obtain ⟨N₀, hN₀⟩ := hleD hw
  refine ⟨N₀, fun N hN => ?_⟩
  have hwN : w ∈ ⨆ ℓ ∈ Finset.range N, harmSub ℓ :=
    biSup_harmSub_mono (Finset.range_mono hN) hN₀
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖u - ∑ ℓ ∈ Finset.range N, projH ℓ u‖ ≤ ‖u - w‖ := norm_sub_sum_projH_le N u w hwN
    _ = dist u w := (dist_eq_norm u w).symm
    _ < ε := huw

private lemma hasSum_norm_sq_projH (u : L2S2) :
    HasSum (fun ℓ : ℕ => ‖projH ℓ u‖ ^ 2) (‖u‖ ^ 2) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun ℓ => sq_nonneg _) _ |>.mpr ?_
  have h1 := ((tendsto_sum_projH u).norm).pow 2
  refine h1.congr fun N => ?_
  exact pythagoras_harm (Finset.range N) (fun ℓ => projH ℓ u) (fun ℓ _ => projH_mem ℓ u)

private lemma summable_norm_sq_projH (u : L2S2) : Summable (fun ℓ : ℕ => ‖projH ℓ u‖ ^ 2) :=
  (hasSum_norm_sq_projH u).summable

private lemma tsum_norm_sq_projH (u : L2S2) : ∑' ℓ : ℕ, ‖projH ℓ u‖ ^ 2 = ‖u‖ ^ 2 :=
  (hasSum_norm_sq_projH u).tsum_eq

private lemma eq_zero_of_projH_eq_zero {u : L2S2} (h : ∀ ℓ : ℕ, projH ℓ u = 0) : u = 0 := by
  have hsq : ‖u‖ ^ 2 = 0 := by
    rw [← tsum_norm_sq_projH u]
    simp [h]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma hasSum_inner_projH (u v : L2S2) :
    HasSum (fun ℓ : ℕ => @inner ℝ L2S2 _ (projH ℓ u) (projH ℓ v)) (@inner ℝ L2S2 _ u v) := by
  have h1 := hasSum_norm_sq_projH (u + v)
  have h2 := hasSum_norm_sq_projH (u - v)
  have hsub := (h1.sub h2).mul_left (1 / 4 : ℝ)
  have hpt : ∀ ℓ : ℕ, (1 / 4 : ℝ) * (‖projH ℓ (u + v)‖ ^ 2 - ‖projH ℓ (u - v)‖ ^ 2) =
      @inner ℝ L2S2 _ (projH ℓ u) (projH ℓ v) := by
    intro ℓ
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
    ring
  have hlim : (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) = @inner ℝ L2S2 _ u v := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  simpa only [hpt, hlim] using hsub

private lemma summable_harm_of_norm_sq {a : ℕ → L2S2} (ha : ∀ ℓ, a ℓ ∈ harmSub ℓ)
    (hsum : Summable (fun ℓ : ℕ => ‖a ℓ‖ ^ 2)) :
    Summable a ∧ (∀ ℓ : ℕ, projH ℓ (∑' m : ℕ, a m) = a ℓ) := by
  have hcauchy : CauchySeq (fun N : ℕ => ∑ ℓ ∈ Finset.range N, a ℓ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    have hdiff : (∑ ℓ ∈ Finset.range n, a ℓ) - (∑ ℓ ∈ Finset.range m, a ℓ) =
        ∑ ℓ ∈ Finset.Ico m n, a ℓ := by
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      have hunion : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hdiff]
    have hpyth := pythagoras_harm (Finset.Ico m n) a (fun ℓ _ => ha ℓ)
    have hdist : ‖∑ ℓ ∈ Finset.Ico m n, a ℓ‖ ^ 2 < ε ^ 2 := by
      rw [hpyth]
      have hdiff_r : (∑ ℓ ∈ Finset.range n, ‖a ℓ‖ ^ 2) - (∑ ℓ ∈ Finset.range m, ‖a ℓ‖ ^ 2) =
          ∑ ℓ ∈ Finset.Ico m n, ‖a ℓ‖ ^ 2 := by
        have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
        have hunion : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      have hbd := hN₀ n hn m hm
      rw [Real.dist_eq, hdiff_r, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbd
      exact hbd
    nlinarith [norm_nonneg (∑ ℓ ∈ Finset.Ico m n, a ℓ)]
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hproj : ∀ ℓ : ℕ, projH ℓ S = a ℓ := by
    intro ℓ
    have ht1 : Filter.Tendsto (fun N : ℕ => projH ℓ (∑ m ∈ Finset.range N, a m))
        Filter.atTop (𝓝 (projH ℓ S)) := (projH ℓ).continuous.continuousAt.tendsto.comp hS
    have hev : ∀ᶠ N in Filter.atTop, projH ℓ (∑ m ∈ Finset.range N, a m) = a ℓ := by
      filter_upwards [Filter.eventually_ge_atTop (ℓ + 1)] with N hN
      rw [map_sum, Finset.sum_eq_single ℓ]
      · exact projH_eq_self_of_mem (ha ℓ)
      · intro m _ hm
        rw [← projH_eq_self_of_mem (ha m), projH_projH_eq_zero hm.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hhas : HasSum a S := by
    change Filter.Tendsto (fun s : Finset ℕ => ∑ b ∈ s, a b) Filter.atTop (𝓝 S)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsumS : HasSum (fun ℓ : ℕ => ‖a ℓ‖ ^ 2) (‖S‖ ^ 2) := by
      have h := hasSum_norm_sq_projH S
      simpa only [hproj] using h
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsumS (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s₀, fun s hs => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hproj_diff : ∀ ℓ : ℕ, ‖projH ℓ (S - ∑ m ∈ s, a m)‖ ^ 2 = if ℓ ∈ s then 0 else ‖a ℓ‖ ^ 2 := by
      intro ℓ
      rw [map_sub, map_sum, hproj ℓ]
      by_cases hℓ : ℓ ∈ s
      · rw [if_pos hℓ, Finset.sum_eq_single ℓ]
        · rw [projH_eq_self_of_mem (ha ℓ), sub_self, norm_zero, sq, mul_zero]
        · intro m _ hm; rw [← projH_eq_self_of_mem (ha m), projH_projH_eq_zero hm.symm]
        · intro h; exact absurd hℓ h
      · rw [if_neg hℓ, Finset.sum_eq_zero (fun m hm => by
          have hne : m ≠ ℓ := fun h => hℓ (h ▸ hm)
          rw [← projH_eq_self_of_mem (ha m), projH_projH_eq_zero hne.symm]), sub_zero]
    have hsq : ‖S - ∑ m ∈ s, a m‖ ^ 2 = ‖S‖ ^ 2 - ∑ ℓ ∈ s, ‖a ℓ‖ ^ 2 := by
      have hsum_s : Summable (fun ℓ : ℕ => if ℓ ∈ s then ‖a ℓ‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := s) fun ℓ hℓ => if_neg hℓ
      have hsum_c : Summable (fun ℓ : ℕ => if ℓ ∈ s then 0 else ‖a ℓ‖ ^ 2) := by
        simpa only [hproj_diff] using summable_norm_sq_projH (S - ∑ m ∈ s, a m)
      have hadd := hsum_s.tsum_add hsum_c
      have hpt : (fun ℓ : ℕ => (if ℓ ∈ s then ‖a ℓ‖ ^ 2 else 0) + (if ℓ ∈ s then 0 else ‖a ℓ‖ ^ 2)) =
          fun ℓ : ℕ => ‖a ℓ‖ ^ 2 := by ext ℓ; split_ifs <;> ring
      have htsum_s : (∑' ℓ : ℕ, if ℓ ∈ s then ‖a ℓ‖ ^ 2 else 0) = ∑ ℓ ∈ s, ‖a ℓ‖ ^ 2 := by
        rw [tsum_eq_sum (s := s) fun ℓ hℓ => if_neg hℓ]
        exact Finset.sum_congr rfl fun ℓ hℓ => if_pos hℓ
      rw [hpt, hsumS.tsum_eq, htsum_s] at hadd
      rw [← tsum_norm_sq_projH (S - ∑ m ∈ s, a m)]
      simp_rw [hproj_diff]
      linarith
    have hbd := hs₀ s hs
    rw [Real.dist_eq, abs_lt] at hbd
    have hlt : ‖S - ∑ m ∈ s, a m‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (S - ∑ m ∈ s, a m)]
  exact ⟨hhas.summable, fun ℓ => by rw [hhas.tsum_eq]; exact hproj ℓ⟩

/-! ### Part 3: Sobolev spaces `H^s(S²)`, banded action of `D_X`, and resolvent/compact splitting -/

private def lam (ℓ : ℕ) : ℝ := ((ℓ * (ℓ + 1) : ℕ) : ℝ)

private lemma lam_nonneg (ℓ : ℕ) : 0 ≤ lam ℓ := by unfold lam; positivity

private lemma one_add_lam_pos (ℓ : ℕ) : 0 < 1 + lam ℓ := by linarith [lam_nonneg ℓ]

private lemma one_add_lam_ge_one (ℓ : ℕ) : 1 ≤ 1 + lam ℓ := by linarith [lam_nonneg ℓ]

private lemma one_add_lam_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) : 1 + lam ℓ₁ ≤ 1 + lam ℓ₂ := by
  unfold lam
  have hnat : ℓ₁ * (ℓ₁ + 1) ≤ ℓ₂ * (ℓ₂ + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have hcast : ((ℓ₁ * (ℓ₁ + 1) : ℕ) : ℝ) ≤ ((ℓ₂ * (ℓ₂ + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private lemma one_add_lam_shift_le (d m ℓ : ℕ) (h : m ≤ ℓ + d) :
    1 + lam m ≤ 2 * ((d + 1 : ℝ) ^ 2) * (1 + lam ℓ) := by
  unfold lam
  have h1 : (m : ℝ) ≤ (ℓ : ℝ) + (d : ℝ) := by exact_mod_cast h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast
  have hsq1 : 1 + (m : ℝ) * (m + 1) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hsq2 : (m : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((ℓ : ℝ) + 1) := by nlinarith
  have hsq3 : ((m : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by
    have : (((d : ℝ) + 1) * ((ℓ : ℝ) + 1)) ^ 2 = ((d : ℝ) + 1) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := by ring
    rw [← this]
    exact pow_le_pow_left₀ (by linarith) hsq2 2
  have hsq4 : ((ℓ : ℝ) + 1) ^ 2 ≤ 2 * (1 + (ℓ : ℝ) * (ℓ + 1)) := by nlinarith
  calc 1 + (m : ℝ) * (m + 1)
      ≤ ((d : ℝ) + 1) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 := hsq1.trans hsq3
    _ ≤ ((d : ℝ) + 1) ^ 2 * (2 * (1 + (ℓ : ℝ) * (ℓ + 1))) :=
        mul_le_mul_of_nonneg_left hsq4 (sq_nonneg _)
    _ = 2 * ((d : ℝ) + 1) ^ 2 * (1 + (ℓ : ℝ) * (ℓ + 1)) := by ring

/-- Sobolev regularity `u ∈ H^s(S²)` defined via the spherical-harmonic spectrum. -/
private def InHs (s : ℕ) (u : L2S2) : Prop :=
  Summable fun ℓ : ℕ => (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2

private lemma inHs_term_nonneg (s ℓ : ℕ) (u : L2S2) :
    0 ≤ (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2 :=
  mul_nonneg (pow_nonneg (one_add_lam_pos ℓ).le s) (sq_nonneg _)

private lemma inHs_one_summable {u : L2S2} (hu : InHs 1 u) :
    Summable fun ℓ : ℕ => (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
  simpa [InHs] using hu

private lemma evalL2_mem_harmSub {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) :
    evalL2 H ∈ harmSub ℓ := ⟨H, hH, rfl⟩

private lemma inHs_zero (u : L2S2) : InHs 0 u := by
  simpa [InHs] using summable_norm_sq_projH u

private lemma inHs_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {u : L2S2} (hu : InHs s₂ u) : InHs s₁ u := by
  refine Summable.of_nonneg_of_le (fun ℓ => inHs_term_nonneg s₁ ℓ u) (fun ℓ => ?_) hu
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_add_lam_ge_one ℓ) h) (sq_nonneg _)

/-- Canonical smooth harmonic polynomial representative of an element of `harmSub ℓ`. -/
private noncomputable def harmPolyRep (ℓ : ℕ) (u : L2S2) : P3 := by
  classical
  exact if h : u ∈ harmSub ℓ then Classical.choose h else 0

private lemma harmPolyRep_mem (ℓ : ℕ) {u : L2S2} (hu : u ∈ harmSub ℓ) :
    harmPolyRep ℓ u ∈ HarmPolySub ℓ := by
  classical
  unfold harmPolyRep
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).1

private lemma evalL2_harmPolyRep (ℓ : ℕ) {u : L2S2} (hu : u ∈ harmSub ℓ) :
    evalL2 (harmPolyRep ℓ u) = u := by
  classical
  unfold harmPolyRep
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).2

private lemma evalS2_harmPolyRep_eq {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) :
    evalS2 (harmPolyRep ℓ (evalL2 H)) = evalS2 H := by
  have hmem : evalL2 H ∈ harmSub ℓ := ⟨H, hH, rfl⟩
  exact continuous_eq_of_mkL2_eq (evalS2_continuous _) (evalS2_continuous _)
    (evalL2_harmPolyRep ℓ hmem)

private lemma mkL2_laplacianS2_harmPoly {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) :
    mkL2 (laplacianS2 (evalS2 H)) = (-lam ℓ) • evalL2 H := by
  have hfun : laplacianS2 (evalS2 H) = fun p => (-lam ℓ) * evalS2 H p := by
    ext p; exact laplacianS2_harmPoly hH p
  rw [hfun, mkL2_smul (-lam ℓ) (evalS2_memLp H), evalL2]

private lemma eq_zero_of_inner_smooth_eq_zero {u : L2S2}
    (h : ∀ φ : S2 → ℝ, IsSmoothOnS2 φ → @inner ℝ L2S2 _ u (mkL2 φ) = 0) : u = 0 := by
  refine eq_zero_of_projH_eq_zero fun ℓ => ?_
  have hmem := projH_mem ℓ u
  set H := harmPolyRep ℓ (projH ℓ u)
  have hH_eq : evalL2 H = projH ℓ u := evalL2_harmPolyRep ℓ hmem
  have hself : @inner ℝ L2S2 _ (projH ℓ u) (projH ℓ u) = 0 := by
    rw [inner_projH_eq ℓ u hmem, ← hH_eq, evalL2]
    exact h (evalS2 H) (poly_isSmoothOnS2 H)
  exact inner_self_eq_zero.mp hself

/-- Weak Laplacian `weakLap u = ∑' ℓ, (-lam ℓ) • projH ℓ u` for `u ∈ H²(S²)`. -/
private noncomputable def weakLap (u : L2S2) : L2S2 :=
  ∑' ℓ : ℕ, (-lam ℓ) • projH ℓ u

private lemma summable_weakLap_of_inHs2 {u : L2S2} (hu : InHs 2 u) :
    Summable (fun ℓ : ℕ => (-lam ℓ) • projH ℓ u) ∧
      ∀ ℓ : ℕ, projH ℓ (weakLap u) = (-lam ℓ) • projH ℓ u := by
  have ha : ∀ ℓ : ℕ, (-lam ℓ) • projH ℓ u ∈ harmSub ℓ := fun ℓ =>
    Submodule.smul_mem _ _ (projH_mem ℓ u)
  have hsum : Summable (fun ℓ : ℕ => ‖(-lam ℓ) • projH ℓ u‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ℓ => ?_) hu
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (lam_nonneg ℓ), mul_pow]
    have hle : lam ℓ ^ 2 ≤ (1 + lam ℓ) ^ 2 := by nlinarith [lam_nonneg ℓ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  exact summable_harm_of_norm_sq ha hsum

private lemma inner_weakLap_smooth {u : L2S2} (hu : InHs 2 u) {φ : S2 → ℝ} (hφ : IsSmoothOnS2 φ) :
    @inner ℝ L2S2 _ u (mkL2 (laplacianS2 φ)) = @inner ℝ L2S2 _ (weakLap u) (mkL2 φ) := by
  have hproj_w := (summable_weakLap_of_inHs2 hu).2
  have hsum1 := hasSum_inner_projH u (mkL2 (laplacianS2 φ))
  have hsum2 := hasSum_inner_projH (weakLap u) (mkL2 φ)
  have hterm : ∀ ℓ : ℕ,
      @inner ℝ L2S2 _ (projH ℓ u) (projH ℓ (mkL2 (laplacianS2 φ))) =
        @inner ℝ L2S2 _ (projH ℓ (weakLap u)) (projH ℓ (mkL2 φ)) := by
    intro ℓ
    have h1 : @inner ℝ L2S2 _ (projH ℓ u) (projH ℓ (mkL2 (laplacianS2 φ))) =
        @inner ℝ L2S2 _ (projH ℓ u) (mkL2 (laplacianS2 φ)) := by
      rw [real_inner_comm (projH ℓ (mkL2 (laplacianS2 φ))),
        inner_projH_eq ℓ _ (projH_mem ℓ u), real_inner_comm]
    have h2 : @inner ℝ L2S2 _ ((-lam ℓ) • projH ℓ u) (projH ℓ (mkL2 φ)) =
        @inner ℝ L2S2 _ ((-lam ℓ) • projH ℓ u) (mkL2 φ) := by
      rw [real_inner_comm (projH ℓ (mkL2 φ)),
        inner_projH_eq ℓ _ (Submodule.smul_mem _ _ (projH_mem ℓ u)), real_inner_comm]
    rw [hproj_w ℓ, h1, h2]
    set H := harmPolyRep ℓ (projH ℓ u)
    have hHmem : H ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ u)
    have hHeq : evalL2 H = projH ℓ u := evalL2_harmPolyRep ℓ (projH_mem ℓ u)
    have hsym := integral_laplacianS2_symm (poly_isSmoothOnS2 H) hφ
    change ∫ p, laplacianS2 (evalS2 H) p * φ p ∂sphereMeasure =
        ∫ p, evalS2 H p * laplacianS2 φ p ∂sphereMeasure at hsym
    rw [← hHeq, evalL2, inner_smul_left,
      inner_mkL2_mkL2 (evalS2_memLp H) (memLp_of_continuous (continuous_of_contDiffOn_radialExt (laplacianS2_isSmoothOnS2 hφ))),
      inner_mkL2_mkL2 (evalS2_memLp H) (memLp_of_continuous (continuous_of_contDiffOn_radialExt hφ)),
      ← hsym]
    simp_rw [laplacianS2_harmPoly hHmem]
    have hfun : (fun p => -((ℓ * (ℓ + 1) : ℕ) : ℝ) * evalS2 H p * φ p) =
        fun p => (-lam ℓ) * (evalS2 H p * φ p) := by ext p; unfold lam; ring
    rw [hfun, integral_const_mul]
    simp
  exact hsum1.unique (by simpa only [hterm] using hsum2)

private lemma mem_H2Dom_iff (u : L2S2) : u ∈ H2Dom ↔ InHs 2 u := by
  constructor
  · rintro ⟨w, hw⟩
    have hproj_w : ∀ ℓ : ℕ, projH ℓ w = (-lam ℓ) • projH ℓ u := by
      intro ℓ
      have hdiff : projH ℓ w - (-lam ℓ) • projH ℓ u ∈ harmSub ℓ :=
        Submodule.sub_mem _ (projH_mem ℓ w) (Submodule.smul_mem _ _ (projH_mem ℓ u))
      set H := harmPolyRep ℓ (projH ℓ w - (-lam ℓ) • projH ℓ u)
      have hHmem : H ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ hdiff
      have hHeq : evalL2 H = projH ℓ w - (-lam ℓ) • projH ℓ u := evalL2_harmPolyRep ℓ hdiff
      have h0 : @inner ℝ L2S2 _ (projH ℓ w - (-lam ℓ) • projH ℓ u) (evalL2 H) = 0 := by
        rw [inner_sub_left, inner_smul_left, inner_projH_eq ℓ w (evalL2_mem_harmSub hHmem),
          inner_projH_eq ℓ u (evalL2_mem_harmSub hHmem), evalL2]
        have hhw := hw (evalS2 H) (poly_isSmoothOnS2 H)
        rw [mkL2_laplacianS2_harmPoly hHmem, inner_smul_right, evalL2] at hhw
        simp only [conj_trivial]
        linarith
      rw [hHeq] at h0
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hsum_w : Summable (fun ℓ : ℕ => lam ℓ ^ 2 * ‖projH ℓ u‖ ^ 2) := by
      have hw_sum := summable_norm_sq_projH w
      refine hw_sum.congr fun ℓ => ?_
      rw [hproj_w ℓ, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (lam_nonneg ℓ), mul_pow]
    have hsum_u := summable_norm_sq_projH u
    refine Summable.of_nonneg_of_le (fun ℓ => inHs_term_nonneg 2 ℓ u) (fun ℓ => ?_)
      ((hsum_u.mul_left 2).add (hsum_w.mul_left 2))
    have hsq : (1 + lam ℓ) ^ 2 ≤ 2 + 2 * lam ℓ ^ 2 := by nlinarith [sq_nonneg (lam ℓ - 1)]
    have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖projH ℓ u‖)
    linarith
  · intro hu
    exact ⟨weakLap u, fun φ hφ => inner_weakLap_smooth hu hφ⟩

private lemma weakLap_eq_of_H2Dom {u w : L2S2} (hu : InHs 2 u)
    (hw : ∀ φ : S2 → ℝ, IsSmoothOnS2 φ →
      @inner ℝ L2S2 _ u (mkL2 (laplacianS2 φ)) = @inner ℝ L2S2 _ w (mkL2 φ)) :
    w = weakLap u := by
  have hsub : w - weakLap u = 0 := by
    refine eq_zero_of_inner_smooth_eq_zero fun φ hφ => ?_
    rw [inner_sub_left, ← hw φ hφ, ← inner_weakLap_smooth hu hφ, sub_self]
  exact sub_eq_zero.mp hsub

/-! Banded action of `D_X` on spherical harmonics -/

private lemma norm_rotDeriv_harmPoly_le {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) (k : Fin 3) :
    ‖evalL2 (polyRot k H)‖ ^ 2 ≤ lam ℓ * ‖evalL2 H‖ ^ 2 := by
  have hsum : ∑ j : Fin 3, ‖evalL2 (polyRot j H)‖ ^ 2 = lam ℓ * ‖evalL2 H‖ ^ 2 := by
    have hlap := integral_laplacianS2_mul (poly_isSmoothOnS2 H) (poly_isSmoothOnS2 H)
    have hlhs : ∫ p, laplacianS2 (evalS2 H) p * evalS2 H p ∂sphereMeasure =
        (-lam ℓ) * ‖evalL2 H‖ ^ 2 := by
      have hfun : (fun p => laplacianS2 (evalS2 H) p * evalS2 H p) =
          fun p => (-lam ℓ) * (evalS2 H p * evalS2 H p) := by
        ext p; rw [laplacianS2_harmPoly hH p]; unfold lam; ring
      rw [hfun, integral_const_mul, ← inner_mkL2_mkL2 (evalS2_memLp H) (evalS2_memLp H),
        real_inner_self_eq_norm_sq, evalL2]
    have hrhs : ∀ j : Fin 3,
        ∫ p, rotDeriv j (evalS2 H) p * rotDeriv j (evalS2 H) p ∂sphereMeasure =
          ‖evalL2 (polyRot j H)‖ ^ 2 := by
      intro j
      have hpt : ∀ p, rotDeriv j (evalS2 H) p = evalS2 (polyRot j H) p := fun p =>
        rotDeriv_evalS2 j H p
      simp_rw [hpt]
      rw [← inner_mkL2_mkL2 (evalS2_memLp _) (evalS2_memLp _), real_inner_self_eq_norm_sq, evalL2]
    change ∫ p, laplacianS2 (evalS2 H) p * evalS2 H p ∂sphereMeasure =
        - ∑ j : Fin 3, ∫ p, rotDeriv j (evalS2 H) p * rotDeriv j (evalS2 H) p ∂sphereMeasure at hlap
    simp_rw [hrhs] at hlap
    linarith
  rw [← hsum]
  exact Finset.single_le_sum (f := fun j => ‖evalL2 (polyRot j H)‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)

private noncomputable def dirHarm (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (ℓ : ℕ) (u : L2S2) : L2S2 :=
  mkL2 (dirDeriv (poincareCompactification n P Q) (evalS2 (harmPolyRep ℓ (projH ℓ u))))

private lemma dirHarm_eq_evalL2 (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (ℓ : ℕ) (u : L2S2) :
    dirHarm n P Q ℓ u =
      evalL2 (∑ k : Fin 3, qPoly n P Q k * polyRot k (harmPolyRep ℓ (projH ℓ u))) := by
  unfold dirHarm evalL2
  congr 1
  ext p
  rw [dirDeriv_poincare]
  simp only [evalS2, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => by rw [rotDeriv_evalS2]; rfl

private lemma dirHarm_eq_of_poly (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) {ℓ : ℕ} {H : P3}
    (hH : H ∈ HarmPolySub ℓ) :
    dirHarm n P Q ℓ (evalL2 H) =
      mkL2 (dirDeriv (poincareCompactification n P Q) (evalS2 H)) := by
  unfold dirHarm
  rw [projH_eq_self_of_mem (evalL2_mem_harmSub hH), evalS2_harmPolyRep_eq hH]

private lemma dirHarm_add (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (ℓ : ℕ) (u v : L2S2) :
    dirHarm n P Q ℓ (u + v) = dirHarm n P Q ℓ u + dirHarm n P Q ℓ v := by
  set Hu := harmPolyRep ℓ (projH ℓ u)
  set Hv := harmPolyRep ℓ (projH ℓ v)
  have hHu : Hu ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ u)
  have hHv : Hv ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ v)
  have hadd : evalL2 (Hu + Hv) = projH ℓ (u + v) := by
    rw [map_add, show evalL2 (Hu + Hv) = evalL2Lin (Hu + Hv) from rfl, map_add]
    exact congrArg₂ (· + ·) (evalL2_harmPolyRep ℓ (projH_mem ℓ u)) (evalL2_harmPolyRep ℓ (projH_mem ℓ v))
  have hHuv : Hu + Hv ∈ HarmPolySub ℓ := Submodule.add_mem _ hHu hHv
  have heq : evalS2 (harmPolyRep ℓ (projH ℓ (u + v))) = evalS2 (Hu + Hv) := by
    rw [← hadd]; exact evalS2_harmPolyRep_eq hHuv
  unfold dirHarm
  rw [heq]
  have hfun : dirDeriv (poincareCompactification n P Q) (evalS2 (Hu + Hv)) =
      fun p => dirDeriv (poincareCompactification n P Q) (evalS2 Hu) p +
        dirDeriv (poincareCompactification n P Q) (evalS2 Hv) p := by
    ext p
    simp only [dirDeriv_poincare, rotDeriv_evalS2, map_add, evalS2, mul_add, Finset.sum_add_distrib]
  rw [hfun]
  have hmem : ∀ R : P3, MemLp (dirDeriv (poincareCompactification n P Q) (evalS2 R)) 2 sphereMeasure := fun R => by
    have hEq : dirDeriv (poincareCompactification n P Q) (evalS2 R) =
        evalS2 (∑ k : Fin 3, qPoly n P Q k * polyRot k R) := by
      ext p; rw [dirDeriv_poincare]; simp only [evalS2, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [rotDeriv_evalS2]; rfl
    rw [hEq]; exact evalS2_memLp _
  exact mkL2_add (hmem Hu) (hmem Hv)

private lemma dirHarm_smul (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (ℓ : ℕ) (c : ℝ) (u : L2S2) :
    dirHarm n P Q ℓ (c • u) = c • dirHarm n P Q ℓ u := by
  set Hu := harmPolyRep ℓ (projH ℓ u)
  have hHu : Hu ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ u)
  have hsm : evalL2 (c • Hu) = projH ℓ (c • u) := by
    rw [map_smul, show evalL2 (c • Hu) = evalL2Lin (c • Hu) from rfl, map_smul]
    exact congrArg (c • ·) (evalL2_harmPolyRep ℓ (projH_mem ℓ u))
  have hHcu : c • Hu ∈ HarmPolySub ℓ := Submodule.smul_mem _ c hHu
  have heq : evalS2 (harmPolyRep ℓ (projH ℓ (c • u))) = evalS2 (c • Hu) := by
    rw [← hsm]; exact evalS2_harmPolyRep_eq hHcu
  unfold dirHarm
  rw [heq]
  have hfun : dirDeriv (poincareCompactification n P Q) (evalS2 (c • Hu)) =
      fun p => c * dirDeriv (poincareCompactification n P Q) (evalS2 Hu) p := by
    ext p
    simp only [dirDeriv_poincare, rotDeriv_evalS2, map_smul]
    simp only [evalS2, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun]
  have hmem : MemLp (dirDeriv (poincareCompactification n P Q) (evalS2 Hu)) 2 sphereMeasure := by
    have hEq : dirDeriv (poincareCompactification n P Q) (evalS2 Hu) =
        evalS2 (∑ k : Fin 3, qPoly n P Q k * polyRot k Hu) := by
      ext p; rw [dirDeriv_poincare]; simp only [evalS2, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [rotDeriv_evalS2]; rfl
    rw [hEq]; exact evalS2_memLp _
  exact mkL2_smul c hmem

private lemma norm_sq_sum_le_card_mul_sum {ι : Type*} (s : Finset ι) (f : ι → L2S2) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    simpa using hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma exists_dirHarm_bound (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℕ) (u : L2S2),
      ‖dirHarm n P Q ℓ u‖ ^ 2 ≤ C * (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
  have hM : ∀ k : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : S2, |evalS2 (qPoly n P Q k) p| ≤ M := fun k => by
    obtain ⟨B, hB⟩ := exists_bound_on_S2 (evalS2_continuous (qPoly n P Q k))
    refine ⟨max B 0, le_max_right _ _, fun p => ?_⟩
    have h1 := hB p
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left B 0)
  let M : ℝ := max (Classical.choose (hM 0)) (max (Classical.choose (hM 1)) (Classical.choose (hM 2)))
  have hM_nn : 0 ≤ M :=
    le_trans (Classical.choose_spec (hM 0)).1 (le_max_left _ _)
  have hM_le : ∀ k : Fin 3, ∀ p : S2, |evalS2 (qPoly n P Q k) p| ≤ M := by
    intro k p
    fin_cases k
    · exact ((Classical.choose_spec (hM 0)).2 p).trans (le_max_left _ _)
    · exact ((Classical.choose_spec (hM 1)).2 p).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact ((Classical.choose_spec (hM 2)).2 p).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨9 * M ^ 2, by positivity, fun ℓ u => ?_⟩
  set H := harmPolyRep ℓ (projH ℓ u)
  have hHmem : H ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ u)
  have hHeq : evalL2 H = projH ℓ u := evalL2_harmPolyRep ℓ (projH_mem ℓ u)
  rw [dirHarm_eq_evalL2, show evalL2 (∑ k : Fin 3, qPoly n P Q k * polyRot k H) =
      ∑ k : Fin 3, evalL2 (qPoly n P Q k * polyRot k H) by
        change evalL2Lin _ = _; exact map_sum evalL2Lin _ _]
  have hterm : ∀ k : Fin 3, ‖evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2 ≤ M ^ 2 * lam ℓ * ‖projH ℓ u‖ ^ 2 := by
    intro k
    have hnorm_le : ‖evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2 ≤ M ^ 2 * ‖evalL2 (polyRot k H)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, evalL2, evalL2,
        inner_mkL2_mkL2 (evalS2_memLp _) (evalS2_memLp _),
        inner_mkL2_mkL2 (evalS2_memLp _) (evalS2_memLp _), ← integral_const_mul]
      refine integral_mono ?_ ?_ fun p => ?_
      · exact ((evalS2_continuous _).mul (evalS2_continuous _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (continuous_const.mul ((evalS2_continuous _).mul (evalS2_continuous _))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · have hq := hM_le k p
        have hq2 : evalS2 (qPoly n P Q k) p ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (evalS2 (qPoly n P Q k) p)]) hq
        have hprod : evalS2 (qPoly n P Q k * polyRot k H) p * evalS2 (qPoly n P Q k * polyRot k H) p =
            evalS2 (qPoly n P Q k) p ^ 2 * (evalS2 (polyRot k H) p * evalS2 (polyRot k H) p) := by
          simp [evalS2]; ring
        rw [hprod]
        exact mul_le_mul_of_nonneg_right hq2 (mul_self_nonneg _)
    calc ‖evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2
        ≤ M ^ 2 * ‖evalL2 (polyRot k H)‖ ^ 2 := hnorm_le
      _ ≤ M ^ 2 * (lam ℓ * ‖evalL2 H‖ ^ 2) := mul_le_mul_of_nonneg_left (norm_rotDeriv_harmPoly_le hHmem k) (sq_nonneg M)
      _ = M ^ 2 * lam ℓ * ‖projH ℓ u‖ ^ 2 := by rw [hHeq]; ring
  have hcs3 : ‖∑ k : Fin 3, evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2 ≤
      3 * ∑ k : Fin 3, ‖evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2 := by
    simpa using norm_sq_sum_le_card_mul_sum (Finset.univ : Finset (Fin 3))
      (fun k => evalL2 (qPoly n P Q k * polyRot k H))
  have hsum3 : ∑ k : Fin 3, ‖evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2 ≤
      3 * (M ^ 2 * lam ℓ * ‖projH ℓ u‖ ^ 2) := by
    rw [Fin.sum_univ_three]
    linarith [hterm 0, hterm 1, hterm 2]
  have hlam_le : lam ℓ ≤ 1 + lam ℓ := by linarith
  calc ‖∑ k : Fin 3, evalL2 (qPoly n P Q k * polyRot k H)‖ ^ 2
      ≤ 3 * (3 * (M ^ 2 * lam ℓ * ‖projH ℓ u‖ ^ 2)) := hcs3.trans (by linarith)
    _ = 9 * M ^ 2 * lam ℓ * ‖projH ℓ u‖ ^ 2 := by ring
    _ ≤ 9 * M ^ 2 * (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
        have : 0 ≤ 9 * M ^ 2 * ‖projH ℓ u‖ ^ 2 := by positivity
        nlinarith

/-- Two-sided band property: `projH m (dirHarm n P Q ℓ u) = 0` whenever `m > ℓ + n + 1` or `ℓ > m + n + 1`. -/
private lemma projH_dirHarm_eq_zero_of_band {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) {m ℓ : ℕ}
    (hband : ℓ + (n + 1) < m ∨ m + (n + 1) < ℓ) (u : L2S2) :
    projH m (dirHarm n P Q ℓ u) = 0 := by
  set H := harmPolyRep ℓ (projH ℓ u)
  have hHmem : H ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ u)
  have hrot_mem : ∀ k : Fin 3, polyRot k H ∈ HarmPolySub ℓ := fun k =>
    ⟨polyRot_isHomogeneous hHmem.1 k, by
      show polyLap (polyRot k H) = 0
      rw [polyRot_comm_polyLap, show polyLap H = 0 from hHmem.2, map_zero]⟩
  have hdeg_le : ∀ {R : P3} {d : ℕ}, R.IsHomogeneous d → R.totalDegree ≤ d := fun {R d} hR => by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have h1 := hR (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply] at h1
    simpa [Finsupp.sum] using h1.le
  have horth_range : ∀ {N : ℕ} {v : L2S2}, v ∈ ⨆ j ∈ Finset.range N, harmSub j →
      ∀ {k : ℕ}, N ≤ k → ∀ z ∈ harmSub k, @inner ℝ L2S2 _ v z = 0 := by
    intro N v hv k hk z hz
    let K : Submodule ℝ L2S2 := {
      carrier := {w | @inner ℝ L2S2 _ w z = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [inner_add_left, hx, hy, add_zero]
      smul_mem' := fun c _ hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [inner_smul_left, hx, mul_zero] }
    have hle : (⨆ j ∈ Finset.range N, harmSub j) ≤ K :=
      iSup₂_le fun j hj w hw => harmSub_orthogonal (by simp only [Finset.mem_range] at hj; omega) w hw z hz
    exact hle hv
  rw [dirHarm_eq_evalL2]
  have hself : @inner ℝ L2S2 _ (projH m (evalL2 (∑ k : Fin 3, qPoly n P Q k * polyRot k H)))
      (projH m (evalL2 (∑ k : Fin 3, qPoly n P Q k * polyRot k H))) = 0 := by
    rw [inner_projH_eq m _ (projH_mem m _)]
    rcases hband with hhi | hlo
    · have htot : (∑ k : Fin 3, qPoly n P Q k * polyRot k H).totalDegree ≤ ℓ + (n + 1) := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_qPoly_le hP hQ k
        have h2 := hdeg_le (hrot_mem k).1
        omega
      exact horth_range (evalL2_mem_iSup_harmSub_of_totalDegree_le htot) (by omega) _ (projH_mem m _)
    · set Z := projH m (evalL2 (∑ k : Fin 3, qPoly n P Q k * polyRot k H))
      set Hz := harmPolyRep m Z
      have hHz_mem : Hz ∈ HarmPolySub m := harmPolyRep_mem m (projH_mem m _)
      have hHz_eq : evalL2 Hz = Z := evalL2_harmPolyRep m (projH_mem m _)
      rw [← hHz_eq, show evalL2 (∑ k : Fin 3, qPoly n P Q k * polyRot k H) =
          ∑ k : Fin 3, evalL2 (qPoly n P Q k * polyRot k H) by
            change evalL2Lin _ = _; exact map_sum evalL2Lin _ _, sum_inner]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [evalL2, evalL2, inner_mkL2_mkL2 (evalS2_memLp _) (evalS2_memLp _)]
      have hswap : ∫ p, evalS2 (qPoly n P Q k * polyRot k H) p * evalS2 Hz p ∂sphereMeasure =
          ∫ p, evalS2 (qPoly n P Q k * Hz) p * evalS2 (polyRot k H) p ∂sphereMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp [evalS2]; ring
      rw [hswap, ← inner_mkL2_mkL2 (evalS2_memLp _) (evalS2_memLp _)]
      have htot : (qPoly n P Q k * Hz).totalDegree ≤ m + (n + 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_qPoly_le hP hQ k
        have h2 := hdeg_le hHz_mem.1
        omega
      exact horth_range (evalL2_mem_iSup_harmSub_of_totalDegree_le htot) (by omega)
        (evalL2 (polyRot k H)) ⟨polyRot k H, hrot_mem k, rfl⟩
  exact inner_self_eq_zero.mp hself

/-- Band-summed `m`-th spherical-harmonic mode of `D_X u`. -/
private noncomputable def weakDirMode (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (m : ℕ) (u : L2S2) : L2S2 :=
  ∑ ℓ ∈ Finset.Icc (m - (n + 1)) (m + (n + 1)), projH m (dirHarm n P Q ℓ u)

private lemma weakDirMode_mem (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (m : ℕ) (u : L2S2) :
    weakDirMode n P Q m u ∈ harmSub m :=
  Submodule.sum_mem _ fun _ _ => projH_mem m _

private lemma weakDirMode_add (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (m : ℕ) (u v : L2S2) :
    weakDirMode n P Q m (u + v) = weakDirMode n P Q m u + weakDirMode n P Q m v := by
  simp only [weakDirMode, dirHarm_add, map_add, Finset.sum_add_distrib]

private lemma weakDirMode_smul (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (m : ℕ) (c : ℝ) (u : L2S2) :
    weakDirMode n P Q m (c • u) = c • weakDirMode n P Q m u := by
  simp only [weakDirMode, dirHarm_smul, map_smul, Finset.smul_sum]

private lemma weakDirMode_eq_sum_range {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) (m N : ℕ)
    (hN : m + (n + 1) < N) (u : L2S2) :
    weakDirMode n P Q m u = ∑ ℓ ∈ Finset.range N, projH m (dirHarm n P Q ℓ u) := by
  unfold weakDirMode
  refine Finset.sum_subset (fun ℓ hℓ => Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hℓ; omega))
    (fun ℓ _ hℓ => ?_)
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hℓ
  exact projH_dirHarm_eq_zero_of_band hP hQ (by omega) u

private lemma card_Icc_band (m d : ℕ) : (Finset.Icc (m - d) (m + d)).card ≤ 2 * d + 1 := by
  rw [Nat.card_Icc]; omega

/-- Core Sobolev bound for `weakDirMode`: `InHs s u → Summable ((1 + lam m)^(s-1) ‖weakDirMode m u‖²)`
with explicit uniform `H^s → H^{s-1}` constant! -/
private lemma summable_weakDirMode_bound {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (_hP : P.totalDegree ≤ n) (_hQ : Q.totalDegree ≤ n) (s : ℕ) (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : L2S2, InHs s u →
      Summable (fun m : ℕ => (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2) ∧
      ∑' m : ℕ, (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2 ≤
        K * ∑' ℓ : ℕ, (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_dirHarm_bound n P Q
  let d : ℕ := n + 1
  let B : ℝ := (2 * (d : ℝ) + 1) * C * (2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨(2 * (d : ℝ) + 1) * B, by positivity, fun u hu => ?_⟩
  have hpt : ∀ m : ℕ, (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2 ≤
      B * ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2 := by
    intro m
    have hcard : ((Finset.Icc (m - d) (m + d)).card : ℝ) ≤ 2 * (d : ℝ) + 1 := by
      exact_mod_cast card_Icc_band m d
    have hcs := norm_sq_sum_le_card_mul_sum (Finset.Icc (m - d) (m + d))
      (fun ℓ => projH m (dirHarm n P Q ℓ u))
    have hsum_le : ∑ ℓ ∈ Finset.Icc (m - d) (m + d), ‖projH m (dirHarm n P Q ℓ u)‖ ^ 2 ≤
        C * ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      calc ‖projH m (dirHarm n P Q ℓ u)‖ ^ 2
          ≤ ‖dirHarm n P Q ℓ u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_projH_le m _) 2
        _ ≤ C * (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := hC ℓ u
        _ = C * ((1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) := by ring
    have hshift : ∀ ℓ ∈ Finset.Icc (m - d) (m + d),
        (1 + lam m) ^ (s - 1) * ((1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) ≤
          (2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1) * ((1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2) := by
      intro ℓ hℓ
      have hm_le : m ≤ ℓ + d := by simp only [Finset.mem_Icc] at hℓ; omega
      have h1 := one_add_lam_shift_le d m ℓ hm_le
      have hpow : (1 + lam m) ^ (s - 1) ≤ (2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1) * (1 + lam ℓ) ^ (s - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (one_add_lam_pos m).le h1 (s - 1)
      have hexp : (1 + lam ℓ) ^ (s - 1) * (1 + lam ℓ) = (1 + lam ℓ) ^ s := by
        rw [← pow_succ, Nat.sub_add_cancel hs]
      calc (1 + lam m) ^ (s - 1) * ((1 + lam ℓ) * ‖projH ℓ u‖ ^ 2)
          ≤ ((2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1) * (1 + lam ℓ) ^ (s - 1)) *
              ((1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hpow (mul_nonneg (one_add_lam_pos ℓ).le (sq_nonneg _))
        _ = (2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1) * ((1 + lam ℓ) ^ (s - 1) * (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) := by ring
        _ = (2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1) * ((1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2) := by rw [hexp]
    have hnorm2 : ‖weakDirMode n P Q m u‖ ^ 2 ≤
        (2 * (d : ℝ) + 1) * C * ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
      calc ‖weakDirMode n P Q m u‖ ^ 2
          ≤ ((Finset.Icc (m - d) (m + d)).card : ℝ) *
              ∑ ℓ ∈ Finset.Icc (m - d) (m + d), ‖projH m (dirHarm n P Q ℓ u)‖ ^ 2 := hcs
        _ ≤ (2 * (d : ℝ) + 1) * (C * ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) :=
            mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (2 * (d : ℝ) + 1) * C * ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by ring
    calc (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2
        ≤ (1 + lam m) ^ (s - 1) * ((2 * (d : ℝ) + 1) * C *
            ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm2 (pow_nonneg (one_add_lam_pos m).le _)
      _ = (2 * (d : ℝ) + 1) * C *
            ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam m) ^ (s - 1) * ((1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) := by
            rw [mul_left_comm ((1 + lam m) ^ (s - 1)), Finset.mul_sum]
      _ ≤ (2 * (d : ℝ) + 1) * C *
            ∑ ℓ ∈ Finset.Icc (m - d) (m + d),
              (2 * ((d + 1 : ℝ) ^ 2)) ^ (s - 1) * ((1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) (by positivity)
      _ = B * ∑ ℓ ∈ Finset.Icc (m - d) (m + d), (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2 := by
            rw [← Finset.mul_sum]; simp only [B]; ring
  -- Bound finite partial sums over `m ∈ Finset.range M` by `(2d + 1) * B * ∑' ℓ, ...`:
  have hfin : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2 ≤
        (2 * (d : ℝ) + 1) * B * ∑' ℓ : ℕ, (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2 := by
    intro M
    let f : ℕ → ℝ := fun ℓ => (1 + lam ℓ) ^ s * ‖projH ℓ u‖ ^ 2
    have hf_nn : ∀ ℓ, 0 ≤ f ℓ := fun ℓ => inHs_term_nonneg s ℓ u
    have h1 : ∑ m ∈ Finset.range M, (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2 ≤
        B * ∑ m ∈ Finset.range M, ∑ ℓ ∈ Finset.Icc (m - d) (m + d), f ℓ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => hpt m
    have h2 : ∑ m ∈ Finset.range M, ∑ ℓ ∈ Finset.Icc (m - d) (m + d), f ℓ ≤
        (2 * (d : ℝ) + 1) * ∑ ℓ ∈ Finset.range (M + d), f ℓ := by
      have hsub : ∀ m ∈ Finset.range M,
          ∑ ℓ ∈ Finset.Icc (m - d) (m + d), f ℓ =
            ∑ ℓ ∈ Finset.range (M + d), if ℓ ∈ Finset.Icc (m - d) (m + d) then f ℓ else 0 := by
        intro m hm
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
        intro ℓ hℓ
        simp only [Finset.mem_range, Finset.mem_Icc] at hm hℓ ⊢; omega
      calc ∑ m ∈ Finset.range M, ∑ ℓ ∈ Finset.Icc (m - d) (m + d), f ℓ
          = ∑ m ∈ Finset.range M, ∑ ℓ ∈ Finset.range (M + d),
              if ℓ ∈ Finset.Icc (m - d) (m + d) then f ℓ else 0 := Finset.sum_congr rfl hsub
        _ = ∑ ℓ ∈ Finset.range (M + d), ∑ m ∈ Finset.range M,
              if ℓ ∈ Finset.Icc (m - d) (m + d) then f ℓ else 0 := Finset.sum_comm
        _ ≤ ∑ ℓ ∈ Finset.range (M + d), (2 * (d : ℝ) + 1) * f ℓ := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              have hfilt : (∑ m ∈ Finset.range M, if ℓ ∈ Finset.Icc (m - d) (m + d) then f ℓ else 0) =
                  ((Finset.range M).filter (fun m => ℓ ∈ Finset.Icc (m - d) (m + d))).card * f ℓ := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              rw [hfilt]
              refine mul_le_mul_of_nonneg_right ?_ (hf_nn ℓ)
              have hcard_le : ((Finset.range M).filter (fun m => ℓ ∈ Finset.Icc (m - d) (m + d))).card ≤
                  (Finset.Icc (ℓ - d) (ℓ + d)).card := by
                refine Finset.card_le_card fun m hm => ?_
                simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
              exact_mod_cast hcard_le.trans (card_Icc_band ℓ d)
        _ = (2 * (d : ℝ) + 1) * ∑ ℓ ∈ Finset.range (M + d), f ℓ := (Finset.mul_sum _ _ _).symm
    have h3 : ∑ ℓ ∈ Finset.range (M + d), f ℓ ≤ ∑' ℓ : ℕ, f ℓ :=
      hu.sum_le_tsum (Finset.range (M + d)) (fun ℓ _ => hf_nn ℓ)
    calc ∑ m ∈ Finset.range M, (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2
        ≤ B * ((2 * (d : ℝ) + 1) * ∑' ℓ : ℕ, f ℓ) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hB_nn)
      _ = (2 * (d : ℝ) + 1) * B * ∑' ℓ : ℕ, f ℓ := by ring
  have hsum : Summable (fun m : ℕ => (1 + lam m) ^ (s - 1) * ‖weakDirMode n P Q m u‖ ^ 2) :=
    summable_of_sum_range_le
      (fun m => mul_nonneg (pow_nonneg (one_add_lam_pos m).le _) (sq_nonneg _)) hfin
  refine ⟨hsum, ?_⟩
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hfin)

/-- Weak directional derivative `D_X u = ∑' m, weakDirMode n P Q m u` on `H^1(S²)`. -/
private noncomputable def weakDir (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (u : L2S2) : L2S2 :=
  ∑' m : ℕ, weakDirMode n P Q m u

private lemma projH_weakDir {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) {u : L2S2} (hu : InHs 1 u) (m : ℕ) :
    projH m (weakDir n P Q u) = weakDirMode n P Q m u := by
  obtain ⟨_, _, hbd⟩ := summable_weakDirMode_bound hP hQ 1 le_rfl
  have hsum : Summable (fun k : ℕ => ‖weakDirMode n P Q k u‖ ^ 2) := by
    simpa using (hbd u hu).1
  exact (summable_harm_of_norm_sq (fun k => weakDirMode_mem n P Q k u) hsum).2 m

private lemma weakDir_inHs {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) {s : ℕ} (hs : 1 ≤ s)
    {u : L2S2} (hu : InHs s u) : InHs (s - 1) (weakDir n P Q u) := by
  obtain ⟨_, _, hbd⟩ := summable_weakDirMode_bound hP hQ s hs
  have hu1 : InHs 1 u := inHs_mono hs hu
  refine (hbd u hu).1.congr fun m => ?_
  rw [projH_weakDir hP hQ hu1 m]

private lemma weakDir_add {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) {u v : L2S2} (hu : InHs 1 u) (hv : InHs 1 v) :
    weakDir n P Q (u + v) = weakDir n P Q u + weakDir n P Q v := by
  have huv : InHs 1 (u + v) := by
    refine Summable.of_nonneg_of_le (fun ℓ => inHs_term_nonneg 1 ℓ (u + v)) (fun ℓ => ?_)
      ((hu.mul_left 2).add (hv.mul_left 2))
    rw [map_add]
    have hsq : ‖projH ℓ u + projH ℓ v‖ ^ 2 ≤ 2 * ‖projH ℓ u‖ ^ 2 + 2 * ‖projH ℓ v‖ ^ 2 := by
      have htri := norm_add_le (projH ℓ u) (projH ℓ v)
      nlinarith [sq_nonneg (‖projH ℓ u‖ - ‖projH ℓ v‖), norm_nonneg (projH ℓ u + projH ℓ v)]
    have := mul_le_mul_of_nonneg_left hsq (one_add_lam_pos ℓ).le
    linarith
  refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun m => ?_)
  rw [map_sub, map_add, projH_weakDir hP hQ huv m, projH_weakDir hP hQ hu m,
    projH_weakDir hP hQ hv m, weakDirMode_add, sub_self]

private lemma weakDir_smul {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) (c : ℝ) {u : L2S2} (hu : InHs 1 u) :
    weakDir n P Q (c • u) = c • weakDir n P Q u := by
  have hcu : InHs 1 (c • u) := by
    refine (hu.mul_left (c ^ 2)).congr fun ℓ => ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun m => ?_)
  rw [map_sub, map_smul, projH_weakDir hP hQ hcu m, projH_weakDir hP hQ hu m,
    weakDirMode_smul, sub_self]

private lemma norm_sq_weakDir_le {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : L2S2, InHs 1 u →
      ‖weakDir n P Q u‖ ^ 2 ≤ K * ∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
  obtain ⟨K, hK_nn, hbd⟩ := summable_weakDirMode_bound hP hQ 1 le_rfl
  refine ⟨K, hK_nn, fun u hu => ?_⟩
  rw [← tsum_norm_sq_projH (weakDir n P Q u)]
  have h1 := (hbd u hu).2
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at h1
  simpa only [projH_weakDir hP hQ hu] using h1

private lemma weakDir_of_harm {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) {ℓ : ℕ} (u : L2S2) :
    weakDir n P Q (projH ℓ u) = dirHarm n P Q ℓ u := by
  have h1 : InHs 1 (projH ℓ u) := by
    refine summable_of_ne_finset_zero (s := {ℓ}) fun k hk => ?_
    rw [Finset.mem_singleton] at hk
    rw [projH_projH_eq_zero hk, norm_zero, sq, mul_zero, mul_zero]
  refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun m => ?_)
  rw [map_sub, projH_weakDir hP hQ h1 m, weakDirMode]
  have hmode : ∀ k : ℕ, dirHarm n P Q k (projH ℓ u) = if k = ℓ then dirHarm n P Q ℓ u else 0 := by
    intro k
    by_cases hk : k = ℓ
    · subst hk
      unfold dirHarm
      rw [projH_eq_self_of_mem (projH_mem k u), if_pos rfl]
    · rw [if_neg hk]
      unfold dirHarm
      rw [projH_projH_eq_zero hk]
      have h0 : evalS2 (harmPolyRep k 0) = evalS2 0 := by
        have hz : evalL2 0 = (0 : L2S2) := by
          change mkL2 (evalS2 0) = 0
          have : evalS2 0 = fun _ => (0 : ℝ) := by ext p; simp [evalS2]
          rw [this, mkL2_zero]
        rw [← hz]; exact evalS2_harmPolyRep_eq (Submodule.zero_mem (HarmPolySub k))
      rw [h0]
      have hfun : dirDeriv (poincareCompactification n P Q) (evalS2 0) = fun _ => 0 := by
        ext p; simp [dirDeriv_poincare, rotDeriv_evalS2, evalS2]
      rw [hfun, mkL2_zero]
  simp_rw [hmode]
  by_cases hmem : ℓ ∈ Finset.Icc (m - (n + 1)) (m + (n + 1))
  · rw [Finset.sum_eq_single ℓ]
    · simp
    · intro k _ hkl; simp [hkl]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero (fun k hk => by
      have hkl : k ≠ ℓ := fun h => hmem (h ▸ hk)
      simp [hkl])]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
    rw [projH_dirHarm_eq_zero_of_band hP hQ (by omega) u, sub_self]

/-- Exact weak-form identity `⟨u, L_X^* φ⟩ = ⟨weakDir u + weakLap u, φ⟩` for all `u ∈ H²(S²)` and smooth `φ`. -/
private lemma inner_adjOp_eq_weakOp {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n)
    {u : L2S2} (hu : InHs 2 u) {φ : S2 → ℝ} (hφ : IsSmoothOnS2 φ) :
    @inner ℝ L2S2 _ u (mkL2 (adjOp (poincareCompactification n P Q) φ)) =
      @inner ℝ L2S2 _ (weakDir n P Q u + weakLap u) (mkL2 φ) := by
  set X := poincareCompactification n P Q
  have hu1 : InHs 1 u := inHs_mono (by omega) hu
  let uN : ℕ → L2S2 := fun N => ∑ ℓ ∈ Finset.range N, projH ℓ u
  have huN_inHs1 : ∀ N, InHs 1 (uN N) := fun N => by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
    have h0 : projH k (uN N) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun ℓ hℓ => projH_projH_eq_zero (fun h => by subst h; exact hk hℓ) u
    rw [h0, norm_zero, sq, mul_zero, mul_zero]
  have hN_eq : ∀ N : ℕ,
      @inner ℝ L2S2 _ (uN N) (mkL2 (adjOp X φ)) =
        @inner ℝ L2S2 _ (weakDir n P Q (uN N) + ∑ ℓ ∈ Finset.range N, (-lam ℓ) • projH ℓ u) (mkL2 φ) := by
    intro N
    have hdir_uN : weakDir n P Q (uN N) = ∑ ℓ ∈ Finset.range N, dirHarm n P Q ℓ u := by
      induction N with
      | zero =>
        simp only [uN, Finset.range_zero, Finset.sum_empty]
        have h0 : weakDir n P Q (0 : L2S2) = 0 := by
          have := weakDir_smul hP hQ 0 (inHs_mono (by omega) hu)
          simpa using this
        exact h0
      | succ k ih =>
        have hsplit : uN (k + 1) = uN k + projH k u := by
          simp only [uN, Finset.sum_range_succ]
        have hk1 : InHs 1 (projH k u) := by
          refine summable_of_ne_finset_zero (s := {k}) fun j hj => ?_
          rw [Finset.mem_singleton] at hj
          rw [projH_projH_eq_zero hj, norm_zero, sq, mul_zero, mul_zero]
        rw [hsplit, weakDir_add hP hQ (huN_inHs1 k) hk1, ih, weakDir_of_harm hP hQ u, Finset.sum_range_succ]
    rw [hdir_uN, ← Finset.sum_add_distrib, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    set H := harmPolyRep ℓ (projH ℓ u)
    have hHmem : H ∈ HarmPolySub ℓ := harmPolyRep_mem ℓ (projH_mem ℓ u)
    have hHeq : evalL2 H = projH ℓ u := evalL2_harmPolyRep ℓ (projH_mem ℓ u)
    have hdir_H : dirHarm n P Q ℓ u = mkL2 (dirDeriv X (evalS2 H)) := by
      unfold dirHarm; rfl
    have hlap_H : (-lam ℓ) • projH ℓ u = mkL2 (laplacianS2 (evalS2 H)) := by
      rw [← hHeq, mkL2_laplacianS2_harmPoly hHmem]
    have hdir_mem : MemLp (dirDeriv X (evalS2 H)) 2 sphereMeasure := by
      have hEq : dirDeriv X (evalS2 H) = evalS2 (∑ k : Fin 3, qPoly n P Q k * polyRot k H) := by
        ext p; rw [dirDeriv_poincare]; simp only [evalS2, map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [rotDeriv_evalS2]; rfl
      rw [hEq]; exact evalS2_memLp _
    have hlap_mem : MemLp (laplacianS2 (evalS2 H)) 2 sphereMeasure :=
      memLp_of_continuous (continuous_of_contDiffOn_radialExt (laplacianS2_isSmoothOnS2 (poly_isSmoothOnS2 H)))
    rw [hdir_H, hlap_H, ← mkL2_add hdir_mem hlap_mem, ← hHeq, evalL2,
      inner_mkL2_mkL2 (evalS2_memLp H) (memLp_of_continuous (continuous_of_contDiffOn_radialExt (adjOp_poincare_isSmoothOnS2 n P Q hφ)))]
    change ∫ p, evalS2 H p * adjOp X φ p ∂sphereMeasure =
        @inner ℝ L2S2 _ (mkL2 (dirDeriv X (evalS2 H) + laplacianS2 (evalS2 H))) (mkL2 φ)
    rw [inner_mkL2_mkL2 (hdir_mem.add hlap_mem) (memLp_of_continuous (continuous_of_contDiffOn_radialExt hφ))]
    exact (integral_op_poincare_eq_adj n P Q (poly_isSmoothOnS2 H) hφ).symm
  -- Pass to the limit `N → ∞`:
  have ht_lhs : Filter.Tendsto (fun N => @inner ℝ L2S2 _ (uN N) (mkL2 (adjOp X φ))) Filter.atTop
      (𝓝 (@inner ℝ L2S2 _ u (mkL2 (adjOp X φ)))) :=
    (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp (tendsto_sum_projH u)
  have ht_lap : Filter.Tendsto (fun N => ∑ ℓ ∈ Finset.range N, (-lam ℓ) • projH ℓ u) Filter.atTop
      (𝓝 (weakLap u)) :=
    (summable_weakLap_of_inHs2 hu).1.hasSum.tendsto_sum_nat
  have ht_dir : Filter.Tendsto (fun N => weakDir n P Q (uN N)) Filter.atTop (𝓝 (weakDir n P Q u)) := by
    obtain ⟨K, hK_nn, hK⟩ := norm_sq_weakDir_le hP hQ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Filter.Tendsto
        (fun N => (∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) -
          ∑ ℓ ∈ Finset.range N, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      have h1 := (inHs_one_summable hu1).hasSum.tendsto_sum_nat
      have h2 := (tendsto_const_nhds (x := ∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2)).sub h1
      rwa [sub_self] at h2
    have hKpos : 0 < K + 1 := by linarith
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail (ε ^ 2 / (K + 1)) (div_pos (sq_pos_of_pos hε) hKpos)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hdiff_inHs1 : InHs 1 (u - uN N) := by
      refine Summable.of_nonneg_of_le (fun ℓ => inHs_term_nonneg 1 ℓ (u - uN N)) (fun ℓ => ?_) hu1
      by_cases hℓ : ℓ < N
      · have hproj0 : projH ℓ (u - uN N) = 0 := by
          rw [map_sub, map_sum, Finset.sum_eq_single ℓ]
          · rw [projH_eq_self_of_mem (projH_mem ℓ u), sub_self]
          · intro j _ hjl; exact projH_projH_eq_zero hjl.symm u
          · intro h; exact absurd (Finset.mem_range.mpr hℓ) h
        rw [hproj0, norm_zero, sq, mul_zero, mul_zero]; exact inHs_term_nonneg 1 ℓ u
      · have hproj_u : projH ℓ (u - uN N) = projH ℓ u := by
          rw [map_sub, map_sum, Finset.sum_eq_zero (fun j hj => projH_projH_eq_zero (by simp only [Finset.mem_range] at hj; omega) u), sub_zero]
        rw [hproj_u]
    have hsub_eq : weakDir n P Q u - weakDir n P Q (uN N) = weakDir n P Q (u - uN N) := by
      have h1 := weakDir_add hP hQ (huN_inHs1 N) hdiff_inHs1
      rw [add_sub_cancel] at h1
      exact (eq_sub_of_add_eq' h1.symm).symm
    rw [hsub_eq]
    have hnorm2 := hK (u - uN N) hdiff_inHs1
    have htsum_eq : ∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ (u - uN N)‖ ^ 2 =
        (∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) -
          ∑ ℓ ∈ Finset.range N, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
      have hproj_ite : ∀ ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ (u - uN N)‖ ^ 2 =
          if ℓ ∈ Finset.range N then 0 else (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
        intro ℓ
        by_cases hℓ : ℓ ∈ Finset.range N
        · rw [if_pos hℓ]
          have hproj0 : projH ℓ (u - uN N) = 0 := by
            rw [map_sub, map_sum, Finset.sum_eq_single ℓ]
            · rw [projH_eq_self_of_mem (projH_mem ℓ u), sub_self]
            · intro j _ hjl; exact projH_projH_eq_zero hjl.symm u
            · intro h; exact absurd hℓ h
          rw [hproj0, norm_zero, sq, mul_zero, mul_zero]
        · rw [if_neg hℓ]
          have hproj_u : projH ℓ (u - uN N) = projH ℓ u := by
            rw [map_sub, map_sum, Finset.sum_eq_zero (fun j hj => projH_projH_eq_zero (fun h => by subst h; exact hℓ hj) u), sub_zero]
          rw [hproj_u]
      have hsum_in : Summable (fun ℓ : ℕ => if ℓ ∈ Finset.range N then (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun ℓ hℓ => if_neg hℓ
      have hsum_out : Summable (fun ℓ : ℕ => if ℓ ∈ Finset.range N then 0 else (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) := by
        simpa only [hproj_ite] using inHs_one_summable hdiff_inHs1
      have hadd := hsum_in.tsum_add hsum_out
      have hpt : (fun ℓ : ℕ => (if ℓ ∈ Finset.range N then (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 else 0) +
          (if ℓ ∈ Finset.range N then 0 else (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2)) =
          fun ℓ : ℕ => (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by ext ℓ; split_ifs <;> ring
      have htsum_in : (∑' ℓ : ℕ, if ℓ ∈ Finset.range N then (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 else 0) =
          ∑ ℓ ∈ Finset.range N, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
        rw [tsum_eq_sum (s := Finset.range N) fun ℓ hℓ => if_neg hℓ]
        exact Finset.sum_congr rfl fun ℓ hℓ => if_pos hℓ
      rw [hpt, htsum_in] at hadd
      simp_rw [hproj_ite]
      linarith
    have hbd := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_lt] at hbd
    have hsq_lt : ‖weakDir n P Q (u - uN N)‖ ^ 2 < ε ^ 2 := by
      rw [htsum_eq] at hnorm2
      have hnonneg : 0 ≤ (∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) -
          ∑ ℓ ∈ Finset.range N, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2 := by
        rw [← htsum_eq]; exact tsum_nonneg fun ℓ => mul_nonneg (one_add_lam_pos ℓ).le (sq_nonneg _)
      calc ‖weakDir n P Q (u - uN N)‖ ^ 2
          ≤ K * ((∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) -
              ∑ ℓ ∈ Finset.range N, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) := hnorm2
        _ ≤ (K + 1) * ((∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) -
              ∑ ℓ ∈ Finset.range N, (1 + lam ℓ) * ‖projH ℓ u‖ ^ 2) := by nlinarith
        _ < (K + 1) * (ε ^ 2 / (K + 1)) := mul_lt_mul_of_pos_left hbd.2 hKpos
        _ = ε ^ 2 := mul_div_cancel₀ _ hKpos.ne'
    nlinarith [norm_nonneg (weakDir n P Q (u - uN N))]
  have ht_rhs : Filter.Tendsto
      (fun N => @inner ℝ L2S2 _ (weakDir n P Q (uN N) + ∑ ℓ ∈ Finset.range N, (-lam ℓ) • projH ℓ u) (mkL2 φ))
      Filter.atTop (𝓝 (@inner ℝ L2S2 _ (weakDir n P Q u + weakLap u) (mkL2 φ))) :=
    (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp (ht_dir.add ht_lap)
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun N => (hN_eq N).symm)

private lemma mem_kerOp_iff {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) (u : L2S2) :
    u ∈ kerOp (poincareCompactification n P Q) ↔
      InHs 2 u ∧ weakDir n P Q u + weakLap u = 0 := by
  constructor
  · rintro ⟨hu_dom, hadj⟩
    have hu2 : InHs 2 u := (mem_H2Dom_iff u).mp hu_dom
    refine ⟨hu2, eq_zero_of_inner_smooth_eq_zero fun φ hφ => ?_⟩
    rw [← inner_adjOp_eq_weakOp hP hQ hu2 hφ]
    exact hadj φ hφ
  · rintro ⟨hu2, h0⟩
    refine ⟨(mem_H2Dom_iff u).mpr hu2, fun φ hφ => ?_⟩
    rw [inner_adjOp_eq_weakOp hP hQ hu2 hφ, h0, inner_zero_left]

private lemma mem_rangeOp_iff {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) (f : L2S2) :
    f ∈ rangeOp (poincareCompactification n P Q) ↔
      ∃ u : L2S2, InHs 2 u ∧ weakDir n P Q u + weakLap u = f := by
  constructor
  · rintro ⟨u, hu_dom, h⟩
    have hu2 : InHs 2 u := (mem_H2Dom_iff u).mp hu_dom
    refine ⟨u, hu2, sub_eq_zero.mp (eq_zero_of_inner_smooth_eq_zero fun φ hφ => ?_)⟩
    rw [inner_sub_left, ← inner_adjOp_eq_weakOp hP hQ hu2 hφ, h φ hφ, sub_self]
  · rintro ⟨u, hu2, rfl⟩
    exact ⟨u, (mem_H2Dom_iff u).mpr hu2, fun φ hφ => inner_adjOp_eq_weakOp hP hQ hu2 hφ⟩

/-! ### Part 4: Resolvent `(I - Δ)⁻¹`, compact operator `K`, Neumann series, and Fredholm Index 0 -/

private noncomputable def resFun (v : L2S2) : L2S2 :=
  ∑' ℓ : ℕ, (1 + lam ℓ)⁻¹ • projH ℓ v

private lemma summable_resFun (v : L2S2) :
    Summable (fun ℓ : ℕ => (1 + lam ℓ)⁻¹ • projH ℓ v) ∧
      ∀ ℓ : ℕ, projH ℓ (resFun v) = (1 + lam ℓ)⁻¹ • projH ℓ v := by
  have ha : ∀ ℓ : ℕ, (1 + lam ℓ)⁻¹ • projH ℓ v ∈ harmSub ℓ := fun ℓ =>
    Submodule.smul_mem _ _ (projH_mem ℓ v)
  have hsum : Summable (fun ℓ : ℕ => ‖(1 + lam ℓ)⁻¹ • projH ℓ v‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ℓ => ?_) (summable_norm_sq_projH v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (one_add_lam_pos ℓ)), mul_pow]
    have hinv : (1 + lam ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_add_lam_ge_one ℓ)
    have hsq : ((1 + lam ℓ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr (one_add_lam_pos ℓ)]
    nlinarith [sq_nonneg ‖projH ℓ v‖]
  exact summable_harm_of_norm_sq ha hsum

private lemma resFun_inHs2 (v : L2S2) : InHs 2 (resFun v) := by
  have hproj := (summable_resFun v).2
  refine (summable_norm_sq_projH v).congr fun ℓ => ?_
  rw [hproj ℓ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (one_add_lam_pos ℓ)), mul_pow]
  have hpos := (one_add_lam_pos ℓ).ne'
  field_simp [hpos]

private lemma weakLap_resFun (v : L2S2) : weakLap (resFun v) = resFun v - v := by
  refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun ℓ => ?_)
  rw [map_sub, map_sub, (summable_weakLap_of_inHs2 (resFun_inHs2 v)).2 ℓ, (summable_resFun v).2 ℓ,
    smul_smul]
  have hpos := (one_add_lam_pos ℓ).ne'
  have hcoeff : (-lam ℓ) * (1 + lam ℓ)⁻¹ = (1 + lam ℓ)⁻¹ - 1 := by field_simp [hpos]; ring
  rw [hcoeff, sub_smul, one_smul, sub_self]

private lemma resFun_of_inHs2 {u : L2S2} (hu : InHs 2 u) : resFun (u - weakLap u) = u := by
  refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun ℓ => ?_)
  rw [map_sub, (summable_resFun _).2 ℓ, map_sub, (summable_weakLap_of_inHs2 hu).2 ℓ,
    neg_smul, sub_neg_eq_add]
  have hcomb : projH ℓ u + lam ℓ • projH ℓ u = (1 + lam ℓ) • projH ℓ u := by
    rw [add_smul, one_smul]
  rw [hcomb, smul_smul, inv_mul_cancel₀ (one_add_lam_pos ℓ).ne', one_smul, sub_self]

private lemma norm_resFun_le (v : L2S2) : ‖resFun v‖ ≤ ‖v‖ := by
  have hsq : ‖resFun v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← tsum_norm_sq_projH (resFun v), ← tsum_norm_sq_projH v]
    refine (summable_norm_sq_projH (resFun v)).tsum_le_tsum (fun ℓ => ?_) (summable_norm_sq_projH v)
    rw [(summable_resFun v).2 ℓ, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (one_add_lam_pos ℓ)), mul_pow]
    have hinv : (1 + lam ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_add_lam_ge_one ℓ)
    have hsq1 : ((1 + lam ℓ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr (one_add_lam_pos ℓ)]
    calc ((1 + lam ℓ)⁻¹) ^ 2 * ‖projH ℓ v‖ ^ 2
        ≤ 1 * ‖projH ℓ v‖ ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      _ = ‖projH ℓ v‖ ^ 2 := one_mul _
  nlinarith [norm_nonneg (resFun v), norm_nonneg v]

private noncomputable def resOp : L2S2 →L[ℝ] L2S2 :=
  LinearMap.mkContinuous
    { toFun := resFun
      map_add' := fun u v => sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun ℓ => by
        rw [map_sub, map_add, (summable_resFun _).2 ℓ, (summable_resFun u).2 ℓ,
          (summable_resFun v).2 ℓ, map_add, smul_add, sub_self])
      map_smul' := fun c u => sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun ℓ => by
        rw [map_sub, map_smul, (summable_resFun _).2 ℓ, (summable_resFun u).2 ℓ,
          map_smul, smul_comm]
        simp only [RingHom.id_apply, sub_self]) }
    1 (fun v => by simpa using norm_resFun_le v)

private noncomputable def projFin (N : ℕ) : L2S2 →L[ℝ] L2S2 :=
  ∑ ℓ ∈ Finset.range N, projH ℓ

private lemma projH_sub_projFin (N ℓ : ℕ) (v : L2S2) :
    projH ℓ (v - projFin N v) = if ℓ < N then 0 else projH ℓ v := by
  rw [map_sub, projFin, FunLike.coe_sum, Finset.sum_apply, map_sum]
  by_cases hℓ : ℓ < N
  · rw [if_pos hℓ, Finset.sum_eq_single ℓ]
    · rw [projH_eq_self_of_mem (projH_mem ℓ v), sub_self]
    · intro k _ hkl; exact projH_projH_eq_zero hkl.symm v
    · intro h; exact absurd (Finset.mem_range.mpr hℓ) h
  · rw [if_neg hℓ, Finset.sum_eq_zero (fun k hk =>
      projH_projH_eq_zero (by simp only [Finset.mem_range] at hk; omega) v), sub_zero]

private lemma finiteDimensional_range_projFin (N : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (projFin N).toLinearMap) := by
  have hle : LinearMap.range (projFin N).toLinearMap ≤ ⨆ ℓ ∈ Finset.range N, harmSub ℓ := by
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, projFin, FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun ℓ hℓ => mem_biSup_harmSub hℓ (projH_mem ℓ v)
  have hfd_sup : ∀ M : ℕ, FiniteDimensional ℝ (⨆ ℓ ∈ Finset.range M, harmSub ℓ : Submodule ℝ L2S2) := by
    intro M
    induction M with
    | zero =>
      have hbot : (⨆ ℓ ∈ Finset.range 0, harmSub ℓ : Submodule ℝ L2S2) = ⊥ := by simp
      rw [hbot]; infer_instance
    | succ k ih =>
      have hsplit : (⨆ ℓ ∈ Finset.range (k + 1), harmSub ℓ : Submodule ℝ L2S2) =
          (⨆ ℓ ∈ Finset.range k, harmSub ℓ) ⊔ harmSub k := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun ℓ hℓ => ?_
          rw [Finset.mem_range] at hℓ
          rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
          · exact le_trans (le_iSup₂_of_le ℓ (Finset.mem_range.mpr hlt) le_rfl) le_sup_left
          · exact le_sup_right
        · refine sup_le ?_ (le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_self k)) le_rfl)
          exact iSup₂_le fun ℓ hℓ =>
            le_iSup₂_of_le ℓ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hℓ))) le_rfl
      rw [hsplit]
      have : FiniteDimensional ℝ (harmSub k) := (finiteDimensional_harmSub k).1
      exact Submodule.finiteDimensional_sup _ _
  have : FiniteDimensional ℝ (⨆ ℓ ∈ Finset.range N, harmSub ℓ : Submodule ℝ L2S2) := hfd_sup N
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Compact operator `K_op = (D_X + I)(I - Δ)⁻¹ : L²(S²) →L[ℝ] L²(S²)`. -/
private noncomputable def K_op {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) : L2S2 →L[ℝ] L2S2 := by
  let K_lin : L2S2 →ₗ[ℝ] L2S2 := {
    toFun := fun v => weakDir n P Q (resFun v) + resFun v
    map_add' := fun u v => by
      have hres : resFun (u + v) = resFun u + resFun v := resOp.map_add u v
      rw [hres, weakDir_add hP hQ (inHs_mono (by omega) (resFun_inHs2 u))
        (inHs_mono (by omega) (resFun_inHs2 v))]
      abel
    map_smul' := fun c u => by
      have hres : resFun (c • u) = c • resFun u := resOp.map_smul c u
      rw [hres, weakDir_smul hP hQ c (inHs_mono (by omega) (resFun_inHs2 u)), smul_add]; rfl }
  have hbd : ∃ C : ℝ, ∀ v : L2S2, ‖K_lin v‖ ≤ C * ‖v‖ := by
    obtain ⟨C0, hC0_nn, hC0⟩ := norm_sq_weakDir_le hP hQ
    refine ⟨Real.sqrt C0 + 1, fun v => ?_⟩
    have hdir2 : ‖weakDir n P Q (resFun v)‖ ^ 2 ≤ C0 * ‖v‖ ^ 2 := by
      have h1 := hC0 (resFun v) (inHs_mono (by omega) (resFun_inHs2 v))
      have hts : ∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ (resFun v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← tsum_norm_sq_projH v]
        refine (inHs_one_summable (inHs_mono (s₁ := 1) (by omega) (resFun_inHs2 v))).tsum_le_tsum
          (fun ℓ => ?_) (summable_norm_sq_projH v)
        rw [(summable_resFun v).2 ℓ, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (one_add_lam_pos ℓ)), mul_pow]
        have hinv : (1 + lam ℓ) * ((1 + lam ℓ)⁻¹) ^ 2 = (1 + lam ℓ)⁻¹ := by
          field_simp [(one_add_lam_pos ℓ).ne']
        have hle : (1 + lam ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_add_lam_ge_one ℓ)
        calc (1 + lam ℓ) * (((1 + lam ℓ)⁻¹) ^ 2 * ‖projH ℓ v‖ ^ 2)
            = (1 + lam ℓ)⁻¹ * ‖projH ℓ v‖ ^ 2 := by rw [← mul_assoc, hinv]
          _ ≤ 1 * ‖projH ℓ v‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = ‖projH ℓ v‖ ^ 2 := one_mul _
      exact h1.trans (mul_le_mul_of_nonneg_left hts hC0_nn)
    have hdir : ‖weakDir n P Q (resFun v)‖ ≤ Real.sqrt C0 * ‖v‖ := by
      have hsq : ‖weakDir n P Q (resFun v)‖ ^ 2 ≤ (Real.sqrt C0 * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC0_nn]; exact hdir2
      nlinarith [norm_nonneg (weakDir n P Q (resFun v)), mul_nonneg (Real.sqrt_nonneg C0) (norm_nonneg v)]
    calc ‖weakDir n P Q (resFun v) + resFun v‖
        ≤ ‖weakDir n P Q (resFun v)‖ + ‖resFun v‖ := norm_add_le _ _
      _ ≤ Real.sqrt C0 * ‖v‖ + ‖v‖ := add_le_add hdir (norm_resFun_le v)
      _ = (Real.sqrt C0 + 1) * ‖v‖ := by ring
  exact LinearMap.mkContinuous K_lin (Classical.choose hbd) (Classical.choose_spec hbd)

private lemma K_op_apply {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) (v : L2S2) :
    K_op hP hQ v = weakDir n P Q (resFun v) + resFun v := rfl

private lemma exists_finiteRank_approx {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) :
    ∃ N : ℕ, ‖K_op hP hQ - (K_op hP hQ).comp (projFin N)‖ ≤ 1 / 2 := by
  obtain ⟨C0, hC0_nn, hC0⟩ := norm_sq_weakDir_le hP hQ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Real.sqrt C0 + 1))
  refine ⟨N, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_⟩
  set w := v - projFin N v
  have hEq : (K_op hP hQ - (K_op hP hQ).comp (projFin N)) v = weakDir n P Q (resFun w) + resFun w := by
    change K_op hP hQ v - K_op hP hQ (projFin N v) = _
    rw [← map_sub, K_op_apply]
  rw [hEq]
  have hw_le : ‖w‖ ≤ ‖v‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← tsum_norm_sq_projH w, ← tsum_norm_sq_projH v]
      refine (summable_norm_sq_projH w).tsum_le_tsum (fun ℓ => ?_) (summable_norm_sq_projH v)
      rw [projH_sub_projFin N ℓ v]
      split_ifs
      · simp
      · exact le_rfl
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hlam_inv_le : ∀ ℓ : ℕ, N ≤ ℓ → (1 + lam ℓ)⁻¹ ≤ (1 + lam N)⁻¹ := fun ℓ hℓ =>
    inv_anti₀ (one_add_lam_pos N) (one_add_lam_mono hℓ)
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) < 2 * (Real.sqrt C0 + 1) := by positivity
    linarith
  have h1N : (N : ℝ) ≤ Real.sqrt (1 + lam N) := by
    have hsq : (N : ℝ) ^ 2 ≤ 1 + lam N := by
      unfold lam; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) N)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrtN_pos : 0 < Real.sqrt (1 + lam N) := Real.sqrt_pos.mpr (one_add_lam_pos N)
  have hdir2 : ‖weakDir n P Q (resFun w)‖ ^ 2 ≤ C0 * (1 + lam N)⁻¹ * ‖v‖ ^ 2 := by
    have h1 := hC0 (resFun w) (inHs_mono (by omega) (resFun_inHs2 w))
    have hts : ∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ (resFun w)‖ ^ 2 ≤ (1 + lam N)⁻¹ * ‖v‖ ^ 2 := by
      rw [← tsum_norm_sq_projH v, ← tsum_mul_left]
      refine (inHs_one_summable (inHs_mono (s₁ := 1) (by omega) (resFun_inHs2 w))).tsum_le_tsum (fun ℓ => ?_)
        ((summable_norm_sq_projH v).mul_left _)
      rw [(summable_resFun w).2 ℓ, projH_sub_projFin N ℓ v]
      split_ifs with hℓ
      · simp; exact mul_nonneg (inv_nonneg.mpr (one_add_lam_pos N).le) (sq_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (one_add_lam_pos ℓ)), mul_pow]
        have hinv : (1 + lam ℓ) * ((1 + lam ℓ)⁻¹) ^ 2 = (1 + lam ℓ)⁻¹ := by
          field_simp [(one_add_lam_pos ℓ).ne']
        have hle := hlam_inv_le ℓ (Nat.le_of_not_lt hℓ)
        calc (1 + lam ℓ) * (((1 + lam ℓ)⁻¹) ^ 2 * ‖projH ℓ v‖ ^ 2)
            = (1 + lam ℓ)⁻¹ * ‖projH ℓ v‖ ^ 2 := by rw [← mul_assoc, hinv]
          _ ≤ (1 + lam N)⁻¹ * ‖projH ℓ v‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    calc ‖weakDir n P Q (resFun w)‖ ^ 2
        ≤ C0 * ∑' ℓ : ℕ, (1 + lam ℓ) * ‖projH ℓ (resFun w)‖ ^ 2 := h1
      _ ≤ C0 * ((1 + lam N)⁻¹ * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hts hC0_nn
      _ = C0 * (1 + lam N)⁻¹ * ‖v‖ ^ 2 := by ring
  have hres2 : ‖resFun w‖ ^ 2 ≤ (1 + lam N)⁻¹ * ‖v‖ ^ 2 := by
    rw [← tsum_norm_sq_projH (resFun w), ← tsum_norm_sq_projH v, ← tsum_mul_left]
    refine (summable_norm_sq_projH (resFun w)).tsum_le_tsum (fun ℓ => ?_)
      ((summable_norm_sq_projH v).mul_left _)
    rw [(summable_resFun w).2 ℓ, projH_sub_projFin N ℓ v]
    split_ifs with hℓ
    · simp; exact mul_nonneg (inv_nonneg.mpr (one_add_lam_pos N).le) (sq_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (one_add_lam_pos ℓ)), mul_pow]
      have hinv1 : (1 + lam ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_add_lam_ge_one ℓ)
      have hinvN := hlam_inv_le ℓ (Nat.le_of_not_lt hℓ)
      have hsq_le : ((1 + lam ℓ)⁻¹) ^ 2 ≤ (1 + lam N)⁻¹ := by
        nlinarith [inv_pos.mpr (one_add_lam_pos ℓ)]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hdir : ‖weakDir n P Q (resFun w)‖ ≤ Real.sqrt C0 * (Real.sqrt (1 + lam N))⁻¹ * ‖v‖ := by
    have hsq : ‖weakDir n P Q (resFun w)‖ ^ 2 ≤ (Real.sqrt C0 * (Real.sqrt (1 + lam N))⁻¹ * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC0_nn, inv_pow, Real.sq_sqrt (one_add_lam_pos N).le]
      exact hdir2
    nlinarith [norm_nonneg (weakDir n P Q (resFun w)),
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg C0) (inv_nonneg.mpr hsqrtN_pos.le)) (norm_nonneg v)]
  have hres : ‖resFun w‖ ≤ (Real.sqrt (1 + lam N))⁻¹ * ‖v‖ := by
    have hsq : ‖resFun w‖ ^ 2 ≤ ((Real.sqrt (1 + lam N))⁻¹ * ‖v‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (one_add_lam_pos N).le]
      exact hres2
    nlinarith [norm_nonneg (resFun w), mul_nonneg (inv_nonneg.mpr hsqrtN_pos.le) (norm_nonneg v)]
  have hcoeff : (Real.sqrt C0 + 1) * (Real.sqrt (1 + lam N))⁻¹ ≤ 1 / 2 := by
    have hinv_le : (Real.sqrt (1 + lam N))⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos h1N
    calc (Real.sqrt C0 + 1) * (Real.sqrt (1 + lam N))⁻¹
        ≤ (Real.sqrt C0 + 1) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_inv_le_iff₀ hN_pos]; linarith
  calc ‖weakDir n P Q (resFun w) + resFun w‖
      ≤ ‖weakDir n P Q (resFun w)‖ + ‖resFun w‖ := norm_add_le _ _
    _ ≤ Real.sqrt C0 * (Real.sqrt (1 + lam N))⁻¹ * ‖v‖ + (Real.sqrt (1 + lam N))⁻¹ * ‖v‖ :=
        add_le_add hdir hres
    _ = ((Real.sqrt C0 + 1) * (Real.sqrt (1 + lam N))⁻¹) * ‖v‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)

/-- Neumann series inverse of `I - S` when `‖S‖ ≤ 1 / 2`. -/
private lemma exists_inv_one_sub {S : L2S2 →L[ℝ] L2S2} (hS : ‖S‖ ≤ 1 / 2) :
    ∃ Q : L2S2 →L[ℝ] L2S2,
      (1 - S) * Q = 1 ∧ Q * (1 - S) = 1 := by
  have hpow : ∀ m : ℕ, ‖S ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc ‖S ^ k * S‖ ≤ ‖S ^ k‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := mul_le_mul ih hS (norm_nonneg S) (by positivity)
  have hsum : Summable (fun m : ℕ => S ^ m) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) hpow
  let Q : L2S2 →L[ℝ] L2S2 := ∑' m : ℕ, S ^ m
  have hleft : S * Q = Q - 1 := by
    have h1 : HasSum (fun m : ℕ => S * S ^ m) (S * Q) :=
      hsum.hasSum.mul_left S
    have h2 : HasSum (fun m : ℕ => S ^ (m + 1)) (Q - 1) := by
      have h0 := hsum.tsum_eq_zero_add
      rw [pow_zero] at h0
      have hs : Summable (fun m : ℕ => S ^ (m + 1)) := (summable_nat_add_iff 1).mpr hsum
      have heq : ∑' m : ℕ, S ^ (m + 1) = Q - 1 := eq_sub_of_add_eq' h0.symm
      rw [← heq]
      exact hs.hasSum
    have hpt : (fun m : ℕ => S * S ^ m) = fun m : ℕ => S ^ (m + 1) := by
      funext m; exact (pow_succ' S m).symm
    rw [hpt] at h1
    exact h1.unique h2
  have hright : Q * S = Q - 1 := by
    have h1 : HasSum (fun m : ℕ => S ^ m * S) (Q * S) :=
      hsum.hasSum.mul_right S
    have h2 : HasSum (fun m : ℕ => S ^ (m + 1)) (Q - 1) := by
      have h0 := hsum.tsum_eq_zero_add
      rw [pow_zero] at h0
      have hs : Summable (fun m : ℕ => S ^ (m + 1)) := (summable_nat_add_iff 1).mpr hsum
      have heq : ∑' m : ℕ, S ^ (m + 1) = Q - 1 := eq_sub_of_add_eq' h0.symm
      rw [← heq]
      exact hs.hasSum
    have hpt : (fun m : ℕ => S ^ m * S) = fun m : ℕ => S ^ (m + 1) := by
      funext m; exact (pow_succ S m).symm
    rw [hpt] at h1
    exact h1.unique h2
  refine ⟨Q, ?_, ?_⟩
  · rw [sub_mul, one_mul, hleft, sub_sub_cancel]
  · rw [mul_sub, mul_one, hright, sub_sub_cancel]

/-- Fredholm Index 0: for every Poincaré vector field `X`, both `kerOp X` and `L2S2 ⧸ rangeOp X`
are finite-dimensional and have the exact same dimension! -/
private lemma fredholm_index_zero {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) :
    FiniteDimensional ℝ (kerOp (poincareCompactification n P Q)) ∧
    FiniteDimensional ℝ (L2S2 ⧸ rangeOp (poincareCompactification n P Q)) ∧
    Module.finrank ℝ (kerOp (poincareCompactification n P Q)) =
      Module.finrank ℝ (L2S2 ⧸ rangeOp (poincareCompactification n P Q)) := by
  set X := poincareCompactification n P Q
  let T : L2S2 →L[ℝ] L2S2 := K_op hP hQ - 1
  have hT_apply : ∀ v : L2S2, T v = weakDir n P Q (resFun v) + weakLap (resFun v) := fun v => by
    change K_op hP hQ v - v = _
    rw [K_op_apply, weakLap_resFun]
    abel
  -- Step 1: Identify `kerOp X ≃ ker T` and `rangeOp X = range T`.
  have hker_equiv : kerOp X ≃ₗ[ℝ] LinearMap.ker T.toLinearMap := {
    toFun := fun u => ⟨u.1 - weakLap u.1, by
      have hu2 : InHs 2 u.1 := ((mem_kerOp_iff hP hQ u.1).mp u.2).1
      have h0 : weakDir n P Q u.1 + weakLap u.1 = 0 := ((mem_kerOp_iff hP hQ u.1).mp u.2).2
      change T (u.1 - weakLap u.1) = 0
      rw [hT_apply, resFun_of_inHs2 hu2, h0]⟩
    invFun := fun v => ⟨resFun v.1, (mem_kerOp_iff hP hQ (resFun v.1)).mpr
      ⟨resFun_inHs2 v.1, by rw [← hT_apply]; exact v.2⟩⟩
    left_inv := fun u => by
      ext1
      exact resFun_of_inHs2 ((mem_kerOp_iff hP hQ u.1).mp u.2).1
    right_inv := fun v => by
      ext1
      change resFun v.1 - weakLap (resFun v.1) = v.1
      rw [weakLap_resFun]; abel
    map_add' := fun u₁ u₂ => by
      ext1
      have h1 : InHs 2 u₁.1 := ((mem_kerOp_iff hP hQ u₁.1).mp u₁.2).1
      have h2 : InHs 2 u₂.1 := ((mem_kerOp_iff hP hQ u₂.1).mp u₂.2).1
      have h12 : InHs 2 (u₁.1 + u₂.1) := (mem_H2Dom_iff _).mp (H2Dom.add_mem ((mem_H2Dom_iff _).mpr h1) ((mem_H2Dom_iff _).mpr h2))
      have hlap_add : weakLap (u₁.1 + u₂.1) = weakLap u₁.1 + weakLap u₂.1 := by
        refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun ℓ => ?_)
        rw [map_sub, map_add, (summable_weakLap_of_inHs2 h12).2 ℓ,
          (summable_weakLap_of_inHs2 h1).2 ℓ, (summable_weakLap_of_inHs2 h2).2 ℓ,
          map_add, smul_add, sub_self]
      change (u₁.1 + u₂.1) - weakLap (u₁.1 + u₂.1) = (u₁.1 - weakLap u₁.1) + (u₂.1 - weakLap u₂.1)
      rw [hlap_add]; abel
    map_smul' := fun c u => by
      ext1
      have hu2 : InHs 2 u.1 := ((mem_kerOp_iff hP hQ u.1).mp u.2).1
      have hcu2 : InHs 2 (c • u.1) := (mem_H2Dom_iff _).mp (H2Dom.smul_mem c ((mem_H2Dom_iff _).mpr hu2))
      have hlap_smul : weakLap (c • u.1) = c • weakLap u.1 := by
        refine sub_eq_zero.mp (eq_zero_of_projH_eq_zero fun ℓ => ?_)
        rw [map_sub, map_smul, (summable_weakLap_of_inHs2 hcu2).2 ℓ,
          (summable_weakLap_of_inHs2 hu2).2 ℓ, map_smul, smul_comm, sub_self]
      change c • u.1 - weakLap (c • u.1) = c • (u.1 - weakLap u.1)
      rw [hlap_smul, smul_sub] }
  have hrange_eq : rangeOp X = LinearMap.range T.toLinearMap := by
    ext f
    rw [mem_rangeOp_iff hP hQ f, LinearMap.mem_range]
    constructor
    · rintro ⟨u, hu2, rfl⟩
      refine ⟨u - weakLap u, ?_⟩
      change T (u - weakLap u) = _
      rw [hT_apply, resFun_of_inHs2 hu2]
    · rintro ⟨v, rfl⟩
      exact ⟨resFun v, resFun_inHs2 v, (hT_apply v).symm⟩
  -- Step 2: Finite-rank splitting `T = -(1 - S) * (1 + F')` with `1 - S` invertible and `F'` finite-rank.
  obtain ⟨N, hN⟩ := exists_finiteRank_approx hP hQ
  let F : L2S2 →L[ℝ] L2S2 := (K_op hP hQ).comp (projFin N)
  let S : L2S2 →L[ℝ] L2S2 := K_op hP hQ - F
  obtain ⟨Qinv, hQ_left, hQ_right⟩ := exists_inv_one_sub (S := S) hN
  let E : L2S2 ≃ₗ[ℝ] L2S2 := LinearEquiv.ofLinearMap (1 - S).toLinearMap Qinv.toLinearMap
    (LinearMap.ext fun v => congrArg (fun A : L2S2 →L[ℝ] L2S2 => A v) hQ_left)
    (LinearMap.ext fun v => congrArg (fun A : L2S2 →L[ℝ] L2S2 => A v) hQ_right)
  let F' : L2S2 →ₗ[ℝ] L2S2 := (-Qinv.toLinearMap).comp F.toLinearMap
  let G : L2S2 →ₗ[ℝ] L2S2 := LinearMap.id + F'
  have hT_fac : ∀ v : L2S2, T v = -E (G v) := by
    intro v
    have hE_Qinv : ∀ w, E (Qinv w) = w := fun w => E.apply_symm_apply w
    have hGv : G v = v - Qinv (F v) := by
      simp [G, F', sub_eq_add_neg]
    rw [hGv, map_sub, hE_Qinv]
    change K_op hP hQ v - v = -((v - S v) - F v)
    have hSF : S v + F v = K_op hP hQ v := by
      change (K_op hP hQ v - F v) + F v = K_op hP hQ v; abel
    rw [← hSF]; abel
  -- `W = range F'` is finite-dimensional.
  let W : Submodule ℝ L2S2 := LinearMap.range F'
  have hW_fd : FiniteDimensional ℝ W := by
    have hfd_proj : FiniteDimensional ℝ (LinearMap.range (projFin N).toLinearMap) :=
      finiteDimensional_range_projFin N
    let φ : LinearMap.range (projFin N).toLinearMap →ₗ[ℝ] L2S2 :=
      ((-Qinv.toLinearMap).comp (K_op hP hQ).toLinearMap).comp (LinearMap.range (projFin N).toLinearMap).subtype
    have hW_eq : W = LinearMap.range φ := by
      ext y
      simp only [W, φ, F', F, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨projFin N x, ⟨x, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨z, ⟨x, rfl⟩⟩, rfl⟩
        exact ⟨x, rfl⟩
    rw [hW_eq]
    exact Module.Finite.range φ
  -- Restrict `G = I + F'` to `GW : W →ₗ[ℝ] W`.
  have hG_maps : ∀ w ∈ W, G w ∈ W := fun w hw =>
    Submodule.add_mem W hw ⟨w, rfl⟩
  let GW : W →ₗ[ℝ] W := G.restrict hG_maps
  -- Step 3: `ker T ≃ₗ[ℝ] ker GW`.
  have hker_T_GW : LinearMap.ker T.toLinearMap ≃ₗ[ℝ] LinearMap.ker GW := {
    toFun := fun v =>
      have hGv : G v.1 = 0 := by
        have h0 : -E (G v.1) = 0 := by rw [← hT_fac]; exact v.2
        exact E.injective (by simpa using neg_eq_zero.mp h0)
      have hvW : v.1 ∈ W := ⟨-v.1, by
        have h1 : v.1 + F' v.1 = 0 := hGv
        rw [map_neg, eq_neg_of_add_eq_zero_right h1, neg_neg]⟩
      ⟨⟨v.1, hvW⟩, by ext1; exact hGv⟩
    invFun := fun w => ⟨w.1.1, by
      change T w.1.1 = 0
      rw [hT_fac, show G w.1.1 = 0 from congrArg Subtype.val w.2, map_zero, neg_zero]⟩
    left_inv := fun v => by ext1; rfl
    right_inv := fun w => by ext1; rfl
    map_add' := fun _ _ => by ext1; rfl
    map_smul' := fun _ _ => by ext1; rfl }
  -- Step 4: `L2S2 ⧸ range T ≃ₗ[ℝ] W ⧸ range GW`.
  have hrange_T : LinearMap.range T.toLinearMap = Submodule.map (-E.toLinearMap) (LinearMap.range G) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.neg_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨G v, ⟨v, rfl⟩, (hT_fac v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, hT_fac v⟩
  let negE : L2S2 ≃ₗ[ℝ] L2S2 := E.trans (LinearEquiv.neg ℝ)
  have hrange_T' : LinearMap.range T.toLinearMap = Submodule.map negE.toLinearMap (LinearMap.range G) := by
    rw [hrange_T]; rfl
  have hmap_le : LinearMap.range G ≤ Submodule.comap negE.toLinearMap (LinearMap.range T.toLinearMap) := by
    rw [hrange_T']; intro x hx; exact ⟨x, hx, rfl⟩
  have hmap_le_inv : LinearMap.range T.toLinearMap ≤ Submodule.comap negE.symm.toLinearMap (LinearMap.range G) := by
    rw [hrange_T']; rintro _ ⟨x, hx, rfl⟩; simpa using hx
  let qEquiv1 : (L2S2 ⧸ LinearMap.range G) ≃ₗ[ℝ] (L2S2 ⧸ LinearMap.range T.toLinearMap) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ (LinearMap.range G) (LinearMap.range T.toLinearMap) negE.toLinearMap hmap_le)
      (Submodule.mapQ (LinearMap.range T.toLinearMap) (LinearMap.range G) negE.symm.toLinearMap hmap_le_inv)
      (LinearMap.ext fun q => by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q; simp)
      (LinearMap.ext fun q => by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q; simp)
  -- Surjective map `πW : W →ₗ[ℝ] L2S2 ⧸ range G` with `ker πW = range GW`:
  let πW : W →ₗ[ℝ] (L2S2 ⧸ LinearMap.range G) := (Submodule.mkQ (LinearMap.range G)).comp W.subtype
  have hπW_surj : Function.Surjective πW := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range G) q
    refine ⟨⟨-F' y, Submodule.neg_mem W ⟨y, rfl⟩⟩, ?_⟩
    change Submodule.Quotient.mk (-F' y) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    refine ⟨-y, ?_⟩
    change -y + F' (-y) = -F' y - y
    rw [map_neg]; abel
  have hπW_ker : LinearMap.ker πW = LinearMap.range GW := by
    ext ⟨w, hw⟩
    simp only [πW, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      have hxW : x ∈ W := by
        have hx_eq : x = w - F' x := eq_sub_of_add_eq hx
        rw [hx_eq]
        exact Submodule.sub_mem W hw ⟨x, rfl⟩
      exact ⟨⟨x, hxW⟩, by ext1; exact hx⟩
    · rintro ⟨⟨x, hxW⟩, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  let qEquiv2 : (W ⧸ LinearMap.range GW) ≃ₗ[ℝ] (L2S2 ⧸ LinearMap.range G) :=
    (Submodule.quotEquivOfEq (LinearMap.range GW) (LinearMap.ker πW) hπW_ker.symm).trans
      (πW.quotKerEquivOfSurjective hπW_surj)
  let cokerEquiv : (W ⧸ LinearMap.range GW) ≃ₗ[ℝ] (L2S2 ⧸ rangeOp X) :=
    qEquiv2.trans (qEquiv1.trans (Submodule.quotEquivOfEq _ _ hrange_eq.symm))
  let kerEquiv : kerOp X ≃ₗ[ℝ] LinearMap.ker GW := hker_equiv.trans hker_T_GW
  have hker_fd : FiniteDimensional ℝ (kerOp X) :=
    Module.Finite.equiv kerEquiv.symm
  have hcoker_fd : FiniteDimensional ℝ (L2S2 ⧸ rangeOp X) :=
    Module.Finite.equiv cokerEquiv
  have hdim_eq : Module.finrank ℝ (kerOp X) = Module.finrank ℝ (L2S2 ⧸ rangeOp X) := by
    rw [kerEquiv.finrank_eq, ← cokerEquiv.finrank_eq]
    have h1 := LinearMap.finrank_range_add_finrank_ker GW
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range GW)
    omega
  exact ⟨hker_fd, hcoker_fd, hdim_eq⟩

/-! ### Part 5: Elliptic bootstrap (`kerOp X ⊆ C²(S²)`) via `O(3)`-invariant reproducing kernel
and uniform term-by-term differentiation -/

private lemma kerOp_bootstrap_step {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) {s : ℕ} (hs : 2 ≤ s)
    {u : L2S2} (hu : InHs s u) (h0 : weakDir n P Q u + weakLap u = 0) :
    InHs (s + 1) u := by
  have hdir : InHs (s - 1) (weakDir n P Q u) := weakDir_inHs hP hQ (by omega) hu
  have hu2 : InHs 2 u := inHs_mono hs hu
  have hlap_eq : weakLap u = -weakDir n P Q u := eq_neg_of_add_eq_zero_right h0
  have hsum_lap : Summable fun ℓ : ℕ => (1 + lam ℓ) ^ (s - 1) * (lam ℓ ^ 2 * ‖projH ℓ u‖ ^ 2) := by
    refine hdir.congr fun ℓ => ?_
    have hproj : projH ℓ (weakDir n P Q u) = lam ℓ • projH ℓ u := by
      have h1 := congrArg (projH ℓ) hlap_eq
      rw [(summable_weakLap_of_inHs2 hu2).2 ℓ, map_neg, neg_smul] at h1
      exact neg_inj.mp h1.symm
    rw [hproj, norm_smul, Real.norm_eq_abs, abs_of_nonneg (lam_nonneg ℓ), mul_pow]
  have hsum_low : InHs (s - 1) u := inHs_mono (by omega) hu
  refine Summable.of_nonneg_of_le (fun ℓ => inHs_term_nonneg (s + 1) ℓ u) (fun ℓ => ?_)
    ((hsum_low.mul_left 2).add (hsum_lap.mul_left 2))
  have hpow : (1 + lam ℓ) ^ (s + 1) = (1 + lam ℓ) ^ (s - 1) * (1 + lam ℓ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hsq : (1 + lam ℓ) ^ 2 ≤ 2 + 2 * lam ℓ ^ 2 := by nlinarith [sq_nonneg (lam ℓ - 1)]
  rw [hpow, mul_assoc]
  have hnn : 0 ≤ (1 + lam ℓ) ^ (s - 1) := pow_nonneg (one_add_lam_pos ℓ).le _
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖projH ℓ u‖)) hnn
  linarith

private lemma kerOp_inHs8 {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n)
    {u : L2S2} (hu : u ∈ kerOp (poincareCompactification n P Q)) : InHs 8 u := by
  obtain ⟨hu2, h0⟩ := (mem_kerOp_iff hP hQ u).mp hu
  have hu3 := kerOp_bootstrap_step hP hQ (by omega) hu2 h0
  have hu4 := kerOp_bootstrap_step hP hQ (by omega) hu3 h0
  have hu5 := kerOp_bootstrap_step hP hQ (by omega) hu4 h0
  have hu6 := kerOp_bootstrap_step hP hQ (by omega) hu5 h0
  have hu7 := kerOp_bootstrap_step hP hQ (by omega) hu6 h0
  exact kerOp_bootstrap_step hP hQ (by omega) hu7 h0

private lemma summable_inv_sq_nat : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hfin : ∀ M : ℕ, ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    intro M
    cases M with
    | zero => simp
    | succ k =>
      have hind : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          2 - ((m + 1 : ℝ)⁻¹) := by
        intro m
        induction m with
        | zero => norm_num
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          have hstep : (((r + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((r + 1 : ℝ)⁻¹) - ((r + 2 : ℝ)⁻¹) := by
            have hdiff : ((r + 1 : ℝ)⁻¹) - ((r + 2 : ℝ)⁻¹) = (((r + 1 : ℝ) * (r + 2))⁻¹) := by
              field_simp [hr.ne', hr2.ne']; ring
            rw [hdiff]
            push_cast
            have hle : (r : ℝ) + 1 ≤ (r : ℝ) + 2 := by linarith
            have hmul : ((r : ℝ) + 1) * ((r : ℝ) + 2) ≤ ((r : ℝ) + 2) ^ 2 := by nlinarith
            have hpos : 0 < ((r : ℝ) + 1) * ((r : ℝ) + 2) := mul_pos hr hr2
            have hcast : ((r : ℝ) + 1 + 1) ^ 2 = ((r : ℝ) + 2) ^ 2 := by ring
            rw [hcast]
            exact inv_anti₀ hpos hmul
          have hcast2 : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
          rw [hcast2]
          linarith
      have h1 := hind k
      have hpos : (0 : ℝ) ≤ ((k + 1 : ℝ)⁻¹) := by positivity
      linarith
  exact summable_of_sum_range_le (fun _ => by positivity) hfin

private lemma summable_pow_mul_norm_projH {u : L2S2} (hu : InHs 8 u) (k : ℕ) (hk : k ≤ 4) :
    Summable fun ℓ : ℕ => ((ℓ + 1 : ℝ) ^ k) * ‖projH ℓ u‖ := by
  have hsq_le : ∀ ℓ : ℕ, ((ℓ + 1 : ℝ) ^ 2) ≤ 2 * (1 + lam ℓ) := fun ℓ => by
    unfold lam; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hpow5 : ∀ ℓ : ℕ, ((ℓ + 1 : ℝ) ^ 10) ≤ 32 * (1 + lam ℓ) ^ 8 := fun ℓ => by
    have h1 : ((ℓ + 1 : ℝ) ^ 10) = (((ℓ + 1 : ℝ) ^ 2)) ^ 5 := by ring
    rw [h1]
    have h2 : (((ℓ + 1 : ℝ) ^ 2)) ^ 5 ≤ (2 * (1 + lam ℓ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (hsq_le ℓ) 5
    have h3 : (1 + lam ℓ) ^ 5 ≤ (1 + lam ℓ) ^ 8 :=
      pow_le_pow_right₀ (one_add_lam_ge_one ℓ) (by omega)
    have h4 : (2 * (1 + lam ℓ)) ^ 5 = 32 * (1 + lam ℓ) ^ 5 := by ring
    linarith
  refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_)
    ((summable_inv_sq_nat.mul_left (1 / 2 : ℝ)).add (hu.mul_left (16 : ℝ)))
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hkle : ((ℓ + 1 : ℝ) ^ k) ≤ ((ℓ + 1 : ℝ) ^ 4) := pow_le_pow_right₀ hℓ1 hk
  have hstep1 : ((ℓ + 1 : ℝ) ^ k) * ‖projH ℓ u‖ ≤ ((ℓ + 1 : ℝ) ^ 4) * ‖projH ℓ u‖ :=
    mul_le_mul_of_nonneg_right hkle (norm_nonneg _)
  have hpos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have ham : ((ℓ + 1 : ℝ) ^ 4) * ‖projH ℓ u‖ ≤
      (1 / 2 : ℝ) * (((ℓ + 1 : ℕ) : ℝ) ^ 2)⁻¹ + (1 / 2 : ℝ) * (((ℓ + 1 : ℝ) ^ 10) * ‖projH ℓ u‖ ^ 2) := by
    have hsq := sq_nonneg ((((ℓ : ℝ) + 1)⁻¹) - (((ℓ : ℝ) + 1) ^ 5 * ‖projH ℓ u‖))
    have hprod : (((ℓ : ℝ) + 1)⁻¹) * (((ℓ : ℝ) + 1) ^ 5 * ‖projH ℓ u‖) = ((ℓ + 1 : ℝ) ^ 4) * ‖projH ℓ u‖ := by
      field_simp [hpos.ne']
    have hinv2 : ((((ℓ : ℝ) + 1)⁻¹)) ^ 2 = (((ℓ + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      push_cast; rw [inv_pow]
    have hsq2 : (((ℓ : ℝ) + 1) ^ 5 * ‖projH ℓ u‖) ^ 2 = ((ℓ + 1 : ℝ) ^ 10) * ‖projH ℓ u‖ ^ 2 := by ring
    nlinarith
  have htail := mul_le_mul_of_nonneg_right (hpow5 ℓ) (sq_nonneg ‖projH ℓ u‖)
  linarith

/-! Explicit orthogonal reflections and `O(3)`-invariance of `laplacianS2` and `harmSub ℓ` -/

private noncomputable def reflectLinear (w : E3) : E3 →ₗ[ℝ] E3 where
  toFun x := x - ((2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2) • w
  map_add' x y := by rw [inner_add_left, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    rw [inner_smul_left]; simp only [conj_trivial, RingHom.id_apply]
    rw [show 2 * (c * @inner ℝ E3 _ x w) / ‖w‖ ^ 2 = c * (2 * @inner ℝ E3 _ x w / ‖w‖ ^ 2) by ring,
      mul_smul, ← smul_sub]

private lemma reflectLinear_involutive {w : E3} (hw : w ≠ 0) (x : E3) :
    reflectLinear w (reflectLinear w x) = x := by
  have hs : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  change (x - ((2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2) • w) -
      ((2 * @inner ℝ E3 _ (x - ((2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2) • w) w) / ‖w‖ ^ 2) • w = x
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  set a : ℝ := @inner ℝ E3 _ x w
  set s : ℝ := ‖w‖ ^ 2
  have hcoeff : 2 * (a - 2 * a / s * s) / s = -(2 * a / s) := by field_simp [hs]; ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma reflectLinear_norm {w : E3} (hw : w ≠ 0) (x : E3) :
    ‖reflectLinear w x‖ = ‖x‖ := by
  have hs : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  set c : ℝ := (2 * @inner ℝ E3 _ x w) / ‖w‖ ^ 2
  have h1 : ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (c * @inner ℝ E3 _ x w) + c ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : 2 * (c * @inner ℝ E3 _ x w) = c ^ 2 * ‖w‖ ^ 2 := by
    dsimp [c]; field_simp [hs]
  have hsq : ‖reflectLinear w x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖x - c • w‖ ^ 2 = ‖x‖ ^ 2
    linarith
  nlinarith [norm_nonneg (reflectLinear w x), norm_nonneg x]

private noncomputable def reflectMap (p q : S2) : E3 ≃ₗᵢ[ℝ] E3 := by
  classical
  by_cases hpq : p = q
  · exact LinearIsometryEquiv.refl ℝ E3
  · have hw0 : p.1 - q.1 ≠ 0 := fun h => hpq (Subtype.ext (sub_eq_zero.mp h))
    exact
      { toLinearEquiv := LinearEquiv.ofLinearMap (reflectLinear (p.1 - q.1)) (reflectLinear (p.1 - q.1))
          (LinearMap.ext (reflectLinear_involutive hw0)) (LinearMap.ext (reflectLinear_involutive hw0))
        norm_map' := reflectLinear_norm hw0 }

private lemma sphereMap_reflectMap (p q : S2) : sphereMap (reflectMap p q) p = q := by
  classical
  ext1
  change reflectMap p q p.1 = q.1
  unfold reflectMap
  split_ifs with hpq
  · subst hpq; rfl
  · change reflectLinear (p.1 - q.1) p.1 = q.1
    change p.1 - ((2 * @inner ℝ E3 _ p.1 (p.1 - q.1)) / ‖p.1 - q.1‖ ^ 2) • (p.1 - q.1) = q.1
    have hp1 : ‖p.1‖ ^ 2 = 1 := by rw [sphere_norm p]; norm_num
    have hq1 : ‖q.1‖ ^ 2 = 1 := by rw [sphere_norm q]; norm_num
    have hw_sq : ‖p.1 - q.1‖ ^ 2 = 2 * @inner ℝ E3 _ p.1 (p.1 - q.1) := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hp1, hq1]; ring
    have hw0 : ‖p.1 - q.1‖ ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro h; exact hpq (Subtype.ext h)
    rw [← hw_sq, div_self hw0, one_smul, sub_sub_cancel]

private lemma radialExt_comp_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) (u : S2 → ℝ) {x : E3} (hx : x ≠ 0) :
    radialExt (fun p => u (sphereMap R p)) x = radialExt u (R x) := by
  have hRx : R x ≠ 0 := fun h => hx (R.injective (by simpa using h))
  rw [radialExt_eq_of_ne_zero _ hx, radialExt_eq_of_ne_zero _ hRx]
  congr 1
  ext1
  change R (radialProj x).1 = (radialProj (R x)).1
  rw [radialProj_of_ne_zero hx, radialProj_of_ne_zero hRx, R.norm_map, map_smul]

private lemma isSmoothOnS2_comp_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) {u : S2 → ℝ} (hu : IsSmoothOnS2 u) :
    IsSmoothOnS2 (fun p => u (sphereMap R p)) := by
  have heq : Set.EqOn (radialExt (fun p => u (sphereMap R p))) (fun x => radialExt u (R x))
      {x : E3 | x ≠ 0} := fun _ hx => radialExt_comp_sphereMap R u hx
  refine ContDiffOn.congr ?_ heq
  refine hu.comp R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn ?_
  intro x hx
  show R x ≠ 0
  intro h; exact hx (R.injective (by simpa using h))

private lemma laplacianS2_comp_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) {u : S2 → ℝ}
    (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0}) (p : S2) :
    laplacianS2 (fun q => u (sphereMap R q)) p = laplacianS2 u (sphereMap R p) := by
  have hp0 : p.1 ≠ 0 := sphere_ne_zero p
  have hRp0 : R p.1 ≠ 0 := sphere_ne_zero (sphereMap R p)
  set Rc : E3 →L[ℝ] E3 := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hRc_apply : ∀ v, Rc v = R v := fun _ => rfl
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (radialExt u)) {x : E3 | x ≠ 0} :=
    hu.fderiv_of_isOpen isOpen_ne (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (radialExt u)) (R p.1) :=
    (hfderiv_c1.contDiffAt (isOpen_ne.mem_nhds hRp0)).differentiableAt (by norm_num)
  set H : E3 →L[ℝ] E3 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (radialExt u)) (R p.1)
  have hH_apply : ∀ v w : E3,
      fderiv ℝ (fun x => fderiv ℝ (radialExt u) x v) (R p.1) w = H w v := by
    intro v w
    have h := (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v (R p.1))).fderiv
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L w) h
    simpa [H] using h'
  have hcomp_deriv : ∀ v : E3,
      fderiv ℝ (fun x => fderiv ℝ (radialExt (fun q => u (sphereMap R q))) x v) p.1 v =
        H (R v) (R v) := by
    intro v
    have hev1 : (fun x => fderiv ℝ (radialExt (fun q => u (sphereMap R q))) x v) =ᶠ[𝓝 p.1]
        fun x => fderiv ℝ (radialExt u) (Rc x) (Rc v) := by
      filter_upwards [isOpen_ne.mem_nhds hp0] with x hx
      have hev0 : radialExt (fun q => u (sphereMap R q)) =ᶠ[𝓝 x] fun y => radialExt u (Rc y) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact radialExt_comp_sphereMap R u hy
      rw [hev0.fderiv_eq]
      have hRx : Rc x ≠ 0 := fun h => hx (R.injective (by simpa [Rc] using h))
      have hd_u : DifferentiableAt ℝ (radialExt u) (Rc x) :=
        ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (isOpen_ne.mem_nhds hRx)).differentiableAt (by norm_num)
      have hc := (hd_u.hasFDerivAt.comp x Rc.hasFDerivAt).fderiv
      have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hc
      simp only [ContinuousLinearMap.comp_apply] at h'
      exact h'
    rw [hev1.fderiv_eq]
    have hd_g : HasFDerivAt (fun z => fderiv ℝ (radialExt u) z (Rc v))
        (fderiv ℝ (fun z => fderiv ℝ (radialExt u) z (Rc v)) (Rc p.1)) (Rc p.1) :=
      (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (Rc v) (Rc p.1))).differentiableAt.hasFDerivAt
    have hc := (hd_g.comp p.1 Rc.hasFDerivAt).fderiv
    have h' := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hc
    simp only [ContinuousLinearMap.comp_apply, hRc_apply] at h'
    change fderiv ℝ ((fun z => fderiv ℝ (radialExt u) z (R v)) ∘ Rc) p.1 v = H (R v) (R v)
    rw [h', hH_apply]
  unfold laplacianS2
  simp_rw [hcomp_deriv]
  have hbilin : ∀ v w : E3,
      H v w = ∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro v w
    conv_lhs => rw [e3_eq_sum_single v, e3_eq_sum_single w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have horth : ∀ i j : Fin 3,
      ∑ k : Fin 3, R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j =
        if i = j then 1 else 0 := by
    intro i j
    have hcoord : ∀ k a : Fin 3,
        R (EuclideanSpace.single k 1) a = R.symm (EuclideanSpace.single a 1) k := by
      intro k a
      have h1 : R (EuclideanSpace.single k 1) a =
          @inner ℝ E3 _ (R (EuclideanSpace.single k 1)) (EuclideanSpace.single a 1) := by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : @inner ℝ E3 _ (R (EuclideanSpace.single k 1)) (EuclideanSpace.single a 1) =
          @inner ℝ E3 _ (EuclideanSpace.single k 1) (R.symm (EuclideanSpace.single a 1)) := by
        have := R.inner_map_map (EuclideanSpace.single k 1) (R.symm (EuclideanSpace.single a 1))
        simpa using this
      rw [h1, h2, EuclideanSpace.inner_single_left]; simp
    simp_rw [hcoord]
    have hdot : ∑ k : Fin 3, R.symm (EuclideanSpace.single i 1) k * R.symm (EuclideanSpace.single j 1) k =
        @inner ℝ E3 _ (R.symm (EuclideanSpace.single i 1)) (R.symm (EuclideanSpace.single j 1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
    rw [hdot, R.symm.inner_map_map, EuclideanSpace.inner_single_right]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hstep : ∑ k : Fin 3, H (R (EuclideanSpace.single k 1)) (R (EuclideanSpace.single k 1)) =
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    Finset.sum_congr rfl fun k _ => hbilin _ _
  rw [hstep]
  calc ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (∑ k : Fin 3, R (EuclideanSpace.single k 1) i * R (EuclideanSpace.single k 1) j) *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then (1 : ℝ) else 0) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          simp_rw [horth]
    _ = ∑ i : Fin 3, H (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji.symm, zero_mul])
            (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, one_mul]
    _ = ∑ i : Fin 3, fderiv ℝ (fun x => fderiv ℝ (radialExt u) x (EuclideanSpace.single i 1))
          (sphereMap R p).1 (EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ => (hH_apply _ _).symm

private lemma mkL2_comp_sphereMap_mem_harmSub (R : E3 ≃ₗᵢ[ℝ] E3) {ℓ : ℕ} {H : P3}
    (hH : H ∈ HarmPolySub ℓ) :
    mkL2 (fun p => evalS2 H (sphereMap R p)) ∈ harmSub ℓ := by
  let f : S2 → ℝ := fun p => evalS2 H (sphereMap R p)
  have hf_smooth : IsSmoothOnS2 f := isSmoothOnS2_comp_sphereMap R (poly_isSmoothOnS2 H)
  have hf_mem : MemLp f 2 sphereMeasure :=
    memLp_of_continuous (continuous_of_contDiffOn_radialExt hf_smooth)
  have hf_eig : ∀ p : S2, laplacianS2 f p = (-lam ℓ) * f p := fun p => by
    have hH_c2 : ContDiffOn ℝ 2 (radialExt (evalS2 H)) {x : E3 | x ≠ 0} :=
      (poly_isSmoothOnS2 H).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change laplacianS2 (fun q => evalS2 H (sphereMap R q)) p = (-lam ℓ) * evalS2 H (sphereMap R p)
    rw [laplacianS2_comp_sphereMap R hH_c2 p, laplacianS2_harmPoly hH (sphereMap R p)]
    unfold lam; ring
  have hproj_zero : ∀ m : ℕ, m ≠ ℓ → projH m (mkL2 f) = 0 := by
    intro m hne
    set Hm := harmPolyRep m (projH m (mkL2 f))
    have hHm : Hm ∈ HarmPolySub m := harmPolyRep_mem m (projH_mem m (mkL2 f))
    have hHm_eq : evalL2 Hm = projH m (mkL2 f) := evalL2_harmPolyRep m (projH_mem m (mkL2 f))
    have hself : @inner ℝ L2S2 _ (projH m (mkL2 f)) (projH m (mkL2 f)) = 0 := by
      rw [inner_projH_eq m (mkL2 f) (projH_mem m (mkL2 f)), ← hHm_eq, evalL2,
        inner_mkL2_mkL2 hf_mem (evalS2_memLp Hm)]
      have hsym := integral_laplacianS2_symm hf_smooth (poly_isSmoothOnS2 Hm)
      change ∫ p, laplacianS2 f p * evalS2 Hm p ∂sphereMeasure =
          ∫ p, f p * laplacianS2 (evalS2 Hm) p ∂sphereMeasure at hsym
      have h1 : (fun p => laplacianS2 f p * evalS2 Hm p) = fun p => (-lam ℓ) * (f p * evalS2 Hm p) := by
        ext p; rw [hf_eig p]; ring
      have h2 : (fun p => f p * laplacianS2 (evalS2 Hm) p) = fun p => (-lam m) * (f p * evalS2 Hm p) := by
        ext p; rw [laplacianS2_harmPoly hHm p]; unfold lam; ring
      rw [h1, h2, integral_const_mul, integral_const_mul] at hsym
      have hlam_ne : lam ℓ ≠ lam m := by
        unfold lam
        intro heq
        have hnat : ℓ * (ℓ + 1) = m * (m + 1) := Nat.cast_injective heq
        rcases lt_trichotomy ℓ m with hlt | rfl | hgt
        · have : ℓ * (ℓ + 1) < m * (m + 1) := by nlinarith
          omega
        · exact hne rfl
        · have : m * (m + 1) < ℓ * (ℓ + 1) := by nlinarith
          omega
      have hdiff : (lam m - lam ℓ) * (∫ p, f p * evalS2 Hm p ∂sphereMeasure) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne.symm)
    exact inner_self_eq_zero.mp hself
  have heq : mkL2 f - projH ℓ (mkL2 f) = 0 := by
    refine eq_zero_of_projH_eq_zero fun m => ?_
    rw [map_sub]
    by_cases hm : m = ℓ
    · subst hm; rw [projH_eq_self_of_mem (projH_mem m _), sub_self]
    · rw [hproj_zero m hm, projH_projH_eq_zero hm, sub_self]
  rw [sub_eq_zero.mp heq]
  exact projH_mem ℓ (mkL2 f)

private lemma mat_mul_eq_one_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    simp [Matrix.det_mul, h0] at h1
  have hA : IsUnit A.det := IsUnit.mk0 A.det hdet
  have hB : A⁻¹ = B := by
    rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  rw [← hB]
  exact Matrix.nonsing_inv_mul A hA

/-- `O(3)`-invariant reproducing kernel `L^∞` bound on `harmSub ℓ`:
`|evalS2 H p| ≤ ((ℓ + 1) / √(sphereMeasure univ)) * ‖evalL2 H‖`. -/
private lemma harmPoly_sup_bound {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ) (p : S2) :
    |evalS2 H p| ≤ ((ℓ + 1 : ℝ) / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 H‖ := by
  have : FiniteDimensional ℝ (harmSub ℓ) := (finiteDimensional_harmSub ℓ).1
  let d : ℕ := Module.finrank ℝ (harmSub ℓ)
  let e : OrthonormalBasis (Fin d) ℝ (harmSub ℓ) := stdOrthonormalBasis ℝ (harmSub ℓ)
  let f : Fin d → S2 → ℝ := fun i => evalS2 (harmPolyRep ℓ (e i).1)
  have hf_eq : ∀ i : Fin d, mkL2 (f i) = (e i).1 := fun i =>
    evalL2_harmPolyRep ℓ (e i).2
  have hf_cont : ∀ i : Fin d, Continuous (f i) := fun i => evalS2_continuous _
  have hf_mem : ∀ i : Fin d, MemLp (f i) 2 sphereMeasure := fun i => evalS2_memLp _
  -- Step 1: `S(q) = ∑ i, (f i q)^2` is constant on `S²` by reflection invariance.
  have hS_const : ∀ q : S2, ∑ i : Fin d, (f i q) ^ 2 = ∑ i : Fin d, (f i p) ^ 2 := by
    intro q
    let R : E3 ≃ₗᵢ[ℝ] E3 := reflectMap p q
    have hRp : sphereMap R p = q := sphereMap_reflectMap p q
    let g : Fin d → S2 → ℝ := fun i r => f i (sphereMap R r)
    have hg_cont : ∀ i, Continuous (g i) := fun i => (hf_cont i).comp (continuous_sphereMap R)
    have hg_mem : ∀ i, MemLp (g i) 2 sphereMeasure := fun i => memLp_of_continuous (hg_cont i)
    have hg_sub : ∀ i, mkL2 (g i) ∈ harmSub ℓ := fun i =>
      mkL2_comp_sphereMap_mem_harmSub R (harmPolyRep_mem ℓ (e i).2)
    have hg_inner : ∀ i₁ i₂ : Fin d,
        @inner ℝ L2S2 _ (mkL2 (g i₁)) (mkL2 (g i₂)) = if i₁ = i₂ then 1 else 0 := by
      intro i₁ i₂
      rw [inner_mkL2_mkL2 (hg_mem i₁) (hg_mem i₂)]
      let hme : MeasurableEquiv S2 S2 :=
        (Homeomorph.mk
          { toFun := sphereMap R
            invFun := sphereMap R.symm
            left_inv := fun r => by ext1; exact R.symm_apply_apply r.1
            right_inv := fun r => by ext1; exact R.apply_symm_apply r.1 }
          (continuous_sphereMap R) (continuous_sphereMap R.symm)).toMeasurableEquiv
      have hmp : MeasurePreserving hme sphereMeasure sphereMeasure := measurePreserving_sphereMap R
      have hint : ∫ r, g i₁ r * g i₂ r ∂sphereMeasure = ∫ r, f i₁ r * f i₂ r ∂sphereMeasure :=
        hmp.integral_comp' (g := fun r => f i₁ r * f i₂ r)
      rw [hint, ← inner_mkL2_mkL2 (hf_mem i₁) (hf_mem i₂), hf_eq i₁, hf_eq i₂]
      change @inner ℝ (harmSub ℓ) _ (e i₁) (e i₂) = _
      by_cases h12 : i₁ = i₂
      · subst h12; rw [if_pos rfl, real_inner_self_eq_norm_sq, e.orthonormal.1 i₁, one_pow]
      · rw [if_neg h12]; exact e.orthonormal.2 h12
    -- Expand `g i` in the orthonormal basis `e`:
    let M : Matrix (Fin d) (Fin d) ℝ := fun i j => @inner ℝ L2S2 _ (e j).1 (mkL2 (g i))
    have hg_expand_L2 : ∀ i : Fin d, mkL2 (g i) = ∑ j : Fin d, M i j • (e j).1 := by
      intro i
      have hrep := e.sum_repr ⟨mkL2 (g i), hg_sub i⟩
      have hval := congrArg Subtype.val hrep
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e.repr_apply_apply]
      rfl
    have hg_expand_pt : ∀ i : Fin d, ∀ r : S2, g i r = ∑ j : Fin d, M i j * f j r := by
      intro i r
      have hmk : mkL2 (fun s => ∑ j : Fin d, M i j * f j s) = ∑ j : Fin d, M i j • (e j).1 := by
        have hstep : ∀ s : Finset (Fin d),
            mkL2 (fun x => ∑ j ∈ s, M i j * f j x) = ∑ j ∈ s, M i j • (e j).1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [mkL2_zero]
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have h1 : MemLp (fun x => M i a * f a x) 2 sphereMeasure :=
              (hf_mem a).const_smul (M i a)
            have h2 : MemLp (fun x => ∑ j ∈ s, M i j * f j x) 2 sphereMeasure :=
              memLp_of_continuous (continuous_finsetSum _ fun j _ => continuous_const.mul (hf_cont j))
            rw [mkL2_add h1 h2, mkL2_smul (M i a) (hf_mem a), hf_eq a, ih]
        exact hstep Finset.univ
      have hcont_rhs : Continuous (fun s => ∑ j : Fin d, M i j * f j s) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (hf_cont j)
      have heq := continuous_eq_of_mkL2_eq (hg_cont i) hcont_rhs (by rw [hg_expand_L2 i, hmk])
      exact congrFun heq r
    have hMMt : M * M.transpose = 1 := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hin := hg_inner i₁ i₂
      rw [hg_expand_L2 i₁, hg_expand_L2 i₂, sum_inner] at hin
      have hsimp : ∑ j₁ : Fin d, @inner ℝ L2S2 _ (M i₁ j₁ • (e j₁).1) (∑ j₂ : Fin d, M i₂ j₂ • (e j₂).1) =
          ∑ j : Fin d, M i₁ j * M.transpose j i₂ := by
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [inner_sum, Finset.sum_eq_single j₁]
        · rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
          have h1 : @inner ℝ L2S2 _ (e j₁).1 (e j₁).1 = 1 := by
            change @inner ℝ (harmSub ℓ) _ (e j₁) (e j₁) = 1
            rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j₁, one_pow]
          rw [h1, mul_one, Matrix.transpose_apply]
        · intro j₂ _ hj
          rw [inner_smul_left, inner_smul_right]
          have h0 : @inner ℝ L2S2 _ (e j₁).1 (e j₂).1 = 0 := e.orthonormal.2 hj.symm
          rw [h0, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      rw [← hsimp, hin]
    have hMtM : M.transpose * M = 1 := mat_mul_eq_one_comm hMMt
    have hcol : ∀ j₁ j₂ : Fin d, ∑ i : Fin d, M i j₁ * M i j₂ = if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      have h := congrFun (congrFun hMtM j₁) j₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    calc ∑ i : Fin d, (f i q) ^ 2
        = ∑ i : Fin d, (g i p) ^ 2 := by simp_rw [g, hRp]
      _ = ∑ i : Fin d, (∑ j : Fin d, M i j * f j p) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hg_expand_pt i p]
      _ = ∑ i : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, (M i j₁ * M i j₂) * (f j₁ p * f j₂ p) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
      _ = ∑ j₁ : Fin d, ∑ j₂ : Fin d, (∑ i : Fin d, M i j₁ * M i j₂) * (f j₁ p * f j₂ p) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j₁ : Fin d, ∑ j₂ : Fin d, (if j₁ = j₂ then (1 : ℝ) else 0) * (f j₁ p * f j₂ p) := by
            simp_rw [hcol]
      _ = ∑ j : Fin d, (f j p) ^ 2 := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_eq_single j₁ (fun j₂ _ h21 => by rw [if_neg h21.symm, zero_mul])
              (fun h => absurd (Finset.mem_univ j₁) h), if_pos rfl, one_mul, sq]
  -- Step 2: Integrate `S(q)` over `S²` to get `S(p) = d / V₀ ≤ (ℓ + 1)² / V₀`.
  let V₀ : ℝ := (sphereMeasure Set.univ).toReal
  have hV₀_pos : 0 < V₀ :=
    ENNReal.toReal_pos sphereMeasure_univ_pos.ne' (measure_ne_top sphereMeasure Set.univ)
  have hS_val : (∑ i : Fin d, (f i p) ^ 2) * V₀ = (d : ℝ) := by
    have h1 : ∫ q, (∑ i : Fin d, (f i q) ^ 2) ∂sphereMeasure = (∑ i : Fin d, (f i p) ^ 2) * V₀ := by
      simp_rw [hS_const]
      rw [integral_const, smul_eq_mul, mul_comm]
      simp [V₀, Measure.real]
    have h2 : ∫ q, (∑ i : Fin d, (f i q) ^ 2) ∂sphereMeasure = (d : ℝ) := by
      rw [integral_finsetSum]
      · have hterm : ∀ i : Fin d, ∫ q, (f i q) ^ 2 ∂sphereMeasure = 1 := fun i => by
          have hsq : (fun q => (f i q) ^ 2) = fun q => f i q * f i q := by ext q; rw [sq]
          rw [hsq, ← inner_mkL2_mkL2 (hf_mem i) (hf_mem i), hf_eq i]
          change @inner ℝ (harmSub ℓ) _ (e i) (e i) = 1
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
        simp [hterm]
      · intro i _
        exact ((hf_cont i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    linarith
  have hd_le : (d : ℝ) ≤ (ℓ + 1 : ℝ) ^ 2 := by exact_mod_cast (finiteDimensional_harmSub ℓ).2
  have hS_le : ∑ i : Fin d, (f i p) ^ 2 ≤ ((ℓ + 1 : ℝ) ^ 2) / V₀ := by
    rw [le_div_iff₀ hV₀_pos, hS_val]; exact hd_le
  -- Step 3: Expand `H` in `e` and apply Cauchy–Schwarz.
  let a : Fin d → ℝ := fun i => e.repr ⟨evalL2 H, evalL2_mem_harmSub hH⟩ i
  have ha_sq : ∑ i : Fin d, (a i) ^ 2 = ‖evalL2 H‖ ^ 2 := by
    have hnorm : ‖e.repr ⟨evalL2 H, evalL2_mem_harmSub hH⟩‖ = ‖evalL2 H‖ :=
      e.repr.norm_map ⟨evalL2 H, evalL2_mem_harmSub hH⟩
    rw [← hnorm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp [a, Real.norm_eq_abs, sq_abs]
  have hH_pt : evalS2 H p = ∑ i : Fin d, a i * f i p := by
    have hrep := e.sum_repr ⟨evalL2 H, evalL2_mem_harmSub hH⟩
    have hval := congrArg Subtype.val hrep
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    have hmk : mkL2 (fun s => ∑ i : Fin d, a i * f i s) = ∑ i : Fin d, a i • (e i).1 := by
      have hstep : ∀ s : Finset (Fin d),
          mkL2 (fun x => ∑ i ∈ s, a i * f i x) = ∑ i ∈ s, a i • (e i).1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [mkL2_zero]
        | insert b s hb ih =>
          simp_rw [Finset.sum_insert hb]
          have h1 : MemLp (fun x => a b * f b x) 2 sphereMeasure := (hf_mem b).const_smul (a b)
          have h2 : MemLp (fun x => ∑ i ∈ s, a i * f i x) 2 sphereMeasure :=
            memLp_of_continuous (continuous_finsetSum _ fun i _ => continuous_const.mul (hf_cont i))
          rw [mkL2_add h1 h2, mkL2_smul (a b) (hf_mem b), hf_eq b, ih]
      exact hstep Finset.univ
    have hcont_rhs : Continuous (fun s => ∑ i : Fin d, a i * f i s) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hf_cont i)
    have heq := continuous_eq_of_mkL2_eq (evalS2_continuous H) hcont_rhs (by
      change evalL2 H = _; rw [← hval, hmk])
    exact congrFun heq p
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a (fun i => f i p)
  rw [← hH_pt, ha_sq] at hcs
  have hsq_bound : (evalS2 H p) ^ 2 ≤ (((ℓ + 1 : ℝ) / Real.sqrt V₀) * ‖evalL2 H‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hV₀_pos.le]
    calc (evalS2 H p) ^ 2
        ≤ ‖evalL2 H‖ ^ 2 * ∑ i : Fin d, (f i p) ^ 2 := hcs
      _ ≤ ‖evalL2 H‖ ^ 2 * (((ℓ + 1 : ℝ) ^ 2) / V₀) := mul_le_mul_of_nonneg_left hS_le (sq_nonneg _)
      _ = ((ℓ + 1 : ℝ) ^ 2 / V₀) * ‖evalL2 H‖ ^ 2 := by ring
  rw [← sq_abs] at hsq_bound
  have hrhs_nn : 0 ≤ ((ℓ + 1 : ℝ) / Real.sqrt V₀) * ‖evalL2 H‖ := by positivity
  nlinarith [abs_nonneg (evalS2 H p)]

private lemma harmPoly_rotDeriv_sup_bound {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ)
    (k : Fin 3) (p : S2) :
    |rotDeriv k (evalS2 H) p| ≤
      ((ℓ + 1 : ℝ) ^ 2 / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 H‖ := by
  have hrot : polyRot k H ∈ HarmPolySub ℓ :=
    ⟨polyRot_isHomogeneous hH.1 k, by
      show polyLap (polyRot k H) = 0
      rw [polyRot_comm_polyLap, show polyLap H = 0 from hH.2, map_zero]⟩
  have hnorm : ‖evalL2 (polyRot k H)‖ ≤ (ℓ + 1 : ℝ) * ‖evalL2 H‖ := by
    have h1 := norm_rotDeriv_harmPoly_le hH k
    have hlam : lam ℓ ≤ (ℓ + 1 : ℝ) ^ 2 := by unfold lam; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hsq : ‖evalL2 (polyRot k H)‖ ^ 2 ≤ ((ℓ + 1 : ℝ) * ‖evalL2 H‖) ^ 2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul_of_nonneg_right hlam (sq_nonneg _))
    nlinarith [norm_nonneg (evalL2 (polyRot k H)), mul_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1) (norm_nonneg (evalL2 H))]
  rw [rotDeriv_evalS2 k H p]
  calc |evalS2 (polyRot k H) p|
      ≤ ((ℓ + 1 : ℝ) / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 (polyRot k H)‖ :=
        harmPoly_sup_bound hrot p
    _ ≤ ((ℓ + 1 : ℝ) / Real.sqrt (sphereMeasure Set.univ).toReal) * ((ℓ + 1 : ℝ) * ‖evalL2 H‖) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ((ℓ + 1 : ℝ) ^ 2 / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 H‖ := by ring

private lemma harmPoly_rotDeriv2_sup_bound {ℓ : ℕ} {H : P3} (hH : H ∈ HarmPolySub ℓ)
    (j k : Fin 3) (p : S2) :
    |rotDeriv j (rotDeriv k (evalS2 H)) p| ≤
      ((ℓ + 1 : ℝ) ^ 3 / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 H‖ := by
  have hrot : polyRot k H ∈ HarmPolySub ℓ :=
    ⟨polyRot_isHomogeneous hH.1 k, by
      show polyLap (polyRot k H) = 0
      rw [polyRot_comm_polyLap, show polyLap H = 0 from hH.2, map_zero]⟩
  have hnorm : ‖evalL2 (polyRot k H)‖ ≤ (ℓ + 1 : ℝ) * ‖evalL2 H‖ := by
    have h1 := norm_rotDeriv_harmPoly_le hH k
    have hlam : lam ℓ ≤ (ℓ + 1 : ℝ) ^ 2 := by unfold lam; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hsq : ‖evalL2 (polyRot k H)‖ ^ 2 ≤ ((ℓ + 1 : ℝ) * ‖evalL2 H‖) ^ 2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul_of_nonneg_right hlam (sq_nonneg _))
    nlinarith [norm_nonneg (evalL2 (polyRot k H)), mul_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1) (norm_nonneg (evalL2 H))]
  have hfun : rotDeriv k (evalS2 H) = evalS2 (polyRot k H) := by ext q; exact rotDeriv_evalS2 k H q
  rw [hfun]
  calc |rotDeriv j (evalS2 (polyRot k H)) p|
      ≤ ((ℓ + 1 : ℝ) ^ 2 / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 (polyRot k H)‖ :=
        harmPoly_rotDeriv_sup_bound hrot j p
    _ ≤ ((ℓ + 1 : ℝ) ^ 2 / Real.sqrt (sphereMeasure Set.univ).toReal) * ((ℓ + 1 : ℝ) * ‖evalL2 H‖) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ((ℓ + 1 : ℝ) ^ 3 / Real.sqrt (sphereMeasure Set.univ).toReal) * ‖evalL2 H‖ := by ring

/-! Ambient gradient decomposition `D(radialExt y)(x) = ∑ k, radialExt (L_k y) x • A_clm k x`
and term-by-term Fréchet differentiation of uniformly bounded `C^1` series -/

private noncomputable def A_clm (k : Fin 3) (x : E3) : E3 →L[ℝ] ℝ :=
  match k.1 with
  | 0 => (‖x‖ ^ 2)⁻¹ • (x 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 -
      x 2 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)
  | 1 => (‖x‖ ^ 2)⁻¹ • (x 2 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 -
      x 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)
  | _ => (‖x‖ ^ 2)⁻¹ • (x 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 -
      x 1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)

private lemma A_clm_contDiffOn (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (A_clm k) {x : E3 | x ≠ 0} := by
  have hnorm2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => (‖x‖ ^ 2)⁻¹) {x : E3 | x ≠ 0} := by
    have hsq : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) {x : E3 | x ≠ 0} := by
      have hp : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => x i ^ 2) {x : E3 | x ≠ 0} := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.contDiffOn).pow 2
      exact ((hp 0).add (hp 1)).add (hp 2)
    have heq : Set.EqOn (fun x : E3 => ‖x‖ ^ 2) (fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) {x : E3 | x ≠ 0} :=
      fun x _ => e3_norm_sq x
    exact (hsq.congr heq).inv fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hcoord : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 => x i) {x : E3 | x ≠ 0} := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.contDiffOn
  fin_cases k
  · exact hnorm2.smul (((hcoord 1).smul contDiffOn_const).sub ((hcoord 2).smul contDiffOn_const))
  · exact hnorm2.smul (((hcoord 2).smul contDiffOn_const).sub ((hcoord 0).smul contDiffOn_const))
  · exact hnorm2.smul (((hcoord 0).smul contDiffOn_const).sub ((hcoord 1).smul contDiffOn_const))

private lemma fderiv_radialExt_eq_sum_A_clm {y : S2 → ℝ}
    (hy : ContDiffOn ℝ 1 (radialExt y) {x : E3 | x ≠ 0}) {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (radialExt y) x = ∑ k : Fin 3, radialExt (rotDeriv k y) x • A_clm k x := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hvec : (‖x‖ ^ 2) • v = (@inner ℝ E3 _ x v) • x +
      ((x 1 * v 2 - x 2 * v 1) • rotVec 0 x +
        (x 2 * v 0 - x 0 * v 2) • rotVec 1 x +
        (x 0 * v 1 - x 1 * v 0) • rotVec 2 x) := by
    have hsq := e3_norm_sq x
    have hdot : @inner ℝ E3 _ x v = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]
    rw [hsq, hdot]
    ext i
    fin_cases i <;>
      simp [rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk] <;> ring
  have happ := congrArg (fderiv ℝ (radialExt y) x) hvec
  simp only [map_add, map_smul, smul_eq_mul, euler_deg0_first hy hx, mul_zero, zero_add] at happ
  rw [← radialExt_rotDeriv_eq hy 0 hx, ← radialExt_rotDeriv_eq hy 1 hx,
    ← radialExt_rotDeriv_eq hy 2 hx] at happ
  rw [Fin.sum_univ_three]
  have hA0 : A_clm 0 x v = (‖x‖ ^ 2)⁻¹ * (x 1 * v 2 - x 2 * v 1) := by simp [A_clm]
  have hA1 : A_clm 1 x v = (‖x‖ ^ 2)⁻¹ * (x 2 * v 0 - x 0 * v 2) := by simp [A_clm]
  have hA2 : A_clm 2 x v = (‖x‖ ^ 2)⁻¹ * (x 0 * v 1 - x 1 * v 0) := by simp [A_clm]
  rw [hA0, hA1, hA2]
  have hmul : ‖x‖ ^ 2 * (radialExt (rotDeriv 0 y) x * ((‖x‖ ^ 2)⁻¹ * (x 1 * v 2 - x 2 * v 1)) +
      radialExt (rotDeriv 1 y) x * ((‖x‖ ^ 2)⁻¹ * (x 2 * v 0 - x 0 * v 2)) +
      radialExt (rotDeriv 2 y) x * ((‖x‖ ^ 2)⁻¹ * (x 0 * v 1 - x 1 * v 0))) =
      ‖x‖ ^ 2 * fderiv ℝ (radialExt y) x v := by
    rw [happ]; field_simp [hnx2]
  exact mul_left_cancel₀ hnx2 hmul.symm

private lemma norm_A_clm_le_on_shell (k : Fin 3) {x : E3} (hx1 : 1 / 2 < ‖x‖) (hx2 : ‖x‖ < 2) :
    ‖A_clm k x‖ ≤ 16 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hcoord_le : ∀ (z : E3) (i : Fin 3), |z i| ≤ ‖z‖ := fun z i => by
    have h := e3_norm_sq z
    have hsq : z i ^ 2 ≤ ‖z‖ ^ 2 := by
      fin_cases i
      · change z 0 ^ 2 ≤ ‖z‖ ^ 2; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
      · change z 1 ^ 2 ≤ ‖z‖ ^ 2; nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)]
      · change z 2 ^ 2 ≤ ‖z‖ ^ 2; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (z i), norm_nonneg z]
  have hinv : (‖x‖ ^ 2)⁻¹ ≤ 4 := by
    have hsq : (1 / 4 : ℝ) < ‖x‖ ^ 2 := by nlinarith
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq.le
    norm_num at this
    exact this
  have hinv_nn : 0 ≤ (‖x‖ ^ 2)⁻¹ := by positivity
  have hbound_pair : ∀ i j : Fin 3, |x i * v j - x j * v i| ≤ 4 * ‖v‖ := fun i j => by
    calc |x i * v j - x j * v i|
        ≤ |x i * v j| + |x j * v i| := abs_sub _ _
      _ = |x i| * |v j| + |x j| * |v i| := by rw [abs_mul, abs_mul]
      _ ≤ ‖x‖ * ‖v‖ + ‖x‖ * ‖v‖ :=
          add_le_add (mul_le_mul (hcoord_le x i) (hcoord_le v j) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (hcoord_le x j) (hcoord_le v i) (abs_nonneg _) (norm_nonneg _))
      _ ≤ 2 * ‖v‖ + 2 * ‖v‖ := by nlinarith [norm_nonneg v]
      _ = 4 * ‖v‖ := by ring
  fin_cases k
  · have hA : A_clm 0 x v = (‖x‖ ^ 2)⁻¹ * (x 1 * v 2 - x 2 * v 1) := by simp [A_clm]
    change |A_clm 0 x v| ≤ 16 * ‖v‖
    rw [hA, abs_mul, abs_of_nonneg hinv_nn]
    calc (‖x‖ ^ 2)⁻¹ * |x 1 * v 2 - x 2 * v 1| ≤ 4 * (4 * ‖v‖) :=
          mul_le_mul hinv (hbound_pair 1 2) (abs_nonneg _) (by norm_num)
      _ = 16 * ‖v‖ := by ring
  · have hA : A_clm 1 x v = (‖x‖ ^ 2)⁻¹ * (x 2 * v 0 - x 0 * v 2) := by simp [A_clm]
    change |A_clm 1 x v| ≤ 16 * ‖v‖
    rw [hA, abs_mul, abs_of_nonneg hinv_nn]
    calc (‖x‖ ^ 2)⁻¹ * |x 2 * v 0 - x 0 * v 2| ≤ 4 * (4 * ‖v‖) :=
          mul_le_mul hinv (hbound_pair 2 0) (abs_nonneg _) (by norm_num)
      _ = 16 * ‖v‖ := by ring
  · have hA : A_clm 2 x v = (‖x‖ ^ 2)⁻¹ * (x 0 * v 1 - x 1 * v 0) := by simp [A_clm]
    change |A_clm 2 x v| ≤ 16 * ‖v‖
    rw [hA, abs_mul, abs_of_nonneg hinv_nn]
    calc (‖x‖ ^ 2)⁻¹ * |x 0 * v 1 - x 1 * v 0| ≤ 4 * (4 * ‖v‖) :=
          mul_le_mul hinv (hbound_pair 0 1) (abs_nonneg _) (by norm_num)
      _ = 16 * ‖v‖ := by ring

/-- Self-contained MVT lemma for term-by-term Fréchet differentiation of uniformly bounded `C^1` series. -/
private lemma hasFDerivAt_tsum_of_bound {U : Set E3} (hU : IsOpen U)
    {F : ℕ → E3 → ℝ} {F' : ℕ → E3 → (E3 →L[ℝ] ℝ)} {M : ℕ → ℝ}
    (_hM_nn : ∀ ℓ, 0 ≤ M ℓ) (hM_sum : Summable M)
    (hF_sum : ∀ z ∈ U, Summable fun ℓ => F ℓ z)
    (hderiv : ∀ ℓ, ∀ z ∈ U, HasFDerivAt (F ℓ) (F' ℓ z) z)
    (hbound : ∀ ℓ, ∀ z ∈ U, ‖F' ℓ z‖ ≤ M ℓ)
    {x : E3} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∑' ℓ : ℕ, F ℓ z) (∑' ℓ : ℕ, F' ℓ x) x := by
  have hF'_sum : Summable fun ℓ => F' ℓ x :=
    Summable.of_norm_bounded hM_sum fun ℓ => hbound ℓ x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
  -- MVT on `Metric.ball x r`: `|F ℓ z - F ℓ x| ≤ M ℓ * ‖z - x‖`.
  have hmvt : ∀ ℓ, ∀ z ∈ Metric.ball x r, |F ℓ z - F ℓ x| ≤ M ℓ * ‖z - x‖ := by
    intro ℓ z hz
    let g : ℝ → ℝ := fun t => F ℓ (x + t • (z - x))
    have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (z - x) ∈ Metric.ball x r := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have hzx : ‖z - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      nlinarith [ht.2, norm_nonneg (z - x)]
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (F' ℓ (x + t • (z - x)) (z - x)) t := by
      intro t ht
      have hpath : HasDerivAt (fun s : ℝ => x + s • (z - x)) (z - x) t := by
        simpa using (hasDerivAt_id t).smul_const (z - x) |>.const_add x
      exact (hderiv ℓ _ (hr_sub (hmem_seg t ht))).comp_hasDerivAt t hpath
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht =>
      (hg_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t => F' ℓ (x + t • (z - x)) (z - x)) zero_lt_one hg_cont
      (fun t ht => hg_deriv t ⟨ht.1.le, ht.2.le⟩)
    have hEq : F ℓ z - F ℓ x = F' ℓ (x + c • (z - x)) (z - x) := by
      simp only [g, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
      exact hslope.symm
    rw [hEq, ← Real.norm_eq_abs]
    calc ‖F' ℓ (x + c • (z - x)) (z - x)‖
        ≤ ‖F' ℓ (x + c • (z - x))‖ * ‖z - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M ℓ * ‖z - x‖ := mul_le_mul_of_nonneg_right
            (hbound ℓ _ (hr_sub (hmem_seg c ⟨hc.1.le, hc.2.le⟩))) (norm_nonneg _)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have htail_t : Filter.Tendsto (fun N : ℕ => (∑' ℓ : ℕ, M ℓ) - ∑ ℓ ∈ Finset.range N, M ℓ)
      Filter.atTop (𝓝 0) := by
    have h1 := hM_sum.hasSum.tendsto_sum_nat
    have h2 := (tendsto_const_nhds (x := ∑' ℓ : ℕ, M ℓ)).sub h1
    rwa [sub_self] at h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_t (ε / 4) (by linarith)
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at hN0
  have htail_eq : ∑' k : ℕ, M (k + N) = (∑' ℓ : ℕ, M ℓ) - ∑ ℓ ∈ Finset.range N, M ℓ := by
    have hsplit := hM_sum.sum_add_tsum_nat_add N
    linarith
  have htail_lt : ∑' k : ℕ, M (k + N) < ε / 4 := by rw [htail_eq]; exact hN0.2
  -- Finite prefix `∑ ℓ ∈ range N, F ℓ` has Fréchet derivative `∑ ℓ ∈ range N, F' ℓ x`:
  have hfin_deriv : HasFDerivAt (fun z => ∑ ℓ ∈ Finset.range N, F ℓ z)
      (∑ ℓ ∈ Finset.range N, F' ℓ x) x :=
    HasFDerivAt.fun_sum fun ℓ _ => hderiv ℓ x hx
  have hfin_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfin_deriv)
    (half_pos hε)
  filter_upwards [hfin_o, Metric.ball_mem_nhds (0 : E3) hr_pos] with h hh_fin hh_ball
  have hxh_ball : x + h ∈ Metric.ball x r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh_ball
  have hxh_U : x + h ∈ U := hr_sub hxh_ball
  have hdiff_sum : Summable fun ℓ : ℕ => (F ℓ (x + h) - F ℓ x) - F' ℓ x h := by
    let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ h
    have hev_sum : Summable fun ℓ : ℕ => F' ℓ x h :=
      (hF'_sum.hasSum.map ev.toAddMonoidHom ev.continuous).summable
    exact ((hF_sum (x + h) hxh_U).sub (hF_sum x hx)).sub hev_sum
  have hL_apply : (∑' ℓ : ℕ, F' ℓ x) h = ∑' ℓ : ℕ, F' ℓ x h := by
    let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ h
    exact (hF'_sum.hasSum.map ev.toAddMonoidHom ev.continuous).tsum_eq.symm
  have htotal : (∑' ℓ : ℕ, F ℓ (x + h)) - (∑' ℓ : ℕ, F ℓ x) - (∑' ℓ : ℕ, F' ℓ x) h =
      ∑' ℓ : ℕ, ((F ℓ (x + h) - F ℓ x) - F' ℓ x h) := by
    let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ h
    have hev_sum : Summable fun ℓ : ℕ => F' ℓ x h :=
      (hF'_sum.hasSum.map ev.toAddMonoidHom ev.continuous).summable
    rw [hL_apply, ← ((hF_sum (x + h) hxh_U).tsum_sub (hF_sum x hx)),
      ← (((hF_sum (x + h) hxh_U).sub (hF_sum x hx)).tsum_sub hev_sum)]
  rw [htotal, ← hdiff_sum.sum_add_tsum_nat_add N]
  have hpre_eq : ∑ ℓ ∈ Finset.range N, ((F ℓ (x + h) - F ℓ x) - F' ℓ x h) =
      (∑ ℓ ∈ Finset.range N, F ℓ (x + h)) - (∑ ℓ ∈ Finset.range N, F ℓ x) -
        (∑ ℓ ∈ Finset.range N, F' ℓ x) h := by
    simp [Finset.sum_sub_distrib]
  have htail_norm_le : ‖∑' k : ℕ, ((F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h)‖ ≤
      (ε / 2) * ‖h‖ := by
    have hpt_bd : ∀ k : ℕ, ‖(F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h‖ ≤
        (2 * ‖h‖) * M (k + N) := fun k => by
      have h1 : ‖F (k + N) (x + h) - F (k + N) x‖ ≤ M (k + N) * ‖h‖ := by
        simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt (k + N) (x + h) hxh_ball
      have h2 : ‖F' (k + N) x h‖ ≤ M (k + N) * ‖h‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound (k + N) x hx) (norm_nonneg h))
      calc ‖(F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h‖
          ≤ ‖F (k + N) (x + h) - F (k + N) x‖ + ‖F' (k + N) x h‖ := norm_sub_le _ _
        _ ≤ M (k + N) * ‖h‖ + M (k + N) * ‖h‖ := add_le_add h1 h2
        _ = (2 * ‖h‖) * M (k + N) := by ring
    have hM_shift : Summable fun k : ℕ => M (k + N) := (summable_nat_add_iff N).mpr hM_sum
    have hnorm_sum : Summable fun k : ℕ => ‖(F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_bd (hM_shift.mul_left (2 * ‖h‖))
    calc ‖∑' k : ℕ, ((F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h)‖
        ≤ ∑' k : ℕ, ‖(F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (2 * ‖h‖) * M (k + N) :=
          hnorm_sum.tsum_le_tsum hpt_bd (hM_shift.mul_left (2 * ‖h‖))
      _ = (2 * ‖h‖) * ∑' k : ℕ, M (k + N) := tsum_mul_left
      _ ≤ (2 * ‖h‖) * (ε / 4) := mul_le_mul_of_nonneg_left htail_lt.le (by positivity)
      _ = (ε / 2) * ‖h‖ := by ring
  calc ‖(∑ ℓ ∈ Finset.range N, ((F ℓ (x + h) - F ℓ x) - F' ℓ x h)) +
          ∑' k : ℕ, ((F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h)‖
      ≤ ‖∑ ℓ ∈ Finset.range N, ((F ℓ (x + h) - F ℓ x) - F' ℓ x h)‖ +
          ‖∑' k : ℕ, ((F (k + N) (x + h) - F (k + N) x) - F' (k + N) x h)‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add (by rwa [hpre_eq]) htail_norm_le
    _ = ε * ‖h‖ := by ring

private lemma tsum_radialExt_differentiable {y : ℕ → S2 → ℝ} {M₀ M₁ : ℕ → ℝ}
    (hy_c1 : ∀ ℓ, ContDiffOn ℝ 1 (radialExt (y ℓ)) {x : E3 | x ≠ 0})
    (hM₀_sum : Summable M₀) (hM₁_nn : ∀ ℓ, 0 ≤ M₁ ℓ) (hM₁_sum : Summable M₁)
    (hbd₀ : ∀ ℓ p, |y ℓ p| ≤ M₀ ℓ)
    (hbd₁ : ∀ ℓ k p, |rotDeriv k (y ℓ) p| ≤ M₁ ℓ) :
    let U : Set E3 := {x : E3 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}
    let ySum : S2 → ℝ := fun p => ∑' ℓ : ℕ, y ℓ p
    let vSum : Fin 3 → S2 → ℝ := fun k p => ∑' ℓ : ℕ, rotDeriv k (y ℓ) p
    (∀ x ∈ U, HasFDerivAt (radialExt ySum) (∑ k : Fin 3, radialExt (vSum k) x • A_clm k x) x) ∧
    (∀ k p, rotDeriv k ySum p = vSum k p) := by
  intro U ySum vSum
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_ne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by
    have := hz.1; simp [h0] at this; linarith
  have hF_sum : ∀ z ∈ U, Summable fun ℓ => radialExt (y ℓ) z := fun z hz => by
    refine Summable.of_norm_bounded hM₀_sum fun ℓ => ?_
    rw [radialExt_eq_of_ne_zero _ (hU_ne z hz), Real.norm_eq_abs]
    exact hbd₀ ℓ (radialProj z)
  have hF'_bd : ∀ ℓ, ∀ z ∈ U, ‖fderiv ℝ (radialExt (y ℓ)) z‖ ≤ 48 * M₁ ℓ := fun ℓ z hz => by
    rw [fderiv_radialExt_eq_sum_A_clm (hy_c1 ℓ) (hU_ne z hz)]
    calc ‖∑ k : Fin 3, radialExt (rotDeriv k (y ℓ)) z • A_clm k z‖
        ≤ ∑ k : Fin 3, ‖radialExt (rotDeriv k (y ℓ)) z • A_clm k z‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, M₁ ℓ * 16 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, radialExt_eq_of_ne_zero _ (hU_ne z hz), Real.norm_eq_abs]
          exact mul_le_mul (hbd₁ ℓ k (radialProj z)) (norm_A_clm_le_on_shell k hz.1 hz.2)
            (norm_nonneg _) (hM₁_nn ℓ)
      _ = 48 * M₁ ℓ := by simp; ring
  have hderiv : ∀ x ∈ U, HasFDerivAt (radialExt ySum)
      (∑ k : Fin 3, radialExt (vSum k) x • A_clm k x) x := by
    intro x hx
    have h1 := hasFDerivAt_tsum_of_bound hU_open
      (fun ℓ => mul_nonneg (by norm_num) (hM₁_nn ℓ)) (hM₁_sum.mul_left 48) hF_sum
      (fun ℓ z hz => ((hy_c1 ℓ).contDiffAt (isOpen_ne.mem_nhds (hU_ne z hz))).differentiableAt (by norm_num) |>.hasFDerivAt)
      hF'_bd hx
    have hev : (fun z => ∑' ℓ : ℕ, radialExt (y ℓ) z) =ᶠ[𝓝 x] radialExt ySum := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      rw [radialExt_eq_of_ne_zero _ (hU_ne z hz)]
      simp_rw [radialExt_eq_of_ne_zero _ (hU_ne z hz)]
      rfl
    have hL_eq : (∑' ℓ : ℕ, fderiv ℝ (radialExt (y ℓ)) x) =
        ∑ k : Fin 3, radialExt (vSum k) x • A_clm k x := by
      simp_rw [fderiv_radialExt_eq_sum_A_clm (hy_c1 _) (hU_ne x hx)]
      have hterm_sum : ∀ k : Fin 3, Summable fun ℓ : ℕ => radialExt (rotDeriv k (y ℓ)) x • A_clm k x := fun k => by
        refine Summable.of_norm_bounded (hM₁_sum.mul_right 16) fun ℓ => ?_
        rw [norm_smul, radialExt_eq_of_ne_zero _ (hU_ne x hx), Real.norm_eq_abs]
        exact mul_le_mul (hbd₁ ℓ k (radialProj x)) (norm_A_clm_le_on_shell k hx.1 hx.2)
          (norm_nonneg _) (hM₁_nn ℓ)
      have htsum_k : ∀ k : Fin 3,
          (∑' ℓ : ℕ, radialExt (rotDeriv k (y ℓ)) x • A_clm k x) =
            radialExt (vSum k) x • A_clm k x := fun k => by
        have hsc_sum : Summable fun ℓ : ℕ => radialExt (rotDeriv k (y ℓ)) x :=
          Summable.of_norm_bounded hM₁_sum fun ℓ => by
            rw [radialExt_eq_of_ne_zero _ (hU_ne x hx), Real.norm_eq_abs]
            exact hbd₁ ℓ k (radialProj x)
        have hsmul : HasSum (fun ℓ : ℕ => radialExt (rotDeriv k (y ℓ)) x • A_clm k x)
            ((∑' ℓ : ℕ, radialExt (rotDeriv k (y ℓ)) x) • A_clm k x) :=
          hsc_sum.hasSum.smul_const (A_clm k x)
        rw [hsmul.tsum_eq, radialExt_eq_of_ne_zero _ (hU_ne x hx)]
        congr 1
        simp_rw [radialExt_eq_of_ne_zero _ (hU_ne x hx)]
        rfl
      simp_rw [Fin.sum_univ_three]
      rw [((hterm_sum 0).add (hterm_sum 1)).tsum_add (hterm_sum 2),
        (hterm_sum 0).tsum_add (hterm_sum 1), htsum_k 0, htsum_k 1, htsum_k 2]
    rw [hL_eq] at h1
    exact h1.congr_of_eventuallyEq hev.symm
  refine ⟨hderiv, fun k p => ?_⟩
  have hpU : p.1 ∈ U := by show 1 / 2 < ‖p.1‖ ∧ ‖p.1‖ < 2; rw [sphere_norm p]; constructor <;> norm_num
  have h1 := hasFDerivAt_tsum_of_bound hU_open
    (fun ℓ => mul_nonneg (by norm_num) (hM₁_nn ℓ)) (hM₁_sum.mul_left 48) hF_sum
    (fun ℓ z hz => ((hy_c1 ℓ).contDiffAt (isOpen_ne.mem_nhds (hU_ne z hz))).differentiableAt (by norm_num) |>.hasFDerivAt)
    hF'_bd hpU
  have hev : (fun z => ∑' ℓ : ℕ, radialExt (y ℓ) z) =ᶠ[𝓝 p.1] radialExt ySum := by
    filter_upwards [hU_open.mem_nhds hpU] with z hz
    rw [radialExt_eq_of_ne_zero _ (hU_ne z hz)]
    simp_rw [radialExt_eq_of_ne_zero _ (hU_ne z hz)]
    rfl
  have hf_eq := (h1.congr_of_eventuallyEq hev.symm).fderiv
  rw [rotDeriv, hf_eq]
  have hF'_sum : Summable fun ℓ => fderiv ℝ (radialExt (y ℓ)) p.1 :=
    Summable.of_norm_bounded (hM₁_sum.mul_left 48) fun ℓ => hF'_bd ℓ p.1 hpU
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (rotVec k p.1)
  exact (hF'_sum.hasSum.map ev.toAddMonoidHom ev.continuous).tsum_eq.symm

private lemma harmSeries_c2 {u : L2S2} (hu8 : InHs 8 u) {H : ℕ → P3}
    (hH_mem : ∀ ℓ, H ℓ ∈ HarmPolySub ℓ) (hH_eq : ∀ ℓ, evalL2 (H ℓ) = projH ℓ u) :
    let u_rep : S2 → ℝ := fun p => ∑' ℓ : ℕ, evalS2 (H ℓ) p
    ContDiffOn ℝ 2 (radialExt u_rep) {x : E3 | x ≠ 0} ∧
    (∀ k p, rotDeriv k u_rep p = ∑' ℓ : ℕ, rotDeriv k (evalS2 (H ℓ)) p) ∧
    (∀ k p, rotDeriv k (rotDeriv k u_rep) p = ∑' ℓ : ℕ, rotDeriv k (rotDeriv k (evalS2 (H ℓ))) p) := by
  intro u_rep
  let y : ℕ → S2 → ℝ := fun ℓ => evalS2 (H ℓ)
  let cV : ℝ := (Real.sqrt (sphereMeasure Set.univ).toReal)⁻¹
  let M1 : ℕ → ℝ := fun ℓ => cV * ((ℓ + 1 : ℝ) ^ 1 * ‖projH ℓ u‖)
  let M2 : ℕ → ℝ := fun ℓ => cV * ((ℓ + 1 : ℝ) ^ 2 * ‖projH ℓ u‖)
  let M3 : ℕ → ℝ := fun ℓ => cV * ((ℓ + 1 : ℝ) ^ 3 * ‖projH ℓ u‖)
  have hM2_nn : ∀ ℓ, 0 ≤ M2 ℓ := fun ℓ => by positivity
  have hM3_nn : ∀ ℓ, 0 ≤ M3 ℓ := fun ℓ => by positivity
  have hM1_sum : Summable M1 := (summable_pow_mul_norm_projH hu8 1 (by omega)).mul_left cV
  have hM2_sum : Summable M2 := (summable_pow_mul_norm_projH hu8 2 (by omega)).mul_left cV
  have hM3_sum : Summable M3 := (summable_pow_mul_norm_projH hu8 3 (by omega)).mul_left cV
  have hbd0 : ∀ ℓ p, |y ℓ p| ≤ M1 ℓ := fun ℓ p => by
    have h := harmPoly_sup_bound (hH_mem ℓ) p
    rw [hH_eq ℓ] at h
    exact h.trans_eq (by dsimp only [M1, cV]; ring)
  have hbd1 : ∀ ℓ k p, |rotDeriv k (y ℓ) p| ≤ M2 ℓ := fun ℓ k p => by
    have h := harmPoly_rotDeriv_sup_bound (hH_mem ℓ) k p
    rw [hH_eq ℓ] at h
    exact h.trans_eq (by dsimp only [M2, cV]; ring)
  have hbd2 : ∀ ℓ j k p, |rotDeriv j (rotDeriv k (y ℓ)) p| ≤ M3 ℓ := fun ℓ j k p => by
    have h := harmPoly_rotDeriv2_sup_bound (hH_mem ℓ) j k p
    rw [hH_eq ℓ] at h
    exact h.trans_eq (by dsimp only [M3, cV]; ring)
  let v : Fin 3 → S2 → ℝ := fun k p => ∑' ℓ : ℕ, rotDeriv k (y ℓ) p
  let w : Fin 3 → Fin 3 → S2 → ℝ := fun j k p => ∑' ℓ : ℕ, rotDeriv j (rotDeriv k (y ℓ)) p
  let U : Set E3 := {x : E3 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_ne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by have := hz.1; simp [h0] at this; linarith
  have hw_cont : ∀ j k, Continuous (w j k) := fun j k =>
    continuous_tsum
      (fun ℓ => continuous_of_contDiffOn_radialExt
        (rotDeriv_isSmoothOnS2 (rotDeriv_isSmoothOnS2 (poly_isSmoothOnS2 (H ℓ)) k) j))
      hM3_sum (fun ℓ p => by simpa [Real.norm_eq_abs] using hbd2 ℓ j k p)
  have hstep1 := tsum_radialExt_differentiable
    (fun ℓ => (poly_isSmoothOnS2 (H ℓ)).of_le (by exact_mod_cast le_top))
    hM1_sum hM2_nn hM2_sum hbd0 hbd1
  have hstep2 : ∀ k : Fin 3,
      (∀ x ∈ U, HasFDerivAt (radialExt (v k)) (∑ j : Fin 3, radialExt (w j k) x • A_clm j x) x) ∧
      (∀ j p, rotDeriv j (v k) p = w j k p) := fun k =>
    tsum_radialExt_differentiable
      (fun ℓ => (rotDeriv_isSmoothOnS2 (poly_isSmoothOnS2 (H ℓ)) k).of_le (by exact_mod_cast le_top))
      hM2_sum hM3_nn hM3_sum (fun ℓ p => hbd1 ℓ k p) (fun ℓ j p => hbd2 ℓ j k p)
  have hv_c1 : ∀ k : Fin 3, ContDiffOn ℝ 1 (radialExt (v k)) U := by
    intro k
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun x hx => ((hstep2 k).1 x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have heq : Set.EqOn (fderiv ℝ (radialExt (v k)))
        (fun x => ∑ j : Fin 3, radialExt (w j k) x • A_clm j x) U := fun x hx =>
      ((hstep2 k).1 x hx).fderiv
    refine ContinuousOn.congr ?_ heq
    have hterm_c : ∀ j : Fin 3, ContinuousOn (fun x => radialExt (w j k) x • A_clm j x) U := fun j => by
      have hw_rad : ContinuousOn (radialExt (w j k)) U := by
        have heq_w : Set.EqOn (radialExt (w j k)) (fun x => w j k (radialProj x)) U :=
          fun x hx => radialExt_eq_of_ne_zero _ (hU_ne x hx)
        exact ((hw_cont j k).comp_continuousOn (continuousOn_radialProj.mono hU_ne)).congr heq_w
      exact hw_rad.smul ((A_clm_contDiffOn j).continuousOn.mono hU_ne)
    simp_rw [Fin.sum_univ_three]
    exact ((hterm_c 0).add (hterm_c 1)).add (hterm_c 2)
  have hu_rep_c2_U : ContDiffOn ℝ 2 (radialExt u_rep) U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun x hx => (hstep1.1 x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have heq : Set.EqOn (fderiv ℝ (radialExt u_rep))
        (fun x => ∑ k : Fin 3, radialExt (v k) x • A_clm k x) U := fun x hx =>
      (hstep1.1 x hx).fderiv
    refine ContDiffOn.congr ?_ heq
    exact ContDiffOn.sum fun k _ => (hv_c1 k).smul
      (((A_clm_contDiffOn k).of_le (by exact_mod_cast le_top)).mono hU_ne)
  have hu_rep_c2 : ContDiffOn ℝ 2 (radialExt u_rep) {x : E3 | x ≠ 0} := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hscaled_mem : ‖x‖⁻¹ • x ∈ U := by
      show 1 / 2 < ‖‖x‖⁻¹ • x‖ ∧ ‖‖x‖⁻¹ • x‖ < 2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      constructor <;> norm_num
    have hscale_c : ContDiffAt ℝ 2 (fun z : E3 => ‖x‖⁻¹ • z) x :=
      ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E3).contDiff.contDiffAt
    have hcomp : ContDiffAt ℝ 2 (fun z : E3 => radialExt u_rep (‖x‖⁻¹ • z)) x :=
      (hu_rep_c2_U.contDiffAt (hU_open.mem_nhds hscaled_mem)).comp x hscale_c
    have hev : radialExt u_rep =ᶠ[𝓝 x] fun z : E3 => radialExt u_rep (‖x‖⁻¹ • z) := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with z hz
      exact (radialExt_smul_pos u_rep hz (inv_pos.mpr hnx)).symm
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  have hrot1 : ∀ k p, rotDeriv k u_rep p = v k p := fun k p => hstep1.2 k p
  have hrot2 : ∀ k p, rotDeriv k (rotDeriv k u_rep) p = w k k p := fun k p => by
    have hfun : rotDeriv k u_rep = v k := funext (hrot1 k)
    rw [hfun]; exact (hstep2 k).2 k p
  exact ⟨hu_rep_c2, hrot1, hrot2⟩

private lemma harmSeries_mkL2 {u : L2S2} (hu8 : InHs 8 u) {H : ℕ → P3}
    (hH_mem : ∀ ℓ, H ℓ ∈ HarmPolySub ℓ) (hH_eq : ∀ ℓ, evalL2 (H ℓ) = projH ℓ u) :
    mkL2 (fun p => ∑' ℓ : ℕ, evalS2 (H ℓ) p) = u := by
  let y : ℕ → S2 → ℝ := fun ℓ => evalS2 (H ℓ)
  let u_rep : S2 → ℝ := fun p => ∑' ℓ : ℕ, y ℓ p
  let cV : ℝ := (Real.sqrt (sphereMeasure Set.univ).toReal)⁻¹
  let M1 : ℕ → ℝ := fun ℓ => cV * ((ℓ + 1 : ℝ) ^ 1 * ‖projH ℓ u‖)
  have hM1_nn : ∀ ℓ, 0 ≤ M1 ℓ := fun ℓ => by positivity
  have hM1_sum : Summable M1 := (summable_pow_mul_norm_projH hu8 1 (by omega)).mul_left cV
  have hbd0 : ∀ ℓ p, |y ℓ p| ≤ M1 ℓ := fun ℓ p => by
    have h := harmPoly_sup_bound (hH_mem ℓ) p
    rw [hH_eq ℓ] at h
    exact h.trans_eq (by dsimp only [M1, cV]; ring)
  have hu_rep_cont : Continuous u_rep :=
    continuous_tsum (fun ℓ => evalS2_continuous (H ℓ)) hM1_sum
      (fun ℓ p => by simpa [Real.norm_eq_abs] using hbd0 ℓ p)
  have ht_unif : Filter.Tendsto (fun N : ℕ => mkL2 (fun p => ∑ ℓ ∈ Finset.range N, y ℓ p))
      Filter.atTop (𝓝 (mkL2 u_rep)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V₀ : ℝ := (sphereMeasure Set.univ).toReal
    have hV₀_pos : 0 < V₀ :=
      ENNReal.toReal_pos sphereMeasure_univ_pos.ne' (measure_ne_top sphereMeasure Set.univ)
    have htail : Filter.Tendsto (fun N : ℕ => (∑' ℓ : ℕ, M1 ℓ) - ∑ ℓ ∈ Finset.range N, M1 ℓ)
        Filter.atTop (𝓝 0) := by
      have h1 := hM1_sum.hasSum.tendsto_sum_nat
      have h2 := (tendsto_const_nhds (x := ∑' ℓ : ℕ, M1 ℓ)).sub h1
      rwa [sub_self] at h2
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail (ε / (Real.sqrt V₀ + 1)) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have hbd := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_lt] at hbd
    have htail_eq : ∑' k : ℕ, M1 (k + N) = (∑' ℓ : ℕ, M1 ℓ) - ∑ ℓ ∈ Finset.range N, M1 ℓ := by
      have hsplit := hM1_sum.sum_add_tsum_nat_add N; linarith
    have hpt : ∀ p : S2, |u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p| ≤ ∑' k : ℕ, M1 (k + N) := by
      intro p
      have hy_sum : Summable fun ℓ : ℕ => y ℓ p :=
        Summable.of_norm_bounded hM1_sum fun ℓ => by
          simpa [Real.norm_eq_abs] using hbd0 ℓ p
      have hdiff : u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p = ∑' k : ℕ, y (k + N) p := by
        have := hy_sum.sum_add_tsum_nat_add N; change (∑' ℓ, y ℓ p) - _ = _; linarith
      rw [hdiff, ← Real.norm_eq_abs]
      have hM1_shift : Summable fun k : ℕ => M1 (k + N) := (summable_nat_add_iff N).mpr hM1_sum
      have hny_sum : Summable fun k : ℕ => ‖y (k + N) p‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by simpa [Real.norm_eq_abs] using hbd0 (k + N) p) hM1_shift
      exact (norm_tsum_le_tsum_norm hny_sum).trans
        (hny_sum.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hbd0 (k + N) p) hM1_shift)
    set δ : ℝ := ∑' k : ℕ, M1 (k + N)
    have hδ_nn : 0 ≤ δ := tsum_nonneg fun k => hM1_nn (k + N)
    have hδ_lt : δ < ε / (Real.sqrt V₀ + 1) := by rw [htail_eq]; exact hbd.2
    rw [dist_eq_norm, norm_sub_rev]
    have hsub_mem : MemLp (fun p => ∑ ℓ ∈ Finset.range N, y ℓ p) 2 sphereMeasure :=
      memLp_of_continuous (continuous_finsetSum _ fun ℓ _ => evalS2_continuous (H ℓ))
    rw [← mkL2_sub (memLp_of_continuous hu_rep_cont) hsub_mem]
    have hsq : ‖mkL2 (fun p => u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p)‖ ^ 2 ≤ δ ^ 2 * V₀ := by
      rw [← real_inner_self_eq_norm_sq]
      change @inner ℝ L2S2 _ (mkL2 (u_rep - fun p => ∑ ℓ ∈ Finset.range N, y ℓ p))
          (mkL2 (u_rep - fun p => ∑ ℓ ∈ Finset.range N, y ℓ p)) ≤ δ ^ 2 * V₀
      rw [inner_mkL2_mkL2 ((memLp_of_continuous hu_rep_cont).sub hsub_mem) ((memLp_of_continuous hu_rep_cont).sub hsub_mem)]
      have hle : ∫ p, (u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p) *
            (u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p) ∂sphereMeasure ≤
          ∫ _p : S2, δ ^ 2 ∂sphereMeasure := by
        refine integral_mono ?_ (integrable_const _) fun p => ?_
        · exact ((hu_rep_cont.sub (continuous_finsetSum _ fun ℓ _ => evalS2_continuous (H ℓ))).mul
            (hu_rep_cont.sub (continuous_finsetSum _ fun ℓ _ => evalS2_continuous (H ℓ)))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · rw [← sq, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p)]) (hpt p)
      refine hle.trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm]; simp [V₀, Measure.real]
    have hnorm_le : ‖mkL2 (fun p => u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p)‖ ≤ δ * Real.sqrt V₀ := by
      have hsq' : ‖mkL2 (fun p => u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p)‖ ^ 2 ≤ (δ * Real.sqrt V₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hV₀_pos.le]; exact hsq
      nlinarith [norm_nonneg (mkL2 (fun p => u_rep p - ∑ ℓ ∈ Finset.range N, y ℓ p)),
        mul_nonneg hδ_nn (Real.sqrt_nonneg V₀)]
    have hmul_lt : δ * Real.sqrt V₀ < ε := by
      calc δ * Real.sqrt V₀ ≤ δ * (Real.sqrt V₀ + 1) := by nlinarith
        _ < (ε / (Real.sqrt V₀ + 1)) * (Real.sqrt V₀ + 1) :=
            mul_lt_mul_of_pos_right hδ_lt (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    exact lt_of_le_of_lt hnorm_le hmul_lt
  have ht_proj : Filter.Tendsto (fun N : ℕ => mkL2 (fun p => ∑ ℓ ∈ Finset.range N, y ℓ p))
      Filter.atTop (𝓝 u) := by
    refine (tendsto_sum_projH u).congr fun N => ?_
    induction N with
    | zero => simp [mkL2_zero]
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      have h1 : MemLp (fun p => ∑ ℓ ∈ Finset.range k, y ℓ p) 2 sphereMeasure :=
        memLp_of_continuous (continuous_finsetSum _ fun ℓ _ => evalS2_continuous (H ℓ))
      rw [mkL2_add h1 (evalS2_memLp (H k)), ih, show mkL2 (y k) = evalL2 (H k) from rfl, hH_eq k]
  exact tendsto_nhds_unique ht_unif ht_proj

private lemma kerOp_series_pde {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    {u : L2S2} (hu : u ∈ kerOp (poincareCompactification n P Q)) (hu8 : InHs 8 u)
    {H : ℕ → P3} (hH_mem : ∀ ℓ, H ℓ ∈ HarmPolySub ℓ) (hH_eq : ∀ ℓ, evalL2 (H ℓ) = projH ℓ u)
    {u_rep : S2 → ℝ}
    (hu_rep_c2 : ContDiffOn ℝ 2 (radialExt u_rep) {x : E3 | x ≠ 0})
    (hrot1 : ∀ k p, rotDeriv k u_rep p = ∑' ℓ : ℕ, rotDeriv k (evalS2 (H ℓ)) p)
    (hrot2 : ∀ k p, rotDeriv k (rotDeriv k u_rep) p = ∑' ℓ : ℕ, rotDeriv k (rotDeriv k (evalS2 (H ℓ))) p) :
    ∀ p : S2, dirDeriv (poincareCompactification n P Q) u_rep p + laplacianS2 u_rep p = 0 := by
  set X := poincareCompactification n P Q
  let y : ℕ → S2 → ℝ := fun ℓ => evalS2 (H ℓ)
  let cV : ℝ := (Real.sqrt (sphereMeasure Set.univ).toReal)⁻¹
  let M2 : ℕ → ℝ := fun ℓ => cV * ((ℓ + 1 : ℝ) ^ 2 * ‖projH ℓ u‖)
  let M3 : ℕ → ℝ := fun ℓ => cV * ((ℓ + 1 : ℝ) ^ 3 * ‖projH ℓ u‖)
  have hM2_nn : ∀ ℓ, 0 ≤ M2 ℓ := fun ℓ => by positivity
  have hM3_nn : ∀ ℓ, 0 ≤ M3 ℓ := fun ℓ => by positivity
  have hM2_sum : Summable M2 := (summable_pow_mul_norm_projH hu8 2 (by omega)).mul_left cV
  have hM3_sum : Summable M3 := (summable_pow_mul_norm_projH hu8 3 (by omega)).mul_left cV
  have hbd1 : ∀ ℓ k p, |rotDeriv k (y ℓ) p| ≤ M2 ℓ := fun ℓ k p => by
    have h := harmPoly_rotDeriv_sup_bound (hH_mem ℓ) k p
    rw [hH_eq ℓ] at h
    exact h.trans_eq (by dsimp only [M2, cV]; ring)
  have hbd2 : ∀ ℓ j k p, |rotDeriv j (rotDeriv k (y ℓ)) p| ≤ M3 ℓ := fun ℓ j k p => by
    have h := harmPoly_rotDeriv2_sup_bound (hH_mem ℓ) j k p
    rw [hH_eq ℓ] at h
    exact h.trans_eq (by dsimp only [M3, cV]; ring)
  have hv_cont : ∀ k, Continuous (rotDeriv k u_rep) := fun k =>
    continuous_of_contDiffOn_radialExt (contDiffOn_rotDeriv (m := 1) (by simpa using hu_rep_c2) k)
  have hw_cont : ∀ k, Continuous (rotDeriv k (rotDeriv k u_rep)) := fun k =>
    continuous_of_contDiffOn_radialExt
      (contDiffOn_rotDeriv (m := 0) (by simpa using contDiffOn_rotDeriv (m := 1) (by simpa using hu_rep_c2) k) k)
  have hop_cont : Continuous (fun p => dirDeriv X u_rep p + laplacianS2 u_rep p) := by
    have hfun : (fun p => dirDeriv X u_rep p + laplacianS2 u_rep p) =
        fun p => (∑ k : Fin 3, evalS2 (qPoly n P Q k) p * rotDeriv k u_rep p) +
          ∑ k : Fin 3, rotDeriv k (rotDeriv k u_rep) p := by
      ext p; rw [dirDeriv_poincare, casimir_identity hu_rep_c2 p]; rfl
    rw [hfun]
    exact (continuous_finsetSum _ fun k _ => (evalS2_continuous _).mul (hv_cont k)).add
      (continuous_finsetSum _ fun k _ => hw_cont k)
  have hop_zero_L2 : mkL2 (fun p => dirDeriv X u_rep p + laplacianS2 u_rep p) = 0 := by
    refine eq_zero_of_inner_smooth_eq_zero fun φ hφ => ?_
    have hφ_cont : Continuous φ := continuous_of_contDiffOn_radialExt hφ
    have hφ_mem : MemLp φ 2 sphereMeasure := memLp_of_continuous hφ_cont
    rw [inner_mkL2_mkL2 (memLp_of_continuous hop_cont) hφ_mem]
    let S_op : ℕ → S2 → ℝ := fun N p =>
      ∑ ℓ ∈ Finset.range N, (dirDeriv X (y ℓ) p + laplacianS2 (y ℓ) p)
    have hS_op_int : ∀ N : ℕ, ∫ p, S_op N p * φ p ∂sphereMeasure =
        @inner ℝ L2S2 _ (∑ ℓ ∈ Finset.range N, projH ℓ u) (mkL2 (adjOp X φ)) := by
      intro N
      have h1 : (fun p => S_op N p * φ p) =
          fun p => ∑ ℓ ∈ Finset.range N, (dirDeriv X (y ℓ) p + laplacianS2 (y ℓ) p) * φ p := by
        ext p; simp [S_op, Finset.sum_mul]
      rw [h1, integral_finsetSum, sum_inner]
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hadj := integral_op_poincare_eq_adj n P Q (poly_isSmoothOnS2 (H ℓ)) hφ
        change ∫ p, (dirDeriv X (y ℓ) p + laplacianS2 (y ℓ) p) * φ p ∂sphereMeasure =
            ∫ p, y ℓ p * adjOp X φ p ∂sphereMeasure at hadj
        rw [hadj, ← hH_eq ℓ, evalL2,
          inner_mkL2_mkL2 (evalS2_memLp (H ℓ))
            (memLp_of_continuous (continuous_of_contDiffOn_radialExt (adjOp_poincare_isSmoothOnS2 n P Q hφ)))]
      · intro ℓ _
        have hcont_ℓ : Continuous (fun p => (dirDeriv X (y ℓ) p + laplacianS2 (y ℓ) p) * φ p) := by
          have hdir_c : Continuous (dirDeriv X (y ℓ)) := by
            have hEq : dirDeriv X (y ℓ) = fun p => ∑ k : Fin 3, evalS2 (qPoly n P Q k) p * rotDeriv k (y ℓ) p := by
              ext p; exact dirDeriv_poincare n P Q (y ℓ) p
            rw [hEq]
            exact continuous_finsetSum _ fun k _ =>
              (evalS2_continuous _).mul (continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 (poly_isSmoothOnS2 (H ℓ)) k))
          exact (hdir_c.add (continuous_of_contDiffOn_radialExt (laplacianS2_isSmoothOnS2 (poly_isSmoothOnS2 (H ℓ))))).mul hφ_cont
        exact hcont_ℓ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ht_rhs : Filter.Tendsto (fun N => ∫ p, S_op N p * φ p ∂sphereMeasure) Filter.atTop (𝓝 0) := by
      simp_rw [hS_op_int]
      have hlim : Filter.Tendsto
          (fun N => @inner ℝ L2S2 _ (∑ ℓ ∈ Finset.range N, projH ℓ u) (mkL2 (adjOp X φ)))
          Filter.atTop (𝓝 (@inner ℝ L2S2 _ u (mkL2 (adjOp X φ)))) :=
        (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp (tendsto_sum_projH u)
      have h0 : @inner ℝ L2S2 _ u (mkL2 (adjOp X φ)) = 0 := hu.2 φ hφ
      rwa [h0] at hlim
    obtain ⟨Bφ, hBφ⟩ := exists_bound_on_S2 hφ_cont
    have hBq : ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ k : Fin 3, ∀ p : S2, |evalS2 (qPoly n P Q k) p| ≤ Bq := by
      have hM : ∀ k : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : S2, |evalS2 (qPoly n P Q k) p| ≤ M := fun k => by
        obtain ⟨B, hB⟩ := exists_bound_on_S2 (evalS2_continuous (qPoly n P Q k))
        exact ⟨max B 0, le_max_right _ _, fun p => by
          have h1 := hB p; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left B 0)⟩
      refine ⟨max (Classical.choose (hM 0)) (max (Classical.choose (hM 1)) (Classical.choose (hM 2))),
        le_trans (Classical.choose_spec (hM 0)).1 (le_max_left _ _), fun k p => ?_⟩
      fin_cases k
      · exact ((Classical.choose_spec (hM 0)).2 p).trans (le_max_left _ _)
      · exact ((Classical.choose_spec (hM 1)).2 p).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact ((Classical.choose_spec (hM 2)).2 p).trans ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨Bq, hBq_nn, hBq_le⟩ := hBq
    let D : ℝ := (3 * Bq * (∑' ℓ : ℕ, M2 ℓ) + 3 * (∑' ℓ : ℕ, M3 ℓ)) * max Bφ 0
    have ht_lhs : Filter.Tendsto (fun N => ∫ p, S_op N p * φ p ∂sphereMeasure) Filter.atTop
        (𝓝 (∫ p, (dirDeriv X u_rep p + laplacianS2 u_rep p) * φ p ∂sphereMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => D) ?_ (integrable_const D) ?_ ?_
      · intro N
        have hcont_N : Continuous (fun p => S_op N p * φ p) := by
          refine (continuous_finsetSum _ fun ℓ _ => ?_).mul hφ_cont
          have hdir_c : Continuous (dirDeriv X (y ℓ)) := by
            have hEq : dirDeriv X (y ℓ) = fun p => ∑ k : Fin 3, evalS2 (qPoly n P Q k) p * rotDeriv k (y ℓ) p := by
              ext p; exact dirDeriv_poincare n P Q (y ℓ) p
            rw [hEq]
            exact continuous_finsetSum _ fun k _ =>
              (evalS2_continuous _).mul (continuous_of_contDiffOn_radialExt (rotDeriv_isSmoothOnS2 (poly_isSmoothOnS2 (H ℓ)) k))
          exact hdir_c.add (continuous_of_contDiffOn_radialExt (laplacianS2_isSmoothOnS2 (poly_isSmoothOnS2 (H ℓ))))
        exact hcont_N.aestronglyMeasurable
      · intro N
        refine Filter.Eventually.of_forall fun p => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hterm_le : ∀ ℓ : ℕ, |dirDeriv X (y ℓ) p + laplacianS2 (y ℓ) p| ≤
            3 * Bq * M2 ℓ + 3 * M3 ℓ := fun ℓ => by
          have hcas : laplacianS2 (y ℓ) p = ∑ k : Fin 3, rotDeriv k (rotDeriv k (y ℓ)) p :=
            casimir_identity ((poly_isSmoothOnS2 (H ℓ)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p
          rw [dirDeriv_poincare, hcas]
          have h1 : |∑ k : Fin 3, MvPolynomial.eval p.1 (qPoly n P Q k) * rotDeriv k (y ℓ) p| ≤ 3 * Bq * M2 ℓ := by
            calc |∑ k : Fin 3, MvPolynomial.eval p.1 (qPoly n P Q k) * rotDeriv k (y ℓ) p|
                ≤ ∑ k : Fin 3, |evalS2 (qPoly n P Q k) p * rotDeriv k (y ℓ) p| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin 3, Bq * M2 ℓ := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [abs_mul]; exact mul_le_mul (hBq_le k p) (hbd1 ℓ k p) (abs_nonneg _) hBq_nn
              _ = 3 * Bq * M2 ℓ := by simp; ring
          have h2 : |∑ k : Fin 3, rotDeriv k (rotDeriv k (y ℓ)) p| ≤ 3 * M3 ℓ := by
            calc |∑ k : Fin 3, rotDeriv k (rotDeriv k (y ℓ)) p|
                ≤ ∑ k : Fin 3, |rotDeriv k (rotDeriv k (y ℓ)) p| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin 3, M3 ℓ := Finset.sum_le_sum fun k _ => hbd2 ℓ k k p
              _ = 3 * M3 ℓ := by simp
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        have hS_le : |S_op N p| ≤ 3 * Bq * (∑' ℓ : ℕ, M2 ℓ) + 3 * (∑' ℓ : ℕ, M3 ℓ) := by
          calc |S_op N p|
              ≤ ∑ ℓ ∈ Finset.range N, |dirDeriv X (y ℓ) p + laplacianS2 (y ℓ) p| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ ℓ ∈ Finset.range N, (3 * Bq * M2 ℓ + 3 * M3 ℓ) := Finset.sum_le_sum fun ℓ _ => hterm_le ℓ
            _ = 3 * Bq * (∑ ℓ ∈ Finset.range N, M2 ℓ) + 3 * (∑ ℓ ∈ Finset.range N, M3 ℓ) := by
                rw [Finset.sum_add_distrib]
                congr 1 <;> rw [← Finset.mul_sum]
            _ ≤ 3 * Bq * (∑' ℓ : ℕ, M2 ℓ) + 3 * (∑' ℓ : ℕ, M3 ℓ) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (hM2_sum.sum_le_tsum _ (fun _ _ => hM2_nn _)) (by positivity))
                  (mul_le_mul_of_nonneg_left (hM3_sum.sum_le_tsum _ (fun _ _ => hM3_nn _)) (by norm_num))
        have hφ_le : |φ p| ≤ max Bφ 0 := by
          have h1 := hBφ p; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left Bφ 0)
        exact mul_le_mul hS_le hφ_le (abs_nonneg _)
          (add_nonneg (mul_nonneg (by positivity) (tsum_nonneg hM2_nn)) (mul_nonneg (by norm_num) (tsum_nonneg hM3_nn)))
      · refine Filter.Eventually.of_forall fun p => ?_
        have ht_S : Filter.Tendsto (fun N => S_op N p) Filter.atTop (𝓝 (dirDeriv X u_rep p + laplacianS2 u_rep p)) := by
          have hpt_sum : ∀ N : ℕ, S_op N p =
              (∑ k : Fin 3, evalS2 (qPoly n P Q k) p * (∑ ℓ ∈ Finset.range N, rotDeriv k (y ℓ) p)) +
              (∑ k : Fin 3, ∑ ℓ ∈ Finset.range N, rotDeriv k (rotDeriv k (y ℓ)) p) := fun N => by
            unfold S_op
            rw [Finset.sum_add_distrib]
            congr 1
            · have hd : ∀ ℓ, dirDeriv X (y ℓ) p = ∑ k : Fin 3, evalS2 (qPoly n P Q k) p * rotDeriv k (y ℓ) p :=
                fun ℓ => dirDeriv_poincare n P Q (y ℓ) p
              simp_rw [hd]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
            · have hc : ∀ ℓ, laplacianS2 (y ℓ) p = ∑ k : Fin 3, rotDeriv k (rotDeriv k (y ℓ)) p :=
                fun ℓ => casimir_identity ((poly_isSmoothOnS2 (H ℓ)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p
              simp_rw [hc]
              exact Finset.sum_comm
          simp_rw [hpt_sum]
          have hlim_dir : Filter.Tendsto
              (fun N => ∑ k : Fin 3, evalS2 (qPoly n P Q k) p * (∑ ℓ ∈ Finset.range N, rotDeriv k (y ℓ) p))
              Filter.atTop (𝓝 (dirDeriv X u_rep p)) := by
            rw [dirDeriv_poincare]
            have htk : ∀ k : Fin 3, Filter.Tendsto
                (fun N => evalS2 (qPoly n P Q k) p * (∑ ℓ ∈ Finset.range N, rotDeriv k (y ℓ) p))
                Filter.atTop (𝓝 (MvPolynomial.eval p.1 (qPoly n P Q k) * rotDeriv k u_rep p)) := fun k => by
              have hsk : Summable fun ℓ : ℕ => rotDeriv k (y ℓ) p :=
                Summable.of_norm_bounded hM2_sum fun ℓ => by
                  simpa [Real.norm_eq_abs] using hbd1 ℓ k p
              simpa [hrot1 k p, evalS2] using tendsto_const_nhds.mul hsk.hasSum.tendsto_sum_nat
            simp_rw [Fin.sum_univ_three]
            exact ((htk 0).add (htk 1)).add (htk 2)
          have hlim_lap : Filter.Tendsto
              (fun N => ∑ k : Fin 3, ∑ ℓ ∈ Finset.range N, rotDeriv k (rotDeriv k (y ℓ)) p)
              Filter.atTop (𝓝 (laplacianS2 u_rep p)) := by
            rw [casimir_identity hu_rep_c2 p]
            have htk : ∀ k : Fin 3, Filter.Tendsto
                (fun N => ∑ ℓ ∈ Finset.range N, rotDeriv k (rotDeriv k (y ℓ)) p)
                Filter.atTop (𝓝 (rotDeriv k (rotDeriv k u_rep) p)) := fun k => by
              have hsk : Summable fun ℓ : ℕ => rotDeriv k (rotDeriv k (y ℓ)) p :=
                Summable.of_norm_bounded hM3_sum fun ℓ => by
                  simpa [Real.norm_eq_abs] using hbd2 ℓ k k p
              simpa [hrot2 k p] using hsk.hasSum.tendsto_sum_nat
            simp_rw [Fin.sum_univ_three]
            exact ((htk 0).add (htk 1)).add (htk 2)
          exact hlim_dir.add hlim_lap
        exact ht_S.mul tendsto_const_nhds
    exact tendsto_nhds_unique ht_lhs ht_rhs
  intro p
  have heq := continuous_eq_of_mkL2_eq hop_cont continuous_const (by rw [hop_zero_L2, mkL2_zero])
  exact congrFun heq p

/-- Every `u ∈ kerOp X` has a classical `C²(S²)` representative `u_rep` solving `(D_X + Δ) u_rep = 0` pointwise! -/
private lemma kerOp_has_C2_rep {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n)
    {u : L2S2} (hu : u ∈ kerOp (poincareCompactification n P Q)) :
    ∃ u_rep : S2 → ℝ,
      ContDiffOn ℝ 2 (radialExt u_rep) {x : E3 | x ≠ 0} ∧
      mkL2 u_rep = u ∧
      ∀ p : S2, dirDeriv (poincareCompactification n P Q) u_rep p + laplacianS2 u_rep p = 0 := by
  have hu8 : InHs 8 u := kerOp_inHs8 hP hQ hu
  let H : ℕ → P3 := fun ℓ => harmPolyRep ℓ (projH ℓ u)
  have hH_mem : ∀ ℓ, H ℓ ∈ HarmPolySub ℓ := fun ℓ => harmPolyRep_mem ℓ (projH_mem ℓ u)
  have hH_eq : ∀ ℓ, evalL2 (H ℓ) = projH ℓ u := fun ℓ => evalL2_harmPolyRep ℓ (projH_mem ℓ u)
  obtain ⟨hc2, hrot1, hrot2⟩ := harmSeries_c2 hu8 hH_mem hH_eq
  exact ⟨fun p => ∑' ℓ : ℕ, evalS2 (H ℓ) p, hc2, harmSeries_mkL2 hu8 hH_mem hH_eq,
    kerOp_series_pde hu hu8 hH_mem hH_eq hc2 hrot1 hrot2⟩

/-! ### Part 6: Ambient-sphere Hopf barrier strong maximum principle and `OMA.solution` -/

private lemma second_deriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {d₂ : ℝ}
    (hmax : IsLocalMax f 0) (hf' : ∀ t, HasDerivAt f (f' t) t)
    (hf'0 : f' 0 = 0) (hd₂ : HasDerivAt f' d₂ 0) : d₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ * f' t) (𝓝[≠] 0) (𝓝 d₂) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hd₂
    simpa [hf'0, sub_zero, smul_eq_mul] using h
  have hlt_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), d₂ / 2 < t⁻¹ * f' t :=
    hslope.eventually (Ioi_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlt_ev
  have hmax_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hmax
  rw [Metric.eventually_nhds_iff] at hmax_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hmax_ev
  let b : ℝ := min δ₁ δ₂ / 2
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < δ₁ := by
    have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    dsimp [b]; linarith
  have hb_lt2 : b < δ₂ := by
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    dsimp [b]; linarith
  have hf_cont : ContinuousOn f (Set.Icc 0 b) := fun t _ => (hf' t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope f f' hb_pos hf_cont (fun t _ => hf' t)
  have hfb : f b ≤ f 0 := hδ₂ (by simpa [Real.dist_eq, abs_of_pos hb_pos] using hb_lt2)
  have hfc_le : f' c ≤ 0 := by
    rw [hcmvt, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb) hb_pos.le
  have hc_lt1 : c < δ₁ := hc.2.trans hb_lt1
  have hc_pos_val : d₂ / 2 < c⁻¹ * f' c :=
    hδ₁ (by simpa [Real.dist_eq, abs_of_pos hc.1] using hc_lt1) hc.1.ne'
  have hfc_pos : 0 < f' c := by
    have : 0 < c⁻¹ * f' c := lt_trans (half_pos hpos) hc_pos_val
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc.1
    nlinarith
  linarith

private lemma hopf_barrier_calc (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (q₁ : S2) (α c₀ : ℝ) :
    let h : S2 → ℝ := fun p => @inner ℝ E3 _ p.1 q₁.1
    let v : S2 → ℝ := fun p => Real.exp (α * h p) - Real.exp (α * c₀)
    IsSmoothOnS2 v ∧
    ∀ p : S2,
      dirDeriv (poincareCompactification n P Q) v p + laplacianS2 v p =
        Real.exp (α * h p) *
          (α ^ 2 * (1 - h p ^ 2) - 2 * α * h p + α * dirDeriv (poincareCompactification n P Q) h p) := by
  intro h v
  let H₁ : P3 := MvPolynomial.C (q₁.1 0) * MvPolynomial.X 0 +
      MvPolynomial.C (q₁.1 1) * MvPolynomial.X 1 +
      MvPolynomial.C (q₁.1 2) * MvPolynomial.X 2
  have hH₁_eq : h = evalS2 H₁ := by
    ext p
    simp only [h, evalS2, H₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, star_trivial]
  have hH₁_mem : H₁ ∈ HarmPolySub 1 := by
    have hhom : H₁.IsHomogeneous 1 := by
      have hterm : ∀ i : Fin 3, (MvPolynomial.C (q₁.1 i) * MvPolynomial.X i : P3).IsHomogeneous 1 := fun i => by
        have h0 : (MvPolynomial.C (q₁.1 i) : P3).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C (Fin 3) (q₁.1 i)
        have h1 : (MvPolynomial.X i : P3).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ i
        simpa using h0.mul h1
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact ⟨hhom, polyLap_eq_zero_of_lt_two (by omega) hhom⟩
  have hh_smooth : IsSmoothOnS2 h := by rw [hH₁_eq]; exact poly_isSmoothOnS2 H₁
  have hv_smooth : IsSmoothOnS2 v := by
    have heq : Set.EqOn (radialExt v)
        (fun x : E3 => Real.exp (α * radialExt h x) - Real.exp (α * c₀)) {x : E3 | x ≠ 0} := by
      intro x hx
      rw [radialExt_eq_of_ne_zero v hx]
      dsimp only [v]
      rw [radialExt_eq_of_ne_zero h hx]
    refine ContDiffOn.congr ?_ heq
    exact (Real.contDiff_exp.contDiffOn.comp (contDiffOn_const.mul hh_smooth) (Set.mapsTo_univ _ _)).sub
      contDiffOn_const
  have hrot_h : ∀ (k : Fin 3) (p : S2), rotDeriv k h p = @inner ℝ E3 _ (rotVec k p.1) q₁.1 := by
    intro k p
    have hd1 := hasDerivAt_comp_rotMap (hh_smooth.of_le (by exact_mod_cast le_top)) k p 0
    have h0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
    rw [h0] at hd1
    have hfun : (fun t : ℝ => h (sphereMap (rotMap k t) p)) = fun t => @inner ℝ E3 _ (rotMap k t p.1) q₁.1 := rfl
    rw [hfun] at hd1
    have hd2 : HasDerivAt (fun t : ℝ => @inner ℝ E3 _ (rotMap k t p.1) q₁.1)
        (@inner ℝ E3 _ (rotVec k p.1) q₁.1) 0 := by
      have hrot0 := hasDerivAt_rotMap k p.1 0
      rw [rotMap_zero] at hrot0
      have hcomp := (innerSL ℝ q₁.1).hasFDerivAt.comp_hasDerivAt 0 hrot0
      have heq_fn : (fun t : ℝ => @inner ℝ E3 _ (rotMap k t p.1) q₁.1) =
          fun t => innerSL ℝ q₁.1 (rotMap k t p.1) := by ext t; simp [real_inner_comm]
      rw [heq_fn]
      exact hcomp.congr_deriv (by simp [real_inner_comm])
    exact hd1.unique hd2
  have hsum_rot_h : ∀ p : S2, ∑ k : Fin 3, (rotDeriv k h p) ^ 2 = 1 - h p ^ 2 := by
    intro p
    simp_rw [hrot_h]
    rw [Fin.sum_univ_three]
    have hp := sphere_coord_sq p
    have hq := sphere_coord_sq q₁
    simp only [h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      rotVec_apply_0, rotVec_apply_1, rotVec_apply_2, e3Mk_apply_zero, e3Mk_apply_one,
      e3Mk_apply_two, star_trivial]
    linear_combination (q₁.1 0 ^ 2 + q₁.1 1 ^ 2 + q₁.1 2 ^ 2) * hp + 1 * hq
  have hrot_v : ∀ (k : Fin 3) (p : S2), rotDeriv k v p = α * Real.exp (α * h p) * rotDeriv k h p := by
    intro k p
    have hd1 := hasDerivAt_comp_rotMap (hv_smooth.of_le (by exact_mod_cast le_top)) k p 0
    have h0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
    rw [h0] at hd1
    have hd_h := hasDerivAt_comp_rotMap (hh_smooth.of_le (by exact_mod_cast le_top)) k p 0
    rw [h0] at hd_h
    have hd2 : HasDerivAt (fun t : ℝ => v (sphereMap (rotMap k t) p))
        (α * Real.exp (α * h p) * rotDeriv k h p) 0 := by
      have h1 := ((hd_h.const_mul α).exp).sub_const (Real.exp (α * c₀))
      exact h1.congr_deriv (by rw [h0]; ring)
    exact hd1.unique hd2
  have hrot2_v : ∀ (k : Fin 3) (p : S2),
      rotDeriv k (rotDeriv k v) p =
        α ^ 2 * Real.exp (α * h p) * (rotDeriv k h p) ^ 2 +
        α * Real.exp (α * h p) * rotDeriv k (rotDeriv k h) p := by
    intro k p
    have hrv_smooth := rotDeriv_isSmoothOnS2 hv_smooth k
    have hd1 := hasDerivAt_comp_rotMap (hrv_smooth.of_le (by exact_mod_cast le_top)) k p 0
    have h0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
    rw [h0] at hd1
    have hd_h := hasDerivAt_comp_rotMap (hh_smooth.of_le (by exact_mod_cast le_top)) k p 0
    rw [h0] at hd_h
    have hd_rh := hasDerivAt_comp_rotMap ((rotDeriv_isSmoothOnS2 hh_smooth k).of_le (by exact_mod_cast le_top)) k p 0
    rw [h0] at hd_rh
    have hfun : (fun t : ℝ => rotDeriv k v (sphereMap (rotMap k t) p)) =
        fun t => (α * Real.exp (α * h (sphereMap (rotMap k t) p))) *
          rotDeriv k h (sphereMap (rotMap k t) p) := by
      ext t; exact hrot_v k _
    rw [hfun] at hd1
    have hd2 := (((hd_h.const_mul α).exp).const_mul α).mul hd_rh
    have heq := hd1.unique hd2
    rw [h0] at heq
    linarith
  refine ⟨hv_smooth, fun p => ?_⟩
  have hdir_v : dirDeriv (poincareCompactification n P Q) v p =
      α * Real.exp (α * h p) * dirDeriv (poincareCompactification n P Q) h p := by
    rw [dirDeriv_poincare, dirDeriv_poincare, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [hrot_v k p]; ring
  have hlap_h : laplacianS2 h p = -2 * h p := by
    rw [hH₁_eq, laplacianS2_harmPoly hH₁_mem p]; norm_num
  have hlap_v : laplacianS2 v p =
      α ^ 2 * Real.exp (α * h p) * (1 - h p ^ 2) + α * Real.exp (α * h p) * (-2 * h p) := by
    rw [casimir_identity (hv_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p]
    simp_rw [hrot2_v]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_rot_h p,
      ← casimir_identity (hh_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p, hlap_h]
  rw [hdir_v, hlap_v]; ring

/-- Ambient-sphere Hopf barrier strong maximum principle: every `C²(S²)` solution of `(D_X + Δ) u = 0`
is constant on `S²`. -/
private lemma strong_max_principle_S2 (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ)
    {u : S2 → ℝ} (hu : ContDiffOn ℝ 2 (radialExt u) {x : E3 | x ≠ 0})
    (hpde : ∀ p : S2, dirDeriv (poincareCompactification n P Q) u p + laplacianS2 u p = 0) :
    ∀ p : S2, u p = u basePt := by
  set X := poincareCompactification n P Q
  have hu_cont : Continuous u := continuous_of_contDiffOn_radialExt hu
  obtain ⟨p_max, _, hp_max⟩ := isCompact_univ.exists_isMaxOn ⟨basePt, Set.mem_univ _⟩ hu_cont.continuousOn
  set M : ℝ := u p_max
  have hu_le_M : ∀ p : S2, u p ≤ M := fun p => hp_max (Set.mem_univ p)
  suffices hall : ∀ p : S2, u p = M by
    intro p; rw [hall p, hall basePt]
  by_contra hnot
  push Not at hnot
  obtain ⟨q₀, hq₀_ne⟩ := hnot
  have hq₀_lt : u q₀ < M := lt_of_le_of_ne (hu_le_M q₀) hq₀_ne
  let K : Set S2 := {p : S2 | u p = M}
  have hK_closed : IsClosed K := isClosed_eq hu_cont continuous_const
  have hK_compact : IsCompact K := isCompact_univ.of_isClosed_subset hK_closed (Set.subset_univ _)
  have hK_ne : K.Nonempty := ⟨p_max, rfl⟩
  have hinner_cont : Continuous (fun p : S2 => @inner ℝ E3 _ p.1 q₀.1) :=
    Continuous.inner continuous_subtype_val continuous_const
  obtain ⟨p₀, hp₀_K, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hinner_cont.continuousOn
  -- Choose `q₁ : S2` with `0 < c₀ := ⟪p₀, q₁⟫ < 1` and `∀ p, c₀ < ⟪p, q₁⟫ → u p < M`.
  have hq₁_ex : ∃ q₁ : S2, 0 < @inner ℝ E3 _ p₀.1 q₁.1 ∧ @inner ℝ E3 _ p₀.1 q₁.1 < 1 ∧
      ∀ p : S2, @inner ℝ E3 _ p₀.1 q₁.1 < @inner ℝ E3 _ p.1 q₁.1 → u p < M := by
    by_cases hantip : p₀.1 + q₀.1 = 0
    · -- `q₀ = -p₀`, so `K = {p₀}`; pick any unit vector `e ⊥ p₀` and set `q₁ = (1/2) p₀ + (√3/2) e`.
      have hq₀_eq : q₀.1 = -p₀.1 := eq_neg_of_add_eq_zero_right hantip
      have hK_sing : ∀ p : S2, u p = M → p = p₀ := by
        intro p hpK
        have hle := hp₀_max hpK
        change @inner ℝ E3 _ p.1 q₀.1 ≤ @inner ℝ E3 _ p₀.1 q₀.1 at hle
        rw [hq₀_eq, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
          sphere_norm p₀, one_pow] at hle
        have h1 : 1 ≤ @inner ℝ E3 _ p.1 p₀.1 := by linarith
        have hdist : ‖p.1 - p₀.1‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, sphere_norm p, sphere_norm p₀]; linarith
        have h0 : ‖p.1 - p₀.1‖ = 0 := by nlinarith [norm_nonneg (p.1 - p₀.1)]
        exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
      have he_ex : ∃ e : E3, ‖e‖ = 1 ∧ @inner ℝ E3 _ p₀.1 e = 0 := by
        by_cases h2 : rotVec 2 p₀.1 ≠ 0
        · refine ⟨(radialProj (rotVec 2 p₀.1)).1, sphere_norm _, ?_⟩
          rw [radialProj_of_ne_zero h2, inner_smul_right, inner_self_rotVec 2 p₀.1, mul_zero]
        · push Not at h2
          have h0 : rotVec 0 p₀.1 ≠ 0 := by
            intro h0
            have hc0 : p₀.1 0 = 0 := by
              have := congrArg (fun z : E3 => z 1) h2; simpa [rotVec_apply_2, e3Mk] using this
            have hc1 : p₀.1 1 = 0 := by
              have := congrArg (fun z : E3 => z 0) h2; simpa [rotVec_apply_2, e3Mk] using this
            have hc2 : p₀.1 2 = 0 := by
              have := congrArg (fun z : E3 => z 1) h0; simpa [rotVec_apply_0, e3Mk] using this
            have hsq := sphere_coord_sq p₀; rw [hc0, hc1, hc2] at hsq; norm_num at hsq
          refine ⟨(radialProj (rotVec 0 p₀.1)).1, sphere_norm _, ?_⟩
          rw [radialProj_of_ne_zero h0, inner_smul_right, inner_self_rotVec 0 p₀.1, mul_zero]
      obtain ⟨e, he_norm, he_orth⟩ := he_ex
      let q₁_vec : E3 := (1 / 2 : ℝ) • p₀.1 + (Real.sqrt 3 / 2 : ℝ) • e
      have hq₁_norm : ‖q₁_vec‖ = 1 := by
        have hsq : ‖q₁_vec‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
            Real.norm_of_nonneg (by positivity), sphere_norm p₀, he_norm,
            inner_smul_left, inner_smul_right, he_orth]
          simp only [conj_trivial, mul_zero, mul_one, add_zero]
          have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith
        nlinarith [norm_nonneg q₁_vec]
      let q₁ : S2 := ⟨q₁_vec, by rw [Metric.mem_sphere, dist_zero_right]; exact hq₁_norm⟩
      have hin : @inner ℝ E3 _ p₀.1 q₁.1 = 1 / 2 := by
        change @inner ℝ E3 _ p₀.1 ((1 / 2 : ℝ) • p₀.1 + (Real.sqrt 3 / 2 : ℝ) • e) = 1 / 2
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          sphere_norm p₀, he_orth]
        norm_num
      refine ⟨q₁, by linarith, by linarith, fun p hlt => ?_⟩
      refine lt_of_le_of_ne (hu_le_M p) fun heq => ?_
      have := hK_sing p heq; subst this; linarith
    · -- `p₀ + q₀ ≠ 0`: set `q₁ := radialProj (p₀ + q₀)`.
      let q₁ : S2 := radialProj (p₀.1 + q₀.1)
      have hsum_pos : 0 < ‖p₀.1 + q₀.1‖ := norm_pos_iff.mpr hantip
      have hne_pq : p₀.1 ≠ q₀.1 := fun h => by
        have : p₀ = q₀ := Subtype.ext h
        rw [← this] at hq₀_lt; exact lt_irrefl M (hp₀_K ▸ hq₀_lt)
      have hinner_lt1 : @inner ℝ E3 _ p₀.1 q₀.1 < 1 := by
        have hdist : 0 < ‖p₀.1 - q₀.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_pq))
        rw [norm_sub_sq_real, sphere_norm p₀, sphere_norm q₀] at hdist
        linarith
      have hsum_sq : ‖p₀.1 + q₀.1‖ ^ 2 = 2 * (1 + @inner ℝ E3 _ p₀.1 q₀.1) := by
        rw [norm_add_sq_real, sphere_norm p₀, sphere_norm q₀]; ring
      have hsum_lt2 : ‖p₀.1 + q₀.1‖ < 2 := by nlinarith
      have hc₀_eq : @inner ℝ E3 _ p₀.1 q₁.1 = ‖p₀.1 + q₀.1‖ / 2 := by
        change @inner ℝ E3 _ p₀.1 (radialProj (p₀.1 + q₀.1)).1 = _
        rw [radialProj_of_ne_zero hantip, inner_smul_right, inner_add_right,
          real_inner_self_eq_norm_sq, sphere_norm p₀, one_pow]
        have : 1 + @inner ℝ E3 _ p₀.1 q₀.1 = ‖p₀.1 + q₀.1‖ ^ 2 / 2 := by linarith
        rw [this]; field_simp [hsum_pos.ne']
      refine ⟨q₁, by rw [hc₀_eq]; linarith, by rw [hc₀_eq]; linarith, fun p hlt => ?_⟩
      refine lt_of_le_of_ne (hu_le_M p) fun hpK => ?_
      have hle_q₀ : @inner ℝ E3 _ p.1 q₀.1 ≤ @inner ℝ E3 _ p₀.1 q₀.1 := hp₀_max hpK
      have hle_p₀ : @inner ℝ E3 _ p.1 p₀.1 ≤ 1 := by
        have h := real_inner_le_norm p.1 p₀.1
        rw [sphere_norm p, sphere_norm p₀, mul_one] at h; exact h
      have hgt : ‖p₀.1 + q₀.1‖ ^ 2 / 2 < @inner ℝ E3 _ p.1 (p₀.1 + q₀.1) := by
        rw [hc₀_eq] at hlt
        change _ < @inner ℝ E3 _ p.1 (radialProj (p₀.1 + q₀.1)).1 at hlt
        rw [radialProj_of_ne_zero hantip, inner_smul_right] at hlt
        have := mul_lt_mul_of_pos_left hlt hsum_pos
        have hcancel : ‖p₀.1 + q₀.1‖ * (‖p₀.1 + q₀.1‖⁻¹ * @inner ℝ E3 _ p.1 (p₀.1 + q₀.1)) =
            @inner ℝ E3 _ p.1 (p₀.1 + q₀.1) := by field_simp [hsum_pos.ne']
        nlinarith
      rw [inner_add_right] at hgt
      linarith
  obtain ⟨q₁, hc₀_pos, hc₀_lt1, hstrict⟩ := hq₁_ex
  let h : S2 → ℝ := fun p => @inner ℝ E3 _ p.1 q₁.1
  set c₀ : ℝ := h p₀
  let c₁ : ℝ := (c₀ + 1) / 2
  have hc₀_lt_c₁ : c₀ < c₁ := by dsimp [c₁]; linarith
  have hc₁_lt1 : c₁ < 1 := by dsimp [c₁]; linarith
  have hc₁_pos : 0 < c₁ := lt_trans hc₀_pos hc₀_lt_c₁
  have h1c₁_pos : 0 < 1 - c₁ ^ 2 := by nlinarith
  -- Bound `|dirDeriv X h|` on `S²`:
  have hh_cont : Continuous h := Continuous.inner continuous_subtype_val continuous_const
  have hdirh_cont : Continuous (dirDeriv X h) := by
    have hfun : dirDeriv X h = fun p => ∑ k : Fin 3, evalS2 (qPoly n P Q k) p * @inner ℝ E3 _ (rotVec k p.1) q₁.1 := by
      ext p
      rw [dirDeriv_poincare]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hH₁_eq : h = evalS2 (MvPolynomial.C (q₁.1 0) * MvPolynomial.X 0 +
          MvPolynomial.C (q₁.1 1) * MvPolynomial.X 1 + MvPolynomial.C (q₁.1 2) * MvPolynomial.X 2) := by
        ext r; simp [h, evalS2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      have hh_sm : IsSmoothOnS2 h := by rw [hH₁_eq]; exact poly_isSmoothOnS2 _
      have hd1 := hasDerivAt_comp_rotMap (hh_sm.of_le (by exact_mod_cast le_top)) k p 0
      have h0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
      rw [h0] at hd1
      have hd2 : HasDerivAt (fun t : ℝ => @inner ℝ E3 _ (rotMap k t p.1) q₁.1)
          (@inner ℝ E3 _ (rotVec k p.1) q₁.1) 0 := by
        have hrot0 := hasDerivAt_rotMap k p.1 0
        rw [rotMap_zero] at hrot0
        have hcomp := (innerSL ℝ q₁.1).hasFDerivAt.comp_hasDerivAt 0 hrot0
        have heq_fn : (fun t : ℝ => @inner ℝ E3 _ (rotMap k t p.1) q₁.1) =
            fun t => innerSL ℝ q₁.1 (rotMap k t p.1) := by ext t; simp [real_inner_comm]
        rw [heq_fn]
        exact hcomp.congr_deriv (by simp [real_inner_comm])
      rw [hd1.unique hd2]; rfl
    rw [hfun]
    exact continuous_finsetSum _ fun k _ => (evalS2_continuous _).mul
      (Continuous.inner ((rotVec k).continuous.comp continuous_subtype_val) continuous_const)
  obtain ⟨MX0, hMX0⟩ := exists_bound_on_S2 hdirh_cont
  let MX : ℝ := max MX0 0
  have hMX_nn : 0 ≤ MX := le_max_right _ _
  have hMX_le : ∀ p : S2, -MX ≤ dirDeriv X h p := fun p => by
    have h1 := hMX0 p; rw [Real.norm_eq_abs] at h1
    have h2 : |dirDeriv X h p| ≤ MX := h1.trans (le_max_left _ _)
    linarith [(abs_le.mp h2).1]
  let α : ℝ := (2 + MX) / (1 - c₁ ^ 2) + 1
  have hα_pos : 0 < α := by positivity
  let v : S2 → ℝ := fun p => Real.exp (α * h p) - Real.exp (α * c₀)
  obtain ⟨hv_smooth, hv_pde⟩ := hopf_barrier_calc n P Q q₁ α c₀
  have hv_cont : Continuous v := continuous_of_contDiffOn_radialExt hv_smooth
  have hv_pos_ann : ∀ p : S2, c₀ ≤ h p → h p ≤ c₁ → 0 < dirDeriv X v p + laplacianS2 v p := by
    intro p hlo hhi
    rw [hv_pde p]
    have h1hp : 1 - c₁ ^ 2 ≤ 1 - h p ^ 2 := by nlinarith
    have hhp_le : h p ≤ 1 := by linarith
    have hquad : 0 < α * (1 - h p ^ 2) - 2 * h p + dirDeriv X h p := by
      have hα_mul : α * (1 - c₁ ^ 2) = 2 + MX + (1 - c₁ ^ 2) := by
        dsimp [α]; field_simp [h1c₁_pos.ne']
      have h1 : α * (1 - c₁ ^ 2) ≤ α * (1 - h p ^ 2) := mul_le_mul_of_nonneg_left h1hp hα_pos.le
      linarith [hMX_le p]
    have hfac : α ^ 2 * (1 - h p ^ 2) - 2 * α * h p + α * dirDeriv X h p =
        α * (α * (1 - h p ^ 2) - 2 * h p + dirDeriv X h p) := by ring
    rw [hfac]
    exact mul_pos (Real.exp_pos _) (mul_pos hα_pos hquad)
  -- Choose `ε > 0` so `w = u + ε • v` satisfies `w < M` on `{h = c₁}`.
  let S₁ : Set S2 := {p : S2 | h p = c₁}
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ p : S2, h p = c₁ → u p + ε * v p < M := by
    rcases S₁.eq_empty_or_nonempty with hempty | hne
    · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
      have : p ∈ (∅ : Set S2) := hempty ▸ hp
      exact False.elim this
    · have hS₁_comp : IsCompact S₁ :=
        isCompact_univ.of_isClosed_subset (isClosed_eq hh_cont continuous_const) (Set.subset_univ _)
      obtain ⟨p₁, hp₁_S₁, hp₁_max⟩ := hS₁_comp.exists_isMaxOn hne hu_cont.continuousOn
      have hu_p₁_lt : u p₁ < M := hstrict p₁ (show h p₀ < h p₁ by
        rw [show h p₁ = c₁ from hp₁_S₁]; exact hc₀_lt_c₁)
      have hv_c₁_pos : 0 < Real.exp (α * c₁) - Real.exp (α * c₀) :=
        sub_pos.mpr (Real.exp_strictMono (mul_lt_mul_of_pos_left hc₀_lt_c₁ hα_pos))
      refine ⟨(M - u p₁) / (2 * (Real.exp (α * c₁) - Real.exp (α * c₀))), by positivity, fun p hp => ?_⟩
      have hvp : v p = Real.exp (α * c₁) - Real.exp (α * c₀) := by simp [v, hp]
      have hup : u p ≤ u p₁ := hp₁_max hp
      rw [hvp]
      have hcancel : (M - u p₁) / (2 * (Real.exp (α * c₁) - Real.exp (α * c₀))) *
          (Real.exp (α * c₁) - Real.exp (α * c₀)) = (M - u p₁) / 2 := by
        field_simp [hv_c₁_pos.ne']
      rw [hcancel]; linarith
  obtain ⟨ε, hε_pos, hε_top⟩ := hε_ex
  let w : S2 → ℝ := fun p => u p + ε * v p
  have hw_c2 : ContDiffOn ℝ 2 (radialExt w) {x : E3 | x ≠ 0} := by
    have heq : Set.EqOn (radialExt w) (fun x => radialExt u x + ε * radialExt v x) {x : E3 | x ≠ 0} :=
      fun x hx => by
        rw [radialExt_eq_of_ne_zero w hx]
        dsimp only [w]
        rw [radialExt_eq_of_ne_zero u hx, radialExt_eq_of_ne_zero v hx]
    exact (hu.add (contDiffOn_const.mul (hv_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))))).congr heq
  have hw_cont : Continuous w := hu_cont.add (continuous_const.mul hv_cont)
  have hw_pde : ∀ p : S2, dirDeriv X w p + laplacianS2 w p =
      ε * (dirDeriv X v p + laplacianS2 v p) := by
    intro p
    have hrot_lin : ∀ (k : Fin 3) (q : S2), rotDeriv k w q = rotDeriv k u q + ε * rotDeriv k v q := by
      intro k q
      have hd1 := hasDerivAt_comp_rotMap (hw_c2.of_le (by norm_num)) k q 0
      have hdu := hasDerivAt_comp_rotMap (hu.of_le (by norm_num)) k q 0
      have hdv := hasDerivAt_comp_rotMap (hv_smooth.of_le (by exact_mod_cast le_top)) k q 0
      have h0 : sphereMap (rotMap k 0) q = q := by ext1; exact rotMap_zero k q.1
      rw [h0] at hd1 hdu hdv
      exact hd1.unique (hdu.add (hdv.const_mul ε))
    have hrot2_lin : ∀ k : Fin 3,
        rotDeriv k (rotDeriv k w) p = rotDeriv k (rotDeriv k u) p + ε * rotDeriv k (rotDeriv k v) p := by
      intro k
      have hd1 := hasDerivAt_comp_rotMap (contDiffOn_rotDeriv (m := 1) (by simpa using hw_c2) k) k p 0
      have hdu := hasDerivAt_comp_rotMap (contDiffOn_rotDeriv (m := 1) (by simpa using hu) k) k p 0
      have hdv := hasDerivAt_comp_rotMap ((rotDeriv_isSmoothOnS2 hv_smooth k).of_le (by exact_mod_cast le_top)) k p 0
      have h0 : sphereMap (rotMap k 0) p = p := by ext1; exact rotMap_zero k p.1
      rw [h0] at hd1 hdu hdv
      have hd1' : HasDerivAt (fun t => rotDeriv k u (sphereMap (rotMap k t) p) +
          ε * rotDeriv k v (sphereMap (rotMap k t) p)) (rotDeriv k (rotDeriv k w) p) 0 := by
        simpa only [← hrot_lin k] using hd1
      exact hd1'.unique (hdu.add (hdv.const_mul ε))
    have hdir_w : dirDeriv X w p = dirDeriv X u p + ε * dirDeriv X v p := by
      rw [dirDeriv_poincare, dirDeriv_poincare, dirDeriv_poincare, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hrot_lin k p]; ring
    have hlap_w : laplacianS2 w p = laplacianS2 u p + ε * laplacianS2 v p := by
      rw [casimir_identity hw_c2 p, casimir_identity hu p,
        casimir_identity (hv_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) p,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => hrot2_lin k
    rw [hdir_w, hlap_w]
    linarith [hpde p]
  -- Prove `w ≤ M` on the closed annulus `A := {c₀ ≤ h ≤ c₁}`!
  let A : Set S2 := {p : S2 | c₀ ≤ h p ∧ h p ≤ c₁}
  have hA_comp : IsCompact A :=
    isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const hh_cont).inter (isClosed_le hh_cont continuous_const))
      (Set.subset_univ _)
  have hp₀_A : p₀ ∈ A := ⟨le_rfl, hc₀_lt_c₁.le⟩
  obtain ⟨p_star, hp_star_A, hp_star_max⟩ := hA_comp.exists_isMaxOn ⟨p₀, hp₀_A⟩ hw_cont.continuousOn
  have hw_le_M : ∀ p ∈ A, w p ≤ M := by
    intro p hp
    have hstar_le : w p_star ≤ M := by
      by_cases hbot : h p_star = c₀
      · have hvp0 : v p_star = 0 := by simp [v, hbot]
        change u p_star + ε * v p_star ≤ M
        rw [hvp0, mul_zero, add_zero]
        exact hu_le_M p_star
      · by_cases htop : h p_star = c₁
        · exact (hε_top p_star htop).le
        · -- Interior maximum: `c₀ < h p_star < c₁`, contradiction by 2nd derivative test!
          exfalso
          have hint_lo : c₀ < h p_star := lt_of_le_of_ne hp_star_A.1 (Ne.symm hbot)
          have hint_hi : h p_star < c₁ := lt_of_le_of_ne hp_star_A.2 htop
          have hrot0 : ∀ k : Fin 3, rotDeriv k w p_star = 0 := fun k => by
            let f : ℝ → ℝ := fun t => w (sphereMap (rotMap k t) p_star)
            have hf_max : IsLocalMax f 0 := by
              have hcont_h : Continuous (fun t : ℝ => h (sphereMap (rotMap k t) p_star)) :=
                hh_cont.comp (Continuous.subtype_mk
                  (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rotMap k p_star.1 t).continuousAt) _)
              have h0_eq : sphereMap (rotMap k 0) p_star = p_star := by ext1; exact rotMap_zero k p_star.1
              have hmem_Ioo : h (sphereMap (rotMap k 0) p_star) ∈ Set.Ioo c₀ c₁ := by
                rw [h0_eq]; exact ⟨hint_lo, hint_hi⟩
              filter_upwards [hcont_h.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hmem_Ioo.1 hmem_Ioo.2)] with t ht
              have htA : sphereMap (rotMap k t) p_star ∈ A := ⟨ht.1.le, ht.2.le⟩
              simpa [f, h0_eq] using hp_star_max htA
            have hd := hasDerivAt_comp_rotMap (hw_c2.of_le (by norm_num)) k p_star 0
            have h0_eq : sphereMap (rotMap k 0) p_star = p_star := by ext1; exact rotMap_zero k p_star.1
            rw [h0_eq] at hd
            exact hf_max.hasDerivAt_eq_zero hd
          have hrot2_le : ∀ k : Fin 3, rotDeriv k (rotDeriv k w) p_star ≤ 0 := fun k => by
            let f : ℝ → ℝ := fun t => w (sphereMap (rotMap k t) p_star)
            let f' : ℝ → ℝ := fun t => rotDeriv k w (sphereMap (rotMap k t) p_star)
            have h0_eq : sphereMap (rotMap k 0) p_star = p_star := by ext1; exact rotMap_zero k p_star.1
            have hf_max : IsLocalMax f 0 := by
              have hcont_h : Continuous (fun t : ℝ => h (sphereMap (rotMap k t) p_star)) :=
                hh_cont.comp (Continuous.subtype_mk
                  (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rotMap k p_star.1 t).continuousAt) _)
              have hmem_Ioo : h (sphereMap (rotMap k 0) p_star) ∈ Set.Ioo c₀ c₁ := by
                rw [h0_eq]; exact ⟨hint_lo, hint_hi⟩
              filter_upwards [hcont_h.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hmem_Ioo.1 hmem_Ioo.2)] with t ht
              have htA : sphereMap (rotMap k t) p_star ∈ A := ⟨ht.1.le, ht.2.le⟩
              simpa [f, h0_eq] using hp_star_max htA
            have hf'0 : f' 0 = 0 := by simp [f', h0_eq, hrot0 k]
            have hd2 := hasDerivAt_comp_rotMap (contDiffOn_rotDeriv (m := 1) (by simpa using hw_c2) k) k p_star 0
            rw [h0_eq] at hd2
            exact second_deriv_nonpos_of_isLocalMax hf_max
              (fun t => hasDerivAt_comp_rotMap (hw_c2.of_le (by norm_num)) k p_star t) hf'0 hd2
          have hdir_zero : dirDeriv X w p_star = 0 := by
            rw [dirDeriv_poincare]
            exact Finset.sum_eq_zero fun k _ => by rw [hrot0 k, mul_zero]
          have hlap_nonpos : laplacianS2 w p_star ≤ 0 := by
            rw [casimir_identity hw_c2 p_star]
            exact Finset.sum_nonpos fun k _ => hrot2_le k
          have hpos := mul_pos hε_pos (hv_pos_ann p_star hp_star_A.1 hp_star_A.2)
          rw [← hw_pde p_star, hdir_zero, zero_add] at hpos
          linarith
    exact (hp_star_max hp).trans hstar_le
  -- Boundary Hopf derivative along the great circle `γ(t) = cos t • p₀ + sin t • ν`!
  let s₀ : ℝ := Real.sqrt (1 - c₀ ^ 2)
  have h1c₀_pos : 0 < 1 - c₀ ^ 2 := by nlinarith
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr h1c₀_pos
  let ν : E3 := s₀⁻¹ • (q₁.1 - c₀ • p₀.1)
  have hν_orth : @inner ℝ E3 _ p₀.1 ν = 0 := by
    simp only [ν, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, sphere_norm p₀,
      one_pow, mul_one]
    have : @inner ℝ E3 _ p₀.1 q₁.1 = c₀ := rfl
    rw [this, sub_self, mul_zero]
  have hν_norm : ‖ν‖ = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by
      simp only [ν, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀_pos.le), mul_pow, inv_pow,
        norm_sub_sq_real, Real.norm_eq_abs, sq_abs, sphere_norm q₁, sphere_norm p₀,
        one_pow, mul_one, inner_smul_right]
      have hcomm : @inner ℝ E3 _ q₁.1 p₀.1 = c₀ := by rw [real_inner_comm]
      rw [hcomm, Real.sq_sqrt h1c₀_pos.le]
      field_simp [h1c₀_pos.ne']
      ring
    nlinarith [norm_nonneg ν]
  have hν_q₁ : @inner ℝ E3 _ ν q₁.1 = s₀ := by
    simp only [ν, inner_smul_left, inner_sub_left, conj_trivial, real_inner_self_eq_norm_sq,
      sphere_norm q₁, one_pow]
    have : @inner ℝ E3 _ p₀.1 q₁.1 = c₀ := rfl
    rw [this, show 1 - c₀ * c₀ = s₀ ^ 2 by rw [Real.sq_sqrt h1c₀_pos.le]; ring]
    field_simp [hs₀_pos.ne']
  let γ_vec : ℝ → E3 := fun t => Real.cos t • p₀.1 + Real.sin t • ν
  have hγ_norm : ∀ t : ℝ, ‖γ_vec t‖ = 1 := fun t => by
    have hsq : ‖γ_vec t‖ ^ 2 = 1 := by
      simp only [γ_vec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs,
        sphere_norm p₀, hν_norm, mul_one, inner_smul_left, inner_smul_right, conj_trivial,
        hν_orth, mul_zero, add_zero]
      linarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (γ_vec t)]
  let γ : ℝ → S2 := fun t => ⟨γ_vec t, by rw [Metric.mem_sphere, dist_zero_right]; exact hγ_norm t⟩
  have hγ0 : γ 0 = p₀ := by ext1; simp [γ, γ_vec]
  have hγ_deriv : HasDerivAt γ_vec ν 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const p₀.1
    have h2 := (Real.hasDerivAt_sin 0).smul_const ν
    exact (h1.add h2).congr_deriv (by simp)
  have hhγ : ∀ t : ℝ, h (γ t) = c₀ * Real.cos t + s₀ * Real.sin t := fun t => by
    simp only [h, γ, γ_vec, inner_add_left, inner_smul_left, conj_trivial, hν_q₁]
    have : @inner ℝ E3 _ p₀.1 q₁.1 = c₀ := rfl
    rw [this]; ring
  have hhγ_deriv : HasDerivAt (fun t => h (γ t)) s₀ 0 := by
    simp_rw [hhγ]
    have h1 := (Real.hasDerivAt_cos 0).const_mul c₀
    have h2 := (Real.hasDerivAt_sin 0).const_mul s₀
    exact (h1.add h2).congr_deriv (by simp)
  have huγ_deriv : HasDerivAt (fun t => u (γ t)) 0 0 := by
    have hd : HasDerivAt (fun t => u (γ t)) (fderiv ℝ (radialExt u) p₀.1 ν) 0 := by
      have hfun : (fun t => u (γ t)) = fun t => radialExt u (γ_vec t) := by
        ext t; exact (radialExt_sphere u (γ t)).symm
      rw [hfun]
      have hd_u : DifferentiableAt ℝ (radialExt u) p₀.1 :=
        ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (isOpen_ne.mem_nhds (sphere_ne_zero p₀))).differentiableAt (by norm_num)
      have hγ0_vec : γ_vec 0 = p₀.1 := by simp [γ_vec]
      have hd0 := (hγ0_vec ▸ hd_u.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
      rw [hγ0_vec] at hd0
      exact hd0
    have hmax_u : IsLocalMax (fun t => u (γ t)) 0 :=
      Filter.Eventually.of_forall fun t => by dsimp only; rw [hγ0, hp₀_K]; exact hu_le_M (γ t)
    rwa [hmax_u.hasDerivAt_eq_zero hd] at hd
  have hvγ_deriv : HasDerivAt (fun t => v (γ t)) (α * Real.exp (α * c₀) * s₀) 0 := by
    have h1 := ((hhγ_deriv.const_mul α).exp).sub_const (Real.exp (α * c₀))
    have h0 : h (γ 0) = c₀ := by rw [hγ0]
    rw [h0] at h1
    exact h1.congr_deriv (by ring)
  have hwγ_deriv : HasDerivAt (fun t => w (γ t)) (ε * (α * Real.exp (α * c₀) * s₀)) 0 :=
    (huγ_deriv.add (hvγ_deriv.const_mul ε)).congr_deriv (by ring)
  set d_pos : ℝ := ε * (α * Real.exp (α * c₀) * s₀)
  have hd_pos : 0 < d_pos := by positivity
  -- For small `t > 0`, `γ t ∈ A`, so `w (γ t) ≤ M = w (γ 0)`, contradicting `d_pos > 0`!
  have hwγ0 : w (γ 0) = M := by
    rw [hγ0]; change u p₀ + ε * (Real.exp (α * h p₀) - Real.exp (α * c₀)) = M
    rw [hp₀_K]; simp [c₀]
  have hslope_h : Filter.Tendsto (fun t : ℝ => t⁻¹ * (h (γ t) - c₀)) (𝓝[>] 0) (𝓝 s₀) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hhγ_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun t ht => ne_of_gt ht))
    have h0 : h (γ 0) = c₀ := by rw [hγ0]
    simpa [h0, smul_eq_mul] using h1
  have hslope_w : Filter.Tendsto (fun t : ℝ => t⁻¹ * (w (γ t) - M)) (𝓝[>] 0) (𝓝 d_pos) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hwγ_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun t ht => ne_of_gt ht))
    simpa [hwγ0, smul_eq_mul] using h1
  have hev_lo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (h (γ t) - c₀) :=
    hslope_h.eventually (Ioi_mem_nhds hs₀_pos)
  have hev_hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (γ t) < c₁ := by
    have hcont_hγ : ContinuousAt (fun t => h (γ t)) 0 := hhγ_deriv.continuousAt
    have h0 : h (γ 0) = c₀ := by rw [hγ0]
    exact nhdsWithin_le_nhds (hcont_hγ.preimage_mem_nhds (Iio_mem_nhds (by rw [h0]; exact hc₀_lt_c₁)))
  have hev_w : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (w (γ t) - M) :=
    hslope_w.eventually (Ioi_mem_nhds hd_pos)
  have hev_all := (hev_lo.and hev_hi).and (hev_w.and self_mem_nhdsWithin)
  obtain ⟨t, ⟨⟨ht_lo, ht_hi⟩, ⟨ht_w, ht_pos⟩⟩⟩ := hev_all.exists
  have ht_pos' : 0 < t := ht_pos
  have hht_lo : c₀ ≤ h (γ t) := by
    have : 0 < h (γ t) - c₀ := by nlinarith [inv_pos.mpr ht_pos']
    linarith
  have hγt_A : γ t ∈ A := ⟨hht_lo, ht_hi.le⟩
  have hwt_le : w (γ t) ≤ M := hw_le_M (γ t) hγt_A
  have hwt_gt : M < w (γ t) := by
    have : 0 < w (γ t) - M := by nlinarith [inv_pos.mpr ht_pos']
    linarith
  linarith

private lemma finrank_kerOp_le_one {n : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ n) (hQ : Q.totalDegree ≤ n) :
    Module.finrank ℝ (kerOp (poincareCompactification n P Q)) ≤ 1 := by
  let c1 : L2S2 := mkL2 (fun _ : S2 => (1 : ℝ))
  have hle : kerOp (poincareCompactification n P Q) ≤ Submodule.span ℝ {c1} := by
    intro u hu
    obtain ⟨u_rep, hu_rep_c2, hu_rep_L2, hu_rep_pde⟩ := kerOp_has_C2_rep hP hQ hu
    have hconst := strong_max_principle_S2 n P Q hu_rep_c2 hu_rep_pde
    have hu_eq : u = u_rep basePt • c1 := by
      rw [← hu_rep_L2]
      have hfun : u_rep = fun _ : S2 => u_rep basePt * (1 : ℝ) := by ext p; rw [hconst p, mul_one]
      conv_lhs => rw [hfun]
      rw [mkL2_smul (u_rep basePt) (memLp_of_continuous continuous_const)]
    rw [hu_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c1))
  let φ : ℝ →ₗ[ℝ] L2S2 := LinearMap.toSpanSingleton ℝ L2S2 c1
  have hspan_eq : Submodule.span ℝ ({c1} : Set L2S2) = LinearMap.range φ :=
    LinearMap.span_singleton_eq_range ℝ L2S2 c1
  have hfd_span : FiniteDimensional ℝ (Submodule.span ℝ ({c1} : Set L2S2)) := by
    rw [hspan_eq]; exact Module.Finite.range φ
  calc Module.finrank ℝ (kerOp (poincareCompactification n P Q))
      ≤ Module.finrank ℝ (Submodule.span ℝ ({c1} : Set L2S2)) := Submodule.finrank_mono hle
    _ = Module.finrank ℝ (LinearMap.range φ) := by rw [hspan_eq]
    _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le φ
    _ = 1 := Module.finrank_self ℝ

end MO183196Proof

theorem OMA.solution : type_of% @OMA.S_mo_183196.main := by
  intro n
  refine ⟨1, fun P Q hP hQ => ?_⟩
  obtain ⟨hker_fd, hcoker_fd, hdim_eq⟩ := MO183196Proof.fredholm_index_zero hP hQ
  have hker_le : Module.finrank ℝ (OMA.S_mo_183196.kerOp (OMA.S_mo_183196.poincareCompactification n P Q)) ≤ 1 :=
    MO183196Proof.finrank_kerOp_le_one hP hQ
  exact ⟨hker_fd, hker_le, hcoker_fd, hdim_eq ▸ hker_le⟩
