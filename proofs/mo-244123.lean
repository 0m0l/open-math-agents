import OMAStatements.S_mo_244123

open Set Filter MeasureTheory Bundle Bornology
open scoped Manifold ContDiff BigOperators Matrix Topology ENNReal

namespace OMA.Counter244123
universe u
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev T := UnitAddTorus (Fin 4)
abbrev X := ULift.{u} (T ⊕ T)
noncomputable abbrev I := 𝓡 4
open OMA.S_mo_244123

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
instance : MeasurableSpace X.{u} := borel _
instance : BorelSpace X.{u} := ⟨rfl⟩
instance : SecondCountableTopology (AddCircle (1 : ℝ)) :=
  (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).isInducing.secondCountableTopology
instance : SecondCountableTopology X.{u} :=
  (Homeomorph.ulift : X.{u} ≃ₜ (T ⊕ T)).isInducing.secondCountableTopology

noncomputable def leftEnd (p : T) (i : Fin 4) : ℝ :=
  ((AddCircle.equivIoc (1 : ℝ) 0 (p i)) : ℝ) - 1 / 2
noncomputable def torusInv (y : E) : T := fun i => (WithLp.ofLp y i : AddCircle (1 : ℝ))
noncomputable def torusChart (p : T) : OpenPartialHomeomorph T E :=
  (OpenPartialHomeomorph.pi (fun i => (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (leftEnd p i)).symm)).trans
    (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.toOpenPartialHomeomorph
lemma torusInv_chart (p : T) (y : E) : (torusChart p).symm y = torusInv y := by
  funext i
  rfl
lemma torusChart_mem (p : T) : p ∈ (torusChart p).source := by
  simp [torusChart]
  intro i
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (leftEnd p i)
  let y : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (p i)).val
  have hy : y ∈ e.source := by
    change y ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (leftEnd p i)).source
    simp only [AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
    change y - 1 / 2 < y ∧ y < y - 1 / 2 + 1
    constructor <;> linarith
  have h := e.map_source hy
  have hq : (y : AddCircle (1 : ℝ)) = p i := (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (p i)
  simpa [e, hq] using h
lemma inv_add (x y : E) : torusInv (x + y) = torusInv x + torusInv y := by
  funext i
  exact QuotientAddGroup.mk_add (N := AddSubgroup.zmultiples (1 : ℝ)) _ _
lemma affine_near (p q : T) (y : E) (hy : (torusChart p).symm y ∈ (torusChart q).source) :
    (fun z => torusChart q ((torusChart p).symm z)) =ᶠ[𝓝 y]
      (fun z => z + (torusChart q ((torusChart p).symm y) - y)) := by
  let d := torusChart q ((torusChart p).symm y) - y
  have he : y + d = torusChart q ((torusChart p).symm y) := by dsimp [d]; abel
  have hd : torusInv (y + d) = torusInv y := by
    rw [he, ← torusInv_chart q, (torusChart q).left_inv hy, torusInv_chart]
  have hd0 : torusInv d = 0 := by
    rw [inv_add] at hd
    exact add_left_cancel (hd.trans (add_zero _).symm)
  have ht : y + d ∈ (torusChart q).target := he ▸ (torusChart q).map_source hy
  have hn : ∀ᶠ z in 𝓝 y, z + d ∈ (torusChart q).target :=
    (continuous_id.add continuous_const).continuousAt ((torusChart q).open_target.mem_nhds ht)
  filter_upwards [hn] with z hz
  change torusChart q ((torusChart p).symm z) = z + d
  have hs : (torusChart q).symm (z + d) = (torusChart p).symm z := by
    simp only [torusInv_chart, inv_add, hd0, add_zero]
  rw [← hs, (torusChart q).right_inv hz]

def left (p : T) : X.{u} := ⟨Sum.inl p⟩
def right (p : T) : X.{u} := ⟨Sum.inr p⟩
lemma leftOpen : Topology.IsOpenEmbedding (left : T → X.{u}) :=
  Homeomorph.ulift.symm.isOpenEmbedding.comp Topology.IsOpenEmbedding.inl
lemma rightOpen : Topology.IsOpenEmbedding (right : T → X.{u}) :=
  Homeomorph.ulift.symm.isOpenEmbedding.comp Topology.IsOpenEmbedding.inr
noncomputable def chart : X.{u} → OpenPartialHomeomorph X.{u} E
  | ⟨Sum.inl p⟩ => (torusChart p).lift_openEmbedding leftOpen
  | ⟨Sum.inr p⟩ => (torusChart p).lift_openEmbedding rightOpen
noncomputable instance : ChartedSpace E X.{u} where
  atlas := range chart
  chartAt := chart
  mem_chart_source := by
    rintro ⟨p|p⟩
    · exact ⟨p, torusChart_mem p, rfl⟩
    · exact ⟨p, torusChart_mem p, rfl⟩
  chart_mem_atlas p := ⟨p, rfl⟩
lemma chartTransition (p q : X.{u}) (y : E) (hy : (chart p).symm y ∈ (chart q).source) :
    ∃ d : E, ((chart q) ∘ (chart p).symm) =ᶠ[𝓝 y] (fun z => z + d) := by
  rcases p with ⟨p|p⟩ <;> rcases q with ⟨q|q⟩
  all_goals simp [chart, OpenPartialHomeomorph.lift_openEmbedding_symm, left, right] at hy
  all_goals
    refine ⟨torusChart q ((torusChart p).symm y) - y, ?_⟩
    simpa [chart, Function.comp_def, OpenPartialHomeomorph.lift_openEmbedding_symm,
      leftOpen.injective.extend_apply, rightOpen.injective.extend_apply] using affine_near p q y hy
instance : IsManifold I ∞ X.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ y hy
  change ContDiffWithinAt ℝ ∞ ((chart q) ∘ (chart p).symm) _ y
  obtain ⟨d, hd⟩ := chartTransition p q y hy.1.2
  exact ((contDiff_id.add (contDiff_const (c := d))).contDiffAt.congr_of_eventuallyEq hd).contDiffWithinAt
lemma flat (p q r : X.{u}) (hp : r ∈ (chartAt E p).source) (hq : r ∈ (chartAt E q).source) :
    fderiv ℝ ((chartAt E q) ∘ (chartAt E p).symm) (chartAt E p r) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨d, hd⟩ := chartTransition p q (chart p r) (by rw [(chart p).left_inv hp]; exact hq)
  change fderiv ℝ ((chart q) ∘ (chart p).symm) (chart p r) = _
  exact hd.fderiv_eq.trans ((hasFDerivAt_id _).add_const d).fderiv

lemma flatSymmL (p r : X.{u}) (hr : r ∈ (chartAt E p).source) :
    (trivializationAt E (TangentSpace I) p).symmL ℝ r = ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hr, tangentBundleCore_coordChange]
  simp [OpenPartialHomeomorph.extend, fderivWithin_univ]
  change fderiv ℝ ((chartAt E r) ∘ (chartAt E p).symm) (chartAt E p r) = (ContinuousLinearMap.id ℝ E : E →L[ℝ] E)
  exact flat p r r hr (mem_chart_source E r)

noncomputable def metric : ContMDiffRiemannianMetric I ∞ E (fun x : X.{u} => TangentSpace I x) where
  inner _ := innerSL ℝ (E := E)
  symm _ _ _ := real_inner_comm (F := E) _ _
  pos _ _ hv := (real_inner_self_pos (F := E)).2 hv
  isVonNBounded _ := by
    change IsVonNBounded ℝ {v : E | inner ℝ v v < 1}
    apply (NormedSpace.isVonNBounded_ball ℝ E 1).subset
    intro v hv
    simp only [Metric.mem_ball, dist_zero_right]
    change inner ℝ v v < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  contMDiff := by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change ContMDiffAt I (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ _ x
    apply (contMDiffAt_const (c := B)).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    simp only [ContinuousLinearMap.inCoordinates, flatSymmL x y hy]
    ext v w
    have hhy : y ∈ (trivializationAt (E →L[ℝ] ℝ) (fun b : X.{u} => TangentSpace I b →L[ℝ] ℝ) x).baseSet := by
      simpa [hom_trivializationAt, TangentBundle.trivializationAt_baseSet] using hy
    simp only [ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hhy, hom_trivializationAt_apply]
    simp [ContinuousLinearMap.inCoordinates, flatSymmL x y hy, B, Trivial.continuousLinearMapAt_trivialization]
    rfl

lemma inv_deriv (p : X.{u}) (y : E) (hy : y ∈ (chartAt E p).target) :
    mfderiv I I (fun z => (chartAt E p).symm z) y = ContinuousLinearMap.id ℝ E := by
  have hp : (chartAt E p).symm y ∈ (chartAt E p).source := (chartAt E p).symm.map_source hy
  rw [← flatSymmL p _ hp, TangentBundle.symmL_trivializationAt hp]
  simp [extChartAt, OpenPartialHomeomorph.extend]
  have hright := (chartAt E p).right_inv hy
  let d (z : E) : E →L[ℝ] E := mfderiv I I (fun w => (chartAt E p).symm w) z
  exact congrArg d hright.symm

lemma density (p : X.{u}) (y : E) (hy : y ∈ (chartAt E p).target) : metricDensity metric p y = 1 := by
  have hG : metricMatrix metric p y = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    unfold metricMatrix
    dsimp only
    rw [inv_deriv p y hy]
    change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) = _
    rw [OrthonormalBasis.inner_eq_ite]
    simp [Matrix.one_apply]
  simp [metricDensity, hG]

lemma torus_map (p : T) : Measure.map (torusChart p).symm ((volume : Measure E).restrict (torusChart p).target) =
    (volume : Measure T).restrict (torusChart p).source := by
  let V : Measure (Fin 4 → ℝ) := volume
  let box : Set (Fin 4 → ℝ) := univ.pi (fun i => Ioc (leftEnd p i) (leftEnd p i + 1))
  let F : (Fin 4 → ℝ) → T := fun y i => (y i : AddCircle (1 : ℝ))
  have hp : MeasurePreserving F (V.restrict box) volume := by
    rw [show V.restrict box = Measure.pi (fun i : Fin 4 => (volume : Measure ℝ).restrict (Ioc (leftEnd p i) (leftEnd p i + 1))) by
      exact Measure.restrict_pi_pi _ _]
    exact measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk 1 (leftEnd p i))
  have hpre : box ∩ F ⁻¹' (torusChart p).source = univ.pi (fun i => Ioo (leftEnd p i) (leftEnd p i + 1)) := by
    ext y
    simp [box, torusChart, F]
    constructor
    · rintro ⟨h₁, h₂⟩ i
      obtain ⟨ha, hb⟩ := h₁ i
      refine ⟨ha, lt_of_le_of_ne hb ?_⟩
      intro he
      apply h₂ i
      rw [he]
      exact AddCircle.coe_add_period 1 _
    · intro h
      refine ⟨fun i => ⟨(h i).1, (h i).2.le⟩, fun i => ?_⟩
      have hh := (AddCircle.openPartialHomeomorphCoe 1 (leftEnd p i)).map_source
        (by simpa using h i)
      simpa using hh
  have heq : ((torusChart p).symm : E → T) = F ∘ WithLp.ofLp := funext (torusInv_chart p)
  rw [heq, ← Measure.map_map hp.measurable (PiLp.volume_preserving_ofLp (Fin 4)).measurable]
  rw [← hp.map_eq, Measure.restrict_map hp.measurable (torusChart p).open_source.measurableSet]
  rw [Measure.restrict_restrict ((torusChart p).open_source.measurableSet.preimage hp.measurable), inter_comm, hpre]
  congr 1
  let s : Set (Fin 4 → ℝ) := univ.pi (fun i => Ioo (leftEnd p i) (leftEnd p i + 1))
  have hs : (torusChart p).target = WithLp.ofLp ⁻¹' s := by
    ext y
    simp [s, torusChart]
    rfl
  have hm : MeasurableSet s := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  rw [hs, ← Measure.restrict_map (PiLp.volume_preserving_ofLp (Fin 4)).measurable hm,
    (PiLp.volume_preserving_ofLp (Fin 4)).map_eq]

noncomputable def mu : Measure X.{u} := Measure.map left volume + Measure.map right volume
lemma lift_map (e : OpenPartialHomeomorph T E) (hv : Measure.map e.symm (volume.restrict e.target) = volume.restrict e.source)
    (f g : T → X.{u}) (hf : Topology.IsOpenEmbedding f) (hg : Topology.IsOpenEmbedding g)
    (hfg : Disjoint (range f) (range g)) :
    Measure.map (e.lift_openEmbedding hf) ((Measure.map f volume + Measure.map g volume).restrict (e.lift_openEmbedding hf).source) =
      volume.restrict (e.lift_openEmbedding hf).target := by
  let c := e.lift_openEmbedding hf
  change Measure.map c ((Measure.map f volume + Measure.map g volume).restrict c.source) = volume.restrict c.target
  have hs : c.source = f '' e.source := rfl
  have hzero : g ⁻¹' c.source = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hfg (by rw [hs] at hx; exact image_subset_range _ _ hx) ⟨x, rfl⟩
  have hrestrict : (Measure.map f volume + Measure.map g volume).restrict c.source = Measure.map f (volume.restrict e.source) := by
    rw [Measure.restrict_add, Measure.restrict_map hf.continuous.measurable c.open_source.measurableSet,
      Measure.restrict_map hg.continuous.measurable c.open_source.measurableSet, hzero, Measure.restrict_empty, Measure.map_zero, add_zero]
    rw [hs, hf.injective.preimage_image]
  have ht : c.target = e.target := rfl
  have hcm (v : Measure X.{u}) : AEMeasurable c (v.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hsm : AEMeasurable c.symm (volume.restrict c.target) :=
    c.symm.continuousOn.aemeasurable c.open_target.measurableSet
  have hh : Measure.map c.symm (volume.restrict c.target) = (Measure.map f volume + Measure.map g volume).restrict c.source := by
    rw [hrestrict, ht]
    simp only [c, OpenPartialHomeomorph.lift_openEmbedding_symm]
    rw [← hv]
    exact (AEMeasurable.map_map_of_aemeasurable hf.continuous.measurable.aemeasurable
      (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)).symm
  rw [← hh, AEMeasurable.map_map_of_aemeasurable (by rw [hh]; exact hcm _) hsm]
  have he : c ∘ c.symm =ᵐ[volume.restrict c.target] id := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
    exact c.right_inv hy
  rw [Measure.map_congr he, Measure.map_id]

lemma side_disjoint : Disjoint (range (left : T → X.{u})) (range right) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  cases h

lemma isVolume : IsRiemannianVolume (metric : ContMDiffRiemannianMetric I ∞ E (fun x : X.{u} => TangentSpace I x)) mu := by
  intro p
  dsimp only
  have hd : (fun y => ENNReal.ofReal (metricDensity metric p y)) =ᵐ[(volume : Measure E).restrict (chartAt E p).target] (1 : E → ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (chartAt E p).open_target.measurableSet] with y hy
    simp [density p y hy]
  rw [withDensity_congr_ae hd, withDensity_one]
  rcases p with ⟨p|p⟩
  · exact lift_map _ (torus_map p) _ _ leftOpen rightOpen side_disjoint
  · have hr := lift_map _ (torus_map p) _ _ rightOpen leftOpen side_disjoint.symm
    rw [add_comm] at hr
    exact hr

lemma torus_mass : (volume : Measure T) univ = 1 := by
  have hp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  have h1 : (volume : Measure (AddCircle (1 : ℝ))) univ = 1 := by
    rw [← hp.map_eq, Measure.map_apply hp.measurable MeasurableSet.univ]
    simp [Real.volume_Ioc]
  change Measure.pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ)))) univ = 1
  rw [Measure.pi_univ]
  simp [h1]

lemma lower (f : X.{u} → ℝ) (hf : Measurable f) (c : ℝ) (ι : T → X.{u}) (hi : Measurable ι)
    (hm : Measure.map ι volume ≤ mu) (h : ∀ x, f (ι x) = c) :
    ENNReal.ofReal |c| ≤ eLpNorm f 2 mu := by
  have hvol : (volume : Measure T) ≠ 0 := by
    intro hh
    have h1 := torus_mass
    simp [hh] at h1
  calc
    _ = eLpNorm (fun _ : T => c) 2 volume := by
      rw [eLpNorm_const _ (by norm_num) hvol]
      simp [Real.enorm_eq_ofReal_abs, torus_mass]
    _ = eLpNorm (f ∘ ι) 2 volume := by congr 1; funext x; exact (h x).symm
    _ = eLpNorm f 2 (Measure.map ι volume) := by
      symm
      exact eLpNorm_map_measure hf.aestronglyMeasurable hi.aemeasurable
    _ ≤ eLpNorm f 2 mu := eLpNorm_mono_measure f hm

def piece (a b : ℝ) : X.{u} → ℝ
  | ⟨Sum.inl _⟩ => a
  | ⟨Sum.inr _⟩ => b
lemma piece_smooth (a b : ℝ) (k : ℕ∞ω) : ContMDiff I 𝓘(ℝ, ℝ) k (piece a b : X.{u} → ℝ) := by
  rintro ⟨p|p⟩
  · apply (contMDiffAt_const (c := a)).congr_of_eventuallyEq
    filter_upwards [(leftOpen.isOpen_range).mem_nhds (show left p ∈ range left from ⟨p, rfl⟩)] with y hy
    obtain ⟨q, rfl⟩ := hy
    rfl
  · apply (contMDiffAt_const (c := b)).congr_of_eventuallyEq
    filter_upwards [(rightOpen.isOpen_range).mem_nhds (show right p ∈ range right from ⟨p, rfl⟩)] with y hy
    obtain ⟨q, rfl⟩ := hy
    rfl
lemma piece_laplace (a b : ℝ) (p : X.{u}) : laplaceBeltrami metric (piece a b) p = 0 := by
  have hh : (fun z : E => piece a b ((chartAt E p).symm z)) = fun _ => piece a b p := by
    funext z
    rcases p with ⟨p|p⟩ <;> rfl
  simp [laplaceBeltrami, hh]

noncomputable def value (t : ℝ) := t ^ 3 * Real.sqrt (1 + t ^ 2)
lemma equation (t : ℝ) (ht : 0 < t) : t + t ^ 3 = value t ^ 2 / t ^ 5 := by
  apply (eq_div_iff (pow_ne_zero _ ht.ne')).mpr
  rw [value, mul_pow, Real.sq_sqrt (by positivity)]
  ring
lemma quotient_lower (t : ℝ) (ht : 0 < t) : t⁻¹ ≤ value t / t ^ 4 := by
  apply (le_div_iff₀ (by positivity)).2
  have hs : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    have hb := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t ^ 2 by linarith [sq_nonneg t])
    simpa using hb
  have hh : t⁻¹ * t ^ 4 = t ^ 3 := by field_simp
  rw [hh, value]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (pow_nonneg ht.le _)

end OMA.Counter244123

open OMA.Counter244123

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244123.main) := by
  intro h
  obtain ⟨C, hC, hb⟩ := h (n := 4) (M := X) metric (by norm_num) mu isVolume
    (fun _ => 1) (fun _ => 1) contMDiff_const contMDiff_const (fun _ => by norm_num)
    (Or.inl fun _ => by norm_num) 1 (by norm_num)
  rw [show 2 * ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) - 2) = 4 by norm_num] at hb
  let t : ℝ := (C + 1)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  let A : X → ℝ := piece (value 1) (value t)
  let φ : X → ℝ := piece 1 t
  have hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A := piece_smooth _ _ _
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ := piece_smooth _ _ _
  have hφp : ∀ x, 0 < φ x := by
    rintro ⟨x|x⟩
    · exact zero_lt_one
    · exact ht
  have hn : ENNReal.ofReal 1 ≤ eLpNorm A 2 mu := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (lower A hA.continuous.measurable (value 1)
      left leftOpen.continuous.measurable (Measure.le_add_right le_rfl) (fun _ => rfl))
    have h1 : (1 : ℝ) ≤ value 1 := by simpa using quotient_lower 1 zero_lt_one
    exact h1.trans (le_abs_self _)
  have he := hb A hA hn φ hφ hφp
  have heq : ∀ x, -OMA.S_mo_244123.laplaceBeltrami metric φ x + 1 * φ x +
      (1 : ℝ) ^ 2 * Real.rpow (φ x) (4 - 1) = A x ^ 2 / Real.rpow (φ x) (4 + 1) := by
    intro x
    have h3 : Real.rpow (φ x) (4 - 1) = φ x ^ (3 : ℕ) := by
      calc
        _ = Real.rpow (φ x) ((3 : ℕ) : ℝ) := by congr 1 <;> norm_num
        _ = _ := Real.rpow_natCast _ _
    have h5 : Real.rpow (φ x) (4 + 1) = φ x ^ (5 : ℕ) := by
      calc
        _ = Real.rpow (φ x) ((5 : ℕ) : ℝ) := by congr 1 <;> norm_num
        _ = _ := Real.rpow_natCast _ _
    rw [show OMA.S_mo_244123.laplaceBeltrami metric φ x = 0 from piece_laplace _ _ _, h3, h5]
    simp only [neg_zero, zero_add, one_mul, one_pow]
    rcases x with ⟨x|x⟩
    · exact equation 1 zero_lt_one
    · exact equation t ht
  specialize he heq
  let f : X → ℝ := fun x => A x / Real.rpow (φ x) 4
  have hfe : f = piece (value 1) (value t / t ^ 4) := by
    funext x
    rcases x with ⟨x|x⟩
    · change value 1 / Real.rpow 1 4 = _
      simp [piece]
    · change value t / Real.rpow t 4 = value t / t ^ 4
      exact congrArg (value t / ·) (Real.rpow_natCast t 4)
  have hf : Measurable f := by
    rw [hfe]
    exact (piece_smooth _ _ 0).continuous.measurable
  have hright : ENNReal.ofReal |value t / t ^ 4| ≤ eLpNorm f 2 mu :=
    lower f hf _ right rightOpen.continuous.measurable (Measure.le_add_left le_rfl)
      (fun x => by rw [hfe]; rfl)
  have hv : C + 1 ≤ |value t / t ^ 4| := by
    have hh := quotient_lower t ht
    exact (by simpa [t] using hh : C + 1 ≤ value t / t ^ 4).trans (le_abs_self _)
  have hcontra := (ENNReal.ofReal_le_ofReal_iff hC).mp ((ENNReal.ofReal_le_ofReal hv).trans (hright.trans he))
  linarith
