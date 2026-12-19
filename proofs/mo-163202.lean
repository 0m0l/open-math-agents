import OMAStatements.S_mo_163202

open MeasureTheory Set Filter OMA.S_mo_163202
open scoped ContDiff Topology FourierTransform InnerProductSpace BigOperators
namespace OMA.Aux163202
universe u
abbrev C0 := AddCircle (1 : ℝ)
abbrev C := ULift.{u} C0
instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
noncomputable abbrev μ : Measure C.{u} := Measure.map ULift.up (volume : Measure C0)
noncomputable abbrev H := Lp ℂ 2 μ.{u}
abbrev E := Coordinates 1
noncomputable abbrev I := CoordinateModel 1
noncomputable def Q : C(C.{u}, ℂ) →L[ℂ] H.{u} := ContinuousMap.toLp 2 μ ℂ
instance : μ.{u}.IsOpenPosMeasure where
  open_pos s hs hn := by
    rw [Measure.map_apply measurable_up hs.measurableSet]
    exact ((hs.preimage continuous_uliftUp).measure_pos volume
      (hn.preimage (Homeomorph.ulift : C.{u} ≃ₜ C0).symm.surjective)).ne'
lemma vol_ball (x : C.{u}) (r : ℝ) : μ (Metric.closedBall x r) = ENNReal.ofReal (min 1 (2*r)) := by
  rw [Measure.map_apply measurable_up Metric.isClosed_closedBall.measurableSet]
  exact AddCircle.volume_closedBall 1 r (x := x.down)

noncomputable def iso : ℝ ≃ₗᵢ[ℝ] E :=
  { toFun := EuclideanSpace.single 0
    invFun := fun x => x.ofLp 0
    left_inv := by intro x; simp
    right_inv := by intro y; ext i; have : i = 0 := Subsingleton.elim _ _; subst i; simp
    map_add' := by intro x y; ext i; have : i = 0 := Subsingleton.elim _ _; subst i; simp
    map_smul' := by intro c x; ext i; have : i = 0 := Subsingleton.elim _ _; subst i; simp
    norm_map' := by simp }
abbrev q (a : ℝ) : C.{u} := ULift.up (a : C0)
@[simp] lemma q_zero : q.{u} 0 = 0 := by
  change ULift.up ((0:ℝ):C0) = ULift.up 0
  simp
noncomputable def ch (a : ℝ) : OpenPartialHomeomorph C.{u} E :=
  (Homeomorph.ulift : C.{u} ≃ₜ C0).toOpenPartialHomeomorph.trans
    ((AddCircle.openPartialHomeomorphCoe 1 a).symm.trans iso.toHomeomorph.toOpenPartialHomeomorph)
lemma ch_source (a : ℝ) : (ch.{u} a).source = {q a}ᶜ := by ext z; cases z; simp [ch, q, Homeomorph.ulift]
lemma ch_target (a : ℝ) : (ch.{u} a).target = iso.symm ⁻¹' Ioo a (a+1) := by ext y; simp [ch]
lemma ch_symm (a : ℝ) (y : E) : (ch.{u} a).symm y = q (iso.symm y) := by simp [ch, Homeomorph.ulift]
lemma q_mem {a x : ℝ} (hx : x ∈ Ioo a (a+1)) : q.{u} x ∈ (ch a).source := by
  have h : iso x ∈ (ch.{u} a).target := by simpa [ch_target] using hx
  simpa [ch_symm] using (ch.{u} a).map_target h
noncomputable instance : ChartedSpace E C.{u} where
  atlas := range ch
  chartAt p := ch (if p = 0 then -(1/2) else 0)
  mem_chart_source p := by
    split_ifs with hp
    · subst p
      simpa using (q_mem.{u} (x := 0) (a := -(1/2)) (by norm_num))
    · simpa [ch_source] using hp
  chart_mem_atlas p := mem_range_self _
lemma q_ne : q.{u} (1/4) ≠ 0 := by
  have h := q_mem.{u} (a := 0) (x := 1/4) (by norm_num)
  rw [ch_source, q_zero] at h
  exact h
lemma integer_diff {x y : ℝ} (he : (x : C0) = (y : C0)) : ∃ k : ℤ, x - y = (k : ℝ) := by
  have hh : ((x-y : ℝ) : C0) = 0 := by simpa [AddCircle.coe_sub] using sub_eq_zero.mpr he
  rw [AddCircle.coe_eq_zero_iff] at hh
  obtain ⟨k,hk⟩ := hh
  exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
instance : IsManifold I ∞ C.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  let e := (ch.{u} a).symm.trans (ch b)
  change ContDiffOn ℝ ∞ (fun y => e y) (id ⁻¹' e.source ∩ range (@id E))
  simp only [preimage_id_eq, range_id, inter_univ]
  intro y hy
  let d := fun z => iso.symm (e z) - iso.symm z
  have hcont : ContinuousWithinAt d e.source y :=
    (iso.symm.continuous.continuousAt.comp_continuousWithinAt (e.continuousOn y hy)).sub
      iso.symm.continuous.continuousWithinAt
  have hint : ∀ z ∈ e.source, ∃ k : ℤ, d z = (k : ℝ) := by
    intro z hz
    apply integer_diff
    have hzb : (ch.{u} a).symm z ∈ (ch b).source := hz.2
    simpa [e, ch_symm] using congrArg ULift.down ((ch b).left_inv hzb)
  have hh : ∀ᶠ z in 𝓝[e.source] y, d z = d y := by
    have hb := hcont.eventually (Metric.ball_mem_nhds (d y) (by norm_num : (0:ℝ)<1))
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hzs
    obtain ⟨k,hk⟩ := hint z hzs
    obtain ⟨l,hl⟩ := hint y hy
    rw [Real.dist_eq, hk, hl, abs_lt] at hz
    have hkl : k = l := by
      have h₁ : (-1 : ℤ) < k-l := by exact_mod_cast hz.1
      have h₂ : k-l < (1 : ℤ) := by exact_mod_cast hz.2
      omega
    simp [hk, hl, hkl]
  have hf : ContDiff ℝ ∞ (fun z : E => z + iso (d y)) := contDiff_id.add contDiff_const
  apply hf.contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [hh] with z hz
    apply iso.symm.injective
    simp only [map_add, LinearIsometryEquiv.symm_apply_apply]
    dsimp [d] at hz ⊢
    linarith
  · apply iso.symm.injective
    simp [d]
lemma measure_ch (a : ℝ) : Measure.map (ch.{u} a) (μ.restrict (ch a).source) =
    (volume : Measure E).restrict (ch.{u} a).target := by
  have hch : Measurable (ch.{u} a) := by
    change Measurable (fun x : C.{u} => iso ((AddCircle.openPartialHomeomorphCoe 1 a).symm x.down))
    simp only [AddCircle.openPartialHomeomorphCoe_symm_apply]
    exact iso.continuous.measurable.comp (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco 1 a).measurable.comp measurable_down))
  have hq := AddCircle.measurePreserving_mk 1 a
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))] at hq
  have hi := iso.symm.measurePreserving.restrict_preimage (isOpen_Ioo (a := a) (b := a+1)).measurableSet
  rw [← ch_target.{u}] at hi
  have hup : MeasurePreserving (ULift.up : C0 → C.{u}) volume μ := ⟨measurable_up,rfl⟩
  have hh : MeasurePreserving (fun z => (ch.{u} a).symm z) ((volume : Measure E).restrict (ch.{u} a).target) μ := by
    simpa only [ch_symm, Function.comp_def] using hup.comp (hq.comp hi)
  rw [← hh.map_eq, Measure.restrict_map hh.measurable (ch a).open_source.measurableSet, Measure.map_map hch hh.measurable]
  rw [Measure.restrict_restrict ((ch a).open_source.measurableSet.preimage hh.measurable)]
  have ht : (ch.{u} a).symm ⁻¹' (ch a).source ∩ (ch.{u} a).target = (ch.{u} a).target :=
    inter_eq_right.mpr (fun _ hy => (ch a).map_target hy)
  rw [ht]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (ch.{u} a).open_target.measurableSet] with y hy
  exact (ch a).right_inv hy
lemma density : IsSmoothPositiveDensity (n := 1) μ.{u} := by
  intro p
  refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
  simp only [ENNReal.ofReal_one]
  rw [show (fun _ : E => (1 : ENNReal)) = 1 from rfl, withDensity_one]
  exact measure_ch (if p = 0 then -(1/2) else 0)

noncomputable def edge (j : ℕ) : ℝ := 1 / ((j : ℝ) + 4)
noncomputable def U (j : ℕ) : Set C.{u} := q '' Ioo (edge (j+1)) (edge j)
lemma edge_pos (j : ℕ) : 0 < edge j := by unfold edge; positivity
lemma edge_lt (j : ℕ) : edge j < (1/2 : ℝ) := by
  unfold edge
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) j]
lemma edge_anti : StrictAnti edge := by
  intro i j hij
  unfold edge
  apply one_div_lt_one_div_of_lt (by positivity)
  have h : (i:ℝ) < (j:ℝ) := by exact_mod_cast hij
  linarith
lemma inI {j : ℕ} {x : ℝ} (hx : x ∈ Ioo (edge (j+1)) (edge j)) : x ∈ Ioo (0:ℝ) 1 :=
  ⟨(edge_pos _).trans hx.1, hx.2.trans ((edge_lt _).trans (by norm_num))⟩
lemma U_open (j : ℕ) : IsOpen (U.{u} j) := by
  rw [ULift.isOpen_iff]
  have he : ULift.up ⁻¹' U.{u} j = (fun x : ℝ => (x : C0)) '' Ioo (edge (j+1)) (edge j) := by
    ext x; simp [U, q]
  rw [he]
  exact (AddCircle.openPartialHomeomorphCoe 1 0).isOpen_image_of_subset_source isOpen_Ioo
    (fun x hx => by simpa using inI hx)
lemma U_nonempty (j : ℕ) : (U.{u} j).Nonempty := (nonempty_Ioo.mpr (edge_anti (Nat.lt_succ_self j))).image _
lemma U_pairwise : Pairwise (fun i j => Disjoint (U.{u} i) (U j)) := by
  have h : ∀ i j : ℕ, i < j → Disjoint (U.{u} i) (U j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have heq : y = x := (AddCircle.openPartialHomeomorphCoe 1 0).injOn
      (by simpa using inI hy) (by simpa using inI hx) (congrArg ULift.down he)
    subst y
    exact ((edge_anti.antitone (Nat.succ_le_of_lt hij)).trans_lt hx.1).not_ge hy.2.le
  intro i j hij
  rcases lt_or_gt_of_ne hij with ht | ht
  · exact h i j ht
  · exact (h j i ht).symm
lemma q_cont : Continuous q.{u} := continuous_uliftUp.comp (AddCircle.continuous_mk' 1)
lemma U_small (s : Set C.{u}) (hs : s ∈ 𝓝 (0 : C.{u})) : ∀ᶠ j in atTop, U j ⊆ s := by
  have hh : q ⁻¹' s ∈ 𝓝 (0 : ℝ) := q_cont.continuousAt (by simpa using hs)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hh
  have ht : Tendsto edge atTop (𝓝 0) := by
    unfold edge
    simpa [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4:ℝ)))))
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj z hz
  obtain ⟨x,hx,rfl⟩ := hz
  apply hsub
  simpa [Real.dist_eq, abs_of_pos ((edge_pos _).trans hx.1)] using hx.2.trans hj
lemma closure_U_subset (j : ℕ) (p : C.{u}) : closure (U j) ⊆ (chartAt E p).source := by
  have hcl : closure (U.{u} j) ⊆ q '' Icc (edge (j+1)) (edge j) :=
    closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image q_cont).isClosed
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hcl hz
  have hx₁ := (edge_pos (j+1)).trans_le hx.1
  have hx₂ := hx.2.trans_lt (edge_lt j)
  change q x ∈ (ch (if p = 0 then -(1/2) else 0)).source
  apply q_mem
  split_ifs <;> constructor <;> linarith

noncomputable def inChart (p : C.{u}) (f : C.{u} → ℂ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ f)
    (hs : tsupport f ⊆ (chartAt E p).source) : SchwartzMap E ℂ := by
  classical
  let e := chartAt E p
  let g := e.target.indicator (f ∘ e.symm)
  have hc : IsCompact (e '' tsupport f) := (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono hs)
  have hsub : tsupport g ⊆ e '' tsupport f := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    have ht : y ∈ e.target := by
      by_contra hh
      exact hy (indicator_of_notMem hh _)
    exact ⟨e.symm y, subset_tsupport _ (by simpa [g, ht] using hy), e.right_inv ht⟩
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport g
    · have ht : y ∈ e.target := by
        obtain ⟨x,hx,rfl⟩ := hsub hy
        exact e.map_source (hs hx)
      have hh : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
        apply ContMDiffOn.contDiffOn
        exact hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := I) (x := p))
      apply ((hh y ht).contDiffAt (e.open_target.mem_nhds ht)).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      simp [g, hz]
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy] with z hz
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
  exact HasCompactSupport.toSchwartzMap (hc.of_isClosed_subset (isClosed_tsupport g) hsub) hg
lemma inChart_apply (p : C.{u}) (f : C.{u} → ℂ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ f)
    (hs : tsupport f ⊆ (chartAt E p).source) (y : E) :
    inChart p f hf hs y = (chartAt E p).target.indicator (f ∘ (chartAt E p).symm) y := rfl
lemma scaleAux {F : Type*} [TopologicalSpace F] [FirstCountableTopology F] [AddCommGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] (v : ℕ → F) :
    ∃ b : ℕ → ℝ, (∀ j, 0 < b j) ∧ Tendsto (fun j => b j • v j) atTop (𝓝 0) := by
  obtain ⟨S,hS⟩ := exists_antitone_basis (𝓝 (0 : F))
  have h (j : ℕ) : ∃ b : ℝ, 0 < b ∧ b • v j ∈ S j := by
    have hh : Continuous (fun b : ℝ => b • v j) := continuous_id.smul continuous_const
    have ht := (hh.continuousAt (x := (0:ℝ))).tendsto
    change Tendsto (fun b : ℝ => b • v j) (𝓝 0) (𝓝 ((0:ℝ) • v j)) at ht
    rw [zero_smul] at ht
    have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
    exact (hpos.and ((ht.mono_left nhdsWithin_le_nhds).eventually (hS.mem j))).exists
  choose b hb hbu using h
  refine ⟨b,hb,fun s hs => ?_⟩
  change ∀ᶠ j in atTop, b j • v j ∈ s
  obtain ⟨N,hN⟩ := hS.mem_iff.mp hs
  filter_upwards [eventually_ge_atTop N] with j hj
  exact hN (hS.antitone hj (hbu j))
lemma simultaneous (f : ℕ → C.{u} → ℂ) (hf : ∀ j, ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ (f j))
    (hs : ∀ j p, tsupport (f j) ⊆ (chartAt E p).source) :
    ∃ b : ℕ → ℝ, (∀ j, 0 < b j) ∧ ∀ p,
    Tendsto (fun j => b j • inChart p (f j) (hf j) (hs j p)) atTop (𝓝 0) := by
  let p₁ : C.{u} := q (1/4)
  let v (p : C.{u}) (j : ℕ) := inChart p (f j) (hf j) (hs j p)
  obtain ⟨b,hb,ht⟩ := scaleAux (fun j => (v 0 j, v p₁ j))
  have h₁ : Tendsto (Prod.fst : SchwartzMap E ℂ × SchwartzMap E ℂ → SchwartzMap E ℂ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have h₂ : Tendsto (Prod.snd : SchwartzMap E ℂ × SchwartzMap E ℂ → SchwartzMap E ℂ) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  refine ⟨b,hb,fun p => ?_⟩
  by_cases hp : p = 0
  · subst p
    exact h₁.comp ht
  · have he : chartAt E p = chartAt E p₁ := by
      change ch.{u} (if p = 0 then -(1/2) else 0) = ch (if p₁ = 0 then -(1/2) else 0)
      simp [hp, show p₁ ≠ 0 from q_ne]
    have hv (j : ℕ) : v p j = v p₁ j := by ext y; simp only [v,inChart_apply,he]
    have ht₂ : Tendsto (fun j => b j • v p₁ j) atTop (𝓝 0) := h₂.comp ht
    simpa only [← hv] using ht₂

noncomputable def chartInput (p : C.{u}) (ψ f : C.{u} → ℂ) : E → ℂ :=
  (chartAt E p).target.indicator (fun y => ψ ((chartAt E p).symm y) * f ((chartAt E p).symm y))
lemma rightSchwartz (p : C.{u}) (f : ℕ → C.{u} → ℂ)
    (hf : ∀ j, ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ (f j))
    (hsf : ∀ j, tsupport (f j) ⊆ (chartAt E p).source)
    (ψ : C.{u} → ℂ) (hψ : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ ψ)
    (hsψ : tsupport ψ ⊆ (chartAt E p).source)
    (b : ℕ → ℝ) (hb : Tendsto (fun j => b j • inChart p (f j) (hf j) (hsf j)) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, Integrable (𝓕 (chartInput p ψ (b j • f j))) ∧
      ∫ ξ, ‖𝓕 (chartInput p ψ (b j • f j)) ξ‖ ≤ K := by
  let g (j : ℕ) := b j • inChart p (f j) (hf j) (hsf j)
  let ψ' := inChart p ψ hψ hsψ
  let W := (SchwartzMap.fourierTransformCLM ℂ).comp (SchwartzMap.smulLeftCLM ℂ (ψ' : E → ℂ))
  let F := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure E)).comp W
  change Tendsto g atTop (𝓝 0) at hb
  have ht : Tendsto (fun j => ‖F (g j)‖) atTop (𝓝 0) := by
    simpa only [map_zero, norm_zero, Function.comp_apply] using (F.continuous.continuousAt.tendsto.comp hb).norm
  obtain ⟨K,hK⟩ := ht.bddAbove_range
  refine ⟨max 0 K, le_max_left _ _, fun j => ?_⟩
  have heq : (SchwartzMap.smulLeftCLM ℂ (ψ' : E → ℂ) (g j) : E → ℂ) = chartInput p ψ (b j • f j) := by
    rw [SchwartzMap.smulLeftCLM_apply ψ'.hasTemperateGrowth]
    funext y
    simp only [g, ψ', inChart_apply, smul_apply, chartInput, Pi.smul_apply]
    by_cases hy : y ∈ (chartAt E p).target <;> simp [hy, smul_eq_mul]
  have hw : (W (g j) : E → ℂ) = 𝓕 (chartInput p ψ (b j • f j)) := by simp [W, SchwartzMap.fourier_coe, heq]
  refine ⟨hw ▸ (W (g j)).integrable, ?_⟩
  rw [← hw, ← SchwartzMap.norm_toLp_one, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ)]
  exact (hK ⟨j, rfl⟩).trans (le_max_right _ _)
lemma chartBound (p : C.{u}) (χ ψ : C.{u} → ℂ) (a : E × E → ℂ) (f : ℕ → C.{u} → ℂ)
    (hc : Continuous χ) (ha : IsOrderZeroSymbol a)
    (K : ℝ) (hK : 0 ≤ K) (hi : ∀ j, Integrable (𝓕 (chartInput p ψ (f j))) ∧
      ∫ ξ, ‖𝓕 (chartInput p ψ (f j)) ξ‖ ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖chartQuantization p χ ψ a (f j) x‖ ≤ B := by
  classical
  obtain ⟨A,hA,hab⟩ := ha.2 0 0
  have hA' : ∀ x ξ, ‖a (x,ξ)‖ ≤ A := by simpa using hab
  obtain ⟨B,hB⟩ := (isCompact_range hc.norm).bddAbove
  refine ⟨max 0 B * (A * K), by positivity, fun j x => ?_⟩
  unfold chartQuantization
  rw [norm_mul]
  apply mul_le_mul ((hB ⟨x,rfl⟩).trans (le_max_right _ _)) _ (norm_nonneg _) (le_max_left _ _)
  rw [Real.fourierInv_eq']
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul, norm_mul]
  have hb := (hi j).1.norm.const_mul A
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb ?_).trans ?_
  · filter_upwards with ξ
    exact mul_le_mul_of_nonneg_right (hA' _ _) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hi j).2 hA
lemma smoothInput (V : Set C.{u}) (hV : IsOpen V) (hn : V.Nonempty) :
    ∃ (f : C.{u} → ℂ) (hf : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ f),
      Function.support f ⊆ V ∧ ‖Q ⟨f,hf.continuous⟩‖ = 1 := by
  obtain ⟨g,hg,hgd,-⟩ := hV.exists_contMDiff_support_eq I (n := ⊤)
  let F : C(C.{u}, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hgd.continuous⟩
  have hF : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ (F : C.{u} → ℂ) :=
    (Complex.ofRealCLM.contDiff.contMDiff).comp hgd
  have hsp : Function.support (F : C.{u} → ℂ) = V := by rw [← hg]; ext x; simp [F, Function.mem_support]
  have hne : F ≠ 0 := by
    obtain ⟨x,hx⟩ := hn
    intro h
    rw [← hsp, h] at hx
    exact hx rfl
  have hp : 0 < ‖Q F‖ := norm_pos_iff.mpr (fun h => hne
    (ContinuousMap.toLp_injective μ (p := 2) (𝕜 := ℂ) (E := ℂ) (by simpa [Q] using h)))
  let c : ℂ := ((‖Q F‖⁻¹ : ℝ) : ℂ)
  let G := c • F
  have hG : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ (G : C.{u} → ℂ) :=
    ((ContinuousLinearMap.mul ℝ ℂ c).contDiff.contMDiff).comp hF
  refine ⟨G,hG, ?_, ?_⟩
  · intro x hx
    rw [← hsp]
    intro h
    exact hx (by simp [G, h])
  · change ‖Q G‖ = 1
    simp [G, c, norm_smul, hp.ne']
lemma uniformOutputs (f : ℕ → C.{u} → ℂ) (hf : ∀ j, ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ (f j))
    (hs : ∀ j p, tsupport (f j) ⊆ (chartAt E p).source)
    (b : ℕ → ℝ) (hb : ∀ p, Tendsto (fun j => b j • inChart p (f j) (hf j) (hs j p)) atTop (𝓝 0))
    (P : BoundedOperators μ.{u}) (hP : P ∈ psiZero (n := 1) μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ᵐ x ∂μ, ‖(b j • P (Q ⟨f j,(hf j).continuous⟩) : H.{u}) x‖ ≤ B := by
  obtain ⟨r,p,χ,ψ,a,k,hk,hdata,hformula⟩ := hP
  have hh (i : Fin r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖chartQuantization (p i) (χ i) (ψ i) (a i) (b j • f j) x‖ ≤ B := by
    obtain ⟨K,hK,hKi⟩ := rightSchwartz (p i) f hf (fun j => hs j (p i)) (ψ i) (hdata i).2.1 (hdata i).2.2.2.1 b (hb (p i))
    exact chartBound (p i) (χ i) (ψ i) (a i) _ (hdata i).1.continuous (hdata i).2.2.2.2 K hK hKi
  choose B hB hbnd using hh
  let v (j : ℕ) := b j • inChart (0 : C.{u}) (f j) (hf j) (hs j 0)
  have htv : Tendsto (fun j => SchwartzMap.seminorm ℝ 0 0 (v j)) atTop (𝓝 0) := by
    have hc : Continuous (SchwartzMap.seminorm ℝ 0 0 : SchwartzMap E ℂ → ℝ) :=
      (schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (0,0)
    have hv : Tendsto v atTop (𝓝 0) := hb 0
    simpa only [map_zero, Function.comp_def] using (hc.continuousAt.tendsto.comp hv)
  obtain ⟨D,hD⟩ := htv.bddAbove_range
  have hfD (j : ℕ) (x : C.{u}) : ‖(b j • f j) x‖ ≤ max 0 D := by
    let e := chartAt E (0 : C.{u})
    by_cases hx : x ∈ e.source
    · have h := SchwartzMap.norm_le_seminorm ℝ (v j) (e x)
      have h' : v j (e x) = (b j • f j) x := by simp [v, inChart_apply, e.map_source hx, e.left_inv hx, e]
      rw [h'] at h
      exact h.trans ((hD ⟨j,rfl⟩).trans (le_max_right _ _))
    · have hz : f j x = 0 := by
        by_contra hh
        exact hx (hs j 0 (subset_tsupport _ hh))
      simp [hz]
  obtain ⟨L,hL⟩ := (isCompact_range hk.continuous.norm).bddAbove
  let K := max 0 L * max 0 D * μ.{u}.real univ
  have hK (j : ℕ) (x : C.{u}) : ‖∫ y, k (x,y) * (b j • f j) y ∂μ‖ ≤ K := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul ((hL ⟨(x,y),rfl⟩).trans (le_max_right _ _)) (hfD j y) (norm_nonneg _) (le_max_left _ _)
  refine ⟨(∑ i, B i) + K, add_nonneg (Finset.sum_nonneg fun i _ => hB i) (by dsimp [K]; positivity), fun j => ?_⟩
  have hsm : ContMDiff I (modelWithCornersSelf ℝ ℂ) ∞ (b j • f j) :=
    ((ContinuousLinearMap.mul ℝ ℂ (b j : ℂ)).contDiff.contMDiff).comp (hf j)
  have heq : Q ⟨b j • f j,hsm.continuous⟩ = b j • Q ⟨f j,(hf j).continuous⟩ := by
    change Q ((b j : ℂ) • (⟨f j,(hf j).continuous⟩ : C(C.{u},ℂ))) = _
    exact Q.map_smul _ _
  have hh := hformula _ hsm
  change (fun x => (P (Q ⟨b j • f j,hsm.continuous⟩)) x) =ᵐ[μ] _ at hh
  rw [heq, P.map_smul_of_tower] at hh
  filter_upwards [hh] with x hx
  rw [hx]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hbnd i j x)) (hK j x))

noncomputable def ind (S : Set C.{u}) (hS : MeasurableSet S) : H.{u} := indicatorConstLp 2 hS (measure_ne_top _ _) 1
lemma ind_coe (S : Set C.{u}) (hS : MeasurableSet S) : (ind S hS : C.{u} → ℂ) =ᵐ[μ] S.indicator (fun _ => 1) := indicatorConstLp_coeFn
lemma smallSet (V : Set C.{u}) (hV : IsOpen V) (hn : V.Nonempty) (b : ℝ) (hb : 0 < b) :
    ∃ (S : Set C.{u}) (hS : MeasurableSet S), S ⊆ V ∧ 0 < ‖ind S hS‖ ∧ ‖ind S hS‖ ≤ b := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨η,hη,he⟩ := exists_eLpNorm_indicator_le (μ := μ.{u}) (p := 2) (by norm_num) (1 : ℂ)
    (ε := ENNReal.ofReal b) (by simp [hb])
  let d : ℝ := min (r/2) ((η : ℝ)/2)
  have hd : 0 < d := by
    have hη' : (0 : ℝ) < η := by exact_mod_cast hη
    dsimp [d]; positivity
  let S := Metric.closedBall x d
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hsmall : μ S ≤ (η : ENNReal) := by
    rw [show S = Metric.closedBall x d from rfl, vol_ball, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    linarith [min_le_right (1:ℝ) (2*d), min_le_right (r/2) ((η : ℝ)/2)]
  have hpos : 0 < μ S := by
    rw [show S = Metric.closedBall x d from rfl, vol_ball]
    simp [hd]
  refine ⟨S,hS, ?_, ?_, ?_⟩
  · intro y hy
    apply hrV
    exact (Metric.mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  · rw [ind, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)) _
  · rw [Lp.norm_def, eLpNorm_congr_ae (ind_coe S hS)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he S hsmall)).trans_eq (ENNReal.toReal_ofReal hb.le)

lemma normMono (v w : H.{u}) (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖w x‖) : ‖v‖ ≤ ‖w‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) (eLpNorm_mono_ae h)
lemma mulMem (f : C.{u} → ℂ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, ‖f x‖ ≤ B) (v : H.{u}) : MemLp (fun x => f x * v x) 2 μ := by
  refine ((Lp.memLp v).const_smul B).mono (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with x
  change ‖f x * v x‖ ≤ ‖B • v x‖
  rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
lemma mulNorm' (v w : H.{u}) (f : C.{u} → ℂ) (ha : (w : C.{u} → ℂ) =ᵐ[μ] fun x => f x * v x)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) : ‖w‖ ≤ B * ‖v‖ := by
  rw [← abs_of_nonneg hB, ← Real.norm_eq_abs, ← norm_smul]
  apply normMono
  filter_upwards [ha, Lp.coeFn_smul B v] with x hx hy
  simp only [hx, hy, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
noncomputable def multiplier (f : C.{u} → ℂ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, ‖f x‖ ≤ B) : BoundedOperators μ.{u} := by
  let F (v : H.{u}) := (mulMem f hf B hB hb v).toLp _
  have hF (v : H.{u}) : (F v : C.{u} → ℂ) =ᵐ[μ] fun x => f x * v x := (mulMem f hf B hB hb v).coeFn_toLp
  let G : H.{u} →ₗ[ℂ] H.{u} := {
    toFun := F
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [hF (v+w), hF v, hF w, Lp.coeFn_add v w, Lp.coeFn_add (F v) (F w)] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, mul_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hF (c • v), hF v, Lp.coeFn_smul c v, Lp.coeFn_smul c (F v)] with x h₁ h₂ h₃ h₄
      simp only [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₃, h₂, smul_eq_mul]
      ring }
  exact G.mkContinuous B (fun v => mulNorm' v (F v) f (hF v) B hB hb)
lemma multiplier_apply (f : C.{u} → ℂ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, ‖f x‖ ≤ B) (v : H.{u}) : (multiplier f hf B hB hb v : C.{u} → ℂ) =ᵐ[μ] fun x => f x * v x :=
  (mulMem f hf B hB hb v).coeFn_toLp
lemma mulNorm (A : BoundedOperators μ.{u}) (f : C.{u} → ℂ)
    (ha : ∀ v : H.{u}, (A v : C.{u} → ℂ) =ᵐ[μ] fun x => f x * v x)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) : ‖A‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun v => mulNorm' v (A v) f (ha v) B hB hb
lemma orthog_support (v w : H.{u}) (hvw : ∀ᵐ x ∂μ, v x = 0 ∨ w x = 0) : ⟪v, w⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hvw] with x hx
  rcases hx with hx | hx <;> simp [hx]
lemma orthoSets (v : ℕ → H.{u}) (S : ℕ → Set C.{u}) (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hv : ∀ i, ‖v i‖ = 1) (hs : ∀ i, ∀ᵐ x ∂μ, x ∉ S i → v i x = 0) : Orthonormal ℂ v := by
  refine ⟨hv, fun i j hij => orthog_support _ _ ?_⟩
  filter_upwards [hs i, hs j] with x hxi hxj
  by_cases h : x ∈ S i
  · exact Or.inr (hxj (Set.disjoint_left.mp (hd hij) h))
  · exact Or.inl (hxi h)
lemma mul_eigen (A : BoundedOperators μ.{u}) (f : C.{u} → ℂ)
    (ha : ∀ v : H.{u}, (A v : C.{u} → ℂ) =ᵐ[μ] fun x => f x * v x) (c : ℂ)
    {S : Set C.{u}} (hf : ∀ x ∈ S, f x = c) (v w : H.{u})
    (hv : ∀ᵐ x ∂μ, x ∉ S → v x = 0) (hw : ∀ᵐ x ∂μ, x ∉ S → w x = 0) :
    A w = c • w ∧ ∀ z, ⟪v, A z⟫_ℂ = c * ⟪v,z⟫_ℂ := by
  constructor
  · apply Lp.ext
    filter_upwards [ha w, Lp.coeFn_smul c w, hw] with x h₁ h₂ h₃
    by_cases hx : x ∈ S <;> simp [h₁, h₂, hf, hx, h₃, smul_eq_mul]
  · intro z
    have hh : ⟪v, A z - c • z⟫_ℂ = 0 := by
      apply orthog_support
      filter_upwards [ha z, hv, Lp.coeFn_sub (A z) (c • z), Lp.coeFn_smul c z] with x h₁ h₂ h₃ h₄
      by_cases hx : x ∈ S
      · exact Or.inr (by rw [h₃, Pi.sub_apply, h₁, h₄, Pi.smul_apply, hf x hx, smul_eq_mul, sub_self])
      · exact Or.inl (h₂ hx)
    simpa [inner_sub_right, inner_smul_right, sub_eq_zero] using hh

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
noncomputable def component (v : F) (hv : ‖v‖ = 1) : ℂ →ₗᵢ[ℂ] F where
  toLinearMap := LinearMap.toSpanSingleton ℂ F v
  norm_map' c := by change ‖c • v‖ = ‖c‖; rw [norm_smul, hv, mul_one]
lemma orthoFamily (v : ℕ → F) (hv : Orthonormal ℂ v) :
    OrthogonalFamily ℂ (fun _ : ℕ => ℂ) (fun i => component (v i) (hv.norm_eq_one i)) := by
  intro i j hij c d
  change ⟪c • v i, d • v j⟫_ℂ = 0
  simp [hv.inner_eq_zero hij]
variable [CompleteSpace F]
noncomputable def synth (v : ℕ → F) (hv : Orthonormal ℂ v) := (orthoFamily v hv).linearIsometry
lemma synth_single (v : ℕ → F) (hv : Orthonormal ℂ v) (i : ℕ) : synth v hv (lp.single 2 i (1 : ℂ)) = v i := by
  simp [synth, OrthogonalFamily.linearIsometry_apply_single, component]
lemma synth_adj (v : ℕ → F) (hv : Orthonormal ℂ v) (z : F) (i : ℕ) :
    (synth v hv).toContinuousLinearMap.adjoint z i = ⟪v i, z⟫_ℂ := by
  let A := (synth v hv).toContinuousLinearMap
  simpa [A, lp.inner_single_left, synth_single] using
    ContinuousLinearMap.adjoint_inner_right A (lp.single 2 i (1 : ℂ)) z
noncomputable def blocks (v w : ℕ → F) (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) : F →L[ℂ] F :=
  (synth w hw).toContinuousLinearMap.comp (synth v hv).toContinuousLinearMap.adjoint
lemma blocks_sum (v w : ℕ → F) (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (z : F) :
    HasSum (fun i => ⟪v i, z⟫_ℂ • w i) (blocks v w hv hw z) := by
  have hh := (orthoFamily w hw).hasSum_linearIsometry ((synth v hv).toContinuousLinearMap.adjoint z)
  change HasSum (fun i => (synth v hv).toContinuousLinearMap.adjoint z i • w i) (blocks v w hv hw z) at hh
  simpa only [synth_adj] using hh
lemma blocks_apply (v w : ℕ → F) (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (i : ℕ) :
    blocks v w hv hw (v i) = w i := by
  rw [← (blocks_sum v w hv hw (v i)).tsum_eq, tsum_eq_single i]
  · simp [inner_self_eq_norm_sq_to_K, hv.norm_eq_one]
  · intro j hji
    simp [hv.inner_eq_zero hji]
lemma blocks_compact (v w : ℕ → F) (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (G : F →L[ℂ] F) (N : ℕ) (c : ℂ)
    (hG : ∀ i ≥ N, G (w i) = c • w i ∧ ∀ z, ⟪v i, G z⟫_ℂ = c * ⟪v i, z⟫_ℂ) :
    IsCompactOperator (G.comp (blocks v w hv hw) - (blocks v w hv hw).comp G : F →L[ℂ] F) := by
  let R (i : ℕ) : F →L[ℂ] F := (ContinuousLinearMap.toSpanSingleton ℂ (w i)).comp (innerSL ℂ (v i))
  let K := ∑ i ∈ Finset.range N, (G.comp (R i) - (R i).comp G)
  have hR (i : ℕ) : IsCompactOperator (R i) :=
    (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℂ (w i))).comp_clm (innerSL ℂ (v i))
  have hK : IsCompactOperator (K : F →L[ℂ] F) := by
    change K ∈ compactOperator (RingHom.id ℂ) F F
    apply Submodule.sum_mem
    intro i hi
    exact ((hR i).clm_comp G).sub ((hR i).comp_clm G)
  convert hK using 1
  funext z
  have hs := ((G.hasSum (blocks_sum v w hv hw z))).sub (blocks_sum v w hv hw (G z))
  change G (blocks v w hv hw z) - blocks v w hv hw (G z) = K z
  rw [← hs.tsum_eq, tsum_eq_sum (s := Finset.range N)]
  · simp [K, R]
  · intro i hi
    obtain ⟨h₁,h₂⟩ := hG i (by simpa using hi)
    simp [h₁, h₂, smul_smul, mul_comm]
end

lemma blocks_local (v w : ℕ → H.{u}) (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (S : ℕ → Set C.{u})
    (hV : ∀ j, ∀ᵐ x ∂μ, x ∉ S j → v j x = 0)
    (hW : ∀ j, ∀ᵐ x ∂μ, x ∉ S j → w j x = 0)
    (hloc : ∀ O ∈ 𝓝 (0 : C.{u}), ∀ᶠ j in atTop, S j ⊆ O) : blocks v w hv hw ∈ pseudolocal μ := by
  let T := blocks v w hv hw
  intro f
  classical
  let B := ‖f‖
  have hB : ∀ x, ‖f x‖ ≤ B := f.norm_coe_le_norm
  let A := multiplier f f.continuous.measurable B (norm_nonneg _) hB
  refine ⟨A, multiplier_apply _ _ _ _ _, ?_⟩
  let K : Set (BoundedOperators μ.{u}) := {F | IsCompactOperator (F : H.{u} → H.{u})}
  change A.comp T - T.comp A ∈ K
  have hclosed : IsClosed K := isClosed_setOfPred_isCompactOperator
  apply hclosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / (4 * (‖T‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let O : Set C.{u} := f ⁻¹' Metric.ball (f 0) δ
  have hO : IsOpen O := f.continuous.isOpen_preimage _ Metric.isOpen_ball
  have h0 : 0 ∈ O := Metric.mem_ball_self hδ
  let g : C.{u} → ℂ := O.piecewise (fun _ => f 0) f
  have hgm : Measurable g := measurable_const.piecewise hO.measurableSet f.continuous.measurable
  have hgb (x) : ‖g x‖ ≤ B := by by_cases hx : x ∈ O <;> simp [g, hx, hB]
  let G := multiplier g hgm B (norm_nonneg _) hgb
  have hg := multiplier_apply g hgm B (norm_nonneg _) hgb
  refine ⟨G.comp T - T.comp G, ?_, ?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hloc O (hO.mem_nhds h0))
    exact blocks_compact v w hv hw G N (f 0) (fun j hj =>
      mul_eigen G g hg (f 0) (fun x hx => by simp [g, hN j hj hx]) (v j) (w j) (hV j) (hW j))
  have hdiff : ‖A - G‖ ≤ δ := by
    refine mulNorm (A-G) (fun x => f x - g x) ?_ δ hδ.le ?_
    · intro z
      filter_upwards [multiplier_apply f f.continuous.measurable B (norm_nonneg _) hB z,
        hg z, Lp.coeFn_sub (A z) (G z)] with x h₁ h₂ h₃
      change ((A z - G z : H.{u}) : C.{u} → ℂ) x = _
      rw [h₃, Pi.sub_apply, h₁, h₂, sub_mul]
    · intro x
      by_cases hx : x ∈ O
      · have hh : ‖f x - f 0‖ < δ := by simpa [O, dist_eq_norm] using hx
        simpa [g, hx] using hh.le
      · simpa [g, hx] using hδ.le
  rw [dist_eq_norm, show A.comp T - T.comp A - (G.comp T - T.comp G) =
      (A-G).comp T - T.comp (A-G) by apply ContinuousLinearMap.ext; intro z; simp; abel]
  calc
    _ ≤ ‖(A-G).comp T‖ + ‖T.comp (A-G)‖ := norm_sub_le _ _
    _ ≤ δ * ‖T‖ + ‖T‖ * δ := add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)))
    _ < ε := by
      have he : δ * (4 * (‖T‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hδ.le (norm_nonneg T)]
lemma projection_gap (P T : BoundedOperators μ.{u}) (v w : H.{u}) (hn : ‖v‖ = 1) (hv : T v = w) (hnw : ‖w‖ = 1)
    (S : Set C.{u}) (hS : MeasurableSet S) (hs : ∀ᵐ x ∂μ, x ∉ S → w x = 0) (b : ℝ) (hb : 0 < b)
    (B : ℝ) (hB : 0 ≤ B) (hPv : ∀ᵐ x ∂μ, ‖(b • P v : H.{u}) x‖ ≤ B) :
    1 ≤ ‖T-P‖ + (B/b) * ‖ind S hS‖ := by
  classical
  let f := S.indicator (fun _ : C.{u} => (1 : ℂ))
  have hf : ∀ x, ‖f x‖ ≤ 1 := by intro x; by_cases hx : x ∈ S <;> simp [f,hx]
  let A := multiplier f (measurable_const.indicator hS) 1 zero_le_one hf
  have hA := multiplier_apply f (measurable_const.indicator hS) 1 zero_le_one hf
  have hi : A w = w := by
    apply Lp.ext
    filter_upwards [hA w, hs] with x hx hz
    change ((A w : H.{u}) : C.{u} → ℂ) x = w x
    rw [hx]
    by_cases hxs : x ∈ S <;> simp [f, hxs, hz]
  have hbP : ‖A (P v)‖ ≤ (B/b) * ‖ind S hS‖ := by
    have hnon : 0 ≤ B/b := by positivity
    rw [← abs_of_nonneg hnon, ← Real.norm_eq_abs, ← norm_smul]
    apply normMono
    filter_upwards [hA (P v), hPv, ind_coe S hS, Lp.coeFn_smul b (P v),
      Lp.coeFn_smul (B/b) (ind S hS)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.smul_apply, h₃, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnon]
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx, one_mul, norm_one, mul_one]
      rw [h₄, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hb] at h₂
      exact (le_div_iff₀ hb).mpr (by linarith)
    · simp [f,hx]
  have hAT : A ((T-P) v) + A (P v) = w := by
    rw [← map_add, sub_apply, sub_add_cancel, hv, hi]
  calc
    1 = ‖w‖ := hnw.symm
    _ ≤ ‖A ((T-P) v)‖ + ‖A (P v)‖ := hAT ▸ (norm_add_le _ _)
    _ ≤ _ := add_le_add (by
      simpa [hn] using (mulNorm' ((T-P) v) (A ((T-P) v)) f (hA _) 1 zero_le_one hf).trans
        (by simpa [hn] using (T-P).le_opNorm v)) hbP

lemma counterexample : closure (psiZero (n := 1) μ.{u}) ≠ pseudolocal μ := by
  classical
  choose f hf hsp hn using fun j => smoothInput (U.{u} j) (U_open j) (U_nonempty j)
  have hs (j : ℕ) (p : C.{u}) : tsupport (f j) ⊆ (chartAt E p).source :=
    (closure_mono (hsp j)).trans (closure_U_subset j p)
  obtain ⟨b,hb,hbs⟩ := simultaneous f hf hs
  choose S hS hsub hpos hsml using fun j => smallSet (U.{u} j) (U_open j) (U_nonempty j)
    (b j / ((j:ℝ)+1)) (div_pos (hb j) (by positivity))
  let v (j : ℕ) : H.{u} := Q ⟨f j, (hf j).continuous⟩
  let w (j : ℕ) : H.{u} := (‖ind (S j) (hS j)‖⁻¹ : ℝ) • ind (S j) (hS j)
  have hwn (j : ℕ) : ‖w j‖ = 1 := by simp [w, norm_smul, (hpos j).ne']
  have hws (j : ℕ) : ∀ᵐ x ∂μ, x ∉ S j → w j x = 0 := by
    filter_upwards [ind_coe (S j) (hS j), Lp.coeFn_smul (‖ind (S j) (hS j)‖⁻¹ : ℝ) (ind (S j) (hS j))] with x hx hy hxS
    change ((‖ind (S j) (hS j)‖⁻¹ : ℝ) • ind (S j) (hS j) : H.{u}) x = 0
    simp only [hy, Pi.smul_apply, hx, indicator_of_notMem hxS, smul_zero]
  have hvs (j : ℕ) : ∀ᵐ x ∂μ, x ∉ U.{u} j → v j x = 0 := by
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (⟨f j,(hf j).continuous⟩ : C(C.{u},ℂ))] with x hx hxU
    change (v j : C.{u} → ℂ) x = f j x at hx
    rw [hx]
    by_contra hh
    exact hxU (hsp j hh)
  have hws' (j : ℕ) : ∀ᵐ x ∂μ, x ∉ U.{u} j → w j x = 0 :=
    (hws j).mono (fun x hx hnU => hx (fun hxS => hnU (hsub j hxS)))
  let hv := orthoSets v U U_pairwise hn hvs
  let hw := orthoSets w U U_pairwise hwn hws'
  let T := blocks v w hv hw
  have hT : T ∈ pseudolocal μ := blocks_local v w hv hw U hvs hws' U_small
  intro heq
  rw [← heq] at hT
  obtain ⟨P,hP,hPT⟩ := Metric.mem_closure_iff.mp hT (1/2) (by norm_num)
  rw [dist_eq_norm] at hPT
  obtain ⟨B,hB,hpb⟩ := uniformOutputs f hf hs b hbs P hP
  obtain ⟨j,hj⟩ := exists_nat_gt (2*B)
  have hh := projection_gap P T (v j) (w j) (hn j) (blocks_apply v w hv hw j) (hwn j)
    (S j) (hS j) (hws j) (b j) (hb j) B hB (hpb j)
  have hle : (B / b j) * ‖ind (S j) (hS j)‖ ≤ B / ((j:ℝ)+1) := by
    refine (mul_le_mul_of_nonneg_left (hsml j) (div_nonneg hB (hb j).le)).trans_eq ?_
    field_simp [(hb j).ne', show (j:ℝ)+1 ≠ 0 by positivity]
  have hlt : B / ((j:ℝ)+1) < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith
end OMA.Aux163202

open OMA.Aux163202 in
theorem OMA.solution : type_of% @OMA.S_mo_163202.main := by
  intro h
  exact counterexample (h 1 C μ density)