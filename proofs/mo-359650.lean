import OMAStatements.S_mo_359650
open Set MeasureTheory Filter Metric OMA.S_mo_359650
open scoped Topology ENNReal
namespace HalfSpace

private noncomputable def below {n} (μ : Measure (Space n)) (f : Space n → ℝ) (t : ℝ) : ℝ :=
  ∫ x in half t, f x ∂μ

private lemma half_m {n} (t : ℝ) : MeasurableSet (half (n := n) t) :=
  measurableSet_lt measurable_fst measurable_const

private lemma below_bound {n} (μ : Measure (Space n)) {f : Space n → ℝ} (hf : Integrable f μ) (t : ℝ) :
    ‖below μ f t‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  apply le_trans (norm_integral_le_integral_norm _)
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => norm_nonneg _)) hf.norm

private lemma below_local {n} (μ : Measure (Space n)) [SFinite μ] {f : Space n → ℝ} (hf : Integrable f μ) :
    LocallyIntegrable (below μ f) volume := by
  let S : Set (ℝ × Space n) := {z | z.2.1 < z.1}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  have hm : AEStronglyMeasurable (below μ f) volume := by
    have H := (hf.aestronglyMeasurable.comp_snd (μ := volume)).indicator hS
    have eq : below μ f = fun t => ∫ x, S.indicator (fun z : ℝ × Space n => f z.2) (t,x) ∂μ := by
      funext t
      rw [below,← integral_indicator (half_m t)]
      rfl
    rw [eq]
    exact H.integral_prod_right'
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact IntegrableOn.of_bound hK.measure_lt_top hm.restrict _ (ae_of_all _ (below_bound μ hf))

private lemma below_dual {n} (μ : Measure (Space n)) [SFinite μ] {f : Space n → ℝ} (hf : Integrable f μ)
    {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ t, g t * below μ f t = ∫ x, (∫ t in Ioi x.1, g t)*f x ∂μ := by
  classical
  let S : Set (ℝ × Space n) := {z | z.2.1 < z.1}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  let F := S.indicator (fun z : ℝ × Space n => g z.1*f z.2)
  have hF : Integrable F (volume.prod μ) := (hg.mul_prod hf).indicator hS
  calc
    _ = ∫ t, ∫ x, F (t,x) ∂μ := by
      congr 1; funext t
      rw [below,← integral_const_mul,← integral_indicator (half_m t)]
      rfl
    _ = ∫ x, (∫ t : ℝ, F (t,x)) ∂μ := integral_integral_swap (f := fun t x => F (t,x)) hF
    _ = _ := by
      congr 1; funext x
      rw [← integral_mul_const,← integral_indicator measurableSet_Ioi]
      rfl

private lemma tail_deriv {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g) (s : ℝ) :
    HasDerivAt (fun s => ∫ t in Ioi s, g t) (-g s) s := by
  have H : (fun s => ∫ t in Ioi s, g t) = fun s => (∫ t in Ioi 0, g t) - ∫ t in 0..s, g t := by
    funext b
    linarith [intervalIntegral.integral_Ioi_sub_Ioi' (a := (0:ℝ)) (b := b) hi.integrableOn hi.integrableOn]
  rw [H]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_sub (∫ t in Ioi 0, g t)

private lemma tail_smooth {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g) :
    ContDiff ℝ 1 (fun s => ∫ t in Ioi s, g t) := by
  apply contDiff_one_iff_deriv.mpr
  exact ⟨fun s => (tail_deriv hg hi s).differentiableAt,by
    convert hg.neg using 1
    funext s
    exact (tail_deriv hg hi s).deriv⟩

private noncomputable def derivIn {n} (v : Space n) (f : Space n → ℝ) (x : Space n) : ℝ := fderiv ℝ f x v

private lemma dcont {n} {U : Set (Space n)} {f : Space n → ℝ} (hf : Test U f) (v : Space n) :
    Continuous (derivIn v f) := (hf.1.continuous_fderiv (by decide)).clm_apply continuous_const

private lemma section_m {n} {E : Set (Space n)} (hE : MeasurableSet E) (t : ℝ) :
    MeasurableSet (sectionAt E t) := hE.preimage (measurable_const.prodMk measurable_id)

private noncomputable def boundary {n} (E : Set (Space n)) (f : Space n → ℝ) (t : ℝ) :=
  ∫ w in sectionAt E t, f (t,w)

private lemma boundary_eq {n} {E : Set (Space n)} (hE : MeasurableSet E)
    (f : Space n → ℝ) (t : ℝ) : boundary E f t = ∫ w, E.indicator f (t,w) := by
  rw [boundary,←integral_indicator (section_m hE t)]
  rfl

private lemma boundary_dual {n} {E : Set (Space n)} (hE : MeasurableSet E)
    {f : Space n → ℝ} {g : ℝ → ℝ} (hi : Integrable (fun x : Space n => g x.1*f x) (volume.restrict E)) :
    ∫ t, g t * boundary E f t = ∫ x in E, g x.1*f x := by
  rw [←integral_indicator hE]
  rw [Measure.volume_eq_prod ℝ (Plane n),integral_prod _ ((integrable_indicator_iff hE).mpr hi)]
  congr 1; funext t
  rw [boundary_eq hE,←integral_const_mul]
  congr 1; funext w
  by_cases h : (t,w)∈E <;> simp [Set.indicator,h]


private lemma fixed {n} {U E : Set (Space n)} (hE : MeasurableSet E)
    (P : Measure (Space n)) [IsFiniteMeasure P] (m : Space n → ℝ)
    (hm : AEStronglyMeasurable m P) (hm' : ∀ᵐ x ∂P, |m x|≤1)
    (v : Space n)
    (gg : ∀ f, Test U f → (∫ x in E, derivIn v f x) = ∫ x, f x*m x ∂P)
    {f : Space n → ℝ} (hf : Test U f) :
    ∀ᵐ t : ℝ, below (volume.restrict E) (derivIn v f) t =
      below P (fun x => f x*m x) t + v.1 * boundary E f t := by
  have fI {μ : Measure (Space n)} [IsFiniteMeasureOnCompacts μ] : Integrable f μ :=
    hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
  have dfI : Integrable (derivIn v f) (volume.restrict E) :=
    (dcont hf v).integrable_of_hasCompactSupport (hf.2.1.fderiv_apply ℝ v)
  have mI : Integrable (fun x => f x*m x) P := fI.mul_bdd hm hm'
  have bI : Integrable (boundary E f) := by
    rw [funext (boundary_eq hE f)]
    exact (fI.indicator hE : Integrable (E.indicator f) volume).integral_prod_left
  apply ae_eq_of_integral_contDiff_smul_eq (below_local _ dfI)
    ((below_local _ mI).add (bI.const_mul v.1).locallyIntegrable)
  intro g hg hgc
  simp only [smul_eq_mul]
  have gI := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hgc
  let G (t : ℝ) := ∫ s in Ioi t, g s
  have hG := tail_smooth hg.continuous gI
  let F (x : Space n) := G x.1 * f x
  have hF : Test U F := ⟨(hG.comp contDiff_fst).mul hf.1, hf.2.1.mul_left,
    tsupport_mul_subset_right.trans hf.2.2⟩
  have hD (x : Space n) :
      derivIn v F x = G x.1 * derivIn v f x - v.1 * (g x.1*f x) := by
    have H := ((tail_deriv hg.continuous gI x.1).comp_hasFDerivAt x
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).mul (hf.1.differentiable (by decide) x).hasFDerivAt
    change fderiv ℝ (fun y : Space n => G y.1 * f y) x v = _
    rw [show fderiv ℝ (fun y : Space n => G y.1*f y) x = _ from H.fderiv]
    simp [derivIn,G]
    ring
  have hdI : Integrable (fun x : Space n => G x.1*derivIn v f x) (volume.restrict E) :=
    ((hG.continuous.comp continuous_fst).mul (dcont hf v)).integrable_of_hasCompactSupport
      (hf.2.1.fderiv_apply ℝ v).mul_left
  have hgI : Integrable (fun x : Space n => g x.1*f x) (volume.restrict E) :=
    ((hg.continuous.comp continuous_fst).mul hf.1.continuous).integrable_of_hasCompactSupport hf.2.1.mul_left
  have H := gg F hF
  simp_rw [hD] at H
  rw [integral_sub hdI (hgI.const_mul v.1), integral_const_mul] at H
  have hR : (∫ x, F x*m x ∂P) = ∫ x, G x.1*(f x*m x) ∂P := by simp [F,mul_assoc]
  rw [hR] at H
  have hgB : Integrable (fun t => g t * below P (fun x => f x*m x) t) := by
    apply gI.mul_bdd (below_local _ mI).aestronglyMeasurable (ae_of_all _ (below_bound _ mI))
  have hgb : Integrable (fun t => g t * boundary E f t) := by
    obtain ⟨C,hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact bI.bdd_mul hg.continuous.aestronglyMeasurable (ae_of_all _ hC)
  change (∫ t, g t * below (volume.restrict E) (derivIn v f) t) = ∫ t, g t*(below P (fun x => f x*m x) t + v.1*boundary E f t)
  simp_rw [mul_add,show ∀ t, g t*(v.1*boundary E f t) = v.1*(g t*boundary E f t) by intro t; ring]
  rw [integral_add hgB (hgb.const_mul v.1), integral_const_mul, below_dual _ dfI gI,
    below_dual _ mI gI,boundary_dual hE hgI]
  change (∫ x in E, G x.1 * derivIn v f x) = _
  linarith


private lemma paramIntegral {B Z X : Type} [PseudoMetricSpace B] [MeasurableSpace Z]
    [MeasurableSpace X] (μ : Measure Z) {K : Set X} (q : Z → X) (hq : Measurable q)
    (w : Z → ℝ) (hw : IntegrableOn w (q ⁻¹' K) μ)
    (F : B → X → ℝ) (hF : ∀ b, Measurable (F b)) (h0 : ∀ b x, x∉K → F b x=0)
    (hpt : ∀ x, Continuous fun b => F b x)
    (C : B → ℝ) (hC : Continuous C) (hbound : ∀ b x, ‖F b x‖ ≤ C b) :
    Continuous fun b => ∫ z, F b (q z)*w z ∂μ := by
  have he (b : B) : (∫ z in q ⁻¹' K, F b (q z)*w z ∂μ) = ∫ z, F b (q z)*w z ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h0 b _ hz,zero_mul]
  simp_rw [←he]
  apply continuous_iff_continuousAt.mpr
  intro b
  apply continuousAt_of_dominated (bound := fun z => (C b+1)*‖w z‖)
  · exact Eventually.of_forall fun u => ((hF u).comp hq).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · filter_upwards [hC.continuousAt.eventually_lt (continuousAt_const (y := C b+1)) (by linarith)] with u hu
    exact ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hbound _ _).trans hu.le) (norm_nonneg _)
  · exact hw.norm.const_mul _
  · exact ae_of_all _ fun z => (hpt _).continuousAt.mul continuousAt_const

private structure Admissible {n} (U K : Set (Space n)) where
  val : Space n → ℝ
  test : Test U val
  supported : tsupport val ⊆ K

private lemma all_on_ball {n} {U E : Set (Space n)} (hE : MeasurableSet E)
    (P : Measure (Space n)) [IsFiniteMeasure P] (m : Space n → ℝ)
    (hm : AEStronglyMeasurable m P) (hm' : ∀ᵐ x ∂P, |m x|≤1) (v : Space n)
    (gg : ∀ f, Test U f → (∫ x in E, derivIn v f x) = ∫ x, f x*m x ∂P) (N : ℕ) :
    ∀ᵐ t : ℝ, ∀ f, Test U f → tsupport f ⊆ closedBall (0 : Space n) N →
      below (volume.restrict E) (derivIn v f) t = below P (fun x => f x*m x) t + v.1*boundary E f t := by
  classical
  let K := closedBall (0 : Space n) (N:ℝ)
  have hk : IsCompact K := isCompact_closedBall ..
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let B := Admissible U K
  let j (b : B) : C(K,ℝ) × C(K,ℝ) :=
    (⟨fun x => b.val x,b.test.1.continuous.comp continuous_subtype_val⟩,
      ⟨fun x => derivIn v b.val x,(dcont b.test v).comp continuous_subtype_val⟩)
  let : PseudoMetricSpace B := PseudoMetricSpace.induced j inferInstance
  have hj : Topology.IsInducing j := ⟨rfl⟩
  have : SecondCountableTopology B := hj.secondCountableTopology
  have zf (b : B) (x : Space n) (hx : x∉K) : b.val x=0 := by
    by_contra h; exact hx (b.supported (subset_tsupport _ h))
  have zd (b : B) (x : Space n) (hx : x∉K) : derivIn v b.val x=0 := by
    by_contra h
    exact hx (b.supported (tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ h)))
  have pF (x : Space n) : Continuous (fun b : B => b.val x) := by
    by_cases hx : x∈K
    · exact (continuous_eval_const (⟨x,hx⟩ : K)).comp hj.continuous.fst
    · simpa only [funext fun b => zf b x hx] using (continuous_const : Continuous fun _ : B => (0:ℝ))
  have pD (x : Space n) : Continuous (fun b : B => derivIn v b.val x) := by
    by_cases hx : x∈K
    · exact (continuous_eval_const (⟨x,hx⟩ : K)).comp hj.continuous.snd
    · simpa only [funext fun b => zd b x hx] using (continuous_const : Continuous fun _ : B => (0:ℝ))
  have bf (b : B) (x : Space n) : ‖b.val x‖ ≤ ‖(j b).1‖ := by
    by_cases hx : x∈K
    · exact (j b).1.norm_coe_le_norm ⟨x,hx⟩
    · simp [zf b x hx]
  have bd (b : B) (x : Space n) : ‖derivIn v b.val x‖ ≤ ‖(j b).2‖ := by
    by_cases hx : x∈K
    · exact (j b).2.norm_coe_le_norm ⟨x,hx⟩
    · simp [zd b x hx]
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense B
  have aeD : ∀ᵐ t : ℝ, ∀ b ∈ D, below (volume.restrict E) (derivIn v b.val) t =
      below P (fun x => b.val x*m x) t + v.1*boundary E b.val t :=
    (ae_ball_iff hD).mpr (fun b _ => fixed hE P m hm hm' v gg b.test)
  filter_upwards [aeD] with t ht
  have cd : Continuous fun b : B => below (volume.restrict E) (derivIn v b.val) t := by
    let μ := (volume.restrict E).restrict (half t)
    have hc : IntegrableOn (fun _ : Space n => (1:ℝ)) (id ⁻¹' K) μ :=
      integrableOn_const hk.measure_lt_top.ne
    simpa only [id_eq,mul_one,below] using paramIntegral μ id measurable_id _ hc
      (fun b : B => derivIn v b.val) (fun b => (dcont b.test v).measurable) zd pD _
      hj.continuous.snd.norm bd
  have cf : Continuous fun b : B => below P (fun x => b.val x*m x) t := by
    have hmI : Integrable m P := Integrable.of_bound hm 1 hm'
    exact paramIntegral (P.restrict (half t)) id measurable_id m hmI.restrict.restrict
      (fun b : B => b.val) (fun b => b.test.1.continuous.measurable) zf pF _
      hj.continuous.fst.norm bf
  have cb : Continuous fun b : B => boundary E b.val t := by
    let q (w : Plane n) := (t,w)
    let μ : Measure (Plane n) := volume.restrict (sectionAt E t)
    have hpre : q ⁻¹' K ⊆ closedBall (0 : Plane n) N := by
      intro w hw
      exact (le_max_right (dist t 0) (dist w 0)).trans hw
    have hc : IntegrableOn (fun _ : Plane n => (1:ℝ)) (q ⁻¹' K) μ :=
      integrableOn_const ((measure_mono hpre).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    simpa only [mul_one,boundary] using paramIntegral μ q (measurable_const.prodMk measurable_id) _ hc
      (fun b : B => b.val) (fun b => b.test.1.continuous.measurable) zf pF _
      hj.continuous.fst.norm bf
  intro f hf hK
  exact closure_minimal (fun b hb => ht b hb) (isClosed_eq cd (cf.add (continuous_const.mul cb))) (hd (⟨f,hf,hK⟩ : B))


private lemma density {n} (E : Set (Space n)) (hE : NullMeasurableSet E volume) :
    E =ᵐ[volume] densityOne E := by
  classical
  let f := E.indicator (fun _ => (1:ℝ))
  have hI : LocallyIntegrable f volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact IntegrableOn.of_bound hK.measure_lt_top
      (aestronglyMeasurable_const.indicator₀ hE).restrict 1 (ae_of_all _ fun x => by
        by_cases h : x∈E <;> simp [f,h])
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hI 0] with x hx
  have H : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, f y) (𝓝[>] 0) (𝓝 (f x)) :=
    hx (fun _ => x) id tendsto_id (Eventually.of_forall fun r => by simp)
  change (x∈E) = (x∈densityOne E)
  apply propext
  constructor
  · intro he
    simpa [densityOne,f,he] using H
  · intro he
    by_contra hn
    have h0 : f x=0 := if_neg hn
    have h1 : f x=1 := tendsto_nhds_unique H he
    linarith

private lemma all_tests {n} {U E : Set (Space n)} (hE : MeasurableSet E)
    (P : Measure (Space n)) [IsFiniteMeasure P] (m : Option (Fin n) → Space n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (m i) P ∧ ∀ᵐ x ∂P, |m i x| ≤ 1)
    (gg : ∀ i f, Test U f → (∫ x in E, derivIn (direction i) f x) = ∫ x, f x*m i x ∂P) :
    ∀ᵐ t : ℝ, ∀ i f, Test U f →
      (∫ x in E ∩ half t, derivIn (direction i) f x) =
        below P (fun x => f x*m i x) t + (direction i).1*boundary E f t := by
  have H := fun i N => all_on_ball hE P (m i) (hm i).1 (hm i).2 (direction i) (gg i) N
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (H i))] with t ht
  intro i f hf
  obtain ⟨r,hr⟩ := hf.2.1.isBounded.subset_closedBall 0
  obtain ⟨N,hN⟩ := exists_nat_ge r
  have h := ht i N f hf (hr.trans (closedBall_subset_closedBall hN))
  simpa only [below,Measure.restrict_restrict (half_m t),inter_comm (half t) E] using h

end HalfSpace

theorem OMA.solution : type_of% @OMA.S_mo_359650.main := by
  intro n U E _ hE P _ m hm gg
  have hcopy := hE
  obtain ⟨D,hD,he⟩ := hcopy
  have hd : ∀ᵐ t : ℝ, sectionAt E t =ᵐ[volume] sectionAt D t := Measure.ae_ae_of_ae_prod he
  have hdens : ∀ᵐ t : ℝ, sectionAt E t =ᵐ[volume] sectionAt (densityOne E) t :=
    Measure.ae_ae_of_ae_prod (HalfSpace.density E hE)
  have hlevels := (Measure.countable_meas_level_set_pos (μ := P) measurable_fst).ae_notMem volume
  have htest := HalfSpace.all_tests (U := U) hD P m hm (fun i f hf => (setIntegral_congr_set he).symm.trans (gg i f hf))
  filter_upwards [hd,hdens,hlevels,htest] with t ht hden hlevel htest
  refine ⟨not_lt.mp hlevel |>.antisymm bot_le,hden,?_⟩
  intro i f hf
  have he' : (E ∩ half t : Set (Space n)) =ᵐ[volume] (D ∩ half t : Set (Space n)) := by
    filter_upwards [he] with x hx
    change (x ∈ E ∧ x ∈ half t) = (x ∈ D ∧ x ∈ half t)
    change (x ∈ E) = (x ∈ D) at hx
    rw [hx]
  rw [setIntegral_congr_set he',setIntegral_congr_set (f := fun w => f (t,w)) ht]
  exact htest i f hf

