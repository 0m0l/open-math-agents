import OMAReductions.R_mo_108830_R1
import Mathlib

open scoped ContDiff Manifold Classical
open Set Function

namespace OMA.H3Proof

private def diagMap {E F : Type} (p : E × F) : (E × E) × F := ((p.1, p.1), p.2)

private def projMap {E F : Type} (q : (E × E) × F) : E × F := (q.1.1, q.2)

private lemma projMap_diagMap {E F : Type} (p : E × F) : projMap (diagMap p) = p := rfl

private lemma diagMap_projMap {E F : Type} {q : (E × E) × F} (hq : q.1.1 = q.1.2) :
    diagMap (projMap q) = q := by
  rcases q with ⟨⟨u₁, u₂⟩, v⟩
  dsimp [diagMap, projMap] at hq ⊢
  rw [hq]

section

variable {E D F B A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B]
  [TopologicalSpace A] [ChartedSpace D A]
  {s t : A → B}

private lemma contDiff_diagMap : ContDiff ℝ ∞ (diagMap : E × F → (E × E) × F) := by
  unfold diagMap; fun_prop

private lemma contDiff_projMap : ContDiff ℝ ∞ (projMap : (E × E) × F → E × F) := by
  unfold projMap; fun_prop

private noncomputable def baseTrans
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) : OpenPartialHomeomorph (E × E) (E × E) :=
  (hst a₀.1).codChart.symm.trans (chartAt (ModelProd E E) (s a₀.1, s a₀.1))

private lemma baseTrans_contDiffOn [IsManifold 𝓘(ℝ, E) ∞ B]
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    ContDiffOn ℝ ∞ (baseTrans hst a₀) (baseTrans hst a₀).source ∧
    ContDiffOn ℝ ∞ (baseTrans hst a₀).symm (baseTrans hst a₀).target := by
  have hmem : (hst a₀.1).codChart.symm.trans (chartAt (ModelProd E E) (s a₀.1, s a₀.1)) ∈
      contDiffGroupoid ∞ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) :=
    IsManifold.compatible_of_mem_maximalAtlas
      (hst a₀.1).codChart_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E)) (n := ∞) (s a₀.1, s a₀.1))
  rcases hmem with ⟨h1, h2⟩
  dsimp [contDiffPregroupoid] at h1 h2
  refine ⟨?_, ?_⟩
  · refine h1.congr_mono (fun p _ => ?_) (fun p hp => ⟨hp, ⟨p, rfl⟩⟩)
    ext <;> rfl
  · refine h2.congr_mono (fun p _ => ?_) (fun p hp => ⟨hp, ⟨p, rfl⟩⟩)
    ext <;> rfl

private noncomputable def fiberAdjust
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) : OpenPartialHomeomorph ((E × E) × F) ((E × E) × F) :=
  (baseTrans hst a₀).prod (OpenPartialHomeomorph.refl F)

private lemma fiberAdjust_contMDiffOn [IsManifold 𝓘(ℝ, E) ∞ B]
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    ContMDiffOn 𝓘(ℝ, (E × E) × F) 𝓘(ℝ, (E × E) × F) ∞
      (fiberAdjust hst a₀) (fiberAdjust hst a₀).source ∧
    ContMDiffOn 𝓘(ℝ, (E × E) × F) 𝓘(ℝ, (E × E) × F) ∞
      (fiberAdjust hst a₀).symm (fiberAdjust hst a₀).target := by
  obtain ⟨h1, h2⟩ := baseTrans_contDiffOn hst a₀
  simp only [contMDiffOn_iff_contDiffOn]
  have hid : ContDiffOn ℝ ∞ (id : F → F) univ := contDiffOn_id
  refine ⟨?_, ?_⟩
  · exact (h1.prodMap hid).congr_mono (fun _ _ => rfl) (fun p hp => ⟨hp.1, mem_univ _⟩)
  · exact (h2.prodMap hid).congr_mono (fun _ _ => rfl) (fun p hp => ⟨hp.1, mem_univ _⟩)

private noncomputable def normChart
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) : OpenPartialHomeomorph A ((E × E) × F) :=
  ((hst a₀.1).domChart.trans (hst a₀.1).equiv.toHomeomorph.toOpenPartialHomeomorph).trans
    (fiberAdjust hst a₀)

private lemma mem_normChart_source_iff
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) {a : A} :
    a ∈ (normChart hst a₀).source ↔
      a ∈ (hst a₀.1).domChart.source ∧
      ((hst a₀.1).equiv ((hst a₀.1).domChart a)).1 ∈ (baseTrans hst a₀).source := by
  simp [normChart, fiberAdjust]

private lemma written_on_domChart
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) {a : A} (ha : a ∈ (hst a₀.1).domChart.source) :
    (hst a₀.1).codChart (s a, t a) = ((hst a₀.1).equiv ((hst a₀.1).domChart a)).1 := by
  have hmem : (hst a₀.1).domChart a ∈ ((hst a₀.1).domChart.extend 𝓘(ℝ, D)).target := by
    simpa [OpenPartialHomeomorph.extend_target'] using (hst a₀.1).domChart.map_source ha
  have hw := (hst a₀.1).writtenInCharts hmem
  dsimp [Function.comp_def] at hw
  rw [(hst a₀.1).domChart.left_inv ha] at hw
  exact Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)

private lemma mem_normChart_source
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    a₀.1 ∈ (normChart hst a₀).source := by
  have ha_dom : a₀.1 ∈ (hst a₀.1).domChart.source := (hst a₀.1).mem_domChart_source
  have ha_cod : (s a₀.1, t a₀.1) ∈ (hst a₀.1).codChart.source := (hst a₀.1).mem_codChart_source
  have hw := written_on_domChart hst a₀ ha_dom
  have heq : (s a₀.1, t a₀.1) = (s a₀.1, s a₀.1) := by rw [a₀.2]
  rw [mem_normChart_source_iff, ← hw]
  refine ⟨ha_dom, (hst a₀.1).codChart.map_source ha_cod, ?_⟩
  change (hst a₀.1).codChart.symm ((hst a₀.1).codChart (s a₀.1, t a₀.1)) ∈
    (chartAt (ModelProd E E) (s a₀.1, s a₀.1)).source
  rw [(hst a₀.1).codChart.left_inv ha_cod, heq]
  exact mem_chart_source (ModelProd E E) (s a₀.1, s a₀.1)

private lemma normChart_fst
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) {a : A} (ha : a ∈ (normChart hst a₀).source) :
    s a ∈ (chartAt E (s a₀.1)).source ∧
    t a ∈ (chartAt E (s a₀.1)).source ∧
    (normChart hst a₀ a).1 = (chartAt E (s a₀.1) (s a), chartAt E (s a₀.1) (t a)) := by
  rw [mem_normChart_source_iff] at ha
  rcases ha with ⟨ha_dom, _, ha_chart⟩
  have ha_cod : (s a, t a) ∈ (hst a₀.1).codChart.source :=
    (hst a₀.1).source_subset_preimage_source ha_dom
  have hw := written_on_domChart hst a₀ ha_dom
  change (hst a₀.1).codChart.symm (((hst a₀.1).equiv ((hst a₀.1).domChart a)).1) ∈
    (chartAt (ModelProd E E) (s a₀.1, s a₀.1)).source at ha_chart
  rw [← hw, (hst a₀.1).codChart.left_inv ha_cod] at ha_chart
  refine ⟨ha_chart.1, ha_chart.2, ?_⟩
  change baseTrans hst a₀ (((hst a₀.1).equiv ((hst a₀.1).domChart a)).1) = _
  rw [← hw]
  change chartAt (ModelProd E E) (s a₀.1, s a₀.1)
    ((hst a₀.1).codChart.symm ((hst a₀.1).codChart (s a, t a))) = _
  rw [(hst a₀.1).codChart.left_inv ha_cod]
  rfl

private lemma normChart_contMDiffOn [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, D) ∞ A]
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, (E × E) × F) ∞ (normChart hst a₀) (normChart hst a₀).source := by
  have hdom : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ (hst a₀.1).domChart (hst a₀.1).domChart.source :=
    contMDiffOn_of_mem_maximalAtlas (hst a₀.1).domChart_mem_maximalAtlas
  have heq : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, (E × E) × F) ∞ (hst a₀.1).equiv :=
    (hst a₀.1).equiv.contDiff.contMDiff
  have hfib := (fiberAdjust_contMDiffOn hst a₀).1
  have h1 : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, (E × E) × F) ∞
      (fun a => (hst a₀.1).equiv ((hst a₀.1).domChart a)) (normChart hst a₀).source :=
    heq.comp_contMDiffOn (hdom.mono fun a ha => ha.1.1)
  exact hfib.comp h1 fun a ha => ha.2

private lemma normChart_symm_contMDiffOn [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, D) ∞ A]
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    ContMDiffOn 𝓘(ℝ, (E × E) × F) 𝓘(ℝ, D) ∞
      (normChart hst a₀).symm (normChart hst a₀).target := by
  have hdom : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, D) ∞
      (hst a₀.1).domChart.symm (hst a₀.1).domChart.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (hst a₀.1).domChart_mem_maximalAtlas
  have heq : ContMDiff 𝓘(ℝ, (E × E) × F) 𝓘(ℝ, D) ∞ (hst a₀.1).equiv.symm :=
    (hst a₀.1).equiv.symm.contDiff.contMDiff
  have hfib := (fiberAdjust_contMDiffOn hst a₀).2
  have h1 : ContMDiffOn 𝓘(ℝ, (E × E) × F) 𝓘(ℝ, D) ∞
      (fun z => (hst a₀.1).equiv.symm ((fiberAdjust hst a₀).symm z)) (normChart hst a₀).target :=
    heq.comp_contMDiffOn (hfib.mono fun z hz => hz.1)
  refine hdom.comp h1 fun z hz => ?_
  have hz' := hz.2
  simpa [normChart] using hz'

private lemma symm_diagMap_spec
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) {p : E × F} (hp : diagMap p ∈ (normChart hst a₀).target) :
    s ((normChart hst a₀).symm (diagMap p)) = t ((normChart hst a₀).symm (diagMap p)) ∧
    chartAt E (s a₀.1) (s ((normChart hst a₀).symm (diagMap p))) = p.1 := by
  have ha : (normChart hst a₀).symm (diagMap p) ∈ (normChart hst a₀).source :=
    (normChart hst a₀).map_target hp
  obtain ⟨hs, ht, hfst⟩ := normChart_fst hst a₀ ha
  rw [(normChart hst a₀).right_inv hp] at hfst
  dsimp [diagMap] at hfst
  have hcs : chartAt E (s a₀.1) (s ((normChart hst a₀).symm (diagMap p))) = p.1 :=
    (congrArg Prod.fst hfst).symm
  have hct : chartAt E (s a₀.1) (t ((normChart hst a₀).symm (diagMap p))) = p.1 :=
    (congrArg Prod.snd hfst).symm
  exact ⟨(chartAt E (s a₀.1)).injOn hs ht (hcs.trans hct.symm), hcs⟩

noncomputable def loopChart
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) : OpenPartialHomeomorph {a : A | s a = t a} (E × F) where
  toFun y := projMap (normChart hst a₀ y.1)
  invFun p :=
    if h : diagMap p ∈ (normChart hst a₀).target then
      ⟨(normChart hst a₀).symm (diagMap p), (symm_diagMap_spec hst a₀ h).1⟩
    else a₀
  source := {y | y.1 ∈ (normChart hst a₀).source}
  target := diagMap ⁻¹' (normChart hst a₀).target
  map_source' y hy := by
    obtain ⟨_, _, hfst⟩ := normChart_fst hst a₀ hy
    have heq : (normChart hst a₀ y.1).1.1 = (normChart hst a₀ y.1).1.2 := by
      rw [hfst, y.2]
    change diagMap (projMap (normChart hst a₀ y.1)) ∈ (normChart hst a₀).target
    rw [diagMap_projMap heq]
    exact (normChart hst a₀).map_source hy
  map_target' p hp := by
    have hp' : diagMap p ∈ (normChart hst a₀).target := hp
    change (if h : diagMap p ∈ (normChart hst a₀).target then
      ⟨(normChart hst a₀).symm (diagMap p), (symm_diagMap_spec hst a₀ h).1⟩ else a₀).1 ∈
      (normChart hst a₀).source
    rw [dif_pos hp']
    exact (normChart hst a₀).map_target hp'
  left_inv' y hy := by
    obtain ⟨_, _, hfst⟩ := normChart_fst hst a₀ hy
    have heq : (normChart hst a₀ y.1).1.1 = (normChart hst a₀ y.1).1.2 := by
      rw [hfst, y.2]
    have hdp : diagMap (projMap (normChart hst a₀ y.1)) = normChart hst a₀ y.1 :=
      diagMap_projMap heq
    have hp : diagMap (projMap (normChart hst a₀ y.1)) ∈ (normChart hst a₀).target := by
      rw [hdp]; exact (normChart hst a₀).map_source hy
    apply Subtype.ext
    rw [dif_pos hp]
    dsimp
    rw [hdp, (normChart hst a₀).left_inv hy]
  right_inv' p hp := by
    have hp' : diagMap p ∈ (normChart hst a₀).target := hp
    change projMap (normChart hst a₀
      (if h : diagMap p ∈ (normChart hst a₀).target then
        ⟨(normChart hst a₀).symm (diagMap p), (symm_diagMap_spec hst a₀ h).1⟩ else a₀).1) = p
    rw [dif_pos hp']
    dsimp
    rw [(normChart hst a₀).right_inv hp', projMap_diagMap]
  open_source := (normChart hst a₀).open_source.preimage continuous_subtype_val
  open_target := (normChart hst a₀).open_target.preimage contDiff_diagMap.continuous
  continuousOn_toFun :=
    contDiff_projMap.continuous.comp_continuousOn
      ((normChart hst a₀).continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ((normChart hst a₀).continuousOn_symm.comp
      contDiff_diagMap.continuous.continuousOn fun _ h => h).congr fun p hp => ?_
    have hp' : diagMap p ∈ (normChart hst a₀).target := hp
    change (if h : diagMap p ∈ (normChart hst a₀).target then
      ⟨(normChart hst a₀).symm (diagMap p), (symm_diagMap_spec hst a₀ h).1⟩ else a₀).1 =
      (normChart hst a₀).symm (diagMap p)
    rw [dif_pos hp']

lemma loopChart_symm_val
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) {p : E × F}
    (hp : diagMap p ∈ (normChart hst a₀).target) :
    ((loopChart hst a₀).symm p).1 = (normChart hst a₀).symm (diagMap p) := by
  change (if h : diagMap p ∈ (normChart hst a₀).target then
    ⟨(normChart hst a₀).symm (diagMap p), (symm_diagMap_spec hst a₀ h).1⟩ else a₀).1 = _
  rw [dif_pos hp]

lemma loopTransition_contDiffOn [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, D) ∞ A]
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ a₁ : {a : A | s a = t a}) :
    ContDiffOn ℝ ∞
      (𝓘(ℝ, E × F) ∘ ((loopChart hst a₀).symm ≫ₕ loopChart hst a₁) ∘ 𝓘(ℝ, E × F).symm)
      (𝓘(ℝ, E × F).symm ⁻¹' ((loopChart hst a₀).symm ≫ₕ loopChart hst a₁).source ∩
        range 𝓘(ℝ, E × F)) := by
  let S := ((loopChart hst a₀).symm ≫ₕ loopChart hst a₁).source
  have hdiag : ContMDiffOn 𝓘(ℝ, E × F) 𝓘(ℝ, (E × E) × F) ∞ diagMap S :=
    contDiff_diagMap.contMDiff.contMDiffOn
  have hsymm : ContMDiffOn 𝓘(ℝ, E × F) 𝓘(ℝ, D) ∞
      (fun p => (normChart hst a₀).symm (diagMap p)) S :=
    (normChart_symm_contMDiffOn hst a₀).comp hdiag fun p hp => hp.1
  have hfwd : ContMDiffOn 𝓘(ℝ, E × F) 𝓘(ℝ, (E × E) × F) ∞
      (fun p => normChart hst a₁ ((normChart hst a₀).symm (diagMap p))) S := by
    refine (normChart_contMDiffOn hst a₁).comp hsymm fun p hp => ?_
    have hp1 : diagMap p ∈ (normChart hst a₀).target := hp.1
    have hp2 : ((loopChart hst a₀).symm p).1 ∈ (normChart hst a₁).source := hp.2
    rwa [loopChart_symm_val hst a₀ hp1] at hp2
  have hcomp : ContMDiffOn 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) ∞
      (fun p => projMap (normChart hst a₁ ((normChart hst a₀).symm (diagMap p)))) S :=
    contDiff_projMap.contMDiff.comp_contMDiffOn hfwd
  rw [contMDiffOn_iff_contDiffOn] at hcomp
  refine hcomp.congr_mono (fun p hp => ?_) fun p hp => hp.1
  have hp1 : diagMap p ∈ (normChart hst a₀).target := hp.1.1
  change projMap (normChart hst a₁ (((loopChart hst a₀).symm p).1)) = _
  rw [loopChart_symm_val hst a₀ hp1]

lemma loopChart_mem_source
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    a₀ ∈ (loopChart hst a₀).source :=
  mem_normChart_source hst a₀

lemma loopChart_mapsTo_base
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    (loopChart hst a₀).source ⊆ (fun y : {a : A | s a = t a} => s y.1) ⁻¹'
      (chartAt E (s a₀.1)).source :=
  fun _ hy => (normChart_fst hst a₀ hy).1

lemma loopChart_written
    (hst : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)))
    (a₀ : {a : A | s a = t a}) :
    EqOn
      (((chartAt E (s a₀.1)).extend 𝓘(ℝ, E)) ∘
        (fun y : {a : A | s a = t a} => s y.1) ∘
        ((loopChart hst a₀).extend 𝓘(ℝ, E × F)).symm)
      (Prod.fst ∘ ContinuousLinearEquiv.refl ℝ (E × F))
      ((loopChart hst a₀).extend 𝓘(ℝ, E × F)).target := by
  intro p hp
  have hp' : diagMap p ∈ (normChart hst a₀).target := by
    have hpt : p ∈ (loopChart hst a₀).target := by
      simpa [OpenPartialHomeomorph.extend_target'] using hp
    exact hpt
  change chartAt E (s a₀.1) (s (((loopChart hst a₀).symm p).1)) = p.1
  rw [loopChart_symm_val hst a₀ hp']
  exact (symm_diagMap_spec hst a₀ hp').2

end

end OMA.H3Proof

theorem OMA.solution : OMA.R_mo_108830_R1.H3 := by
  intro E D F B A _ _ _ _ _ _ _ _ _ _ _ _ s t hst
  let c : ChartedSpace (E × F) {a : A | s a = t a} :=
    { atlas := Set.range (OMA.H3Proof.loopChart hst)
      chartAt := OMA.H3Proof.loopChart hst
      mem_chart_source := OMA.H3Proof.loopChart_mem_source hst
      chart_mem_atlas := fun a₀ => ⟨a₀, rfl⟩ }
  have hc : @IsManifold ℝ _ (E × F) _ _ (E × F) _ 𝓘(ℝ, E × F) ∞
      {a : A | s a = t a} _ c := by
    let _ := c
    apply isManifold_of_contDiffOn
    rintro e e' ⟨a₀, rfl⟩ ⟨a₁, rfl⟩
    exact OMA.H3Proof.loopTransition_contDiffOn hst a₀ a₁
  refine ⟨c, hc, ?_⟩
  let _ := c
  have _ := hc
  intro a₀
  exact Manifold.IsSubmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℝ (E × F))
    (chartAt (E × F) a₀)
    (chartAt E (s a₀.1))
    (mem_chart_source (E × F) a₀)
    (mem_chart_source E (s a₀.1))
    (IsManifold.chart_mem_maximalAtlas a₀)
    (IsManifold.chart_mem_maximalAtlas (s a₀.1))
    (OMA.H3Proof.loopChart_mapsTo_base hst a₀)
    (OMA.H3Proof.loopChart_written hst a₀)
