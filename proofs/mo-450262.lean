import OMAStatements.S_mo_450262
import Mathlib

namespace OMA.Aux450262
open Set Filter TopologicalSpace Function MeasureTheory Metric
open scoped Topology ENNReal NNReal
abbrev Bits := ℕ → Bool

lemma bit_split (D : Set Bits) (hD : ¬ D.Countable) :
    ∃ k : ℕ, ∀ b : Bool, ¬({v ∈ D | v k = b}).Countable := by
  classical
  by_contra! h
  choose a ha using h
  let z : Bits := fun k => !(a k)
  apply hD
  apply ((Set.countable_singleton z).union (Set.countable_iUnion ha)).mono
  intro v hv
  by_cases hh : v = z
  · exact Or.inl hh
  · right
    obtain ⟨k,hk⟩ : ∃ k, v k ≠ z k := by simpa only [funext_iff,not_forall] using hh
    apply Set.mem_iUnion.mpr
    refine ⟨k,hv,?_⟩
    change v k ≠ !(a k) at hk
    simpa using hk

lemma small_piece {X : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    (f : X → Bits) (C : Set X) (hc : ¬(f '' C).Countable) (r : ℝ) (hr : 0 < r) :
    ∃ x, ¬(f '' (C ∩ closedBall x r)).Countable := by
  by_contra! H
  apply hc
  apply (Set.countable_iUnion (fun n => H (denseSeq X n))).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq X).exists_dist_lt x hr
  exact mem_iUnion.mpr ⟨n,x,⟨hx,mem_closedBall.mpr (by simpa only [dist_comm] using hn.le)⟩,rfl⟩

lemma split_closed {X : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    (f : X → Bits) (hf : Continuous f) (C : Set X) (hC : IsClosed C)
    (hD : ¬(f '' C).Countable) (e : ℝ) (he : 0 < e) :
    ∃ D : Bool → Set X,
      (∀ b, IsClosed (D b) ∧ ¬(f '' D b).Countable ∧ D b ⊆ C ∧ ediam (D b) ≤ ENNReal.ofReal e) ∧
      Disjoint (f '' D false) (f '' D true) := by
  obtain ⟨k,hk⟩ := bit_split _ hD
  let V (b : Bool) := C ∩ {x | f x k = b}
  have hv (b : Bool) : ¬(f '' V b).Countable := by
    intro hn
    apply hk b (hn.mono ?_)
    rintro _ ⟨⟨x,hx,rfl⟩,hxb⟩
    exact ⟨x,⟨hx,hxb⟩,rfl⟩
  choose p hp using fun b => small_piece f (V b) (hv b) (e/2) (half_pos he)
  refine ⟨fun b => V b ∩ closedBall (p b) (e/2),fun b => ⟨?_,hp b,fun x hx => hx.1.1,?_⟩,?_⟩
  · exact (hC.inter (isClosed_eq ((continuous_apply k).comp hf) continuous_const)).inter isClosed_closedBall
  · apply ediam_le_of_forall_dist_le
    intro x hx y hy
    have h1 := Metric.mem_closedBall.mp hx.2
    have h2 := Metric.mem_closedBall.mp hy.2
    linarith [dist_triangle_right x y (p b)]
  · rw [Set.disjoint_left]
    rintro v ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have hx' : f x k = false := hx.1.2
    have hy' : f y k = true := hy.1.2
    rw [hyx,hx'] at hy'
    contradiction

lemma cantor_image {X : Type*} [TopologicalSpace X] [PolishSpace X] (f : X → Bits)
    (hf : Continuous f) (hu : ¬(range f).Countable) :
    ∃ g : Bits → X, Continuous g ∧ Injective (f ∘ g) := by
  classical
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  haveI : Nonempty X := by
    by_contra! h
    haveI : IsEmpty X := h
    exact hu (countable_range f)
  let P := {C : Set X // IsClosed C ∧ ¬(f '' C).Countable}
  let start : P := ⟨univ,isClosed_univ,by simpa using hu⟩
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose child hchild hdis using fun (C : P) (n : ℕ) => split_closed f hf C.1 C.2.1 C.2.2 (e n) (he n)
  let tree : List Bool → P := fun l => by
    induction l with
    | nil => exact start
    | cons b l ih => exact ⟨child ih (l.length+1) b, (hchild ih _ b).1, (hchild ih _ b).2.1⟩
  let D (l : List Bool) := (tree l).1
  have step (b : Bool) (l : List Bool) : D (b::l) = child (tree l) (l.length+1) b := rfl
  have hanti : CantorScheme.ClosureAntitone D := CantorScheme.Antitone.closureAntitone
    (fun l b => (step b l).symm ▸ (hchild (tree l) _ b).2.2.1) (fun l => (tree l).2.1)
  have hd : CantorScheme.VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0:ℝ≥0∞))
      tendsto_const_nhds (by simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hlim)
    · exact .of_forall fun _ => bot_le
    · filter_upwards [eventually_ge_atTop 1] with m hm
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [PiNat.res_succ,step]
      simpa only [PiNat.res_length,Function.comp_apply] using (hchild (tree (PiNat.res x n)) ((PiNat.res x n).length+1) (x n)).2.2.2
  have hne (l : List Bool) : (D l).Nonempty := by
    by_contra! h
    exact (tree l).2.2 (by change (f '' D l).Countable; simp [h])
  have hdom (x : Bits) : x ∈ (CantorScheme.inducedMap D).1 := by
    rw [hanti.map_of_vanishingDiam hd hne]; trivial
  let g (x : Bits) := (CantorScheme.inducedMap D).2 ⟨x,hdom x⟩
  refine ⟨g,hd.map_continuous.comp (continuous_id.subtype_mk hdom),?_⟩
  intro x y hxy
  apply PiNat.res_injective
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PiNat.res_succ,PiNat.res_succ,ih]
    congr 1
    have hx : g x ∈ D (x n :: PiNat.res y n) := by
      rw [←ih,←PiNat.res_succ]; exact CantorScheme.map_mem (A := D) ⟨x,hdom x⟩ (n+1)
    have hy : g y ∈ D (y n :: PiNat.res y n) := CantorScheme.map_mem ⟨y,hdom y⟩ (n+1)
    rw [step] at hx hy
    have hd' := Set.disjoint_left.mp (hdis (tree (PiNat.res y n)) ((PiNat.res y n).length+1))
    change f (g x) = f (g y) at hxy
    cases h1 : x n <;> cases h2 : y n <;> first | rfl | (rw [h1] at hx; rw [h2] at hy)
    · exact False.elim (hd' (mem_image_of_mem f hx) (hxy.symm ▸ mem_image_of_mem f hy))
    · exact False.elim (hd' (mem_image_of_mem f hy) (hxy ▸ mem_image_of_mem f hx))

lemma cant_meas : ¬ ∀ t : Set Bits, MeasurableSet t := by
  intro h
  let B := MeasurableSpace.countableGeneratingSet Bits
  have hB : Cardinal.mk B ≤ Cardinal.continuum := by
    apply le_trans _ Cardinal.aleph0_le_continuum
    exact Cardinal.mk_le_aleph0_iff.mpr (MeasurableSpace.countable_countableGeneratingSet (α := Bits)).to_subtype
  have H := MeasurableSpace.cardinal_measurableSet_le_continuum hB
  change Cardinal.mk {t : Set Bits | @MeasurableSet _ (MeasurableSpace.generateFrom
    (MeasurableSpace.countableGeneratingSet Bits)) t} ≤ _ at H
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at H
  have he : {t : Set Bits | MeasurableSet t} = univ := Set.eq_univ_of_forall h
  rw [he,Cardinal.mk_univ,Cardinal.mk_set] at H
  have hb : Cardinal.mk Bits = Cardinal.continuum := by simp [Bits,Cardinal.mk_arrow,Cardinal.mk_bool]
  rw [hb] at H
  exact (not_le_of_gt (Cardinal.cantor _)) H

lemma count_discrete {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] (f : X → Z)
    (hf : Surjective f) (hall : ∀ s : Set Z, MeasurableSet (f ⁻¹' s)) : Countable Z := by
  classical
  letI := upgradeStandardBorel X
  by_contra hu
  obtain ⟨j,_,hj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let code (z : Z) := j (hf.hasRightInverse.choose z)
  have hc : Injective code := hj.comp hf.hasRightInverse.choose_spec.injective
  let F := code ∘ f
  have hm : Measurable F := fun t _ => hall (code ⁻¹' t)
  have hr : ¬ (range F).Countable := by
    change ¬ (range (code ∘ f)).Countable
    rw [Set.range_comp,hf.range_eq,image_univ]
    intro h
    letI := h.to_subtype
    exact hu (Equiv.ofInjective code hc).injective.countable
  obtain ⟨t,ht,htc,htp⟩ := hm.exists_continuous
  obtain ⟨g,hgc,hgi⟩ := @cantor_image X t htp F htc hr
  letI : TopologicalSpace X := (upgradeStandardBorel X).toTopologicalSpace
  letI : BorelSpace X := (upgradeStandardBorel X).toBorelSpace
  have hgo : Continuous g := continuous_le_rng ht hgc
  have hinj : Injective (f ∘ g) := by intro x y h; exact hgi (congrArg code h)
  apply cant_meas
  intro S
  have h := hgo.measurable (hall ((f ∘ g) '' S))
  change MeasurableSet ((f ∘ g) ⁻¹' ((f ∘ g) '' S)) at h
  simpa only [hinj.preimage_image] using h

lemma disjoint_count {X Y I : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] (g : X → Y) (hm : ∀ U : Set Y, IsOpen U → MeasurableSet (g ⁻¹' U))
    (U : I → Set Y) (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hn : ∀ i, ∃ x, g x ∈ U i) : Countable I := by
  classical
  let D := g ⁻¹' ⋃ i, U i
  have hD : MeasurableSet D := hm _ (isOpen_iUnion ho)
  letI : StandardBorelSpace D := hD.standardBorel
  have hx (x : D) : ∃ i, g x.1 ∈ U i := mem_iUnion.mp x.2
  choose label hl using hx
  have uniq (x : D) (i : I) (hi : g x.1 ∈ U i) : label x = i := by
    by_contra h
    exact Set.disjoint_left.mp (hd h) (hl x) hi
  refine count_discrete label (fun i => ?_) (fun s => ?_)
  · obtain ⟨x,hx⟩ := hn i
    exact ⟨⟨x,mem_iUnion.mpr ⟨i,hx⟩⟩,uniq _ i hx⟩
  · let V := ⋃ i : s, U i
    have he : label ⁻¹' s = Subtype.val ⁻¹' (g ⁻¹' V) := by
      ext x
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨⟨label x,h⟩,hl x⟩
      · intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        change label x ∈ s
        rw [uniq x i hi]
        exact i.property
    rw [he]
    exact measurable_subtype_coe (hm _ (isOpen_iUnion fun i => ho i))

lemma net_exists {Y : Type*} [PseudoEMetricSpace Y] (r : ℝ≥0) :
    ∃ N : Set Y, Metric.IsSeparated r N ∧ Metric.IsCover r univ N := by
  obtain ⟨N,hN⟩ := zorn_subset {S : Set Y | S ⊆ univ ∧ Metric.IsSeparated r S}
    (fun c hc chain => by
      refine ⟨⋃₀ c,⟨subset_univ _,?_⟩,fun _ => subset_sUnion_of_mem⟩
      intro x hx y hy hxy
      obtain ⟨P,hP,hx⟩ := mem_sUnion.mp hx
      obtain ⟨Q,hQ,hy⟩ := mem_sUnion.mp hy
      rcases chain.total hP hQ with h | h
      · exact (hc hQ).2 (h hx) hy hxy
      · exact (hc hP).2 hx (h hy) hxy)
  exact ⟨N,hN.1.2,Metric.IsCover.of_maximal_isSeparated hN⟩

lemma separable_target {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [PseudoEMetricSpace Y] (g : X → Y) (hg : Surjective g)
    (hm : ∀ U : Set Y, IsOpen U → MeasurableSet (g ⁻¹' U)) : SeparableSpace Y := by
  classical
  let r (n : ℕ) : ℝ≥0 := (1/2 : ℝ≥0)^n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  choose N hS hN using fun n => net_exists (Y := Y) (r n)
  have hn (n : ℕ) : (N n).Countable := by
    apply Set.countable_coe_iff.mp
    let δ : ℝ≥0∞ := (r n : ℝ≥0∞)/2
    have hδ : 0 < δ := by exact ENNReal.div_pos (by exact_mod_cast (hr n).ne') (by simp)
    apply disjoint_count g hm (fun y : N n => eball (y:Y) δ) (fun _ => isOpen_eball)
    · intro i j hij
      apply eball_disjoint
      have H := hS n i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
      exact (by simp [δ, ENNReal.add_halves] : δ+δ = (r n : ℝ≥0∞)).le.trans H.le
    · intro y
      obtain ⟨x,hx⟩ := hg y
      exact ⟨x,hx ▸ mem_eball_self hδ⟩
  refine ⟨⋃ n, N n,countable_iUnion hn,?_⟩
  intro x
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by exact_mod_cast hδ : 0 < δ) (by norm_num : (1/2:ℝ≥0) < 1)
  obtain ⟨y,hy,hd⟩ := hN n (show x ∈ (univ : Set Y) from trivial)
  refine ⟨y,mem_iUnion.mpr ⟨n,hy⟩,?_⟩
  exact lt_trans (lt_of_le_of_lt hd (by exact_mod_cast hn : (r n:ℝ≥0∞)<(δ:ℝ≥0∞))) hδε

open OMA.S_mo_450262
noncomputable def varMetric (Y : Type*) [MeasurableSpace Y] : PseudoEMetricSpace (ProbabilityMeasure Y) :=
  PseudoEMetricSpace.ofEDist variationDistance (fun μ => by simp [variationDistance,SignedMeasure.totalVariation_zero])
    (fun μ ν => by
      unfold variationDistance
      rw [←SignedMeasure.totalVariation_neg, neg_sub])
    (fun μ ν ζ => by
      simp only [variationDistance,SignedMeasure.totalVariation_eq_variation]
      rw [show μ.toMeasure.toSignedMeasure - ζ.toMeasure.toSignedMeasure =
        (μ.toMeasure.toSignedMeasure-ν.toMeasure.toSignedMeasure)+(ν.toMeasure.toSignedMeasure-ζ.toMeasure.toSignedMeasure) by abel]
      exact le_trans (VectorMeasure.variation_add_le (s := univ)) (by simp))

lemma var_eq (Y : Type*) [MeasurableSpace Y] :
    (varMetric Y).toUniformSpace.toTopologicalSpace = variationTopology Y := by
  letI m := varMetric Y
  letI : TopologicalSpace (ProbabilityMeasure Y) := m.toUniformSpace.toTopologicalSpace
  have eball_eq (μ : ProbabilityMeasure Y) (r : ℝ≥0) :
      eball μ (r:ℝ≥0∞) = {ν | variationDistance μ ν < (r:ℝ≥0∞)} := by
    ext ν
    exact mem_eball'
  apply IsTopologicalBasis.eq_generateFrom
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨μ,r,_,rfl⟩
    rw [← eball_eq]
    exact isOpen_eball
  · intro μ U hμ ho
    obtain ⟨e,he,hsub⟩ := EMetric.isOpen_iff.mp ho μ hμ
    obtain ⟨r,hr,hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
    refine ⟨eball μ r,⟨μ,r,by exact_mod_cast hr,eball_eq μ r⟩,mem_eball_self hr,?_⟩
    exact (eball_subset_eball hre.le).trans hsub

end OMA.Aux450262

open OMA.Aux450262 OMA.S_mo_450262 MeasureTheory Set TopologicalSpace
theorem OMA.solution : type_of% @OMA.S_mo_450262.main := by
  intro X Y _ _ _ _ _ _
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : MeasurableSpace Y := borel Y
  intro g hg
  rw [← var_eq Y] at hg ⊢
  letI m := varMetric Y
  letI : TopologicalSpace (ProbabilityMeasure Y) := m.toUniformSpace.toTopologicalSpace
  apply separable_target (rangeFactorization g) (rangeFactorization_surjective (f := g))
  intro U hU
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  exact hg (MeasurableSpace.measurableSet_generateFrom hV)

