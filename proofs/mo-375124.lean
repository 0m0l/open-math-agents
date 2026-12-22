import OMAStatements.S_mo_375124

namespace OMA.P_mo_375124

open OMA.S_mo_375124 MeasureTheory Set Filter
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y}

private theorem ac_map_iff (hf : MeasurableEmbedding f) {μ m : Measure X} :
    μ.map f ≪ m.map f ↔ μ ≪ m := by
  refine ⟨?_, hf.absolutelyContinuous_map⟩
  intro h s hs
  have he (ν : Measure X) : ν.map f (f '' s) = ν s := by
    rw [hf.map_apply, hf.injective.preimage_image]
  rw [← he μ]
  exact h ((he m).trans hs)

private theorem pullback_eq_of_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {g : A → B} (hg : MeasurableEmbedding g) {ν : Measure B}
    (h : ∀ᵐ y ∂ν, y ∈ range g) : (ν.comap g).map g = ν := by
  rw [hg.map_comap, Measure.restrict_eq_self_of_ae_mem h]

private theorem pullback_eq_of_ac (hf : MeasurableEmbedding f)
    {ν : Measure Y} {m : Measure X} (h : ν ≪ m.map f) :
    (ν.comap f).map f = ν :=
  pullback_eq_of_ae hf (h.ae_le (hf.ae_map_iff.mpr (Eventually.of_forall fun x => mem_range_self x)))

private theorem p2_map_iff (hi : Isometry f) (hf : MeasurableEmbedding f) (μ : Measure X) :
    P2 (μ.map f) ↔ P2 μ := by
  have hprob := Measure.isProbabilityMeasure_map_iff (μ := μ) hf.measurable.aemeasurable
  have hcenter (x : X) :
      MemLp (fun y => dist (f x) y) 2 (μ.map f) ↔ MemLp (fun y => dist x y) 2 μ := by
    rw [hf.memLp_map_measure_iff]
    simp only [Function.comp_def, hi.dist_eq]
  constructor
  · rintro ⟨hprobY, y, hy⟩
    haveI : IsProbabilityMeasure μ := hprob.mp hprobY
    have hX : Nonempty X := by
      by_contra hn
      haveI : IsEmpty X := not_nonempty_iff.mp hn
      have he : (univ : Set X) = ∅ := Subsingleton.elim _ _
      have hone : μ univ = 1 := measure_univ
      simp [he] at hone
    let x := Classical.choice hX
    haveI : IsProbabilityMeasure (μ.map f) := hprobY
    refine ⟨inferInstance, x, (hcenter x).mp ?_⟩
    have hsum := (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ.map f) (dist (f x) y)).add hy
    refine hsum.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact dist_triangle _ _ _
  · rintro ⟨hprobX, x, hx⟩
    exact ⟨hprob.mpr hprobX, f x, (hcenter x).mpr hx⟩

private theorem coupling_map_iff (hf : MeasurableEmbedding f)
    (π : Measure (X × X)) (μ ν : Measure X) :
    Coupling (π.map (Prod.map f f)) (μ.map f) (ν.map f) ↔ Coupling π μ ν := by
  have hg := (hf.prodMap hf).measurable
  have hfst : (π.map (Prod.map f f)).map Prod.fst = (π.map Prod.fst).map f := by
    rw [Measure.map_map measurable_fst hg, Measure.map_map hf.measurable measurable_fst]
    rfl
  have hsnd : (π.map (Prod.map f f)).map Prod.snd = (π.map Prod.snd).map f := by
    rw [Measure.map_map measurable_snd hg, Measure.map_map hf.measurable measurable_snd]
    rfl
  unfold Coupling
  rw [hfst, hsnd]
  exact and_congr hf.map_injective.eq_iff hf.map_injective.eq_iff

private theorem coupling_pullback (hf : MeasurableEmbedding f)
    {q : Measure (Y × Y)} {μ ν : Measure X}
    (hq : Coupling q (μ.map f) (ν.map f)) :
    (q.comap (Prod.map f f)).map (Prod.map f f) = q := by
  have hfst : ∀ᵐ y ∂q.map Prod.fst, y ∈ range f := by
    rw [hq.1]
    exact hf.ae_map_iff.mpr (Eventually.of_forall fun x => mem_range_self x)
  have hsnd : ∀ᵐ y ∂q.map Prod.snd, y ∈ range f := by
    rw [hq.2]
    exact hf.ae_map_iff.mpr (Eventually.of_forall fun x => mem_range_self x)
  apply pullback_eq_of_ae (hf.prodMap hf)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hfst,
    ae_of_ae_map measurable_snd.aemeasurable hsnd] with z hz₁ hz₂
  obtain ⟨x₁, hx₁⟩ := hz₁
  obtain ⟨x₂, hx₂⟩ := hz₂
  exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

private theorem cost_map (hi : Isometry f) (hf : MeasurableEmbedding f)
    (π : Measure (X × X)) : cost (π.map (Prod.map f f)) = cost π := by
  unfold cost
  rw [(hf.prodMap hf).lintegral_map]
  simp only [Prod.map_fst, Prod.map_snd, hi.edist_eq]

private theorem w2sq_map (hi : Isometry f) (hf : MeasurableEmbedding f)
    (μ ν : Measure X) : w2sq (μ.map f) (ν.map f) = w2sq μ ν := by
  unfold w2sq
  apply le_antisymm
  · refine le_iInf fun π => ?_
    have hπ := (coupling_map_iff hf π.val μ ν).mpr π.property
    exact iInf_le_of_le ⟨π.val.map (Prod.map f f), hπ⟩ (cost_map hi hf π.val).le
  · refine le_iInf fun q => ?_
    let π := q.val.comap (Prod.map f f)
    have he : π.map (Prod.map f f) = q.val := coupling_pullback hf q.property
    have hπ : Coupling π μ ν :=
      (coupling_map_iff hf π μ ν).mp (he.symm ▸ q.property)
    exact iInf_le_of_le ⟨π, hπ⟩ ((cost_map hi hf π).symm.trans (congrArg cost he)).le

private theorem invDensity_map (hf : MeasurableEmbedding f)
    (D : ℝ) {μ m : Measure X} [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) :
    (fun x => invDensity D (μ.map f) (m.map f) (f x)) =ᵐ[μ] invDensity D μ m := by
  have he : ∀ᵐ x ∂μ, (μ.map f).rnDeriv (m.map f) (f x) = μ.rnDeriv m x :=
    h.ae_le (hf.rnDeriv_map μ m)
  filter_upwards [he] with x hx
  unfold invDensity
  rw [hx]

private theorem renyi_map (hf : MeasurableEmbedding f)
    (D : ℝ) {μ m : Measure X} [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) :
    renyi D (μ.map f) (m.map f) = renyi D μ m := by
  unfold renyi
  rw [hf.lintegral_map]
  exact lintegral_congr_ae (invDensity_map hf D h)

private theorem distortion_map (hi : Isometry f) (hf : MeasurableEmbedding f)
    (K D : ℝ) (t : Time) {π : Measure (X × X)} {μ ν m : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite m]
    (hμ : μ ≪ m) (hν : ν ≪ m) (hπ : Coupling π μ ν) :
    distortion K D t (μ.map f) (ν.map f) (m.map f) (π.map (Prod.map f f)) =
      distortion K D t μ ν m π := by
  have hfst : ∀ᵐ z ∂π.map Prod.fst,
      invDensity D (μ.map f) (m.map f) (f z) = invDensity D μ m z := by
    rw [hπ.1]
    exact invDensity_map hf D hμ
  have hsnd : ∀ᵐ z ∂π.map Prod.snd,
      invDensity D (ν.map f) (m.map f) (f z) = invDensity D ν m z := by
    rw [hπ.2]
    exact invDensity_map hf D hν
  unfold distortion
  rw [(hf.prodMap hf).lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hfst,
    ae_of_ae_map measurable_snd.aemeasurable hsnd] with z hz₁ hz₂
  simp only [Prod.map_fst, Prod.map_snd, hi.dist_eq, hz₁, hz₂]

private theorem cd_map_iff (hi : Isometry f) (hf : MeasurableEmbedding f)
    (m : Measure X) [SigmaFinite m] (K N : ℝ) : CD K N m ↔ CD K N (m.map f) := by
  constructor
  · intro h a b ha hb ham hbm
    let μ := a.comap f
    let ν := b.comap f
    have hma : μ.map f = a := pullback_eq_of_ac hf ham
    have hmb : ν.map f = b := pullback_eq_of_ac hf hbm
    rw [← hma] at ha ham ⊢
    rw [← hmb] at hb hbm ⊢
    have hμ := (p2_map_iff hi hf μ).mp ha
    have hν := (p2_map_iff hi hf ν).mp hb
    haveI : IsProbabilityMeasure μ := hμ.1
    haveI : IsProbabilityMeasure ν := hν.1
    have hμm := (ac_map_iff hf).mp ham
    have hνm := (ac_map_iff hf).mp hbm
    obtain ⟨π, γ, hπ, hc, h₀, h₁, hp, hg, hd⟩ := h μ ν hμ hν hμm hνm
    refine ⟨π.map (Prod.map f f), fun t => (γ t).map f,
      (coupling_map_iff hf π μ ν).mpr hπ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cost_map hi hf, w2sq_map hi hf, hc]
    · exact congrArg (Measure.map f) h₀
    · exact congrArg (Measure.map f) h₁
    · intro t
      exact ⟨(p2_map_iff hi hf _).mpr (hp t).1, hf.absolutelyContinuous_map (hp t).2⟩
    · intro s t
      simpa only [w2sq_map hi hf] using hg s t
    · intro t D hD
      haveI : IsProbabilityMeasure (γ t) := (hp t).1.1
      simpa only [distortion_map hi hf K D t hμm hνm hπ, renyi_map hf D (hp t).2] using hd t D hD
  · intro h μ ν hμ hν hμm hνm
    haveI : IsProbabilityMeasure μ := hμ.1
    haveI : IsProbabilityMeasure ν := hν.1
    obtain ⟨q, η, hq, hc, h₀, h₁, hp, hg, hd⟩ := h (μ.map f) (ν.map f)
      ((p2_map_iff hi hf μ).mpr hμ) ((p2_map_iff hi hf ν).mpr hν)
      (hf.absolutelyContinuous_map hμm) (hf.absolutelyContinuous_map hνm)
    let π := q.comap (Prod.map f f)
    let γ := fun t => (η t).comap f
    have hmap : π.map (Prod.map f f) = q := coupling_pullback hf hq
    have hγ (t : Time) : (γ t).map f = η t := pullback_eq_of_ac hf (hp t).2
    have hπ : Coupling π μ ν := (coupling_map_iff hf π μ ν).mp (hmap.symm ▸ hq)
    have hP (t : Time) : P2 (γ t) ∧ γ t ≪ m := by
      refine ⟨(p2_map_iff hi hf _).mp ?_, (ac_map_iff hf).mp ?_⟩
      · rw [hγ]; exact (hp t).1
      · rw [hγ]; exact (hp t).2
    refine ⟨π, γ, hπ, ?_, ?_, ?_, hP, ?_, ?_⟩
    · simpa only [← hmap, cost_map hi hf, w2sq_map hi hf] using hc
    · exact hf.map_injective ((hγ 0).trans h₀)
    · exact hf.map_injective ((hγ 1).trans h₁)
    · intro s t
      simpa only [← hγ s, ← hγ t, w2sq_map hi hf] using hg s t
    · intro t D hD
      haveI : IsProbabilityMeasure (γ t) := (hP t).1.1
      simpa only [← hmap, ← hγ t, distortion_map hi hf K D t hμm hνm hπ,
        renyi_map hf D (hP t).2] using hd t D hD

end OMA.P_mo_375124

theorem OMA.solution : type_of% @OMA.S_mo_375124.main := by
  intro X Y _ _ _ _ _ _ f hi hf m _ K N _
  exact OMA.P_mo_375124.cd_map_iff hi hf m K N
