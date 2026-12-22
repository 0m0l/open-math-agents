import OMAStatements.S_mo_375124
import Mathlib

open MeasureTheory Set OMA.S_mo_375124
open scoped ENNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}

private theorem p2_map [MetricSpace X] [BorelSpace X] [MetricSpace Y]
    (hi : Isometry f) (hf : MeasurableEmbedding f)
    (μ : Measure X) : P2 (μ.map f) ↔ P2 μ := by
  unfold P2
  rw [Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable]
  refine and_congr_right fun hμ => ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    rw [hf.memLp_map_measure_iff] at hy
    refine ⟨x, ((memLp_const (dist (f x) y)).add hy).mono'
      (continuous_const.dist continuous_id |>.aestronglyMeasurable) (ae_of_all _ fun z => ?_)⟩
    rw [Real.norm_of_nonneg dist_nonneg, ← hi.dist_eq x z]
    exact dist_triangle _ _ _
  · rintro ⟨x, hx⟩
    refine ⟨f x, hf.memLp_map_measure_iff.mpr ?_⟩
    simpa only [Function.comp_def, hi.dist_eq] using hx

private theorem supported (hf : MeasurableEmbedding f) (μ : Measure X) :
    ∀ᵐ y ∂μ.map f, y ∈ range f :=
  hf.ae_map_iff.mpr (ae_of_all _ fun x => ⟨x, rfl⟩)

private theorem lift_ac (hf : MeasurableEmbedding f) {m : Measure X} {ν : Measure Y}
    (h : ν ≪ m.map f) : ∃ μ : Measure X, μ ≪ m ∧ μ.map f = ν := by
  refine ⟨ν.comap f, ?_, (hf.map_comap ν).trans
    (Measure.restrict_eq_self_of_ae_mem (h.ae_le (supported hf m)))⟩
  intro s hs
  rw [hf.comap_apply]
  apply h
  rwa [hf.map_apply, hf.injective.preimage_image]

private theorem coupling_map (hf : MeasurableEmbedding f) (π : Measure (X × X))
    (μ ν : Measure X) :
    Coupling (π.map (Prod.map f f)) (μ.map f) (ν.map f) ↔ Coupling π μ ν := by
  unfold Coupling
  rw [Measure.map_map measurable_fst (hf.prodMap hf).measurable,
    Measure.map_map measurable_snd (hf.prodMap hf).measurable]
  change π.map (f ∘ Prod.fst) = μ.map f ∧ π.map (f ∘ Prod.snd) = ν.map f ↔ _
  rw [← Measure.map_map hf.measurable measurable_fst,
    ← Measure.map_map hf.measurable measurable_snd, hf.map_injective.eq_iff,
    hf.map_injective.eq_iff]

-- The two marginal identities force concentration on the product of the ranges.
private theorem lift_plan (hf : MeasurableEmbedding f) {π : Measure (Y × Y)}
    {μ ν : Measure X} (h : Coupling π (μ.map f) (ν.map f)) :
    ∃ ρ : Measure (X × X), Coupling ρ μ ν ∧ ρ.map (Prod.map f f) = π := by
  have h₁ : ∀ᵐ y ∂π.map Prod.fst, y ∈ range f := h.1.symm ▸ supported hf μ
  have h₂ : ∀ᵐ y ∂π.map Prod.snd, y ∈ range f := h.2.symm ▸ supported hf ν
  have he : (π.comap (Prod.map f f)).map (Prod.map f f) = π := by
    rw [(hf.prodMap hf).map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
      ae_of_ae_map measurable_snd.aemeasurable h₂] with z hz hw
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hw
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact ⟨_, (coupling_map hf _ μ ν).mp (by rw [he]; exact h), he⟩

private theorem cost_map [MetricSpace X] [MetricSpace Y]
    (hi : Isometry f) (hf : MeasurableEmbedding f)
    (π : Measure (X × X)) : cost (π.map (Prod.map f f)) = cost π := by
  unfold cost
  rw [(hf.prodMap hf).lintegral_map]
  simp only [Prod.map_fst, Prod.map_snd, hi.edist_eq]

private theorem w_map [MetricSpace X] [MetricSpace Y]
    (hi : Isometry f) (hf : MeasurableEmbedding f) (μ ν : Measure X) :
    w2sq (μ.map f) (ν.map f) = w2sq μ ν := by
  unfold w2sq
  apply le_antisymm
  · refine le_iInf fun ⟨π, hπ⟩ => ?_
    exact iInf_le_of_le ⟨_, (coupling_map hf π μ ν).mpr hπ⟩ (cost_map hi hf π).le
  · refine le_iInf fun ⟨π, hπ⟩ => ?_
    obtain ⟨ρ, hρ, rfl⟩ := lift_plan hf hπ
    exact iInf_le_of_le ⟨ρ, hρ⟩ (cost_map hi hf ρ).ge

private theorem density_map (hf : MeasurableEmbedding f) {μ m : Measure X}
    [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) (D : ℝ) :
    ∀ᵐ x ∂μ, invDensity D (μ.map f) (m.map f) (f x) = invDensity D μ m x := by
  filter_upwards [h.ae_le (hf.rnDeriv_map μ m)] with x hx
  exact congrArg (fun a : ℝ≥0∞ => a ^ (-(1 / D))) hx

private theorem renyi_map [MetricSpace X] (hf : MeasurableEmbedding f) {μ m : Measure X}
    [SigmaFinite m] (hp : P2 μ) (h : μ ≪ m) (D : ℝ) :
    renyi D (μ.map f) (m.map f) = renyi D μ m := by
  have := hp.1
  unfold renyi
  rw [hf.lintegral_map]
  exact lintegral_congr_ae (density_map hf h D)

private theorem distortion_map [MetricSpace X] [MetricSpace Y]
    (hi : Isometry f) (hf : MeasurableEmbedding f)
    {μ ν m : Measure X} [SigmaFinite m] (hp : P2 μ) (hq : P2 ν)
    (ha : μ ≪ m) (hb : ν ≪ m) {π : Measure (X × X)} (hπ : Coupling π μ ν)
    (K D : ℝ) (t : Time) :
    distortion K D t (μ.map f) (ν.map f) (m.map f) (π.map (Prod.map f f)) =
      distortion K D t μ ν m π := by
  have := hp.1
  have := hq.1
  unfold distortion
  rw [(hf.prodMap hf).lintegral_map]
  apply lintegral_congr_ae
  have h₁ := density_map hf ha D
  have h₂ := density_map hf hb D
  rw [← hπ.1] at h₁
  rw [← hπ.2] at h₂
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
    ae_of_ae_map measurable_snd.aemeasurable h₂] with z hz hw
  rw [hπ.1] at hz
  rw [hπ.2] at hw
  simp only [Prod.map_fst, Prod.map_snd, hi.dist_eq, hz, hw]

theorem OMA.solution : type_of% @OMA.S_mo_375124.main := by
  intro X Y _ _ _ _ _ _ f hi hf m _ K N _
  constructor
  · intro h μ' ν' hp' hq' ha' hb'
    obtain ⟨μ, ha, rfl⟩ := lift_ac hf ha'
    obtain ⟨ν, hb, rfl⟩ := lift_ac hf hb'
    have hp := (p2_map hi hf μ).mp hp'
    have hq := (p2_map hi hf ν).mp hq'
    obtain ⟨π, γ, hc, ho, h₀, h₁, hg, hs, hd⟩ := h μ ν hp hq ha hb
    refine ⟨π.map (Prod.map f f), fun t => (γ t).map f, (coupling_map hf π μ ν).mpr hc,
      by rw [cost_map hi hf, w_map hi hf, ho],
      congrArg (Measure.map f) h₀, congrArg (Measure.map f) h₁,
      fun t => ⟨(p2_map hi hf _).mpr (hg t).1, (hg t).2.map hf.measurable⟩, ?_, ?_⟩
    · intro s t
      rw [w_map hi hf, w_map hi hf, hs]
    · intro t D hD
      rw [distortion_map hi hf hp hq ha hb hc, renyi_map hf (hg t).1 (hg t).2]
      exact hd t D hD
  · intro h μ ν hp hq ha hb
    obtain ⟨π', γ', hc', ho, h₀, h₁, hg, hs, hd⟩ :=
      h _ _ ((p2_map hi hf _).mpr hp) ((p2_map hi hf _).mpr hq)
        (ha.map hf.measurable) (hb.map hf.measurable)
    obtain ⟨π, hc, rfl⟩ := lift_plan hf hc'
    choose γ hac he using fun t => lift_ac hf (hg t).2
    have hγ (t : Time) : P2 (γ t) := (p2_map hi hf _).mp (by rw [he]; exact (hg t).1)
    rw [cost_map hi hf, w_map hi hf] at ho
    refine ⟨π, γ, hc, ho, hf.map_injective ((he 0).trans h₀),
      hf.map_injective ((he 1).trans h₁), fun t => ⟨hγ t, hac t⟩, ?_, ?_⟩
    · intro s t
      rw [← w_map hi hf (γ s), ← w_map hi hf μ, he, he, hs]
    · intro t D hD
      have ht := hd t D hD
      rw [distortion_map hi hf hp hq ha hb hc, ← he t, renyi_map hf (hγ t) (hac t)] at ht
      exact ht
