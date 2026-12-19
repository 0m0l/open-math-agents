import OMAStatements.S_mo_481514

/-!
Credit: @bigdegenenergy.

For a base isometric to a nonempty compact real interval, the largest
transport cost is the interval length. A product coupling bounds every
cost from above, and the Dirac masses at the endpoints attain the bound.
This recovers the length without assuming that a transport isometry
preserves Dirac masses. We use intervals `[0, r]`, since translating a
nonempty compact real interval does not change its isometry type.
-/

namespace OMA.R_mo_481514_R1

open MeasureTheory
open OMA.S_mo_481514 (P1 wassersteinOne HasFiniteFirstMoment)
open scoped ENNReal

universe u v

/-- The interval case: a cost-preserving equivalence forces equal lengths. -/
def H1 : Prop :=
  ∀ (X Y : Type)
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (r s : ℝ),
    0 ≤ r → 0 ≤ s →
    (X ≃ᵢ Set.Icc (0 : ℝ) r) → (Y ≃ᵢ Set.Icc (0 : ℝ) s) →
    (∃ e : P1 X ≃ P1 Y,
      ∀ μ ν : P1 X, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν) →
    r = s

/-- Open remainder: at least one of the bases has no interval presentation. -/
def H2 : Prop :=
  ∀ (X Y : Type)
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y],
    ¬ ((∃ r : ℝ, 0 ≤ r ∧ Nonempty (X ≃ᵢ Set.Icc (0 : ℝ) r)) ∧
       (∃ s : ℝ, 0 ≤ s ∧ Nonempty (Y ≃ᵢ Set.Icc (0 : ℝ) s))) →
    (∃ e : P1 X ≃ P1 Y,
      ∀ μ ν : P1 X, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν) →
    Nonempty (X ≃ᵢ Y)

section IntervalProof

private theorem cost_le_of_edist_le {X : Type u} [MetricSpace X] [MeasurableSpace X]
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) (μ ν : P1 X) :
    wassersteinOne X μ ν ≤ D := by
  let γ : ProbabilityMeasure (X × X) := μ.val.prod ν.val
  have hfst : (γ : Measure (X × X)).fst = (μ.val : Measure X) :=
    Measure.fst_prod
  have hsnd : (γ : Measure (X × X)).snd = (ν.val : Measure X) :=
    Measure.snd_prod
  calc
    wassersteinOne X μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X)) := by
      unfold wassersteinOne
      exact (iInf_le _ γ).trans ((iInf_le _ hfst).trans (iInf_le _ hsnd))
    _ ≤ ∫⁻ _z, D ∂(γ : Measure (X × X)) := lintegral_mono (fun z => hD z.1 z.2)
    _ = D := by rw [lintegral_const, measure_univ, mul_one]

private theorem exists_dirac_pair {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x y : X) :
    ∃ μ ν : P1 X, edist x y ≤ wassersteinOne X μ ν := by
  let μ : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
  let ν : ProbabilityMeasure X := ⟨Measure.dirac y, inferInstance⟩
  have hx : HasFiniteFirstMoment X μ := by
    refine ⟨x, ?_⟩
    change (∫⁻ z, edist z x ∂Measure.dirac x) ≠ ⊤
    simp [lintegral_dirac]
  have hy : HasFiniteFirstMoment X ν := by
    refine ⟨y, ?_⟩
    change (∫⁻ z, edist z y ∂Measure.dirac y) ≠ ⊤
    simp [lintegral_dirac]
  refine ⟨⟨μ, hx⟩, ⟨ν, hy⟩, ?_⟩
  unfold wassersteinOne
  refine le_iInf (fun γ => le_iInf (fun hfst => le_iInf (fun hsnd => ?_)))
  change (γ : Measure (X × X)).fst = Measure.dirac x at hfst
  change (γ : Measure (X × X)).snd = Measure.dirac y at hsnd
  have hx_ae : ∀ᵐ z ∂(γ : Measure (X × X)), z.1 = x := by
    rw [ae_iff]
    change (γ : Measure (X × X)) (Prod.fst ⁻¹' ({x} : Set X)ᶜ) = 0
    rw [← Measure.fst_apply (measurableSet_singleton x).compl, hfst]
    simp
  have hy_ae : ∀ᵐ z ∂(γ : Measure (X × X)), z.2 = y := by
    rw [ae_iff]
    change (γ : Measure (X × X)) (Prod.snd ⁻¹' ({y} : Set X)ᶜ) = 0
    rw [← Measure.snd_apply (measurableSet_singleton y).compl, hsnd]
    simp
  have heq : (fun z : X × X => edist z.1 z.2) =ᵐ[(γ : Measure (X × X))]
      (fun _ => edist x y) := by
    filter_upwards [hx_ae, hy_ae] with z h₁ h₂
    simp only [h₁, h₂]
  rw [lintegral_congr_ae heq, lintegral_const, measure_univ, mul_one]

private theorem interval_cost_diameter {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {r : ℝ} (hr : 0 ≤ r) (f : X ≃ᵢ Set.Icc (0 : ℝ) r) :
    (∀ μ ν : P1 X, wassersteinOne X μ ν ≤ ENNReal.ofReal r) ∧
    (∃ μ ν : P1 X, wassersteinOne X μ ν = ENNReal.ofReal r) := by
  have hdist (x y : X) : edist x y ≤ ENNReal.ofReal r := by
    apply (edist_le_ofReal hr).2
    rw [← f.dist_eq x y]
    change dist (f x : ℝ) (f y : ℝ) ≤ r
    rw [Real.dist_eq, abs_le]
    have hx := (f x).property
    have hy := (f y).property
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hub := cost_le_of_edist_le hdist
  refine ⟨hub, ?_⟩
  let a : Set.Icc (0 : ℝ) r := ⟨0, le_rfl, hr⟩
  let b : Set.Icc (0 : ℝ) r := ⟨r, hr, le_rfl⟩
  obtain ⟨μ, ν, hμν⟩ := exists_dirac_pair (f.symm b) (f.symm a)
  have hab : edist (f.symm b) (f.symm a) = ENNReal.ofReal r := by
    rw [edist_dist, f.symm.dist_eq]
    change ENNReal.ofReal (dist r 0) = ENNReal.ofReal r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]
  rw [hab] at hμν
  exact ⟨μ, ν, le_antisymm (hub μ ν) hμν⟩

/-- Both lengths are attained, and the cost-preserving equivalence transfers
    each attained bound to the other space. -/
theorem interval_special_case : H1 := by
  intro X Y _ _ _ _ _ _ r s hr hs f g he
  obtain ⟨e, he⟩ := he
  obtain ⟨hX, μ, ν, hμν⟩ := interval_cost_diameter hr f
  obtain ⟨hY, σ, τ, hστ⟩ := interval_cost_diameter hs g
  apply le_antisymm
  · apply (ENNReal.ofReal_le_ofReal_iff hs).1
    rw [← hμν, ← he μ ν]
    exact hY (e μ) (e ν)
  · apply (ENNReal.ofReal_le_ofReal_iff hr).1
    rw [← hστ]
    simpa only [← he, e.apply_symm_apply] using hX (e.symm σ) (e.symm τ)

end IntervalProof

section Transport

variable {X : Type u} {Y : Type v}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem moment_map (f : X ≃ᵢ Y) (μ : P1 X) :
    HasFiniteFirstMoment Y (μ.val.map f.continuous.measurable.aemeasurable) := by
  obtain ⟨x, hx⟩ := μ.property
  refine ⟨f x, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map measurable_edist_left f.continuous.measurable]
  simpa only [f.edist_eq] using hx

private theorem map_inverse (f : X ≃ᵢ Y) (μ : Measure X) :
    (μ.map f).map f.symm = μ := by
  rw [Measure.map_map f.symm.continuous.measurable f.continuous.measurable]
  have h : (f.symm : Y → X) ∘ (f : X → Y) = id := funext f.symm_apply_apply
  rw [h, Measure.map_id]

private theorem cost_map_le [TopologicalSpace.SeparableSpace Y] (f : X ≃ᵢ Y)
    (μ ν : P1 X) (μ' ν' : P1 Y)
    (hμ : (μ'.val : Measure Y) = (μ.val : Measure X).map f)
    (hν : (ν'.val : Measure Y) = (ν.val : Measure X).map f) :
    wassersteinOne Y μ' ν' ≤ wassersteinOne X μ ν := by
  unfold wassersteinOne
  refine le_iInf (fun γ => le_iInf (fun hfst => le_iInf (fun hsnd => ?_)))
  let g (z : X × X) : Y × Y := (f z.1, f z.2)
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable g := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  let γ' : ProbabilityMeasure (Y × Y) := γ.map hg.aemeasurable
  have hγ : (γ' : Measure (Y × Y)) = (γ : Measure (X × X)).map g :=
    ProbabilityMeasure.toMeasure_map γ _
  have hfst' : (γ' : Measure (Y × Y)).fst = (μ'.val : Measure Y) := by
    rw [hγ, hμ, ← hfst]
    change Measure.map Prod.fst (Measure.map g _) = Measure.map f (Measure.map Prod.fst _)
    rw [Measure.map_map measurable_fst hg, Measure.map_map hf measurable_fst]
    rfl
  have hsnd' : (γ' : Measure (Y × Y)).snd = (ν'.val : Measure Y) := by
    rw [hγ, hν, ← hsnd]
    change Measure.map Prod.snd (Measure.map g _) = Measure.map f (Measure.map Prod.snd _)
    rw [Measure.map_map measurable_snd hg, Measure.map_map hf measurable_snd]
    rfl
  calc
    _ ≤ ∫⁻ z, edist z.1 z.2 ∂(γ' : Measure (Y × Y)) :=
      (iInf_le _ γ').trans ((iInf_le _ hfst').trans (iInf_le _ hsnd'))
    _ = ∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X)) := by
      rw [hγ, lintegral_map measurable_edist hg]
      simp only [g, f.edist_eq]

/-- Pushforward along a base isometry transports finite moments and couplings;
    the inverse base isometry gives the reverse cost inequality. -/
private theorem transport_equiv [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.SeparableSpace Y] (f : X ≃ᵢ Y) :
    ∃ E : P1 X ≃ P1 Y,
      ∀ μ ν : P1 X, wassersteinOne Y (E μ) (E ν) = wassersteinOne X μ ν := by
  let F (μ : P1 X) : P1 Y := ⟨_, moment_map f μ⟩
  let G (ν : P1 Y) : P1 X := ⟨_, moment_map f.symm ν⟩
  have hF (μ : P1 X) : ((F μ).val : Measure Y) = (μ.val : Measure X).map f :=
    ProbabilityMeasure.toMeasure_map μ.val f.continuous.measurable.aemeasurable
  have hG (ν : P1 Y) : ((G ν).val : Measure X) = (ν.val : Measure Y).map f.symm :=
    ProbabilityMeasure.toMeasure_map ν.val f.symm.continuous.measurable.aemeasurable
  have hl (μ : P1 X) : G (F μ) = μ := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [hG, hF, map_inverse f]
  have hr (ν : P1 Y) : F (G ν) = ν := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [hF, hG]
    simpa only [f.symm_symm] using map_inverse f.symm (ν.val : Measure Y)
  refine ⟨⟨F, G, hl, hr⟩, ?_⟩
  intro μ ν
  change wassersteinOne Y (F μ) (F ν) = wassersteinOne X μ ν
  apply le_antisymm (cost_map_le f μ ν (F μ) (F ν) (hF μ) (hF ν))
  simpa only [hl] using
    cost_map_le f.symm (F μ) (F ν) (G (F μ)) (G (F ν)) (hG (F μ)) (hG (F ν))

end Transport

private theorem combine_small (h1 : H1) (h2 : H2)
    (X Y : Type)
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (he : ∃ e : P1 X ≃ P1 Y,
      ∀ μ ν : P1 X, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν) :
    Nonempty (X ≃ᵢ Y) := by
  classical
  by_cases h : (∃ r : ℝ, 0 ≤ r ∧ Nonempty (X ≃ᵢ Set.Icc (0 : ℝ) r)) ∧
      (∃ s : ℝ, 0 ≤ s ∧ Nonempty (Y ≃ᵢ Set.Icc (0 : ℝ) s))
  · obtain ⟨⟨r, hr, ⟨f⟩⟩, ⟨s, hs, ⟨g⟩⟩⟩ := h
    have hrs : r = s := h1 X Y r s hr hs f g he
    subst s
    exact ⟨f.trans g.symm⟩
  · exact h2 X Y h he

/-- Every Polish metric space, at any universe level, has a small isometric
    copy: the range of its Kuratowski embedding into bounded real sequences. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_481514.main := by
  intro h1 h2 X Y _ _ _ _ _ _ _ _ _ _ he
  let A := Set.range (kuratowskiEmbedding X)
  let B := Set.range (kuratowskiEmbedding Y)
  let f : X ≃ᵢ A := (kuratowskiEmbedding.isometry X).isometryEquivOnRange
  let g : Y ≃ᵢ B := (kuratowskiEmbedding.isometry Y).isometryEquivOnRange
  have : CompleteSpace A := f.symm.completeSpace
  have : CompleteSpace B := g.symm.completeSpace
  have : TopologicalSpace.SeparableSpace A := f.surjective.denseRange.separableSpace f.continuous
  have : TopologicalSpace.SeparableSpace B := g.surjective.denseRange.separableSpace g.continuous
  let : MeasurableSpace A := borel A
  let : MeasurableSpace B := borel B
  have : BorelSpace A := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  obtain ⟨F, hF⟩ := transport_equiv f.symm
  obtain ⟨G, hG⟩ := transport_equiv g
  obtain ⟨e, hE⟩ := he
  have he' : ∃ k : P1 A ≃ P1 B,
      ∀ μ ν : P1 A, wassersteinOne B (k μ) (k ν) = wassersteinOne A μ ν := by
    refine ⟨(F.trans e).trans G, fun μ ν => ?_⟩
    change wassersteinOne B (G (e (F μ))) (G (e (F ν))) = wassersteinOne A μ ν
    rw [hG, hE, hF]
  obtain ⟨j⟩ := combine_small h1 h2 A B he'
  exact ⟨(f.trans j).trans g.symm⟩

end OMA.R_mo_481514_R1
