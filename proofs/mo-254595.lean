import OMAStatements.S_mo_254595

open OMA.S_mo_254595
open MeasureTheory ProbabilityTheory Set Filter Cardinal
open scoped Topology

private theorem baire_singleton_real {X : Type} [MetricSpace X] :
    @MeasurableSingletonClass X (baireSigma X) := by
  refine @MeasurableSingletonClass.mk X (baireSigma X) ?_
  intro x
  let f : ContinuousMap X ℝ := ⟨fun y => dist y x, continuous_id.dist continuous_const⟩
  apply le_iSup (fun g : ContinuousMap X ℝ =>
    MeasurableSpace.comap (fun y : X => g y) (borel ℝ)) f
  refine ⟨{0}, measurableSet_singleton _, ?_⟩
  ext y
  simp [f]

private theorem baire_le_borel_real {Y : Type} [TopologicalSpace Y] :
    baireSigma Y ≤ borel Y := by
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  apply iSup_le
  intro f
  exact f.continuous.measurable.comap_le

private theorem dirac_reg_real {Y : Type} [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (y : Y) : (Measure.dirac y).Regular := by
  classical
  refine { toIsFiniteMeasureOnCompacts := inferInstance
           outerRegular := ?_
           innerRegular := ?_ }
  · intro A hA r hr
    by_cases h : y ∈ A
    · refine ⟨univ, subset_univ _, isOpen_univ, ?_⟩
      simpa [Measure.dirac_apply, h] using hr
    · refine ⟨{y}ᶜ, ?_, isClosed_singleton.isOpen_compl, ?_⟩
      · intro z hz
        simpa only [mem_compl_iff, mem_singleton_iff] using
          (show z ≠ y from fun e => h (e ▸ hz))
      · simpa [Measure.dirac_apply, h] using hr
  · intro U hU r hr
    by_cases h : y ∈ U
    · refine ⟨{y}, singleton_subset_iff.mpr h, isCompact_singleton, ?_⟩
      simpa [Measure.dirac_apply, h] using hr
    · simp [Measure.dirac_apply, h] at hr

private theorem exists_bad_real (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] (hc : Cardinal.mk X = 𝔠) :
    ∃ S : Set X, ¬ @MeasurableSet X (borel X) S := by
  classical
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  by_contra! h
  obtain ⟨b, hb, he⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := X)
  have hbound := MeasurableSpace.cardinal_measurableSet_le_continuum
    ((Cardinal.le_aleph0_iff_set_countable.mpr hb).trans Cardinal.aleph0_le_continuum)
  have hc' : Cardinal.mk (Set X) ≤ 𝔠 := by
    apply le_trans (Cardinal.mk_le_of_injective
      (f := fun s : Set X => (⟨s, h s⟩ : {t : Set X | MeasurableSet t}))
      (fun a b e => congrArg Subtype.val e))
    rw [he]
    exact hbound
  rw [Cardinal.mk_set, hc] at hc'
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) hc'

private theorem onePoint_meas_real {X D : Type} [MetricSpace X]
    [TopologicalSpace D] [DiscreteTopology D] (e : X → D)
    (he : Function.Injective e) :
    @Measurable X (OnePoint D) (baireSigma X) (baireSigma (OnePoint D))
      (fun x => (e x : OnePoint D)) := by
  letI : MeasurableSpace X := baireSigma X
  letI : MeasurableSingletonClass X := baire_singleton_real
  rw [measurable_iff_comap_le, baireSigma, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro f
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have hf := OnePoint.continuousAt_infty'.mp f.continuous.continuousAt
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] at hf
  have hcnt := hf.countable_compl_preimage_ker
  rw [ker_nhds] at hcnt
  refine (measurable_const (a := f OnePoint.infty)).measurable_of_countable_ne ?_
  apply (hcnt.preimage he).mono
  intro x hx
  simpa [Function.comp_def, ne_comm] using hx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254595.main) := by
  classical
  intro H
  let X := ℕ → Bool
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let D := ULift.{0} X
  letI : TopologicalSpace D := ⊥
  letI : DiscreteTopology D := discreteTopology_bot D
  let Y := OnePoint D
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let e : X → D := ULift.up
  let g : X → Y := fun x => (e x : OnePoint D)
  have he : Function.Injective e := ULift.up_injective
  have hg : @Measurable X Y (baireSigma X) (baireSigma Y) g :=
    onePoint_meas_real e he
  let κ := @Kernel.deterministic X Y (baireSigma X) (baireSigma Y) g hg
  let ν : X → Measure Y := fun x => Measure.dirac (g x)
  obtain ⟨S, hS⟩ := exists_bad_real X (by
    change Cardinal.mk (ℕ → Bool) = 𝔠
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat]
    rfl)
  let F : Set Y := (fun d : D => (d : OnePoint D)) '' (e '' S)
  have hF : MeasurableSet F := (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)).measurableSet
  have h := H X Y κ ν
    (fun x => by change IsFiniteMeasure (@Measure.dirac Y (baireSigma Y) (g x)); infer_instance)
    (fun x => dirac_reg_real (g x))
    (fun x E hE => by
      change Measure.dirac (g x) E = @Measure.dirac Y (baireSigma Y) (g x) E
      exact (Measure.dirac_apply' _ (baire_le_borel_real E hE)).trans
        (@Measure.dirac_apply' Y (baireSigma Y) E (g x) hE).symm)
    F hF
  apply hS
  have hp := h (measurableSet_singleton (1 : ℝ))
  convert hp using 1
  ext x
  have hmem : g x ∈ F ↔ x ∈ S := by
    change (e x : OnePoint D) ∈ (fun d : D => (d : OnePoint D)) '' (e '' S) ↔ x ∈ S
    rw [OnePoint.coe_injective.mem_set_image, he.mem_set_image]
  by_cases hx : x ∈ S <;> simp [ν, Measure.dirac_apply, hmem, hx]
