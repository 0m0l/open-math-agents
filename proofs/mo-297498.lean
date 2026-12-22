import OMAStatements.S_mo_297498
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #186581 by xor2k.
open MeasureTheory Set
namespace MO297498H
abbrev Time := OMA.S_mo_297498.Time

def Dep (A : Set (Time → ℝ)) : Prop :=
  ∃ D : Set Time, D.Countable ∧ ∀ f g : Time → ℝ, (∀ t ∈ D, f t = g t) → (f ∈ A ↔ g ∈ A)

theorem dep_of_meas (A : Set (Time → ℝ)) (hA : MeasurableSet A) : Dep A := by
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hA
  refine MeasurableSpace.generateFrom_induction _ (fun A _ => Dep A) ?_ ?_ ?_ ?_ A hA
  · intro t ht _
    obtain ⟨i, B, -, rfl⟩ := ht
    refine ⟨{i}, countable_singleton i, fun f g h => ?_⟩
    simp [h i rfl]
  · exact ⟨∅, countable_empty, fun f g _ => by simp⟩
  · intro t _ ih
    obtain ⟨D, hD, h⟩ := ih
    exact ⟨D, hD, fun f g hfg => by simp [h f g hfg]⟩
  · intro s _ ih
    choose D hD h using ih
    refine ⟨⋃ n, D n, countable_iUnion hD, fun f g hfg => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n => h n f g (fun t ht => hfg t (mem_iUnion.mpr ⟨n, ht⟩))

def S : Set (Time → ℝ) := {f | (Function.support f).Countable}

theorem meets (A : Set (Time → ℝ)) (hA : MeasurableSet A) (f : Time → ℝ) (hf : f ∈ A) :
    ∃ g ∈ S, g ∈ A := by
  classical
  obtain ⟨D, hD, h⟩ := dep_of_meas A hA
  refine ⟨fun t => if t ∈ D then f t else 0, hD.mono ?_, (h _ f (fun t ht => by simp [ht])).mpr hf⟩
  intro t ht
  by_contra hn
  exact ht (by simp [hn])

noncomputable def ν : Measure ℝ := (1/2 : ENNReal) • (Measure.dirac (1:ℝ) + Measure.dirac (-1))

instance : IsProbabilityMeasure ν := ⟨by
  simp only [ν, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, ← mul_assoc]; norm_num [ENNReal.inv_mul_cancel]⟩

theorem nu_int (g : ℝ → ℝ) : Integrable g ν ∧ ∫ x, g x ∂ν = (g 1 + g (-1)) / 2 := by
  refine ⟨?_, ?_⟩
  · unfold ν
    refine Integrable.smul_measure ?_ (by simp)
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  · unfold ν
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [integral_dirac]
    ring

noncomputable def μ : Measure (Time → ℝ) := Measure.infinitePi (fun _ : Time => ν)

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

theorem car : (Subtype.instMeasurableSpace : MeasurableSpace S) ≤
    (OuterMeasure.comap Subtype.val μ.toOuterMeasure).caratheodory := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := hB
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro T
  simp only [OuterMeasure.comap_apply, Measure.coe_toOuterMeasure]
  rw [image_inter_preimage, image_sdiff_preimage, measure_inter_add_sdiff _ hA]

noncomputable def Q : Measure S := (OuterMeasure.comap Subtype.val μ.toOuterMeasure).toMeasure car

theorem Q_map : Q.map Subtype.val = μ := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA, Q, toMeasure_apply _ _ (measurable_subtype_coe hA),
    OuterMeasure.comap_apply, Measure.coe_toOuterMeasure, image_preimage_eq_inter_range,
    Subtype.range_coe]
  apply le_antisymm (measure_mono inter_subset_left)
  rw [← measure_toMeasurable (A ∩ S)]
  apply measure_mono
  intro f hf
  by_contra hn
  obtain ⟨g, hgS, hg⟩ := meets (A \ toMeasurable μ (A ∩ S))
    (hA.diff (measurableSet_toMeasurable _ _)) f ⟨hf, hn⟩
  exact hg.2 (subset_toMeasurable _ _ ⟨hg.1, hgS⟩)

instance : IsProbabilityMeasure Q := by
  constructor
  have := Measure.map_apply measurable_subtype_coe MeasurableSet.univ (μ := Q)
  rw [Q_map, preimage_univ] at this
  rw [← this]; exact measure_univ

theorem Q_eval (t : Time) : Q.map (fun ω : S => ω.val t) = ν := by
  have : (fun ω : S => ω.val t) = (fun f : Time → ℝ => f t) ∘ Subtype.val := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply t) measurable_subtype_coe, Q_map, μ,
    Measure.infinitePi_map_eval]

theorem Q_int (t : Time) (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable (fun ω : S => g (ω.val t)) Q ∧ ∫ ω, g (ω.val t) ∂Q = (g 1 + g (-1)) / 2 := by
  have hm : Measurable (fun ω : S => ω.val t) := (measurable_pi_apply t).comp measurable_subtype_coe
  have h1 := (integrable_map_measure (μ := Q) hg.aestronglyMeasurable hm.aemeasurable).mp
  rw [Q_eval] at h1
  refine ⟨h1 (nu_int g).1, ?_⟩
  have h2 := integral_map hm.aemeasurable (f := g) (μ := Q) hg.aestronglyMeasurable
  rw [Q_eval] at h2
  rw [← h2, (nu_int g).2]

theorem path_zero (ω : S) : ω.val =ᵐ[(volume : Measure Time)] 0 := by
  have hc : (Function.support ω.val).Countable := ω.2
  have h0 : (volume : Measure Time) (⋃ t ∈ Function.support ω.val, {t}) = 0 := by
    rw [measure_biUnion_null_iff hc]
    intro t _
    rw [← volume_image_subtype_coe measurableSet_Icc, image_singleton, Real.volume_singleton]
  rw [biUnion_of_singleton] at h0
  rw [Filter.EventuallyEq, ae_iff]
  simpa [Function.support] using h0
end MO297498H

open MeasureTheory ProbabilityTheory MO297498H in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297498.main) := by
  intro h
  have hm : ∀ t : Time, Measurable (fun ω : S => ω.val t) :=
    fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  refine h S _ Q inferInstance (fun ω t => ω.val t) (fun ω t => ω.val t)
    measurable_subtype_coe measurable_subtype_coe ?_ ?_ rfl ?_ ?_
  · intro t
    have h1 := Q_int t id measurable_id
    have h2 := Q_int t (fun x => x ^ 2) (by fun_prop)
    refine ⟨h1.1, h2.1, ?_, ?_⟩
    · rw [show (fun ω : S => ω.val t) = (fun ω : S => id (ω.val t)) from rfl, h1.2]; norm_num
    · rw [h2.2]; norm_num
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    simp_rw [Q_eval]
    exact Q_map
  · intro ω
    have hz := path_zero ω
    exact ⟨(measurable_const : Measurable (fun _ : Time => (0:ℝ))).nullMeasurable.congr hz.symm,
      (integrable_zero _ _ _).congr hz.symm⟩
  · have : (fun ω : S => ∫ t, ω.val t ∂(volume : Measure Time)) = fun _ => 0 := by
      funext ω
      rw [integral_congr_ae (path_zero ω)]
      simp
    rw [this]; exact measurable_const
