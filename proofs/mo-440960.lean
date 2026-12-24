import OMAStatements.S_mo_440960
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory
open OMA.S_mo_440960

namespace OMA.P_mo_440960

private lemma integrable_ind {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma condCouplingRect_eq_mul_condExp {X : Type} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    condCouplingRect m μ A B =
      ∫ x, (μ[A.indicator (fun _ => (1 : ℝ)) | m]) x *
        (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ := by
  unfold condCouplingRect
  have h1 : ∫ x in A, (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ =
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x *
        (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h1, ← integral_condExp hm]
  have hint_prod :
      Integrable (fun x => A.indicator (fun _ => (1 : ℝ)) x *
        (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x) μ := by
    have hsm : AEStronglyMeasurable
        (fun x => A.indicator (fun _ => (1 : ℝ)) x *
          (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x) μ :=
      (integrable_ind μ hA).aestronglyMeasurable.mul
        integrable_condExp.aestronglyMeasurable
    refine Integrable.mono'
      (integrable_condExp (m := m) (μ := μ) (f := B.indicator (fun _ => (1 : ℝ)))).norm hsm ?_
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [hx]
  have hpull :
      μ[fun x => A.indicator (fun _ => (1 : ℝ)) x *
          (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x | m] =ᵐ[μ]
        fun x => (μ[A.indicator (fun _ => (1 : ℝ)) | m]) x *
          (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hint_prod
      (integrable_ind μ hA)
  exact integral_congr_ae hpull

end OMA.P_mo_440960

theorem OMA.solution : type_of% @OMA.S_mo_440960.main := by
  intro X m m₀ μ _ hm A B hA hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold condCouplingRect
    have huniv : (Set.univ : Set X).indicator (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
      ext x; simp
    rw [huniv, condExp_const hm]
    simp [Measure.real]
  · unfold condCouplingRect
    rw [setIntegral_univ, integral_condExp hm, integral_indicator hB,
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  · intro hAm
    unfold condCouplingRect
    rw [setIntegral_condExp hm (OMA.P_mo_440960.integrable_ind μ hB) hAm,
      setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  · rw [OMA.P_mo_440960.condCouplingRect_eq_mul_condExp μ hm hA hB,
      OMA.P_mo_440960.condCouplingRect_eq_mul_condExp μ hm hB hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
