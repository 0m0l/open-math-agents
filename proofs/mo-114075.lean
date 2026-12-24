import OMAStatements.S_mo_114075
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_114075.main := by
  intro a b hab f hf
  have hint : IntegrableOn f (Icc a b) := hf.integrableOn_Icc
  refine ⟨fun x => ∫ t in a..x, f t, intervalIntegral.integral_same, ?_, ?_⟩
  · rw [← uIcc_of_le hab.le] at hint ⊢
    exact intervalIntegral.continuousOn_primitive_interval hint
  · intro x hx
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    · exact ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hint.aestronglyMeasurable⟩
    · exact hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
