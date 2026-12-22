import OMAStatements.S_mo_487307
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  let _ : MeasurableSpace Bool := ⊥
  let μ : Measure Bool := .dirac false
  have hm (f : Bool → Bool) : Measurable f := fun s hs => by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    exacts [.empty, .univ]
  let T : Bool ≃ᵐ Bool := ⟨Equiv.swap false true, hm _, hm _⟩
  have fp : {b : Bool | T b = b} = ∅ := by ext b; cases b <;> simp [T]
  refine ⟨Bool, ⊥, μ, T, fun h => ?_, fun s hs => ?_, by simp [fp], by simp [fp], Lp.const ∞ μ 1, ?_, fun g => ?_⟩
  · obtain ⟨F, _, hF, hsep⟩ := h.countably_separated.exists_countable_separating
    cases hsep false (by simp) true (by simp) fun s hs => by
      rcases MeasurableSpace.measurableSet_bot_iff.mp (hF s hs) with rfl | rfl <;> simp
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> rfl
  · rw [← norm_ne_zero_iff, Lp.norm_const ∞ μ (1:ℂ) (by simp)]; simp
  · obtain ⟨c, hg⟩ := eq_const_of_measurable_bot (Lp.stronglyMeasurable g).measurable
    exact .of_forall fun b => by
      change (Lp.const ∞ μ 1 : Lp ℂ ∞ μ) b * g b = g (T.symm b) * _
      rw [congr_fun hg b, congr_fun hg (T.symm b), mul_comm]
