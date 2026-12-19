import OMAStatements.S_mo_293687
import Mathlib

open MeasureTheory Set OMA.S_mo_293687 in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_293687.main := by
  intro X Y _ _ _ _ _ _ R A hRA
  refine ⟨‖A‖₊ + 1, by positivity, ?_⟩
  intro T r s hT hr hs
  let E : (Fin (r + 1) → ℝ → X) →ₗ[ℝ] (Fin (r + 1) → ℝ → Y) :=
    { toFun := fun u j t => A (u j t)
      map_add' := fun u v => by ext j t; simp
      map_smul' := fun c u => by ext j t; simp }
  refine ⟨E, fun u j t => rfl, ?_⟩
  intro u hu
  have hle : ∀ v : X, ‖A v‖ₑ ≤ ((‖A‖₊ + 1 : ℝ≥0) : ℝ≥0∞) * ‖v‖ₑ := by
    intro v
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc ‖A v‖₊ ≤ ‖A‖₊ * ‖v‖₊ := A.le_opNNNorm v
      _ ≤ (‖A‖₊ + 1) * ‖v‖₊ := by gcongr; exact le_self_add
  refine ⟨⟨fun j => A.comp_memLp' (hu.1 j), ?_⟩, ?_, ?_⟩
  · intro j φ hφ hφc hφs
    obtain ⟨h1, h2, h3⟩ := hu.2 j φ hφ hφc hφs
    have e1 : (fun t => deriv φ t • E u j.castSucc t) =
        fun t => A (deriv φ t • u j.castSucc t) := by
      ext t; simp [E]
    have e2 : (fun t => φ t • E u j.succ t) = fun t => A (φ t • u j.succ t) := by
      ext t; simp [E]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; exact A.integrable_comp h1
    · rw [e2]; exact A.integrable_comp h2
    · rw [e1, e2, A.integral_comp_comm h1, A.integral_comp_comm h2, h3, map_neg]
  · exact Filter.Eventually.of_forall fun t j => hRA (u j t)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (Filter.Eventually.of_forall fun t => hle (u j t)) _
