import OMAStatements.S_mo_472360
import Mathlib

/-!
On complex lines take the identity on Lp and zero at the other endpoint.
At the midpoint the proposed upper bound vanishes even at one.
-/

open OMA.S_mo_472360 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472360.main) := by
  intro h
  let D : InterpolationData (X := ℝ) ℂ ℂ ℂ ℂ ℂ :=
    ⟨ContinuousLinearMap.id ℂ ℂ, 0, 0, 0⟩
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hb := (h D (1 / 2) ht).1 1
  simp [D] at hb
  exact one_pos.not_ge hb
