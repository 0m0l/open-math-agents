import OMAStatements.S_mo_332041
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_332041
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  let a : ℝ := ‖u‖ ^ (p - 2)
  let b : ℝ := ‖v‖ ^ (p - 2)
  change 0 ≤ ⟪a • u - b • v, u - v⟫ ∧
    (⟪a • u - b • v, u - v⟫ = 0 ↔ u = v)
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg u) _
  have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg v) _
  have hexp : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hprod : 0 ≤ (a - b) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg u) h hexp))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg u) h 2))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg v) h hexp))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg v) h 2))
  have hidentity :
      2 * ⟪a • u - b • v, u - v⟫ =
        (a + b) * ‖u - v‖ ^ 2 + (a - b) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq (u - v)]
    simp only [inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  by_cases huv : u = v
  · subst v
    simp
  · have hsum : 0 < a + b := by
      by_cases hu : u = 0
      · have hv : v ≠ 0 := fun hv => huv (hu.trans hv.symm)
        have hbpos : 0 < b := Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) _
        linarith
      · have hapos : 0 < a := Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _
        linarith
    have hdist : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hterm : 0 < (a + b) * ‖u - v‖ ^ 2 := mul_pos hsum (pow_pos hdist 2)
    have hstrict : 0 < ⟪a • u - b • v, u - v⟫ := by linarith
    exact ⟨hstrict.le, ⟨fun hz => (hstrict.ne' hz).elim, fun h => (huv h).elim⟩⟩
