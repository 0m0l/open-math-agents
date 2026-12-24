import OMAStatements.S_mo_215710
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_215710

theorem OMA.solution : type_of% @OMA.S_mo_215710.main := by
  intro N H _ _ u hu
  have hnorm_pos : ∀ i : Fin N, 0 < ‖u i‖ := fun i => norm_pos_iff.mpr (hu i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold pearsonCorr
    rw [real_inner_comm, mul_comm ‖u i‖ ‖u j‖]
  · intro i
    unfold pearsonCorr
    rw [real_inner_self_eq_norm_sq, sq]
    exact div_self (mul_pos (hnorm_pos i) (hnorm_pos i)).ne'
  · intro i j
    unfold pearsonCorr
    have hden : 0 < ‖u i‖ * ‖u j‖ := mul_pos (hnorm_pos i) (hnorm_pos j)
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    exact abs_real_inner_le_norm (u i) (u j)
  · intro v
    let w : Fin N → H := fun i => (‖u i‖⁻¹ : ℝ) • u i
    have hgram : ∀ i j : Fin N, pearsonCorr u i j = inner ℝ (w i) (w j) := by
      intro i j
      unfold pearsonCorr
      simp only [w, inner_smul_left, inner_smul_right, conj_trivial]
      rw [div_eq_mul_inv, mul_inv]
      ring
    have hsum :
        ∑ i : Fin N, ∑ j : Fin N, v i * pearsonCorr u i j * v j =
          inner ℝ (∑ i : Fin N, v i • w i) (∑ j : Fin N, v j • w j) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgram i j]
      simp only [inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hsum, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
