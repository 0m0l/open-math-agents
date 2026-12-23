import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2
import Mathlib

-- Credit: @sunidhiashtekar
open scoped Matrix

namespace CaccettaEquilibrium

/-- A zero row contradicts the corresponding diagonal entry of a right inverse. -/
private theorem positiveRowSum {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (rightInv : A * B = 1)
    (nonneg : ∀ i j, 0 ≤ A i j) (i : I) :
    0 < (A *ᵥ (fun _ => (1 : ℝ))) i := by
  change 0 < ∑ j, A i j * 1
  simp only [mul_one]
  apply (Finset.sum_pos_iff_of_nonneg (fun j _ => nonneg i j)).mpr
  by_contra! noPos
  have zeroRow (j : I) : A i j = 0 :=
    le_antisymm (noPos j (Finset.mem_univ j)) (nonneg i j)
  have diag := congrArg (fun M : Matrix I I ℝ => M i i) rightInv
  simpa [Matrix.mul_apply, zeroRow] using diag

theorem equilibrium {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (unit : IsUnit M) (nn : ∀ i j, 0 ≤ M⁻¹ i j) :
    ∃ x y : I → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      M *ᵥ x = (fun _ => 1) ∧ M.transpose *ᵥ y = (fun _ => 1) := by
  have hdet := M.isUnit_iff_isUnit_det.mp unit
  have left := M.nonsing_inv_mul hdet
  have right := M.mul_nonsing_inv hdet
  have tleft : M⁻¹.transpose * M.transpose = 1 := by
    rw [← Matrix.transpose_mul, right, Matrix.transpose_one]
  have tright : M.transpose * M⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, left, Matrix.transpose_one]
  refine ⟨M⁻¹ *ᵥ (fun _ => 1), M⁻¹.transpose *ᵥ (fun _ => 1),
    positiveRowSum _ _ left nn, positiveRowSum _ _ tleft (fun i j => nn j i), ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, right, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, tright, Matrix.one_mulVec]

end CaccettaEquilibrium

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H2 := by
  intro I _ _ _ M unit nn
  exact CaccettaEquilibrium.equilibrium M unit nn
