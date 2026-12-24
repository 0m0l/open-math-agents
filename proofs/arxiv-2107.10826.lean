import OMAStatements.S_arxiv_2107_10826
import Mathlib

open Matrix

namespace OMA.P2107

lemma inv_case (n b : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (n + 1)) (Fin b) ℝ) (C : Matrix (Fin b) (Fin (n + 1)) ℝ)
    (D : Matrix (Fin b) (Fin b) ℝ) (hd : D.det ≠ 0) :
    (fromBlocks A B C D).det * D.det ^ n =
      (Matrix.of fun i j =>
        (fromBlocks (Matrix.of fun _ _ : Fin 1 => A i j) (Matrix.of fun _ l => B i l)
          (Matrix.of fun l _ => C l j) D).det).det := by
  let _ := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hd)
  have hx : (Matrix.of fun i j =>
        (fromBlocks (Matrix.of fun _ _ : Fin 1 => A i j) (Matrix.of fun _ l => B i l)
          (Matrix.of fun l _ => C l j) D).det) = D.det • (A - B * ⅟D * C) := by
    ext i j
    rw [Matrix.of_apply, det_fromBlocks₂₂, Matrix.det_fin_one]
    simp [Matrix.mul_apply, Matrix.sub_apply]
  rw [hx, det_fromBlocks₂₂, Matrix.det_smul, Fintype.card_fin]
  ring

end OMA.P2107

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10826.main := by
  intro n b A B C D
  let Dt : ℝ → Matrix (Fin b) (Fin b) ℝ := fun t => Matrix.of fun i j => D i j + if i = j then t else 0
  let g : ℝ → ℝ := fun t => (fromBlocks A B C (Dt t)).det * (Dt t).det ^ n -
      (Matrix.of fun i j =>
        (fromBlocks (Matrix.of fun _ _ : Fin 1 => A i j) (Matrix.of fun _ l => B i l)
          (Matrix.of fun l _ => C l j) (Dt t)).det).det
  have hDt : Continuous Dt := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Dt, Matrix.of_apply]
    split_ifs <;> fun_prop
  have hg : Continuous g := by
    have h1 : ∀ (P : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin 1) (Fin b) ℝ)
        (R : Matrix (Fin b) (Fin 1) ℝ),
        Continuous fun t => (fromBlocks P Q R (Dt t)).det := fun P Q R =>
      (continuous_const.matrix_fromBlocks continuous_const continuous_const hDt).matrix_det
    refine Continuous.sub (Continuous.mul ?_ (hDt.matrix_det.pow n)) ?_
    · exact (continuous_const.matrix_fromBlocks continuous_const continuous_const hDt).matrix_det
    · refine Continuous.matrix_det ?_
      exact continuous_pi fun i => continuous_pi fun j => h1 _ _ _
  have hdet : ∀ t, (Dt t).det = (charpoly (-D)).eval t := by
    intro t
    rw [eval_charpoly]
    congr 1
    ext i j
    simp only [Dt, Matrix.of_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  have hfin : {t : ℝ | (charpoly (-D)).eval t = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot (charpoly_monic (-D)).ne_zero
  have hsub : {t : ℝ | (charpoly (-D)).eval t = 0}ᶜ ⊆ {t | g t = 0} := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
    rw [← hdet] at ht
    simp only [g]
    rw [OMA.P2107.inv_case n b A B C (Dt t) ht, sub_self]
  have hdense : Dense {t : ℝ | g t = 0} :=
    ((hfin.countable).dense_compl ℝ).mono hsub
  have hclosed : IsClosed {t : ℝ | g t = 0} := isClosed_eq hg continuous_const
  have h0 : g 0 = 0 := by
    have : (0 : ℝ) ∈ closure {t : ℝ | g t = 0} := by rw [hdense.closure_eq]; trivial
    rwa [hclosed.closure_eq] at this
  have hD0 : Dt 0 = D := by
    ext i j; simp [Dt]
  simp only [g, hD0] at h0
  linarith
