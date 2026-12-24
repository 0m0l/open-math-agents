import OMAStatements.S_arxiv_2301_08459
import Mathlib

open MvPolynomial OMA.S_arxiv_2301_08459

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08459.main := by
  intro h
  let f : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 * X 1 ^ 2
  have pd2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℂ) = 0 := by
    rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  obtain ⟨c, hc⟩ := h 2 4 (by decide) (by decide) f
    (((isHomogeneous_X ℂ 0).pow 2).mul ((isHomogeneous_X ℂ 1).pow 2)) (-12) (by norm_num)
    (by unfold hessianDet; rw [Matrix.det_fin_two, Fin.prod_univ_two]
        simp [f, pderiv_X, pd2, map_neg, map_ofNat]; ring)
  have e11 := congrArg (eval ![1, 1]) hc
  have e10 := congrArg (eval ![1, 0]) hc
  have e01 := congrArg (eval ![0, 1]) hc
  simp [f, Fin.sum_univ_two] at e11 e10 e01
  exact one_ne_zero (α := ℂ) (by linear_combination e11 - e10 - e01)
