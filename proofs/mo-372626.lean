import OMAStatements.S_mo_372626
import Mathlib
open OMA.S_mo_372626 MvPolynomial
private theorem ac (w : Equiv.Perm (Fin 3)) (i : Fin 3) : act w (coord i) = coord (w i) := by
  have h := Equiv.sum_comp w coord
  simp only [Fin.sum_univ_three] at h
  fin_cases i <;> simp [act, coord] at * <;> linear_combination -h

theorem OMA.solution : type_of% @OMA.S_mo_372626.main := by
  intro a b _ _
  refine ⟨∏ i, coord i, fun w => ?_, ?_⟩
  · simp only [map_prod, ac]; exact Equiv.prod_comp w coord
  let f : A →ₐ[ℝ] ℝ := aeval ![1,1]
  let g : A →ₐ[ℝ] ℝ := aeval ![-1,-1]
  have negc (i : Fin 3) : g (coord i) = -f (coord i) := by
    fin_cases i <;> norm_num [f,g,coord]
  have eqB (s : ℝ) (i : Fin 3) : f (B s i) = g (B s i) := by
    have cs : f (C s) = g (C s) := by simp [f,g]
    simp only [B,map_sum,map_pow,map_mul,negc,cs,mul_neg,neg_sq]
  have sub : Algebra.adjoin ℝ ({B (3*a) 0, B (-3*b) 2} : Set A) ≤ AlgHom.equalizer f g := by
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with h | h
    · subst x; exact eqB _ _
    · change x = _ at h; subst x; exact eqB _ _
  intro hin
  have he : f (∏ i, coord i) = g (∏ i, coord i) := sub hin
  rw [Fin.prod_univ_three] at he
  change f (X 0 * X 1 * -(X 0 + X 1)) = g (X 0 * X 1 * -(X 0 + X 1)) at he
  norm_num [f,g] at he
