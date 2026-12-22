import OMAStatements.S_mo_452689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  let T := J.adjoint.comp J
  let L := -J.adjoint
  have ht (φ ψ : H) : inner ℝ (T φ) ψ = inner ℝ (J φ) (J ψ) :=
    J.adjoint_inner_left ψ (J φ)
  have hl (e : E) (ψ : H) : inner ℝ (L e) ψ = -inner ℝ e (J ψ) := by
    simp only [L, ContinuousLinearMap.neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨T, L, hJ.continuous_comp J.adjoint.continuous, ht, hl, ?_⟩
  intro h φ hφ
  apply ext_inner_right ℝ
  intro ψ
  rw [inner_add_left, ht, hl, hφ ψ, inner_sub_left, sub_eq_add_neg]
