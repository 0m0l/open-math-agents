import OMAStatements.S_mo_258879
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_258879

theorem OMA.solution : type_of% @OMA.S_mo_258879.main := by
  intro m
  constructor
  · intro l hl
    have inj : Set.InjOn (node (m := m)) (Finset.univ : Finset (Fin (m+1))) := by
      intro i _ j _ h
      simp only [node,neg_inj,add_left_inj,Nat.cast_inj] at h
      exact Fin.ext h
    have low : (X^l : ℝ[X]).degree < (Finset.univ : Finset (Fin (m+1))).card := by
      rw [degree_X_pow,Finset.card_univ,Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hl
    have h := congrArg (eval (1:ℝ)) (Lagrange.eq_interpolate inj low)
    rw [Lagrange.interpolate_apply,eval_finsetSum] at h
    simp only [eval_pow,eval_X,one_pow,eval_mul,eval_C] at h
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (coeff i) (node i ^ l))).trans h.symm
  · intro X Y H W Z _ _ _ _ _ _ _ _ _ _ J P R D jet pos bound ι _ A C U L parts K
    have kn : 0 ≤ K := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pos i)
    have cost (u) : ‖P u‖ ≤ K*‖u‖ := by
      rw [← J.norm_map,jet]
      apply (norm_sum_le _ _).trans
      unfold K
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound i u) (abs_nonneg _)
    let T := P.mkContinuous K cost
    let E := U + ∑ i, (C i).comp (T.comp (A i))
    refine ⟨cost,E,?_,?_⟩
    · intro x
      simp only [E,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.comp_apply,map_add,map_sum]
      exact parts x
    · apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply ((C i).opNorm_comp_le _).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right
        (P.mkContinuous_norm_le kn cost) (norm_nonneg _))
