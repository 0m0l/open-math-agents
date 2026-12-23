import OMAStatements.S_mo_308840

open OMA.S_mo_308840

theorem eval_normPolynomial {n r : ℕ} (p : ℕ) (hp : Even p)
    (L : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (c : Fin r → ℝ) :
    MvPolynomial.eval c (normPolynomial p L) = normPower p (L c) := by
  unfold normPolynomial normPower
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, Matrix.toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec, hp.pow_abs]

theorem OMA.solution : type_of% @OMA.S_mo_308840.main := by
  intro n r s p X Y bX bY _ hp
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨bX.equivFun.symm.trans (U.trans bY.equivFun), ?_⟩
    apply MvPolynomial.funext
    intro c
    rw [eval_normPolynomial p hp, eval_normPolynomial p hp]
    have e : bY.equivFun.symm (bY.equivFun (U (bX.equivFun.symm c))) = U (bX.equivFun.symm c) :=
      bY.equivFun.symm_apply_apply _
    change normPower p (bX.equivFun.symm c : X).val =
      normPower p (bY.equivFun.symm (bY.equivFun (U (bX.equivFun.symm c)))).val
    rw [e]
    exact hU _
  · rintro ⟨S, hS⟩
    refine ⟨bX.equivFun.trans (S.trans bY.equivFun.symm), fun x => ?_⟩
    have h := congrArg (MvPolynomial.eval (bX.equivFun x)) hS
    rw [eval_normPolynomial p hp, eval_normPolynomial p hp] at h
    simpa using h
