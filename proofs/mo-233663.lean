import OMAStatements.S_mo_233663

open Polynomial Complex

theorem OMA.solution : type_of% @OMA.S_mo_233663.main := by
  intro n r hr p e
  constructor
  · intro i x
    have hd : p.natDegree < n + 1 := by simp [p]
    have hz : p.eval (r i) = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp only [e, iteratedDeriv_cexp_const_mul, ← mul_assoc]
    rw [← Finset.sum_mul, ← eval_eq_sum_range' hd, hz, zero_mul]
  · let χ : Fin n → Multiplicative ℂ →* ℂ := fun i =>
      { toFun := fun x => e i x.toAdd
        map_one' := by simp [e]
        map_mul' := by intro x y; simp [e, mul_add, Complex.exp_add] }
    have hinj : Function.Injective χ := by
      intro i j h
      have he : e i = e j := by
        funext x
        exact DFunLike.congr_fun h (Multiplicative.ofAdd x)
      apply hr
      have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv 1 f 0) he
      simp only [e, iteratedDeriv_cexp_const_mul] at hd
      simpa using hd
    exact (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ hinj
