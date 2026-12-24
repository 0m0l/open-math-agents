import OMAStatements.S_mo_252331

open OMA.S_mo_252331

theorem OMA.solution : type_of% @OMA.S_mo_252331.main := by
  intro K _ _ n
  let Y := young K n
  have hcomp : Y.rangeRestrict.comp Y.range.subtype = (3 : K) • LinearMap.id :=
    LinearMap.ext fun ⟨_, f, hf⟩ => Subtype.ext <| by
      subst hf; change Y (Y f) = (3 : K) • Y f
      funext ⟨i, j, k⟩; simp [Y, young]; ring
  have htrace : LinearMap.trace K _ Y = (3 : K) * Module.finrank K Y.range := by
    change LinearMap.trace K _ (Y.range.subtype.comp Y.rangeRestrict) = _
    rw [LinearMap.trace_comp_comm', hcomp, map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K _) Y] at htrace
  have htr : Matrix.trace (LinearMap.toMatrix (Pi.basisFun K _) (Pi.basisFun K _) Y) = (n : K) ^ 3 - n := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, Y, young, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, Prod.mk.injEq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [show ∀ i j k : Fin n, (j = i ∧ k = j ∧ i = k) ↔ j = i ∧ k = i by grind, ite_and, eq_comm]
    ring
  have ha : 3 * Module.finrank K (young K n).range + n = n ^ 3 := by
    exact_mod_cast (by linear_combination -htrace + htr : (3 * Module.finrank K Y.range + n : K) = n ^ 3)
  cases n with
  | zero => omega
  | succ m =>
    exact (Nat.div_eq_of_eq_mul_left (by decide) (by rw [Nat.add_sub_cancel]; nlinarith only [ha])).symm
