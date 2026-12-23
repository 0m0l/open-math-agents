import OMAStatements.S_mo_392545
open OMA.S_mo_392545
-- J t r = shear(-x) std shear(x) with x = t f'(r), written out inline; matrix identities by simp and grind.
theorem OMA.solution : type_of% @OMA.S_mo_392545.main := by
  intro _ _ f _
  refine ⟨fun t r => let x := t * deriv f r; !![-x, -1; 1+x^2, x], fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop, fun r _ => ⟨?_, fun t => ⟨?_, fun v hv => ?_, ?_⟩⟩⟩ <;> try (simp [shear, std, Matrix.one_fin_two] <;> grind)
  by_cases h : v 0 = 0 <;> simp_all [area, Matrix.mulVec, dotProduct, funext_iff, Fin.forall_fin_two] <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (t * deriv f r * v 0 + v 1)]
