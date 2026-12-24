import OMAStatements.S_mo_368759

open OMA.S_mo_368759

theorem OMA.solution : type_of% @OMA.S_mo_368759.main := by
  intro I _ L
  classical
  let e (i : I) : I → ℤ := fun j => if i = j then 1 else 0
  refine ⟨fun i => L (e i), ?_, ?_⟩
  · intro x
    have hx : (∑ i, x i • e i) = x := by
      funext j
      simp [Finset.sum_apply, e, Pi.smul_apply, smul_eq_mul, mul_ite]
    calc
      L x = L (∑ i, x i • e i) := congrArg L hx.symm
      _ = ∑ i, x i * L (e i) := by simp only [map_sum, map_smul, smul_eq_mul]
  · intro w hw
    funext i
    simpa [e, ite_mul] using (hw (e i)).symm
