import OMAStatements.S_mo_277318

open OMA.S_mo_277318

theorem OMA.solution : type_of% @OMA.S_mo_277318.main := by
  intro V E _ _ _ s t
  have hMatrix : LinearMap.toMatrix' (cob s t) =
      (fun (e : E) (v : V) => (if t e = v then (1 : ℚ) else 0) -
        (if s e = v then 1 else 0)) := by
    ext e v
    simp [cob, Pi.single_apply]
  rw [← hMatrix, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hDim := (LinearMap.range (cob s t)).finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hDim
  rw [← hDim, Nat.add_sub_cancel]
