import OMAStatements.S_mo_347214

open ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_347214.main := by
  intro n
  let : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Set.Ioi (0 : ℝ))
  let e : {z : ℂ // z ≠ 0} ≃ₜ Circle × Set.Ioi (0 : ℝ) :=
    homeomorphUnitSphereProd ℂ
  let c : {z : ℂ // z ≠ 0} ≃ₕ Circle :=
    (e.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr h)).trans
      (Homeomorph.prodUnique Circle Unit).toHomotopyEquiv
  exact ⟨ContinuousMap.HomotopyEquiv.piCongrRight fun _ => c⟩
