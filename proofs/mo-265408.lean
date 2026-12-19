import OMAStatements.S_mo_265408

open OMA.S_mo_265408

theorem OMA.solution : type_of% @OMA.S_mo_265408.main := by
  intro R A I _ _ _ L
  let lifted : LieAlgebroid (I → R) (I → A) :=
    { bracket := fun X Y t => L.bracket (X t) (Y t)
      anchor := fun X f t => L.anchor (X t) (f t)
      bracket_add_left := fun X Y Z => funext fun t => L.bracket_add_left (X t) (Y t) (Z t)
      bracket_add_right := fun X Y Z => funext fun t => L.bracket_add_right (X t) (Y t) (Z t)
      bracket_self := fun X => funext fun t => L.bracket_self (X t)
      jacobi := fun X Y Z => funext fun t => L.jacobi (X t) (Y t) (Z t)
      anchor_add_left := fun X Y f => funext fun t => L.anchor_add_left (X t) (Y t) (f t)
      anchor_smul_left := fun f g X => funext fun t => L.anchor_smul_left (f t) (g t) (X t)
      anchor_add_right := fun X f g => funext fun t => L.anchor_add_right (X t) (f t) (g t)
      anchor_mul_right := fun X f g => funext fun t => L.anchor_mul_right (X t) (f t) (g t)
      leibniz := fun X Y f => funext fun t => L.leibniz (X t) (Y t) (f t)
      anchor_bracket := fun X Y f => funext fun t => L.anchor_bracket (X t) (Y t) (f t) }
  exact ⟨lifted, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
