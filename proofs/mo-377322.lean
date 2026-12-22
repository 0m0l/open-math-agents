import OMAStatements.S_mo_377322

/-!
A bimodule map `f` out of the ring is determined by `f 1`, since `f r = r • f 1`, and `f 1` is
central because `r • f 1 = f r = f 1` acted on by `r` from the right. Conversely for a central
point `m` the map `r ↦ r • m` is left linear, and it is right linear because the two actions
commute and agree on `m`.
-/

-- The inverse is the flipped scalar action (smulAddHom R M).flip m; the binders are auto-introduced.
theorem OMA.solution : type_of% @OMA.S_mo_377322.main :=
  ⟨⟨fun f => ⟨f.1 1, fun r => by rw [← f.2.1 r 1, ← f.2.2 1 r, mul_one, one_mul]⟩,
    fun m => ⟨(smulAddHom _ _).flip m.1, fun a b => mul_smul a b m.1, fun a b => by simp [mul_smul, m.2 b, smul_comm]⟩,
    fun f => Subtype.ext (by ext r; simp [← f.2.1 r 1]),
    fun m => Subtype.ext (one_smul _ m.1)⟩, fun f => rfl⟩
