import OMAStatements.S_mo_219104

open OMA.S_mo_219104

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    let r := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
    change LinearMap.trace k V (r (h * g * h⁻¹)) = LinearMap.trace k V (r g)
    rw [map_mul r, LinearMap.trace_mul_comm, ← map_mul r, ← mul_assoc,
      inv_mul_cancel, one_mul]
  · intro g
    exact LinearMap.trace_prodMap' _ _
  · intro g
    exact LinearMap.trace_tensorProduct' _ _
