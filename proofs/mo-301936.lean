import OMAStatements.S_mo_301936

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change (MulAut.conj h (θ x) = 1) ↔ θ x = 1
    rw [← map_one (MulAut.conj h), (MulAut.conj h).injective.eq_iff, map_one]
  · constructor
    · exact fun hf x y e => hf (congrArg (MulAut.conj h) e)
    · exact fun hf => (MulAut.conj h).injective.comp hf
  · apply Abelianization.hom_ext
    apply MonoidHom.ext
    intro x
    change Abelianization.of (h * θ x * h⁻¹) = Abelianization.of (θ x)
    rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of h), mul_inv_cancel_right]
  · intro K _ ρ x
    change ρ (h * θ x * h⁻¹) = _
    rw [map_mul, map_mul, map_inv]
  · intro g
    apply MonoidHom.ext
    intro x
    change θ (g * x * g⁻¹) = θ g * θ x * (θ g)⁻¹
    rw [map_mul, map_mul, map_inv]
