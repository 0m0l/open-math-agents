import OMAStatements.S_mo_301936
import Mathlib

/-- conjugation is an automorphism, trivial on the abelianization -/
theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h θ'
  have hθ' : ∀ x : G, θ' x = h * θ x * h⁻¹ := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hθ', conj_eq_one_iff]
  · constructor
    · intro hi x y hxy
      apply hi
      rw [hθ', hθ', hxy]
    · intro hi x y hxy
      rw [hθ', hθ'] at hxy
      exact hi (mul_left_cancel (mul_right_cancel hxy))
  · apply Abelianization.hom_ext
    ext x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Abelianization.map_of, Abelianization.map_of,
      hθ', map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  · intro K _ ρ x
    rw [hθ', map_mul, map_mul, map_inv]
  · intro g
    ext x
    simp
