import OMAStatements.S_mo_70186

open OMA.S_mo_70186

theorem OMA.solution : type_of% @OMA.S_mo_70186.main := by
  intro R _
  have characterize (M : Type) [CommMonoid M] (α : M →* R) :
      Subsingleton (Characteristic α) ↔ ∀ m : M, IsUnit (α m) := by
    constructor
    · intro h m
      have eq : (m : Characteristic α) = ((1 : M) : Characteristic α) :=
        h.elim _ _
      obtain ⟨u, v, _, hv, huv⟩ := (charCon α).eq.mp eq
      rw [one_mul] at huv
      apply isUnit_of_mul_isUnit_left (y := α u)
      rwa [← map_mul, huv]
    · intro h
      refine ⟨fun x y => Con.induction_on₂ x y ?_⟩
      intro a b
      exact (charCon α).eq.mpr ⟨b, a, h b, h a, mul_comm a b⟩
  refine ⟨?_, (characterize Rˣ (Units.coeHom R)).mpr (fun u => u.isUnit), characterize⟩
  intro u
  exact ⟨u, rfl, fun v hv => Units.coeHom_injective hv⟩
