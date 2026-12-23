import OMAStatements.S_mo_321002
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  have : FiniteDimensional K L := Module.Finite.trans E L
  refine ⟨⟨(Units.map ((Algebra.norm K : L →* K))).range, ?_⟩, ?_⟩
  · intro k
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Units.ext hx⟩
  · intro x
    refine ⟨Units.map ((Algebra.norm E : L →* E)) x, ?_⟩
    simp only [Units.coe_map]
    exact Algebra.norm_norm (R := K) (S := E) (a := (x : L))
