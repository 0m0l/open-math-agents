import OMAStatements.S_mo_371748
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_371748.main := by
  refine ⟨fun k G V _ _ _ _ => ⟨MonoidAlgebra.lift k (V →ₗ[k] V) G⟩, ?_⟩
  intro k G V W _ _ _ _ _ _ ρV ρW f
  constructor
  · intro h a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.lift_of]
      exact h g
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
    | smul r a ha =>
      rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ha]
  · intro h g
    have := h (MonoidAlgebra.of k G g)
    simpa only [MonoidAlgebra.lift_of] using this
