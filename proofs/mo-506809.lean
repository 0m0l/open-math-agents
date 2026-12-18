import OMAStatements.S_mo_506809
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_506809.main := by
  intro R _ _ _ _ A B C hAB hBC ⟨E, h1, h2, h3, h4⟩
  let ι : B →ₗ[ℂ] C :=
    { toFun := fun b => ⟨b.1, hBC b.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨E.comp ι, fun a => h1 a, fun a₁ a₂ t => h2 a₁ a₂ (ι t),
    fun t => h3 (ι t), fun t => h4 (ι t)⟩
