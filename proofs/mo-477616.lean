import OMAStatements.S_mo_477616
import Mathlib

/-!
The morphism `d⁻¹ • g` is a retraction of `f`:
`f ≫ (d⁻¹ • g) = d⁻¹ • (f ≫ g) = d⁻¹ • d • 𝟙 X = 𝟙 X`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_477616.main := by
  intro C _ _ _ X Y f g d hd h
  exact IsSplitMono.mk' ⟨d⁻¹ • g, by
    rw [Linear.comp_smul, h, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩
