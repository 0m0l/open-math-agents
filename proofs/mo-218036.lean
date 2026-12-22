import OMAStatements.S_mo_218036
import Mathlib

/-!
Functoriality of group homology: the composite of the maps induced by the inclusion and the
retraction is the map induced by the composite homomorphism, which is the identity of G₁, so it is
the identity. Hence the map induced by the inclusion has a left inverse and is injective.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_218036.main := by
  intro G₁ G₂ _ _ ι ρ h n
  have h1 : OMA.S_mo_218036.rationalMap ι n ≫ OMA.S_mo_218036.rationalMap ρ n = 𝟙 _ := by
    unfold OMA.S_mo_218036.rationalMap
    exact (groupHomology.map_comp (A := Rep.trivial ℚ G₁ ℚ) (B := Rep.trivial ℚ G₂ ℚ)
      (C := Rep.trivial ℚ G₁ ℚ) ι ρ (𝟙 (Rep.trivial ℚ G₁ ℚ)) (𝟙 (Rep.trivial ℚ G₂ ℚ)) n).symm.trans
      ((groupHomology.map_congr h rfl n).trans (groupHomology.map_id n))
  refine ⟨h1, Function.LeftInverse.injective (g := OMA.S_mo_218036.rationalMap ρ n) fun v => ?_⟩
  rw [← CategoryTheory.comp_apply, h1, CategoryTheory.id_apply]
