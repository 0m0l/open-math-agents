import OMAStatements.S_mo_496416
import Mathlib

/-!
In `Over A` there is no morphism from `𝟙 A` to `0 : A ⟶ A`: such a morphism `f` satisfies
`f.left ≫ 0 = 𝟙 A`, i.e. `0 = 𝟙 A`. A preadditive structure would provide the zero morphism between
these two objects, and an equivalence with a preadditive category would provide the preimage of a
zero morphism.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_496416.main := by
  intro C _ _ A hA
  have key : (Over.mk (𝟙 A) ⟶ Over.mk (0 : A ⟶ A)) → False := by
    intro f
    have h : f.left ≫ (0 : A ⟶ A) = 𝟙 A := Over.w f
    rw [comp_zero] at h
    exact hA h.symm
  refine ⟨?_, ?_⟩
  · rintro ⟨_⟩
    exact key 0
  · rintro D _ _ ⟨e⟩
    exact key (e.functor.preimage 0)
