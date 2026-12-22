import OMAStatements.S_mo_349745
import Mathlib

open CategoryTheory OMA.S_mo_349745

universe u

theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨?_, ?_⟩
  · let i : V ⥤q CategoryTheory.Quotient r :=
      Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor
    have hi : Paths.lift i = CategoryTheory.Quotient.functor r :=
      (Paths.lift_unique i (CategoryTheory.Quotient.functor r) rfl).symm
    refine ⟨CategoryTheory.Quotient r, inferInstance, i, ?_, ?_⟩
    · intro x y a b hab
      rw [hi]
      exact CategoryTheory.Quotient.sound r hab
    · intro D _ p hp
      refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) hp, ?_, ?_⟩
      · change Paths.of V ⋙q (CategoryTheory.Quotient.functor r ⋙
          CategoryTheory.Quotient.lift r (Paths.lift p) hp).toPrefunctor = p
        exact Paths.lift_spec p
      · intro G hG
        apply CategoryTheory.Quotient.lift_unique
        exact Paths.lift_unique p _ hG
  · intro C D _ _ i j hi hj
    obtain ⟨F, hF, -⟩ := hi.2 D j hj.1
    obtain ⟨G, hG, -⟩ := hj.2 C i hi.1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · obtain ⟨K, -, hK⟩ := hi.2 C i hi.1
      have e1 := hK (F ⋙ G) (by
        change (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor = i
        rw [hF, hG])
      have e2 := hK (𝟭 C) rfl
      exact e1.trans e2.symm
    · obtain ⟨K, -, hK⟩ := hj.2 D j hj.1
      have e1 := hK (G ⋙ F) (by
        change (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor = j
        rw [hG, hF])
      have e2 := hK (𝟭 D) rfl
      exact e1.trans e2.symm
