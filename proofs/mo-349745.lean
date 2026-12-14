import OMAStatements.S_mo_349745
import Mathlib

open CategoryTheory OMA.S_mo_349745 in
theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨⟨CategoryTheory.Quotient r, inferInstance,
    Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor, ?_, ?_⟩, ?_⟩
  · unfold Respects
    intro x y a b hab
    have e : Paths.lift (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor) =
        CategoryTheory.Quotient.functor r :=
      (Paths.lift_unique _ (CategoryTheory.Quotient.functor r) rfl).symm
    rw [e]
    exact CategoryTheory.Quotient.sound r hab
  · intro D _ p hp
    refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) (fun x y f₁ f₂ h => hp x y f₁ f₂ h),
      ?_, ?_⟩
    · show Paths.of V ⋙q (CategoryTheory.Quotient.functor r ⋙
        CategoryTheory.Quotient.lift r (Paths.lift p)
          (fun x y f₁ f₂ h => hp x y f₁ f₂ h)).toPrefunctor = p
      rw [CategoryTheory.Quotient.lift_spec]
      exact Paths.lift_spec p
    · intro F' hF'
      apply CategoryTheory.Quotient.lift_unique
      exact Paths.lift_unique p (CategoryTheory.Quotient.functor r ⋙ F') hF'
  · intro C D _ _ i j hi hj
    obtain ⟨hi1, hi2⟩ := hi
    obtain ⟨hj1, hj2⟩ := hj
    obtain ⟨F, hF, -⟩ := hi2 D j hj1
    obtain ⟨G, hG, -⟩ := hj2 C i hi1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · obtain ⟨U, -, huniq⟩ := hi2 C i hi1
      have h1 : i ⋙q (F ⋙ G).toPrefunctor = i := by
        show (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor = i
        rw [hF, hG]
      have h2 : i ⋙q (𝟭 C).toPrefunctor = i := rfl
      rw [huniq _ h1, huniq _ h2]
    · obtain ⟨U, -, huniq⟩ := hj2 D j hj1
      have h1 : j ⋙q (G ⋙ F).toPrefunctor = j := by
        show (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor = j
        rw [hG, hF]
      have h2 : j ⋙q (𝟭 D).toPrefunctor = j := rfl
      rw [huniq _ h1, huniq _ h2]
