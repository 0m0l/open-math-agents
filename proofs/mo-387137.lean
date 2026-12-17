import OMAStatements.S_mo_387137

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- A tensor-absorbing initial object gives the off-diagonal homs of a discrete enrichment. -/
theorem OMA.solution : type_of% @OMA.S_mo_387137.main := by
  intro V _ _ _ initialLeft initialRight S
  classical
  let H (x y : S) : V := if x = y then 𝟙_ V else ⊥_ V
  have hom_self (x : S) : H x x = 𝟙_ V := if_pos rfl
  have hom_ne {x y : S} (h : x ≠ y) : H x y = ⊥_ V := if_neg h
  have initialHom {x y : S} (h : x ≠ y) : IsInitial (H x y) := by
    rw [hom_ne h]
    exact initialIsInitial
  have tensorLeft {A : V} (h : IsInitial A) (B : V) : IsInitial (A ⊗ B) :=
    (initialLeft B).ofIso (whiskerRightIso (initialIsInitial.uniqueUpToIso h) B)
  have tensorRight (A : V) {B : V} (h : IsInitial B) : IsInitial (A ⊗ B) :=
    (initialRight A).ofIso (whiskerLeftIso A (initialIsInitial.uniqueUpToIso h))
  have initialPair (x y z : S) (h : ¬ (x = y ∧ y = z)) :
      IsInitial (H x y ⊗ H y z) := by
    by_cases hxy : x = y
    · exact tensorRight _ (initialHom (fun hyz => h ⟨hxy, hyz⟩))
    · exact tensorLeft (initialHom hxy) _
  let ident (x : S) : 𝟙_ V ⟶ H x x := eqToHom (hom_self x).symm
  let compose (x y z : S) : H x y ⊗ H y z ⟶ H x z :=
    if h : x = y ∧ y = z then
      by
        obtain ⟨rfl, rfl⟩ := h
        exact eqToHom (congrArg (fun A => A ⊗ A) (hom_self x)) ≫
          (λ_ (𝟙_ V)).hom ≫ ident x
    else (initialPair x y z h).to _
  have compose_self (x : S) : compose x x x =
      eqToHom (congrArg (fun A => A ⊗ A) (hom_self x)) ≫ (λ_ (𝟙_ V)).hom ≫ ident x := by
    dsimp only [compose]
    rw [dif_pos (And.intro rfl rfl : x = x ∧ x = x)]
  refine ⟨{
    Hom := H
    id := ident
    comp := compose
    id_comp := ?_
    comp_id := ?_
    assoc := ?_ }, hom_self, fun _ _ h => hom_ne h⟩
  · intro x y
    by_cases h : x = y
    · subst y
      simp [compose_self, ident, H]
    · exact (initialHom h).hom_ext _ _
  · intro x y
    by_cases h : x = y
    · subst y
      simp only [compose_self, ident]
      generalize hom_self x = e
      generalize H x x = A at e ⊢
      subst A
      simp [unitors_equal]
    · exact (initialHom h).hom_ext _ _
  · intro w x y z
    by_cases hwx : w = x
    · by_cases hxyz : x = y ∧ y = z
      · obtain ⟨rfl, rfl⟩ := hxyz
        subst w
        simp only [compose_self, ident]
        generalize hom_self x = e
        generalize H x x = A at e ⊢
        subst A
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        monoidal_coherence
      · exact (tensorRight _ (initialPair x y z hxyz)).hom_ext _ _
    · exact (tensorLeft (initialHom hwx) _).hom_ext _ _
