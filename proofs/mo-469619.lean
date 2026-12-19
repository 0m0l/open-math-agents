import OMAStatements.S_mo_469619

-- The crux is that for every X : Parity with X.value = 1,
-- (β_ X X).hom ≠ 𝟙 (X ⊗ X).

open CategoryTheory OMA.S_mo_469619
open scoped MonoidalCategory

private theorem parity_self_braiding_ne_id (X : Parity) (hX : X.value = 1) :
    (β_ X X).hom ≠ 𝟙 (X ⊗ X) := by
  intro h
  have hValue := congrArg ParityHom.value h
  change X.value * X.value = 0 at hValue
  rw [hX] at hValue
  exact (by decide : (1 : ZMod 2) * 1 ≠ 0) hValue

theorem OMA.solution : type_of% @OMA.S_mo_469619.main := by
  intro B _ _ _ _ T h
  obtain ⟨_, F, hMonoidal, hEquivalence, hBraiding⟩ := h
  letI : F.Monoidal := hMonoidal
  letI : F.IsEquivalence := hEquivalence
  let X : Parity := ⟨1⟩
  have hDiagonal := hBraiding X X
  simp only [eqToHom_refl, Category.id_comp] at hDiagonal
  have hMap : F.map (β_ X X).hom = 𝟙 _ :=
    (cancel_epi (Functor.LaxMonoidal.μ F X X)).mp
      (hDiagonal.trans (Category.comp_id _).symm)
  apply parity_self_braiding_ne_id X rfl
  apply F.map_injective
  exact hMap.trans (F.map_id (X ⊗ X)).symm
