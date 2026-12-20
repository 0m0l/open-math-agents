import OMAStatements.S_mo_510404

/- Crux. Test the Kan property on the diagram of powers of each t by
the weight. This computes precomposition by L on every representable.
It avoids any calculation of mapping spaces inside a weighted colimit. -/
open CategoryTheory SSet OMA.S_mo_510404

theorem OMA.solution : type_of% @OMA.S_mo_510404.main := by
  intro A B I P T _ _ _ _ _ h g F W power X Y L D R C kan onB onA change natB natA leg
  have square (t : hoFunctor.obj T) (e : Y ⟶ t) :
      onA t (L ≫ e) = R.map (onB t e) := by
    have hb := natB Y t e (𝟙 Y)
    rw [Category.id_comp] at hb
    rw [natA, leg, hb, R.map_comp]
  have iso : IsIso L := by
    apply isIso_of_coyoneda_map_bijective
    intro t
    have eq : (fun e : Y ⟶ t => L ≫ e) =
        (onA t).symm ∘ (fun e : D ⟶ C t => R.map e) ∘ (onB t) := by
      funext e
      exact (onA t).apply_eq_iff_eq.mp (by simpa using square t e)
    rw [eq]
    exact (onA t).symm.bijective.comp ((kan (C t)).comp (onB t).bijective)
  refine ⟨iso, ?_⟩
  intro M Z _ S
  let U := restrict (M.rep (inv L)) Z
  let η : 𝟭 _ ≅ S ⋙ U :=
    (M.unit Y Z).symm ≪≫
      (eqToIso (by rw [IsIso.inv_hom_id] :
        restrict (M.rep (𝟙 Y)) Z = restrict (M.rep (inv L ≫ L)) Z)) ≪≫
      M.comp (inv L) L Z
  let ε : U ⋙ S ≅ 𝟭 _ :=
    (M.comp L (inv L) Z).symm ≪≫
      (eqToIso (by rw [IsIso.hom_inv_id] :
        restrict (M.rep (L ≫ inv L)) Z = restrict (M.rep (𝟙 X)) Z)) ≪≫ M.unit X Z
  let e := CategoryTheory.Equivalence.mk S U η ε
  exact ⟨e.isEquivalence_functor, fun K H =>
    (e.fullyFaithfulFunctor.homEquiv (X := K) (Y := H)).bijective⟩
