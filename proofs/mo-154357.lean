import OMAStatements.S_mo_154357

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_154357

theorem OMA.solution : type_of% @OMA.S_mo_154357.main := by
  constructor
  · intro X Y f y S A _ _ _ _ _ _ _ _ p
    let k := (Y.residueField y : Type)
    constructor
    · have : Algebra.IsAlgebraic k A := IsAlgClosure.isAlgebraic
      have : Algebra.IsAlgebraic S A := Algebra.IsAlgebraic.tower_top (K := k) S
      have : IsSepClosed S := IsSepClosure.sep_closed (k := k)
      exact Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
    · refine ⟨pullbackLeftPullbackSndIso p
          (sp k S) (sp S A) ≪≫ pullback.congrHom rfl ?_⟩
      dsimp only [sp]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k S A]
  · intro S A _ _ _ _ _ hnot ⟨e⟩
    have : IsAlgClosed A := IsAlgClosure.isAlgClosed S
    let isoR :=
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫
        Scheme.Γ.mapIso e.op ≪≫
        Scheme.ΓSpecIso (CommRingCat.of S)
    exact hnot (IsAlgClosed.of_ringEquiv A S isoR.commRingCatIsoToRingEquiv)
