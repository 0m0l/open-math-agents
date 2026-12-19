import OMAStatements.S_mo_289903

namespace OMA.Mo289903

open CategoryTheory Limits HomotopicalAlgebra Opposite OMA.S_mo_289903

private def idOperad : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute _ _ hn hk := by
    subst hn
    simp [hk 0]

private lemma idOperad_isIdentity : IsIdentityOperad idOperad :=
  fun _ => Iff.rfl

private lemma hasLifting_of_iso {A B X Y : Prop} (i : A ⟶ B) (p : X ⟶ Y) [IsIso i] :
    HasLiftingProperty i p :=
  ⟨fun {f _} _ => ⟨⟨inv i ≫ f, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

private lemma latchingIndex_zero_false (x : LatchingIndex 0) : False := by
  have hx := x.prop
  dsimp [properDirect] at hx
  have hlen : (SimplexCategory.mk 0).len = 0 := rfl
  omega

private lemma not_reedyCofibrant_bar :
    ¬ ReedyCofibrant idOperad_isIdentity (bar idOperad_isIdentity True) := by
  intro hReedy
  let _ := algebraColimits idOperad_isIdentity
  have hcof : IsIso ((algebraEquivalence idOperad_isIdentity).functor.map
      (latchingMap (bar idOperad_isIdentity True) 0)) := hReedy 0
  let emptyCocone : Cocone (latchingForget 0 ⋙ bar idOperad_isIdentity True) :=
    { pt := (algebraEquivalence idOperad_isIdentity).inverse.obj False
      ι :=
        { app := fun x => False.elim (latchingIndex_zero_false x)
          naturality := fun x => False.elim (latchingIndex_zero_false x) } }
  let toFalse :
      colimit (latchingForget 0 ⋙ bar idOperad_isIdentity True) ⟶
        (algebraEquivalence idOperad_isIdentity).inverse.obj False :=
    colimit.desc _ emptyCocone
  let hFalse := (algebraEquivalence idOperad_isIdentity).functor.map toFalse
  let hTrue : True ⟶
      (algebraEquivalence idOperad_isIdentity).functor.obj
        (colimit (latchingForget 0 ⋙ bar idOperad_isIdentity True)) :=
    @inv _ _ _ _ _ hcof
  exact leOfHom (hTrue ≫ hFalse) trivial

end OMA.Mo289903

section

open CategoryTheory HomotopicalAlgebra OMA.S_mo_289903 OMA.Mo289903

theorem OMA.solution : type_of% @OMA.S_mo_289903.main := by
  let _ : CategoryWithFibrations Prop := fib
  let _ : CategoryWithCofibrations Prop := cof
  let _ : CategoryWithWeakEquivalences Prop := weq
  let propModel : ModelCategory Prop :=
    { cm2 := by
        change (⊤ : MorphismProperty Prop).HasTwoOutOfThreeProperty
        infer_instance
      cm3a := ⟨fun _ _ => by dsimp [weakEquivalences]; trivial⟩
      cm3b := ⟨fun _ _ => by dsimp [fibrations]; trivial⟩
      cm3c := by
        change (MorphismProperty.isomorphisms Prop).IsStableUnderRetracts
        infer_instance
      cm4a := fun {A B X Y} i p {_ _ _} => by
        have : IsIso i := by
          change cofibrations Prop i
          exact Cofibration.mem
        exact hasLifting_of_iso i p
      cm4b := fun {A B X Y} i p {_ _ _} => by
        have : IsIso i := by
          change cofibrations Prop i
          exact Cofibration.mem
        exact hasLifting_of_iso i p
      cm5a := ⟨fun f => ⟨⟨_, 𝟙 _, f, Category.id_comp f,
        ⟨by change IsIso (𝟙 _); infer_instance, by dsimp [weakEquivalences]; trivial⟩,
        by dsimp [fibrations]; trivial⟩⟩⟩
      cm5b := ⟨fun f => ⟨⟨_, 𝟙 _, f, Category.id_comp f,
        by change IsIso (𝟙 _); infer_instance,
        ⟨by dsimp [fibrations]; trivial, by dsimp [weakEquivalences]; trivial⟩⟩⟩⟩ }
  let algModel : ModelCategory (Algebra idOperad) :=
    let _ : ModelCategory Prop := propModel
    let _ : CategoryWithCofibrations (Algebra idOperad) := algebraCof idOperad_isIdentity
    let _ : CategoryWithFibrations (Algebra idOperad) := algebraFib idOperad_isIdentity
    let _ : CategoryWithWeakEquivalences (Algebra idOperad) := algebraWeq idOperad_isIdentity
    ModelCategory.transport (algebraEquivalence idOperad_isIdentity) rfl rfl rfl
  refine ⟨propModel, idOperad, idOperad_isIdentity,
    algModel, rfl, rfl, rfl, rfl, rfl, rfl, not_reedyCofibrant_bar⟩

end
