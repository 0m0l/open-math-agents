import OMAStatements.S_mo_289903
import Mathlib

open CategoryTheory Limits HomotopicalAlgebra Opposite OMA.S_mo_289903

private def idOperad : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute n k hn hk := by
    subst hn
    simp [hk]

private lemma idOperad_isIdentity : IsIdentityOperad idOperad :=
  fun _ => Iff.rfl

private lemma not_reedyCofibrant_bar_true :
    ¬ ReedyCofibrant idOperad_isIdentity (bar idOperad_isIdentity True) := by
  let _ := algebraColimits idOperad_isIdentity
  intro hRC
  have h0 : (algebraCof idOperad_isIdentity).cofibrations
      (latchingMap (bar idOperad_isIdentity True) 0) := hRC 0
  have hiso : IsIso ((algebraEquivalence idOperad_isIdentity).functor.map
      (latchingMap (bar idOperad_isIdentity True) 0)) := h0
  let bot : Algebra idOperad := (algebraEquivalence idOperad_isIdentity).inverse.obj False
  let c : Cocone (latchingForget 0 ⋙ bar idOperad_isIdentity True) :=
    { pt := bot
      ι :=
        { app := fun x => False.elim (Nat.not_lt_zero _ x.prop.2)
          naturality := fun x => False.elim (Nat.not_lt_zero _ x.prop.2) } }
  let toBot : colimit (latchingForget 0 ⋙ bar idOperad_isIdentity True) ⟶ bot :=
    colimit.desc _ c
  let f : ((algebraEquivalence idOperad_isIdentity).functor.obj
      ((bar idOperad_isIdentity True).obj (op (SimplexCategory.mk 0)))) ⟶
      ((algebraEquivalence idOperad_isIdentity).functor.obj bot) :=
    inv ((algebraEquivalence idOperad_isIdentity).functor.map
      (latchingMap (bar idOperad_isIdentity True) 0)) ≫
      (algebraEquivalence idOperad_isIdentity).functor.map toBot
  exact f.le trivial

theorem OMA.solution : type_of% @OMA.S_mo_289903.main := by
  let propModel : ModelCategory Prop :=
    { categoryWithFibrations := fib
      categoryWithCofibrations := cof
      categoryWithWeakEquivalences := weq
      cm1a := inferInstance
      cm1b := inferInstance
      cm2 :=
        { comp_mem := fun _ _ _ _ => trivial
          of_postcomp := fun _ _ _ _ => trivial
          of_precomp := fun _ _ _ _ => trivial }
      cm3a := ⟨fun _ _ => trivial⟩
      cm3b := ⟨fun _ _ => trivial⟩
      cm3c := MorphismProperty.IsStableUnderRetracts.isomorphisms
      cm4a := by
        intro A B X Y i p hi _ _
        have : IsIso i := hi.mem
        infer_instance
      cm4b := by
        intro A B X Y i p hi _ _
        have : IsIso i := hi.mem
        infer_instance
      cm5a := ⟨fun {X Y} f =>
        ⟨⟨X, 𝟙 X, f, Category.id_comp f,
          ⟨MorphismProperty.isomorphisms.infer_property (𝟙 X), trivial⟩, trivial⟩⟩⟩
      cm5b := ⟨fun {X Y} f =>
        ⟨⟨X, 𝟙 X, f, Category.id_comp f,
          MorphismProperty.isomorphisms.infer_property (𝟙 X), ⟨trivial, trivial⟩⟩⟩⟩ }
  let _ : ModelCategory Prop := propModel
  let _ : CategoryWithCofibrations (Algebra idOperad) := algebraCof idOperad_isIdentity
  let _ : CategoryWithFibrations (Algebra idOperad) := algebraFib idOperad_isIdentity
  let _ : CategoryWithWeakEquivalences (Algebra idOperad) := algebraWeq idOperad_isIdentity
  let algModel : ModelCategory (Algebra idOperad) :=
    ModelCategory.transport (algebraEquivalence idOperad_isIdentity) rfl rfl rfl
  exact ⟨propModel, idOperad, idOperad_isIdentity, algModel,
    rfl, rfl, rfl, rfl, rfl, rfl, not_reedyCofibrant_bar_true⟩
