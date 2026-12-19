import Mathlib

namespace OMA.S_mo_473289

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

abbrev SpaceFunctor := Scheme.{u}ᵒᵖ ⥤ Type u

-- Every base change of this chart to a scheme is represented by a scheme.
def Chart {A : Scheme.{u}} {F : SpaceFunctor.{u}} (a : yoneda.obj A ⟶ F)
    (cover : Bool) : Prop :=
  ∀ (T : Scheme.{u}) (t : yoneda.obj T ⟶ F), ∃ (P : Scheme.{u}) (p : P ⟶ T) (q : P ⟶ A),
    IsPullback (yoneda.map p) (yoneda.map q) t a ∧ Etale p ∧ (cover = true → Surjective p)

def IsSpace (F : SpaceFunctor.{u}) : Prop :=
  Presheaf.IsSheaf Scheme.etaleTopology F ∧
  (∀ (A B : Scheme.{u}) (a : yoneda.obj A ⟶ F) (b : yoneda.obj B ⟶ F),
    ∃ (P : Scheme.{u}) (p : P ⟶ A) (q : P ⟶ B),
      IsPullback (yoneda.map p) (yoneda.map q) a b) ∧
  ∃ (A : Scheme.{u}) (a : yoneda.obj A ⟶ F), Chart a true

def IsEtale {U X : SpaceFunctor.{u}} (f : U ⟶ X) : Prop :=
  ∃ (A : Scheme.{u}) (a : yoneda.obj A ⟶ U), Chart a true ∧ Chart (a ≫ f) false

structure GmSpace (S : Scheme.{u}) where
  F : SpaceFunctor.{u}
  space : IsSpace F
  base : F ⟶ yoneda.obj S
  act : ∀ {T : Scheme.{u}}, Γ(T, ⊤)ˣ → F.obj (op T) → F.obj (op T)
  overBase : ∀ {T : Scheme.{u}} (g : Γ(T, ⊤)ˣ) (x : F.obj (op T)),
    base.app (op T) (act g x) = base.app (op T) x
  unit : ∀ {T : Scheme.{u}} (x : F.obj (op T)), act 1 x = x
  mul : ∀ {T : Scheme.{u}} (g h : Γ(T, ⊤)ˣ) (x : F.obj (op T)),
    act (g * h) x = act g (act h x)
  natural : ∀ {T V : Scheme.{u}} (i : V ⟶ T) (g : Γ(T, ⊤)ˣ) (x : F.obj (op T)),
    F.map i.op (act g x) = act (Units.map i.appTop.hom.toMonoidHom g) (F.map i.op x)

def Fixed {S T : Scheme.{u}} (X : GmSpace S) (x : X.F.obj (op T)) : Prop :=
  ∀ (V : Scheme.{u}) (i : V ⟶ T) (g : Γ(V, ⊤)ˣ),
    X.act g (X.F.map i.op x) = X.F.map i.op x

theorem main : ∀ (S : Scheme.{u}) (U X : GmSpace S) (f : U.F ⟶ X.F),
    f ≫ X.base = U.base → IsEtale f →
    (∀ (T : Scheme.{u}) (g : Γ(T, ⊤)ˣ) (x : U.F.obj (op T)),
      f.app (op T) (U.act g x) = X.act g (f.app (op T) x)) →
    ∀ (T : Scheme.{u}) (x : U.F.obj (op T)),
      Fixed U x ↔ Fixed X (f.app (op T) x) := by sorry

end OMA.S_mo_473289
