import Mathlib.Logic.Equiv.Defs

/-!
# Eilenberg-Watts calculus for monads: restriction, extension of scalars, and coinduction

Source: https://mathoverflow.net/questions/504168/eilenberg-watts-calculus-for-monads

Formalization of the monadic Eilenberg-Watts calculus answering MathOverflow #504168:
1. **Forgetful-Commuting Functors = Monad Morphisms**: For any two monads `A, B` on a
   category `C`, functors `F : C^A → C^B` commuting strictly with the forgetful functors
   to `C` are in canonical bijection with monad morphisms `φ : B → A`, via pullback /
   restriction of scalars `φ*(X, α) = (X, α ∘ φ_X)`.
2. **Extension of Scalars via Reflexive Coequalizers (Linton's Construction)**: For a monad
   morphism `φ : B → A` and a `B`-algebra `(Y, γ)`, if the coequalizer `q : A Y → Q` of
   `A(γ)` and `μ^A_Y ∘ A(φ_Y)` exists in `C` and is preserved by `A` and `A²`, then `Q`
   inherits a canonical `A`-algebra structure left-adjoint to restriction of scalars:
   `AlgHom QA X ≃ AlgHom Y (restrictAlg φ X)`.
3. **Coinduction via Equalizers by Duality (`C^op`)**: Passing to the opposite category `C^op`
   (where monads are comonads), for a comonad morphism `ψ : D → E` on `C` and an `E`-coalgebra
   `(Y, δ)`, the equalizer `e : K → D Y` of `D(δ)` and `D(ψ_Y) ∘ δ^D_Y` (when preserved by
   `D` and `D²`) gives the explicit coinduction right adjoint to corestriction of scalars.
-/

namespace OMA.S_mo_504168

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- The opposite category `C^op`. -/
def SmallCat.op (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id := C.id
  comp g f := C.comp f g
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc h g f := (C.assoc f g h).symm

/-- A monad `T = (T, η, μ)` on `C`. -/
structure MonadOn (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)
  eta : ∀ X, C.Hom X (obj X)
  eta_nat : ∀ {X Y} (f : C.Hom X Y), C.comp (map f) (eta X) = C.comp (eta Y) f
  mu : ∀ X, C.Hom (obj (obj X)) (obj X)
  mu_nat : ∀ {X Y} (f : C.Hom X Y), C.comp (map f) (mu X) = C.comp (mu Y) (map (map f))
  mu_assoc : ∀ X, C.comp (mu X) (mu (obj X)) = C.comp (mu X) (map (mu X))
  mu_eta_left : ∀ X, C.comp (mu X) (eta (obj X)) = C.id (obj X)
  mu_eta_right : ∀ X, C.comp (mu X) (map (eta X)) = C.id (obj X)

/-- A monad morphism `φ : B → A` on `C`. -/
structure MonadHom {C : SmallCat} (B A : MonadOn C) where
  app : ∀ X, C.Hom (B.obj X) (A.obj X)
  nat : ∀ {X Y} (f : C.Hom X Y), C.comp (A.map f) (app X) = C.comp (app Y) (B.map f)
  map_eta : ∀ X, C.comp (app X) (B.eta X) = A.eta X
  map_mu : ∀ X, C.comp (app X) (B.mu X) =
    C.comp (A.mu X) (C.comp (app (A.obj X)) (B.map (app X)))

/-- An Eilenberg-Moore `T`-algebra `(X, α : T X → X)`. -/
structure EMAlg {C : SmallCat} (T : MonadOn C) where
  carrier : C.Obj
  act : C.Hom (T.obj carrier) carrier
  unit : C.comp act (T.eta carrier) = C.id carrier
  assoc : C.comp act (T.mu carrier) = C.comp act (T.map act)

/-- A homomorphism of `T`-algebras. -/
structure AlgHom {C : SmallCat} {T : MonadOn C} (X Y : EMAlg T) where
  val : C.Hom X.carrier Y.carrier
  comm : C.comp val X.act = C.comp Y.act (T.map val)

/-- A functor `C^A → C^B` strictly commuting with the forgetful functors to `C`. -/
structure ForgetfulCommutingFunctor {C : SmallCat} (A B : MonadOn C) where
  onAct : ∀ X : EMAlg A, C.Hom (B.obj X.carrier) X.carrier
  onUnit : ∀ X : EMAlg A, C.comp (onAct X) (B.eta X.carrier) = C.id X.carrier
  onAssoc : ∀ X : EMAlg A,
    C.comp (onAct X) (B.mu X.carrier) = C.comp (onAct X) (B.map (onAct X))
  onHom : ∀ {X Y : EMAlg A} (f : AlgHom X Y),
    C.comp f.val (onAct X) = C.comp (onAct Y) (B.map f.val)

/-- Restriction (pullback) of scalars `φ* : C^A → C^B` along `φ : B → A`. -/
def restrictAlg {C : SmallCat} {B A : MonadOn C} (φ : MonadHom B A) (X : EMAlg A) : EMAlg B where
  carrier := X.carrier
  act := C.comp X.act (φ.app X.carrier)
  unit := by rw [← C.assoc, φ.map_eta, X.unit]
  assoc := by
    rw [← C.assoc, φ.map_mu, C.assoc, C.assoc, X.assoc, ← C.assoc, ← C.assoc,
      C.assoc (A.map X.act), φ.nat, ← C.assoc, ← B.map_comp, C.assoc]

/-- A coequalizer `q : B → Q` of a parallel pair `f, g : A ⇉ B` in `C`. -/
structure IsCoequalizer {C : SmallCat} {A B Q : C.Obj}
    (f g : C.Hom A B) (q : C.Hom B Q) : Prop where
  comm : C.comp q f = C.comp q g
  univ : ∀ {Z : C.Obj} (h : C.Hom B Z), C.comp h f = C.comp h g →
    ∃! u : C.Hom Q Z, C.comp u q = h

/-- An equalizer `e : K → B` of a parallel pair `f, g : B ⇉ A` in `C`
    (equivalently, a coequalizer in `C^op`). -/
def IsEqualizer (C : SmallCat) {K B A : C.Obj}
    (f g : C.Hom B A) (e : C.Hom K B) : Prop :=
  IsCoequalizer (C := C.op) (A := A) (B := B) (Q := K) f g e

theorem main :
    (∀ {C : SmallCat} (A B : MonadOn C),
      Nonempty (MonadHom B A ≃ ForgetfulCommutingFunctor A B)) ∧
    (∀ {C : SmallCat} {B A : MonadOn C} (φ : MonadHom B A) (Y : EMAlg B)
      (Q : C.Obj) (q : C.Hom (A.obj Y.carrier) Q),
      let f := A.map Y.act
      let g := C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))
      IsCoequalizer f g q →
      IsCoequalizer (A.map f) (A.map g) (A.map q) →
      IsCoequalizer (A.map (A.map f)) (A.map (A.map g)) (A.map (A.map q)) →
      ∃ QA : EMAlg A, QA.carrier = Q ∧
        ∀ X : EMAlg A, Nonempty (AlgHom QA X ≃ AlgHom Y (restrictAlg φ X))) ∧
    (∀ {C : SmallCat} {D E : MonadOn C.op} (ψ : MonadHom E D) (Y : EMAlg E)
      (K : C.Obj) (e : C.Hom K (D.obj Y.carrier)),
      let f : C.Hom (D.obj Y.carrier) (D.obj (E.obj Y.carrier)) := D.map Y.act
      let g : C.Hom (D.obj Y.carrier) (D.obj (E.obj Y.carrier)) :=
        C.op.comp (D.mu Y.carrier) (D.map (ψ.app Y.carrier))
      IsEqualizer C f g e →
      IsEqualizer C (D.map f) (D.map g) (D.map e) →
      IsEqualizer C (D.map (D.map f)) (D.map (D.map g)) (D.map (D.map e)) →
      ∃ KD : EMAlg D, KD.carrier = K ∧
        ∀ X : EMAlg D, Nonempty (AlgHom KD X ≃ AlgHom Y (restrictAlg ψ X))) := by
  sorry

end OMA.S_mo_504168
