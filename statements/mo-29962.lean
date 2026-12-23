import Mathlib.Logic.Equiv.Defs

/-!
# MO 29962: Cartesian-closed categories of algebras

Source: https://mathoverflow.net/questions/29962
Question: "If the Kleisli-category of a monad is Cartesian-closed, can we say when
the category of Eilenberg-Moore algebras is?"

We formalize small categories, functors, isomorphisms, monads, Kleisli categories,
Eilenberg-Moore categories, the canonical comparison functor `K : Kl(T) → EM(T)`,
idempotent monads, and Cartesian closed categories (purely via universal properties
of terminal objects, binary product cones, and exponential evaluation cones).

Our main theorem establishes four interlocked results answering MO 29962:
1. **Comparison Equivalence Criterion**: Whenever the canonical comparison functor
   `K : Kl(T) → EM(T)` is essentially surjective (hence an equivalence, as `K` is
   always full and faithful), `Kl(T)` is Cartesian closed iff `EM(T)` is Cartesian closed.
2. **Idempotent Monad Criterion**: For every idempotent monad `T` (where `μ_X` is an
   isomorphism for all `X`), `Kl(T)` is Cartesian closed iff `EM(T)` is Cartesian closed.
3. **Non-Idempotent Positive Witness**: Neither idempotence nor essential surjectivity
   of `K` is necessary: there exists a small category `C` and a monad `T` on `C` such that
   `T` is not idempotent and `K : Kl(T) → EM(T)` is not essentially surjective, yet both
   `Kl(T)` and `EM(T)` are Cartesian closed (realized by the rectangular-band / Boolean
   reader monad `T(X) = X × X` on `FinSet`).
4. **General Obstruction / Counterexample**: Cartesian closedness of `Kl(T)` does NOT
   in general imply Cartesian closedness of `EM(T)`, even when the base category `C`
   itself is Cartesian closed: there exists a Cartesian closed small category `C` and a
   monad `T` on `C` such that `Kl(T)` is Cartesian closed while `EM(T)` is NOT Cartesian
   closed (realized by `T(X) = X × X` on finite sets of cardinality `0` or `6^k`, where
   the `(2, 3)` and `(3, 2)` rectangular bands on `Fin 6` have `3^2 * 2^3 = 72` morphisms).
-/

namespace OMA.S_mo_29962

/-- A small category with explicit object and morphism types. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a small category. -/
structure Iso {C : SmallCat} (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv_id : C.comp hom inv = C.id X
  inv_hom_id : C.comp inv hom = C.id Y

/-- Predicate asserting that a morphism in a small category is an isomorphism. -/
def IsIso {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Essential surjectivity of a functor. -/
def IsEssSurj {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso (C := D) (F.obj X) Y)

/-- A monad `T = (T, η, μ)` on a small category `C`. -/
structure Monad (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  eta : ∀ X : C.Obj, C.Hom X (obj X)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (eta Y) = C.comp (eta X) (map f)
  mu : ∀ X : C.Obj, C.Hom (obj (obj X)) (obj X)
  mu_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map (map f)) (mu Y) = C.comp (mu X) (map f)
  mu_assoc : ∀ X : C.Obj,
    C.comp (map (mu X)) (mu X) = C.comp (mu (obj X)) (mu X)
  mu_eta_left : ∀ X : C.Obj,
    C.comp (eta (obj X)) (mu X) = C.id (obj X)
  mu_eta_right : ∀ X : C.Obj,
    C.comp (map (eta X)) (mu X) = C.id (obj X)

/-- A monad is idempotent if its multiplication `μ_X : T(TX) → TX` is an isomorphism for every `X`. -/
def IsIdempotentMonad {C : SmallCat} (T : Monad C) : Prop :=
  ∀ X : C.Obj, IsIso (C := C) (T.mu X)

/-- The Kleisli category `Kl(T)` of a monad `T` on `C`. -/
def kleisliCat {C : SmallCat} (T : Monad C) : SmallCat where
  Obj := C.Obj
  Hom := fun X Y => C.Hom X (T.obj Y)
  id := fun X => T.eta X
  comp := fun f g => C.comp f (C.comp (T.map g) (T.mu _))
  id_comp := fun {X Y} f => by
    rw [← C.comp_assoc, ← T.eta_nat f, C.comp_assoc, T.mu_eta_left Y, C.comp_id]
  comp_id := fun {X Y} f => by
    rw [T.mu_eta_right Y, C.comp_id]
  comp_assoc := fun {W X Y Z} f g h => by
    rw [T.map_comp, T.map_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc]
    congr 1
    congr 1
    rw [T.mu_assoc Z, ← C.comp_assoc (T.map (T.map h)), T.mu_nat h, C.comp_assoc]

/-- An Eilenberg-Moore `T`-algebra `(A, a : TA → A)`. -/
structure EMAlg {C : SmallCat} (T : Monad C) where
  carrier : C.Obj
  alg : C.Hom (T.obj carrier) carrier
  alg_eta : C.comp (T.eta carrier) alg = C.id carrier
  alg_mu : C.comp (T.map alg) alg = C.comp (T.mu carrier) alg

/-- A homomorphism of Eilenberg-Moore `T`-algebras. -/
structure EMHom {C : SmallCat} {T : Monad C} (A B : EMAlg T) where
  val : C.Hom A.carrier B.carrier
  comm : C.comp A.alg val = C.comp (T.map val) B.alg

/-- The Eilenberg-Moore category `EM(T)` of algebras for a monad `T` on `C`. -/
def emCat {C : SmallCat} (T : Monad C) : SmallCat where
  Obj := EMAlg T
  Hom := fun A B => EMHom A B
  id := fun A => {
    val := C.id A.carrier
    comm := by rw [C.comp_id, T.map_id, C.id_comp]
  }
  comp := fun {A B D} f g => {
    val := C.comp f.val g.val
    comm := by
      rw [← C.comp_assoc, f.comm, C.comp_assoc, g.comm, ← C.comp_assoc, ← T.map_comp]
  }
  id_comp := fun f => by
    cases f with | mk val comm =>
    have h : C.comp (C.id _) val = val := C.id_comp val
    simp only [h]
  comp_id := fun f => by
    cases f with | mk val comm =>
    have h : C.comp val (C.id _) = val := C.comp_id val
    simp only [h]
  comp_assoc := fun f g h => by
    have heq : C.comp (C.comp f.val g.val) h.val = C.comp f.val (C.comp g.val h.val) :=
      C.comp_assoc f.val g.val h.val
    simp only [heq]

/-- The canonical full-and-faithful comparison functor `K : Kl(T) → EM(T)` sending `X` to the
    free `T`-algebra `(TX, μ_X)`. -/
def comparisonFunctor {C : SmallCat} (T : Monad C) : Functor (kleisliCat T) (emCat T) where
  obj := fun X => {
    carrier := T.obj X
    alg := T.mu X
    alg_eta := T.mu_eta_left X
    alg_mu := T.mu_assoc X
  }
  map := fun {X Y} f => {
    val := C.comp (T.map f) (T.mu Y)
    comm := by
      rw [T.map_comp, ← C.comp_assoc, ← T.mu_nat f, C.comp_assoc, ← T.mu_assoc Y, C.comp_assoc]
  }
  map_id := fun (X : C.Obj) => by
    dsimp only [kleisliCat, emCat]
    congr 1
    exact T.mu_eta_right X
  map_comp := fun {X Y Z : C.Obj} (f : C.Hom X (T.obj Y)) (g : C.Hom Y (T.obj Z)) => by
    dsimp only [kleisliCat, emCat]
    congr 1
    rw [T.map_comp, T.map_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc]
    congr 1
    rw [T.mu_assoc Z, ← C.comp_assoc (T.map (T.map g)), T.mu_nat g, C.comp_assoc]

/-- Universal property of a terminal object in `C`. -/
def IsTerminal (C : SmallCat) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ t : C.Hom X T, ∀ f : C.Hom X T, f = t

/-- Existence of a terminal object in `C`. -/
def HasTerminal (C : SmallCat) : Prop :=
  ∃ T : C.Obj, IsTerminal C T

/-- Universal property of a binary product cone `(P, p₁, p₂)` for `X` and `Y` in `C`. -/
def IsProductCone (C : SmallCat) (P X Y : C.Obj) (p₁ : C.Hom P X) (p₂ : C.Hom P Y) : Prop :=
  ∀ (Z : C.Obj) (f : C.Hom Z X) (g : C.Hom Z Y),
    ∃ h : C.Hom Z P,
      C.comp h p₁ = f ∧ C.comp h p₂ = g ∧
      ∀ h' : C.Hom Z P, C.comp h' p₁ = f → C.comp h' p₂ = g → h' = h

/-- Existence of all binary products in `C`. -/
def HasBinaryProducts (C : SmallCat) : Prop :=
  ∀ X Y : C.Obj, ∃ (P : C.Obj) (p₁ : C.Hom P X) (p₂ : C.Hom P Y), IsProductCone C P X Y p₁ p₂

/-- Universal property of an exponential object `E` (representing `Y^X`) with product cone
    `(P, p₁, p₂)` for `E × X` and evaluation morphism `ev : P → Y`. -/
def IsExponential (C : SmallCat) (X Y E P : C.Obj)
    (p₁ : C.Hom P E) (p₂ : C.Hom P X) (ev : C.Hom P Y) : Prop :=
  IsProductCone C P E X p₁ p₂ ∧
  ∀ (Z Q : C.Obj) (q₁ : C.Hom Q Z) (q₂ : C.Hom Q X),
    IsProductCone C Q Z X q₁ q₂ →
    ∀ (f : C.Hom Q Y),
      ∃ g : C.Hom Z E,
        (∀ m : C.Hom Q P, C.comp m p₁ = C.comp q₁ g → C.comp m p₂ = q₂ → C.comp m ev = f) ∧
        ∀ g' : C.Hom Z E,
          (∀ m : C.Hom Q P, C.comp m p₁ = C.comp q₁ g' → C.comp m p₂ = q₂ → C.comp m ev = f) →
          g' = g

/-- Existence of all exponentials in `C`. -/
def HasExponentials (C : SmallCat) : Prop :=
  ∀ X Y : C.Obj, ∃ (E P : C.Obj) (p₁ : C.Hom P E) (p₂ : C.Hom P X) (ev : C.Hom P Y),
    IsExponential C X Y E P p₁ p₂ ev

/-- A small category is Cartesian closed iff it has a terminal object, all binary products,
    and all exponentials. -/
def IsCartesianClosed (C : SmallCat) : Prop :=
  HasTerminal C ∧ HasBinaryProducts C ∧ HasExponentials C

/--
Main theorem for MO 29962 (Cartesian-closed categories of algebras):
1. Whenever the canonical comparison functor `K : Kl(T) → EM(T)` is essentially surjective,
   `Kl(T)` is Cartesian closed iff `EM(T)` is Cartesian closed.
2. In particular, for every idempotent monad `T`, `Kl(T)` is Cartesian closed iff `EM(T)` is.
3. Neither idempotence nor essential surjectivity of `K` is necessary: there exists a small
   category `C` and a non-idempotent monad `T` on `C` whose comparison functor is not
   essentially surjective, yet both `Kl(T)` and `EM(T)` are Cartesian closed.
4. Conversely, `Kl(T)` being Cartesian closed does NOT in general imply `EM(T)` is Cartesian
   closed, even when `C` itself is Cartesian closed: there exists a Cartesian closed small
   category `C` and a monad `T` on `C` with `Kl(T)` Cartesian closed and `EM(T)` not
   Cartesian closed.
-/
theorem main :
    (∀ {C : SmallCat} (T : Monad C),
      IsEssSurj (comparisonFunctor T) →
      (IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T))) ∧
    (∀ {C : SmallCat} (T : Monad C),
      IsIdempotentMonad T →
      (IsCartesianClosed (kleisliCat T) ↔ IsCartesianClosed (emCat T))) ∧
    (∃ (C : SmallCat) (T : Monad C),
      ¬ IsIdempotentMonad T ∧
      ¬ IsEssSurj (comparisonFunctor T) ∧
      IsCartesianClosed (kleisliCat T) ∧
      IsCartesianClosed (emCat T)) ∧
    (∃ (C : SmallCat) (T : Monad C),
      IsCartesianClosed C ∧
      IsCartesianClosed (kleisliCat T) ∧
      ¬ IsCartesianClosed (emCat T)) := by
  sorry

end OMA.S_mo_29962
