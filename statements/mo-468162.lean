import Mathlib.Logic.Basic

/-!
# MathOverflow 468162: Can Postnikov Towers Converge Without Postnikov Completeness?

This file formalizes Lurie's two conditions in *Higher Topos Theory* (Proposition 5.5.6.26)
and *Spectral Algebraic Geometry* (Warning A.7.2.2) for Postnikov towers in a category
equipped with reflective `n`-truncations and sequential limits (`PostnikovCat`):

- Condition `(1) => (2)` (`PostnikovConvergent`): every object `X` is the limit of its
  Postnikov tower `⋯ → τ_{≤ 2} X → τ_{≤ 1} X → τ_{≤ 0} X`.
- Condition `(2) => (1)` (`PretowersEffective`): every Postnikov pretower
  `⋯ → X_2 → X_1 → X_0` is the Postnikov tower of its limit `lim_n X_n`.
- Postnikov completeness (`PostnikovEquiv`): the canonical Postnikov-tower / limit
  adjunction between `C` and `Post(C)` is an equivalence.

Main results formalized in `main`:
1. **HTT Proposition 5.5.6.26**: For every `PostnikovCat`, every object admits a canonical
   Postnikov tower; `PostnikovConvergent C` implies the Postnikov-tower functor
   `C → Post(C)` is fully faithful; and `PostnikovEquiv C ↔ PostnikovConvergent C ∧ PretowersEffective C`.
2. **Negative Answer / Separation Counterexample**: Condition `(1) => (2)` does **not** imply
   `(2) => (1)`. There exists a complete-lattice `PostnikovCat.{0}` (a 0-topos with
   finite-stabilizing reflective truncations on `Nat → Prop`) satisfying `PostnikovConvergent`,
   yet failing `PretowersEffective` and `PostnikovEquiv`, witnessed by an explicit Postnikov
   pretower whose limit fails to exhibit `X_n` as its `n`-truncation for every `n : Nat`.
3. **Positive Benchmarks (Non-Degeneracy)**:
   - A `PostnikovCat.{0}` (standard tail-closure on `Nat → Prop`) that is `PostnikovEquiv`
     with non-`0`-truncated objects.
   - A genuinely non-thin `PostnikovCat.{1}` (`Nat`-graded abelian groups with degree
     truncations, possessing distinct parallel morphisms) that is `PostnikovEquiv`.
4. **Postnikov Completion Property (SAG Warning A.7.2.2)**: For every `PostnikovCat`, every
   object of `Post(C)` is the limit of its stabilization Postnikov tower in `Post(C)`, and
   every Postnikov pretower of objects in `Post(C)` has a diagonal limit in `Post(C)` whose
   projections exhibit each stage as its `k`-truncation.
-/

namespace OMA.S_mo_468162

universe u

/-- A category (objects and morphisms in universe `u`). -/
structure Cat : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Isomorphism in a category `C`. -/
def IsIso {C : Cat.{u}} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A sequential tower `⋯ → X_2 → X_1 → X_0` in `C`. -/
structure Tower (C : Cat.{u}) : Type u where
  obj : Nat → C.Obj
  proj : ∀ n : Nat, C.Hom (obj (n + 1)) (obj n)

/-- A cone over a sequential tower `T` with apex `W`. -/
structure Cone {C : Cat.{u}} (T : Tower C) (W : C.Obj) : Type u where
  leg : ∀ n : Nat, C.Hom W (T.obj n)
  comm : ∀ n : Nat, C.comp (T.proj n) (leg (n + 1)) = leg n

/-- Universal property of a limit cone over a sequential tower. -/
def IsLimitCone {C : Cat.{u}} {T : Tower C} {L : C.Obj} (c : Cone T L) : Prop :=
  ∀ (W : C.Obj) (d : Cone T W),
    ∃ u : C.Hom W L,
      (∀ n : Nat, C.comp (c.leg n) u = d.leg n) ∧
      (∀ u' : C.Hom W L, (∀ n : Nat, C.comp (c.leg n) u' = d.leg n) → u' = u)

/-- A category equipped with a nested sequence of reflective `n`-truncations and sequential limits. -/
structure PostnikovCat : Type (u + 1) extends Cat.{u} where
  IsTrunc : Nat → Obj → Prop
  isTrunc_mono : ∀ {n : Nat} {X : Obj}, IsTrunc n X → IsTrunc (n + 1) X
  truncObj : Nat → Obj → Obj
  trunc_isTrunc : ∀ (n : Nat) (X : Obj), IsTrunc n (truncObj n X)
  truncUnit : ∀ (n : Nat) (X : Obj), Hom X (truncObj n X)
  truncLift : ∀ (n : Nat) {X Y : Obj}, IsTrunc n Y → Hom X Y → Hom (truncObj n X) Y
  truncLift_comp : ∀ (n : Nat) {X Y : Obj} (hY : IsTrunc n Y) (f : Hom X Y),
    comp (truncLift n hY f) (truncUnit n X) = f
  truncLift_uniq : ∀ (n : Nat) {X Y : Obj} (hY : IsTrunc n Y) (f : Hom X Y)
    (g : Hom (truncObj n X) Y), comp g (truncUnit n X) = f → g = truncLift n hY f
  limObj : Tower toCat → Obj
  limCone : ∀ T : Tower toCat, Cone T (limObj T)
  limLift : ∀ {T : Tower toCat} {W : Obj}, Cone T W → Hom W (limObj T)
  limLift_comp : ∀ {T : Tower toCat} {W : Obj} (d : Cone T W) (n : Nat),
    comp ((limCone T).leg n) (limLift d) = d.leg n
  limLift_uniq : ∀ {T : Tower toCat} {W : Obj} (d : Cone T W) (u : Hom W (limObj T)),
    (∀ n : Nat, comp ((limCone T).leg n) u = d.leg n) → u = limLift d

/-- `p : X → Y` exhibits `Y` as the `n`-truncation of `X`. -/
def ExhibitsTrunc (C : PostnikovCat.{u}) (n : Nat) {X Y : C.Obj} (p : C.Hom X Y) : Prop :=
  C.IsTrunc n Y ∧
  ∀ (Z : C.Obj), C.IsTrunc n Z → ∀ f : C.Hom X Z,
    ∃ g : C.Hom Y Z, C.comp g p = f ∧ ∀ g' : C.Hom Y Z, C.comp g' p = f → g' = g

/-- A Postnikov pretower in `C`: a tower `⋯ → X_2 → X_1 → X_0` where each `X_{n+1} → X_n`
exhibits `X_n` as the `n`-truncation of `X_{n+1}`. -/
structure PostnikovPretower (C : PostnikovCat.{u}) : Type u where
  toTower : Tower C.toCat
  exhibits : ∀ n : Nat, ExhibitsTrunc C n (toTower.proj n)

/-- A morphism of Postnikov pretowers in `Post(C)`. -/
structure PretowerMor {C : PostnikovCat.{u}} (S T : PostnikovPretower C) : Type u where
  app : ∀ n : Nat, C.Hom (S.toTower.obj n) (T.toTower.obj n)
  comm : ∀ n : Nat, C.comp (T.toTower.proj n) (app (n + 1)) = C.comp (app n) (S.toTower.proj n)

/-- Composition of morphisms of Postnikov pretowers. -/
def PretowerMor.comp {C : PostnikovCat.{u}} {R S T : PostnikovPretower C}
    (g : PretowerMor S T) (f : PretowerMor R S) : PretowerMor R T where
  app := fun n => C.comp (g.app n) (f.app n)
  comm := fun n => by
    calc C.comp (T.toTower.proj n) (C.comp (g.app (n + 1)) (f.app (n + 1)))
        = C.comp (C.comp (T.toTower.proj n) (g.app (n + 1))) (f.app (n + 1)) := (C.assoc _ _ _).symm
      _ = C.comp (C.comp (g.app n) (S.toTower.proj n)) (f.app (n + 1)) := by rw [g.comm n]
      _ = C.comp (g.app n) (C.comp (S.toTower.proj n) (f.app (n + 1))) := C.assoc _ _ _
      _ = C.comp (g.app n) (C.comp (f.app n) (R.toTower.proj n)) := by rw [f.comm n]
      _ = C.comp (C.comp (g.app n) (f.app n)) (R.toTower.proj n) := (C.assoc _ _ _).symm

/-- Identity morphism of a Postnikov pretower. -/
def PretowerMor.id {C : PostnikovCat.{u}} (T : PostnikovPretower C) : PretowerMor T T where
  app := fun n => C.id (T.toTower.obj n)
  comm := fun n => by rw [C.comp_id, C.id_comp]

/-- Isomorphism of Postnikov pretowers in `Post(C)`. -/
def IsPretowerIso {C : PostnikovCat.{u}} {S T : PostnikovPretower C} (f : PretowerMor S T) : Prop :=
  ∃ g : PretowerMor T S, PretowerMor.comp g f = PretowerMor.id S ∧ PretowerMor.comp f g = PretowerMor.id T

/-- A cone `c : Cone T X` exhibits `T` as the Postnikov tower of `X`. -/
def IsPostnikovTowerCone (C : PostnikovCat.{u}) {X : C.Obj} {T : PostnikovPretower C}
    (c : Cone T.toTower X) : Prop :=
  ∀ n : Nat, ExhibitsTrunc C n (c.leg n)

/-- Condition `(1) => (2)` (Postnikov convergence): every object `X` is the limit of its
Postnikov tower. -/
def PostnikovConvergent (C : PostnikovCat.{u}) : Prop :=
  ∀ (X : C.Obj) (T : PostnikovPretower C) (c : Cone T.toTower X),
    IsPostnikovTowerCone C c → IsLimitCone c

/-- Condition `(2) => (1)` (Effective Postnikov pretowers): every Postnikov pretower `T` is
the Postnikov tower of its limit `lim T`. -/
def PretowersEffective (C : PostnikovCat.{u}) : Prop :=
  ∀ (T : PostnikovPretower C), IsPostnikovTowerCone C (C.limCone T.toTower)

/-- Postnikov completeness (equivalence `C ≃ Post(C)`): every object `X` has a Postnikov tower
`F X` whose comparison map `X → lim (F X)` is an isomorphism, every pretower `T` is isomorphic
to `F (lim T)` via the canonical counit, and `F` is fully faithful on morphisms. -/
def PostnikovEquiv (C : PostnikovCat.{u}) : Prop :=
  ∃ (F : C.Obj → PostnikovPretower C) (c : ∀ X : C.Obj, Cone (F X).toTower X),
    (∀ X : C.Obj, IsPostnikovTowerCone C (c X)) ∧
    (∀ X : C.Obj, ∃ u : C.Hom X (C.limObj (F X).toTower),
      (∀ n : Nat, C.comp ((C.limCone (F X).toTower).leg n) u = (c X).leg n) ∧ IsIso u) ∧
    (∀ T : PostnikovPretower C, ∃ ε : PretowerMor (F (C.limObj T.toTower)) T,
      (∀ n : Nat, C.comp (ε.app n) ((c (C.limObj T.toTower)).leg n) = (C.limCone T.toTower).leg n) ∧
      IsPretowerIso ε) ∧
    (∀ (X Y : C.Obj),
      (∀ f g : C.Hom X Y,
        (∀ n : Nat, C.comp ((c Y).leg n) f = C.comp ((c Y).leg n) g) → f = g) ∧
      (∀ m : PretowerMor (F X) (F Y),
        ∃ f : C.Hom X Y, ∀ n : Nat, C.comp (m.app n) ((c X).leg n) = C.comp ((c Y).leg n) f))

/-- The category `Post(C)` of Postnikov pretowers in `C`. -/
def PostCat (C : PostnikovCat.{u}) : Cat.{u} where
  Obj := PostnikovPretower C
  Hom := PretowerMor
  id := PretowerMor.id
  comp := PretowerMor.comp
  id_comp := fun f => by
    cases f with
    | mk app comm =>
      show PretowerMor.mk (fun n => C.comp (C.id _) (app n)) _ = PretowerMor.mk app comm
      congr 1
      funext n
      exact C.id_comp (app n)
  comp_id := fun f => by
    cases f with
    | mk app comm =>
      show PretowerMor.mk (fun n => C.comp (app n) (C.id _)) _ = PretowerMor.mk app comm
      congr 1
      funext n
      exact C.comp_id (app n)
  assoc := fun h g f => by
    show PretowerMor.mk (fun n => C.comp (C.comp (h.app n) (g.app n)) (f.app n)) _ =
      PretowerMor.mk (fun n => C.comp (h.app n) (C.comp (g.app n) (f.app n))) _
    congr 1
    funext n
    exact C.assoc (h.app n) (g.app n) (f.app n)

/-- A Postnikov pretower `T` in `Post(C)` is `k`-truncated if its transition maps above degree `k`
are isomorphisms (equivalently, `T` stabilizes at level `k`). -/
def IsPostTrunc {C : PostnikovCat.{u}} (k : Nat) (T : PostnikovPretower C) : Prop :=
  ∀ m : Nat, k ≤ m → IsIso (T.toTower.proj m)

/-- `p : S → T` in `Post(C)` exhibits `T` as the `k`-truncation of `S` in `Post(C)`. -/
def ExhibitsPostTrunc {C : PostnikovCat.{u}} (k : Nat) {S T : PostnikovPretower C}
    (p : PretowerMor S T) : Prop :=
  IsPostTrunc k T ∧
  ∀ (Z : PostnikovPretower C), IsPostTrunc k Z → ∀ f : PretowerMor S Z,
    ∃ g : PretowerMor T Z,
      PretowerMor.comp g p = f ∧
      ∀ g' : PretowerMor T Z, PretowerMor.comp g' p = f → g' = g

/-- Main theorem resolving MathOverflow 468162:
1. **HTT Proposition 5.5.6.26**: Every object in a `PostnikovCat` admits a Postnikov tower;
   `PostnikovConvergent C` implies the Postnikov-tower functor `C → Post(C)` is fully faithful;
   and `PostnikovEquiv C ↔ PostnikovConvergent C ∧ PretowersEffective C`.
2. **Separation Counterexample (Answer: Yes, convergence does not imply completeness)**:
   There exists a `PostnikovCat.{0}` satisfying `(1) => (2)` (`PostnikovConvergent C`), yet
   failing `(2) => (1)` (`¬ PretowersEffective C`) and `¬ PostnikovEquiv C`, with an explicit
   Postnikov pretower `T` whose limit fails `ExhibitsTrunc C n` at every degree `n : Nat`.
3. **Positive Benchmarks (Non-Degeneracy)**:
   - There exists a `PostnikovCat.{0}` satisfying `PostnikovEquiv C` with a non-`0`-truncated object.
   - There exists a non-thin `PostnikovCat.{1}` (possessing two distinct parallel morphisms)
     satisfying `PostnikovEquiv C` with a non-`0`-truncated object.
4. **Postnikov Completion Property (SAG Warning A.7.2.2)**: For every `PostnikovCat`, every
   `T : PostnikovPretower C` is the limit in `Post(C)` of its stabilization tower
   `⋯ → τ_{≤ 2} T → τ_{≤ 1} T → τ_{≤ 0} T`, and every tower of pretowers in `Post(C)` whose
   transition maps satisfy `ExhibitsPostTrunc` has a limit `D` in `Post(C)` whose projections
   satisfy `ExhibitsPostTrunc` at every level `k : Nat`. -/
theorem main :
    (∀ (C : PostnikovCat.{u}),
      (∀ X : C.Obj, ∃ (T : PostnikovPretower C) (c : Cone T.toTower X), IsPostnikovTowerCone C c) ∧
      (PostnikovConvergent C →
        ∀ (X Y : C.Obj) (S T : PostnikovPretower C)
          (cX : Cone S.toTower X) (cY : Cone T.toTower Y),
          IsPostnikovTowerCone C cX → IsPostnikovTowerCone C cY →
          (∀ f g : C.Hom X Y,
            (∀ n : Nat, C.comp (cY.leg n) f = C.comp (cY.leg n) g) → f = g) ∧
          (∀ m : PretowerMor S T,
            ∃ f : C.Hom X Y, ∀ n : Nat, C.comp (m.app n) (cX.leg n) = C.comp (cY.leg n) f)) ∧
      (PostnikovEquiv C ↔ PostnikovConvergent C ∧ PretowersEffective C)) ∧
    (∃ C : PostnikovCat.{0},
      PostnikovConvergent C ∧
      ¬ PretowersEffective C ∧
      ¬ PostnikovEquiv C ∧
      ∃ T : PostnikovPretower C, ∀ n : Nat, ¬ ExhibitsTrunc C n ((C.limCone T.toTower).leg n)) ∧
    (∃ C : PostnikovCat.{0}, PostnikovEquiv C ∧ ∃ X : C.Obj, ¬ C.IsTrunc 0 X) ∧
    (∃ C : PostnikovCat.{1},
      PostnikovEquiv C ∧
      (∃ X : C.Obj, ¬ C.IsTrunc 0 X) ∧
      (∃ (X Y : C.Obj) (f g : C.Hom X Y), f ≠ g)) ∧
    (∀ (C : PostnikovCat.{u}),
      (∀ S : PostnikovPretower C,
        ∃ (τ : Tower (PostCat C)) (c : Cone τ S),
          (∀ k : Nat, ExhibitsPostTrunc k (τ.proj k)) ∧
          (∀ k : Nat, ExhibitsPostTrunc k (c.leg k)) ∧
          IsLimitCone c) ∧
      (∀ (τ : Tower (PostCat C)),
        (∀ k : Nat, ExhibitsPostTrunc k (τ.proj k)) →
        ∃ (D : PostnikovPretower C) (c : Cone τ D),
          IsLimitCone c ∧ ∀ k : Nat, ExhibitsPostTrunc k (c.leg k))) := by
  sorry

end OMA.S_mo_468162
