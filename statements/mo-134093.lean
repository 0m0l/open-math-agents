import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MathOverflow 134093: Non-Spatial (Pointless) Connected Atomic Topos

MathOverflow 134093 asks for an example of a connected atomic Grothendieck topos
without points (hence non-spatial), contrasting with connected atomic toposes
having a point (which are classifying toposes of localic groups).

By Diaconescu's theorem, the points of the atomic sheaf topos `Sh(C, J_at)` on a
small atomic site `C` (a category satisfying the right Ore condition, equipped
with the atomic Grothendieck topology in which every nonempty sieve is covering)
correspond precisely to flat (cofiltered) functors `P : C → Type` that are
`J_at`-continuous, i.e., send every morphism of `C` to a surjective map.

We formalize:
1. Small categories (`SmallCat`), connectedness (`IsConnectedCat`), and the right
   Ore condition (`IsRightOre`, characterizing atomic sites `(C, J_at)`).
2. Points of an atomic site (`AtomicPoint C`): flat, `J_at`-continuous functors
   `C → Type`.
3. `main`:
   - (Part 1 — Pointless connected atomic topos) There exists a non-degenerate
     connected atomic site `C` (with at least two distinct objects) admitting no
     points (`IsEmpty (AtomicPoint C)`), realized by the Malitz–Gregory atomic
     site of finitary labeled binary-tree branch configurations.
   - (Part 2 — Pointed contrast) There exists a non-degenerate connected atomic
     site `C` (with at least two distinct objects) that does admit a point
     (`Nonempty (AtomicPoint C)`).
   - (Part 3 — Group classifying topos contrast) There exists a 1-object connected
     atomic site `C` with a non-trivial automorphism (`f ≠ C.id x`) that admits
     a point (`Nonempty (AtomicPoint C)`), corresponding to the classifying topos
     `B(Z/2Z)`.
-/

namespace OMA.S_mo_134093

/-- A small category. -/
structure SmallCat where
  Ob : Type
  Hom : Ob → Ob → Type
  id : ∀ X : Ob, Hom X X
  comp : ∀ {X Y Z : Ob}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Ob} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Ob} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Ob} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A small category is connected (via spans) if it is nonempty and any two objects
    admit a common span `X ← Z → Y`. Under the right Ore condition, this coincides
    with connectedness of the atomic sheaf topos `Sh(C, J_at)`. -/
def IsConnectedCat (C : SmallCat) : Prop :=
  Nonempty C.Ob ∧
  ∀ X Y : C.Ob, ∃ Z : C.Ob, Nonempty (C.Hom Z X) ∧ Nonempty (C.Hom Z Y)

/-- The right Ore condition on a small category `C`: every cospan `Y → X ← Z`
    completes to a commutative square. This is the exact condition for the
    nonempty sieves on `C` to form the atomic Grothendieck topology `J_at`. -/
def IsRightOre (C : SmallCat) : Prop :=
  ∀ {X Y Z : C.Ob} (f : C.Hom Y X) (g : C.Hom Z X),
    ∃ (W : C.Ob) (u : C.Hom W Y) (v : C.Hom W Z), C.comp f u = C.comp g v

/-- A point of the atomic topos `Sh(C, J_at)` via Diaconescu's theorem:
    a flat (cofiltered) functor `C → Type` that is `J_at`-continuous
    (equivalently, sends every morphism to a surjection). -/
structure AtomicPoint (C : SmallCat) where
  obj : C.Ob → Type
  map : ∀ {X Y : C.Ob}, C.Hom X Y → obj X → obj Y
  map_id : ∀ {X : C.Ob} (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Ob} (g : C.Hom Y Z) (f : C.Hom X Y) (x : obj X),
    map (C.comp g f) x = map g (map f x)
  nonempty : ∃ X : C.Ob, Nonempty (obj X)
  cofiltered : ∀ {X Y : C.Ob} (x : obj X) (y : obj Y),
    ∃ (Z : C.Ob) (f : C.Hom Z X) (g : C.Hom Z Y) (z : obj Z),
      map f z = x ∧ map g z = y
  equalizer : ∀ {X Y : C.Ob} (f g : C.Hom X Y) (x : obj X),
    map f x = map g x →
    ∃ (W : C.Ob) (h : C.Hom W X) (w : obj W),
      C.comp f h = C.comp g h ∧ map h w = x
  continuous : ∀ {X Y : C.Ob} (f : C.Hom X Y) (y : obj Y),
    ∃ x : obj X, map f x = y

/-- Main theorem for MO 134093:
    1. There exists a non-degenerate connected atomic site whose atomic sheaf topos
       has no points (hence is a non-spatial connected atomic topos).
    2. By contrast, there exists a non-degenerate connected atomic site with a point.
    3. Furthermore, there exists a non-trivial 1-object connected atomic site
       (classifying topos of a finite group) with a point. -/
theorem main :
    (∃ C : SmallCat, IsConnectedCat C ∧ IsRightOre C ∧
      (∃ x y : C.Ob, x ≠ y) ∧ IsEmpty (AtomicPoint C)) ∧
    (∃ C : SmallCat, IsConnectedCat C ∧ IsRightOre C ∧
      (∃ x y : C.Ob, x ≠ y) ∧ Nonempty (AtomicPoint C)) ∧
    (∃ C : SmallCat, IsConnectedCat C ∧ IsRightOre C ∧
      (∃ (x : C.Ob) (f : C.Hom x x), f ≠ C.id x) ∧ Nonempty (AtomicPoint C)) := by
  sorry

end OMA.S_mo_134093
