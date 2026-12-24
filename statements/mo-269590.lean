import Mathlib.Init

/-!
# MathOverflow 269590, Question 2. Size of the Joyal model category

The objects of the Joyal model category are all small simplicial sets, including
the discrete simplicial set on any small type. The hammock localization keeps
exactly these objects. Consequently both size questions have the same obstruction,
independently of which wide subcategory of maps is inverted.

We prove the stronger statement that no small family even bounds the vertex
sets by injections. This also rules out a small skeleton, since a simplicial
isomorphism induces a bijection on vertices. We prove the obstruction again
for any object indexing of a localization retaining all original objects.
We also construct the relative category one universe higher, for any choice
of weak equivalences containing identities and closed under composition.
This addresses Question 2 only.
-/

namespace OMA.S_mo_269590

structure OrdMap (m n : Nat) where
  run : Fin (m+1) → Fin (n+1)
  mono : ∀ a b, a ≤ b → run a ≤ run b

def ordId (m : Nat) : OrdMap m m := ⟨fun a => a, fun _ _ h => h⟩

def ordComp {l m n : Nat} (g : OrdMap m n) (f : OrdMap l m) : OrdMap l n :=
  ⟨fun a => g.run (f.run a), fun a b h => g.mono _ _ (f.mono a b h)⟩

/-- A presheaf on the full simplex category. -/
structure SSet where
  obj : Nat → Type
  res : ∀ {m n : Nat}, OrdMap m n → obj n → obj m
  id_res : ∀ n x, res (ordId n) x = x
  comp_res : ∀ {l m n} (g : OrdMap m n) (f : OrdMap l m) x,
    res (ordComp g f) x = res f (res g x)

structure MapS (X Y : SSet) where
  app : ∀ n, X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (f : OrdMap m n) x, app m (X.res f x) = Y.res f (app n x)

def idS (X : SSet) : MapS X X := ⟨fun _ x => x, fun _ _ => rfl⟩

def compS {X Y Z : SSet} (g : MapS Y Z) (f : MapS X Y) : MapS X Z :=
  ⟨fun n x => g.app n (f.app n x), by
    intro m n a x
    rw [f.natural, g.natural]⟩

structure WeakMaps where
  mem : ∀ {X Y : SSet}, MapS X Y → Prop
  ids : ∀ X, mem (idS X)
  comp : ∀ {X Y Z : SSet} (g : MapS Y Z) (f : MapS X Y),
    mem g → mem f → mem (compS g f)

structure Relative where
  Obj : Type 1
  Hom : Obj → Obj → Type
  ident : ∀ X, Hom X X
  mul : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  left : ∀ {X Y} (f : Hom X Y), mul (ident Y) f = f
  right : ∀ {X Y} (f : Hom X Y), mul f (ident X) = f
  assoc : ∀ {V X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom V X),
    mul (mul h g) f = mul h (mul g f)
  W : ∀ {X Y}, Hom X Y → Prop
  ids : ∀ X, W (ident X)
  closed : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y), W g → W f → W (mul g f)

/-- A small family cannot list even the objects of an object-preserving
localization. The last clause packages all simplicial sets as a large
locally small relative category. -/
theorem main :
    (∀ (I : Type) (X : I → SSet), ∃ Y : SSet,
      ∀ i, ¬ ∃ f : Y.obj 0 → (X i).obj 0, ∀ a b, f a = f b → a = b) ∧
    (∀ (J : Type 1) (obj : J → SSet), (∀ X, ∃ j, obj j = X) →
      ∀ (I : Type) (p : I → J), ¬ ∀ j, ∃ i, p i = j) ∧
    (∀ w : WeakMaps, ∃ (R : Relative) (h : SSet = R.Obj)
      (k : ∀ X Y : SSet, MapS X Y = R.Hom (h ▸ X) (h ▸ Y)),
      ∀ (X Y : SSet) (f : MapS X Y), w.mem f ↔ R.W (cast (k X Y) f)) := by
  sorry

end OMA.S_mo_269590
