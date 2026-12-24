import Mathlib

/-!
# Is the groupoid of sections and vertical homotopies a stack?

Source: https://mathoverflow.net/questions/358692/is-this-a-stack

We formalize the general stack assertion in Question 1 for the section-indexed
interpretation: an object over an open is a continuous section of the given
continuous map, with its pullback bundle as a label. Arrows are vertical
homotopies modulo vertical homotopy relative to the two ends. In particular,
one can label all objects with pullbacks of the trivial real line bundle.

For every continuous map of spaces and every open cover of every open, the
assertion asks for effective descent of objects and unique gluing of arrows
between fixed objects. We use normalized Čech data, with transitions indexed
by strictly increasing pairs and the cocycle on strictly increasing triples.
Identities and inverse transitions are implicit in this convention. All
conditions on arrows are equality up to homotopy relative to the ends.
The smooth fibration and modifications mentioned in the question are
separate from this general assertion.
-/

namespace OMA.S_mo_358692

open TopologicalSpace Set
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous section over the given open, with composition equal to inclusion. -/
structure Section (f : C(X, Y)) (U : Opens Y) where
  map : C(U, X)
  projects : ∀ x, f (map x) = (x : Y)

/-- The inclusion of one open in another. -/
def incl {U V : Opens Y} (h : U ≤ V) : C(U, V) :=
  ⟨fun x => ⟨x, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

def Section.restrict {f : C(X, Y)} {U V : Opens Y} (s : Section f V)
    (h : U ≤ V) : Section f U :=
  ⟨s.map.comp (incl h), fun x => s.projects (incl h x)⟩

/-- A representative of an arrow. The projection is constant in the homotopy parameter. -/
abbrev Arrow {f : C(X, Y)} {U : Opens Y} (s t : Section f U) :=
  ContinuousMap.HomotopyWith s.map t.map (fun g => ∀ x, f (g x) = (x : Y))

def Arrow.restrict {f : C(X, Y)} {U V : Opens Y} {s t : Section f V}
    (H : Arrow s t) (h : U ≤ V) : Arrow (s.restrict h) (t.restrict h) where
  toHomotopy := H.toHomotopy.compContinuousMap (incl h)
  prop' := fun r x => H.prop' r (incl h x)

/-- Equality of arrow classes, expressed by a vertical homotopy fixing both ends. -/
def Same {f : C(X, Y)} {U : Opens Y} {s t : Section f U}
    (H K : Arrow s t) : Prop :=
  ∃ L : C(I × (I × U), X),
    (∀ x, L (0, x) = H x) ∧
    (∀ x, L (1, x) = K x) ∧
    (∀ r x, L (r, (0, x)) = s.map x) ∧
    (∀ r x, L (r, (1, x)) = t.map x) ∧
    (∀ r v x, f (L (r, (v, x))) = (x : Y))

/-- An open cover, indexed by a linearly ordered type to express normalized Čech data. -/
structure Cover (U : Opens Y) (ι : Type) where
  opens : ι → Opens Y
  le : ∀ i, opens i ≤ U
  covers : ∀ y ∈ U, ∃ i, y ∈ opens i

variable {f : C(X, Y)} {U : Opens Y} {ι : Type} [LinearOrder ι]

def EffectiveObjects (V : Cover U ι) (f : C(X, Y)) : Prop :=
  ∀ (s : ∀ i, Section f (V.opens i))
    (g : ∀ i j, i < j →
      Arrow ((s i).restrict (inf_le_left : V.opens i ⊓ V.opens j ≤ V.opens i))
        ((s j).restrict inf_le_right)),
    (∀ i j k (hij : i < j) (hjk : j < k),
      Same
        ((Arrow.restrict (g i j hij)
          (inf_le_left : (V.opens i ⊓ V.opens j) ⊓ V.opens k ≤ V.opens i ⊓ V.opens j)).trans
          (Arrow.restrict (g j k hjk) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)))
        (Arrow.restrict (g i k (hij.trans hjk))
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right))) →
    ∃ (t : Section f U) (a : ∀ i, Arrow (t.restrict (V.le i)) (s i)),
      ∀ i j (hij : i < j),
        Same
          ((Arrow.restrict (a i)
            (inf_le_left : V.opens i ⊓ V.opens j ≤ V.opens i)).trans (g i j hij))
          (Arrow.restrict (a j) inf_le_right)

def GlueArrows (V : Cover U ι) (f : C(X, Y)) : Prop :=
  ∀ (s t : Section f U)
    (g : ∀ i, Arrow (s.restrict (V.le i)) (t.restrict (V.le i))),
    (∀ i j, i < j →
      Same (Arrow.restrict (g i) (inf_le_left : V.opens i ⊓ V.opens j ≤ V.opens i))
        (Arrow.restrict (g j) inf_le_right)) →
    ∃ H : Arrow s t,
      (∀ i, Same (Arrow.restrict H (V.le i)) (g i)) ∧
      ∀ K : Arrow s t, (∀ i, Same (Arrow.restrict K (V.le i)) (g i)) → Same H K

def IsStack (f : C(X, Y)) : Prop :=
  ∀ (U : Opens Y) (ι : Type) [LinearOrder ι] (V : Cover U ι),
    EffectiveObjects V f ∧ GlueArrows V f

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)), IsStack f := by
  sorry

end OMA.S_mo_358692
