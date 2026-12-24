import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Homology functors and weak cofibers

Source: Perry Hart, https://mathoverflow.net/questions/451766 (CC BY-SA 4.0);
Paul C. Kainen, Weak Adjoint Functors, Math. Z. 122 (1971), Remark 3.6.
-- Credit: @kent234535 (original PR #266599: Codex, gpt-6.2-sol; revised formulation: GPT-6.3 Astra)

We ask for a negative answer even excluding the zero functor. The expected
example is reduced homology in degree one with coefficients in F₂: the image
of each map is a vector subspace and so splits also as an abelian subgroup.
The question only asks for splitting as abelian groups, not naturally.

Objects are small pointed connected CW complexes. We present the homotopy
category by representatives: functors identify based homotopic maps, and
the coproduct universal property has uniqueness up to based homotopy.
-/

namespace OMA.S_mo_451766

open Topology
open scoped unitInterval

/-- A pointed connected Hausdorff CW complex. -/
structure Space where
  carrier : Type
  [top : TopologicalSpace carrier]
  [haus : T2Space carrier]
  [connected : ConnectedSpace carrier]
  [cw : CWComplex (Set.univ : Set carrier)]
  pt : carrier
  isVertex : ∃ i : Topology.CWComplex.cell (Set.univ : Set carrier) 0,
    Topology.CWComplex.map (C := (Set.univ : Set carrier)) 0 i 0 = pt

instance spaceTopo (Z : Space) : TopologicalSpace Z.carrier := Z.top

/-- Representatives for morphisms of the based homotopy category. -/
structure Based (X Y : Space) where
  toMap : C(X.carrier, Y.carrier)
  fixed : toMap X.pt = Y.pt

variable {A X B Y : Space}

/-- Identity representative. -/
def identity (X : Space) : Based X X := ⟨ContinuousMap.id _, rfl⟩

/-- Composite of pointed maps in diagrammatic order. -/
def thenMap (f : Based A X) (g : Based X B) : Based A B :=
  ⟨g.toMap.comp f.toMap, by simp [f.fixed, g.fixed]⟩

/-- Equality of morphisms means homotopy relative to the basepoint. -/
def same (f g : Based X Y) : Prop :=
  f.toMap.HomotopicRel g.toMap {X.pt}

/-- Glue the bottom of the cylinder to X along f and collapse both its
top and the basepoint segment to the basepoint of X. -/
inductive Glue (f : Based A X) :
    X.carrier ⊕ (I × A.carrier) → X.carrier ⊕ (I × A.carrier) → Prop where
  | bottom (a : A.carrier) : Glue f (.inr (0, a)) (.inl (f.toMap a))
  | top (a : A.carrier) : Glue f (.inr (1, a)) (.inl X.pt)
  | segment (t : I) : Glue f (.inr (t, A.pt)) (.inl X.pt)

/-- Reduced mapping cone, equipped with the quotient topology. -/
abbrev Cone (f : Based A X) := Quot (Glue f)

/-- The canonical map from X into the reduced mapping cone. -/
def inclusion (f : Based A X) : C(X.carrier, Cone f) :=
  ⟨fun x => Quot.mk (Glue f) (.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- B is based homotopy equivalent to the cone of f, with g corresponding
to the canonical map up to based homotopy. No CW structure on the cone
of a noncellular representative is required. -/
def Cofiber (f : Based A X) (g : Based X B) : Prop :=
  ∃ (u : C(Cone f, B.carrier)) (v : C(B.carrier, Cone f)),
    u (inclusion f X.pt) = B.pt ∧ v B.pt = inclusion f X.pt ∧
    (v.comp u).HomotopicRel (ContinuousMap.id _) {inclusion f X.pt} ∧
    (u.comp v).HomotopicRel (ContinuousMap.id _) {B.pt} ∧
    (u.comp (inclusion f)).HomotopicRel g.toMap {X.pt}

/-- Universal property of a small coproduct in the based homotopy category. -/
def IsWedge {J : Type} (F : J → Space) (W : Space) (ι : ∀ j, Based (F j) W) : Prop :=
  ∀ (Y : Space) (k : ∀ j, Based (F j) Y),
    ∃ t : Based W Y, (∀ j, same (thenMap (ι j) t) (k j)) ∧
      ∀ s : Based W Y, (∀ j, same (thenMap (ι j) s) (k j)) → same s t

/-- Homotopy-invariant functor to abelian groups, exact on cofiber
sequences and carrying small coproducts to coproducts in Ab. -/
structure Homology where
  obj : Space → Type
  [ab : ∀ Z, AddCommGroup (obj Z)]
  map : ∀ {U V}, Based U V → (obj U →+ obj V)
  congr : ∀ {U V} (f g : Based U V), same f g → map f = map g
  map_id : ∀ U, map (identity U) = AddMonoidHom.id (obj U)
  map_comp : ∀ {U V W} (f : Based U V) (g : Based V W),
    map (thenMap f g) = (map g).comp (map f)
  exactness : ∀ {U V W} (f : Based U V) (g : Based V W),
    Cofiber f g → (map f).range = (map g).ker
  coproduct : ∀ {J : Type} (F : J → Space) (W : Space) (ι : ∀ j, Based (F j) W),
    IsWedge F W ι → ∀ (G : Type) [AddCommGroup G] (k : ∀ j, obj (F j) →+ G),
      ∃! t : obj W →+ G, ∀ j, t.comp (map (ι j)) = k j

instance homologyAb (h : Homology) (Z : Space) : AddCommGroup (h.obj Z) := h.ab Z

/-- The inclusion of the image of h(g) has a left inverse in Ab. -/
def ImageSplits (h : Homology) (g : Based X B) : Prop :=
  ∃ r : h.obj B →+ (h.map g).range, ∀ y : (h.map g).range, r y.val = y

/-- A nonzero homology functor for which no cofiber sequence witnesses
the nonsplitting assumed in Kainen's argument. -/
theorem main :
    ∃ h : Homology, (∃ Z : Space, Nontrivial (h.obj Z)) ∧
      ∀ {A X B : Space} (f : Based A X) (g : Based X B), Cofiber f g → ImageSplits h g := by
  sorry

end OMA.S_mo_451766
