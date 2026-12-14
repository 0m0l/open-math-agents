import Mathlib

/-!
Source: https://mathoverflow.net/questions/414930

This answers the final question, which asks what Choice principles follow from
an extending linear order. The author's clarification excludes class
parameters from the set axioms. Every set-sized model of ZF therefore admits
the class expansion proved below. Each sentence in the pure set language has
the same interpretation in the expansion, since its set domain and membership
are preserved. By first-order completeness, the theory with the extending
linear order has exactly the same pure set consequences as ZF.

The construction takes all external subsets of the set model as classes and
uses the order-extension theorem in the metatheory. This supplies a class
relation in the expansion without imposing a choice principle on the set model.

The input is the semantic reduct of an arbitrary model of ZF to the operations
and facts used below. The rank is the model's von Neumann rank and the pairing
is its Kuratowski pairing. Internal injections require graphs that are sets of
the model. The existence of the least-rank witnesses and of their Scott sets is
the Scott construction in ZF. Mutual internal injections express equipotence
by the Cantor–Schröder–Bernstein theorem of ZF. No external well-foundedness of
the model's membership or of its entire rank order is required.
-/

universe u

namespace OMA.S_mo_414930

/-- A graph is required to exist in the original set sort. -/
def InternalInjection {V : Type u} (mem : V → V → Prop)
    (orderedPair : V × V ↪ V) (a b : V) : Prop :=
  ∃ graph : V,
    (∀ p, mem p graph → ∃ x y, mem x a ∧ mem y b ∧ p = orderedPair (x, y)) ∧
    (∀ x, mem x a → ∃! y, mem (orderedPair (x, y)) graph) ∧
    (∀ x x' y, mem (orderedPair (x, y)) graph → mem (orderedPair (x', y)) graph → x = x')

def SameSize {V : Type u} (mem : V → V → Prop) (orderedPair : V × V ↪ V)
    (a b : V) : Prop :=
  InternalInjection mem orderedPair a b ∧ InternalInjection mem orderedPair b a

def LeastRankRepresentative {V : Type u} (mem : V → V → Prop)
    (orderedPair : V × V ↪ V) (rank : V → V) (a x : V) : Prop :=
  SameSize mem orderedPair x a ∧
    ∀ y, SameSize mem orderedPair y a → ¬ mem (rank y) (rank x)

/-- The set sort and the semantic ZF facts needed to construct Scott cardinals. -/
structure SetModel (V : Type u) where
  mem : V → V → Prop
  orderedPair : V × V ↪ V
  rank : V → V
  extensionality : ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b
  identity : ∀ a, InternalInjection mem orderedPair a a
  compose : ∀ {a b c}, InternalInjection mem orderedPair a b →
    InternalInjection mem orderedPair b c → InternalInjection mem orderedPair a c
  leastRank : ∀ a, ∃ x, LeastRankRepresentative mem orderedPair rank a x
  scottSet : ∀ a, ∃ c, ∀ x, mem x c ↔ LeastRankRepresentative mem orderedPair rank a x

/-- The Scott cardinal is an actual set of least-rank representatives. -/
def IsScottCode {V : Type u} (M : SetModel V) (a c : V) : Prop :=
  ∀ x, M.mem x c ↔ LeastRankRepresentative M.mem M.orderedPair M.rank a x

def ScottCardinals {V : Type u} (M : SetModel V) := {c : V // ∃ a, IsScottCode M a c}

def CardinalLE {V : Type u} (M : SetModel V) (c d : ScottCardinals M) : Prop :=
  ∃ a b, IsScottCode M a c.1 ∧ IsScottCode M b d.1 ∧
    InternalInjection M.mem M.orderedPair a b

/-- A full class expansion satisfies the stated predicative comprehension.
Set membership in a class is typed, and sets embed as their member classes. -/
structure ClassExpansion {V : Type u} (M : SetModel V) where
  Class : Type u
  member : V → Class → Prop
  setAsClass : V ↪ Class
  preservesMembership : ∀ x a, member x (setAsClass a) ↔ M.mem x a
  extensionality : ∀ A B, (∀ x, member x A ↔ member x B) → A = B
  comprehension : ∀ p : V → Prop, ∃ A, ∀ x, member x A ↔ p x

/-- The relation is coded by a single class of ordered pairs. -/
def ClassCardinalRelation {V : Type u} {M : SetModel V}
    (C : ClassExpansion M) (R : C.Class) (a b : ScottCardinals M) : Prop :=
  C.member (M.orderedPair (a.1, b.1)) R

theorem main : ∀ (V : Type u) (M : SetModel V),
    ∃ (C : ClassExpansion M) (R : C.Class),
      IsLinearOrder (ScottCardinals M) (ClassCardinalRelation C R) ∧
      (∀ a b, CardinalLE M a b → ClassCardinalRelation C R a b) ∧
      (∀ z, C.member z R →
        ∃ a b : ScottCardinals M, z = M.orderedPair (a.1, b.1)) ∧
      ∀ φ : (V → V → Prop) → Prop,
        φ (fun x a => C.member x (C.setAsClass a)) ↔ φ M.mem := by
  sorry

end OMA.S_mo_414930
