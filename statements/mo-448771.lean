import Mathlib

/-!
Source: https://mathoverflow.net/questions/448771
Reference: Xuexing Lu, *Causal-net category*, arXiv:2201.08963v5 (6 May 2023),
https://arxiv.org/pdf/2201.08963v5. Credit: @kent234535.

The map on endomorphisms in Theorem 1.2.1 is noninjective for the closed
construction and nonsurjective for the open construction.

**The fibers in v5, Section 1.2.** Let S be the discrete category on
M = (Z/2) × ℕ, with tensor given by addition and tensor unit 0 in M. Every
finite acyclic directed multigraph admits a topological numbering of its vertices
and an enumeration of its edges, so it has a presentation `Net`. The tensor of
an incident edge family is its sum, including the empty sum 0. In S there is
exactly one vertex arrow when the incoming and outgoing sums agree and no arrow
otherwise. Thus a closed diagram, modulo polarization, is exactly `Flow`.

In the canonical zero extension, denote the new object by ⊥₀, represented by
`⊤` in `WithTop M`. Its tensor with any object is ⊥₀. The old identities stay
in the extension, and each ordered pair of objects has a new zero arrow through
⊥₀. The identity at ⊥₀ is its zero arrow. Consequently a vertex arrow has a
Boolean coordinate: false selects the zero arrow and true selects an old
identity. The latter exists precisely when the two sums agree and are old
objects. Composition with a zero arrow factors through ⊥₀, and tensoring a
zero arrow with another arrow also factors through ⊥₀ by tensor absorption.
Thus composition and tensor of arrows both combine their flags by conjunction.

For the external gauge, permuting any incoming or outgoing list leaves the
sum unchanged and its symmetry is the identity of that sum (including the
identity of ⊥₀). The external conjugation therefore fixes the vertex flag,
and it keeps edge labels by definition. For the internal gauge, the old and
new labels on each edge are permutations of the same tensor factors. They
are equal as objects and the indicated symmetry is their identity. Its
conjugations leave every flag unchanged. Conversely, equal data in these
coordinates represent diagrams related by an external gauge: choose the
permutations between their orders at every vertex and use the identity
symmetries. Any admissible data give a representative by choosing any orders.
These arguments identify the two gauge quotients with `Flow` and `OpenDiagram`
respectively. `OpenDiagram.toOpenData` is injective since its omitted field is
only a proof of admissibility. The zero convention depicts boundary vertices
with zero arrows as absent in progressive diagrams. The fiber in v5 is the
gauge quotient on the fixed net, with the admissible zero flags described above.

**The maps on these fibers in v5, Section 1.1.** A functor of path categories
is specified by its vertex map and the directed image path of each edge, as in
`CauMap`. Relabeling a net transports its edge labels and vertex arrows along
the bijections. In each elementary move below, untouched coordinates are
transported unchanged. The tensor unit here is the original object 0 in M,
so its identity has flag true in the zero extension.

1. Subdividing e puts its old label x on both segments and inserts Id_x at
   the new vertex. Its flag is true exactly when x is old. For the all-unit
   input the segments have label 0 and the new flag is true.
2. Inserting an edge between existing vertices puts the tensor unit 0 on it
   by the unit convention. At its endpoints the old arrow is transported by
   unitors and, if necessary, symmetries moving the new factor to the chosen
   slot. These are identities at the old tensor sums since adding 0 leaves
   them unchanged. This keeps the endpoint flags and gives an all-unit output
   on an all-unit input.
3. Inserting an isolated vertex leaves the old diagram intact. Both sums at
   the new vertex are empty, and the unit and identity conventions give Id_0,
   whose flag is true. Hence the all-unit diagram extends to the new net.
4. Merging two vertices tensors their arrows, with permutations for the
   chosen orders. The edge labels are carried over and the merged flag is
   the conjunction of the two old flags. In particular true and true give true.
5. Coarse-graining parallel edges replaces their labels x, y by x + y.
   Reordering and regrouping the incident factors at the two endpoints leaves
   the tensor sums equal and transports each arrow by identity isomorphisms.
   The flags stay the same, and on the all-unit diagram the new label is 0 + 0.
6. Contracting the single edge between two vertices composes their arrows
   along that edge. With other incident edges present, one tensors with
   identities on the side wires and reorders before composing. If either
   old arrow is zero, the result is zero. If both flags are true, every
   incident edge label is old since a sum containing ⊥₀ equals ⊥₀. All side
   identities are then old identities and the composite is an old identity.
   Thus the new flag is the conjunction, true on the all-unit diagram.

For an arbitrary path functor f, the subdivision–coarse-graining–embedding
factorization of v5, Theorem 3.4.3, gives the coordinate formulas as follows.
First the subdivision gives each original edge its own copy of its nonempty
image path and labels every segment by the original label. Its intermediate
vertices carry the identities of those labels. The coarse-graining can be
performed by the moves in Theorem 3.4.4. Each surviving target edge combines
exactly the copied segments lying over it, by summing their labels. A directed
path in a DAG visits each edge at most once, so each original label is counted
once per target edge on its image path. A collapsed edge has empty image and
contributes no surviving label. Each coarse-grained vertex combines the flags
of exactly the vertices above it by conjunction. Those vertices consist of
original vertices mapped there and one intermediate vertex for each image
path through it strictly between its endpoints. In the final embedding, an
edge outside the image gets label 0, the empty sum, and a vertex outside the
image gets the identity of the unit, the empty conjunction. Adding incident
unit edges during the embedding leaves this flag true. Therefore the edge
formula is exactly `CauMap.edgeAction` for both versions, and the flag formula
is exactly `CauMap.openAction` for legal open inputs. The latter computes the
coordinates of the actual image; the proof of admissibility is part of the
fiber description and is immaterial for comparing images. By v5 Theorem
3.4.5 the generator checks cover every morphism, and the coordinate formulas
establish the same preservation directly for all `CauMap`s in Lean.

**Endomorphisms and the witnesses.** A strong symmetric monoidal functor from S
to itself is exactly an additive endomorphism of M: the required isomorphisms
force the unit and sum laws, and their coherence is automatic for identities.
Its zero extension fixes ⊥₀, preserves the arrow flags, and applies the
endomorphism to the old labels. In the closed version the nonnegative weight
of every edge is zero by balance and induction along the topological order.
The identity and weight erasure therefore induce identical maps on all closed
fibers. The open transformation sends every diagram to the all-unit diagram
on its net. The preservation above establishes naturality. On the two-edge
path, take the open diagram with all edge labels ⊥₀ and all vertex flags false.
Every zero-extended monoidal endomorphism still gives ⊥₀ on both edges, while
the transformation gives the original tensor unit there.
-/

open scoped BigOperators

namespace OMA.S_mo_448771

structure Net where
  n : ℕ
  m : ℕ
  source : Fin m → Fin n
  target : Fin m → Fin n
  forward : ∀ e, source e < target e

def incoming (G : Net) (v : Fin G.n) : Finset (Fin G.m) :=
  Finset.univ.filter fun e => G.target e = v

def outgoing (G : Net) (v : Fin G.n) : Finset (Fin G.m) :=
  Finset.univ.filter fun e => G.source e = v

/-- Paths in the free category of the net, including the length-zero paths. -/
inductive Path (G : Net) : Fin G.n → Fin G.n → Type where
  | nil (v : Fin G.n) : Path G v v
  | cons (e : Fin G.m) {w : Fin G.n} :
      Path G (G.target e) w → Path G (G.source e) w

def Path.edges {G : Net} {v w : Fin G.n} : Path G v w → List (Fin G.m)
  | .nil _ => []
  | .cons e p => e :: p.edges

/-- The intermediate vertices are the targets of all path segments except the last. -/
def Path.interior {G : Net} {v w : Fin G.n} (p : Path G v w) : List (Fin G.n) :=
  p.edges.dropLast.map G.target

/-- A functor of free path categories, specified on vertices and generating edges. -/
structure CauMap (G H : Net) where
  vertex : Fin G.n → Fin H.n
  path : ∀ e : Fin G.m, Path H (vertex (G.source e)) (vertex (G.target e))

/-- Objects of the discrete symmetric monoidal category. -/
abbrev Color := ZMod 2 × ℕ

/-- Closed decorations, with the unique vertex arrow expressed as a balance equation. -/
def Flow (G : Net) :=
  { label : Fin G.m → Color // ∀ v,
    (∑ e ∈ incoming G v, label e) = ∑ e ∈ outgoing G v, label e }

def eraseWeight : Color →+ Color where
  toFun x := (x.1, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

def mapFlow (f : Color →+ Color) (G : Net) (d : Flow G) : Flow G :=
  ⟨fun e => f (d.val e), fun v => by
    simpa only [map_sum] using congrArg f (d.property v)⟩

abbrev OpenColor := WithTop Color

/-- Coordinates for open decorations on a fixed net, before imposing the vertex typing rule. -/
structure OpenData (G : Net) where
  label : Fin G.m → OpenColor
  flag : Fin G.n → Bool

/-- A true flag is an old identity. A false flag is the formal zero arrow,
    which is also the identity at the adjoined object. -/
structure OpenDiagram (G : Net) extends OpenData G where
  valid : ∀ v, flag v = true →
    (∑ e ∈ incoming G v, label e) = (∑ e ∈ outgoing G v, label e) ∧
    (∑ e ∈ incoming G v, label e) ≠ ⊤

def extendColor (f : Color →+ Color) : OpenColor →+ OpenColor where
  toFun := WithTop.map f
  map_zero' := by
    change (↑(f 0) : OpenColor) = ↑(0 : Color)
    rw [map_zero]
  map_add' a b := WithTop.map_add f a b

/-- Apply the canonical zero extension of an original monoidal endomorphism. -/
def mapOpen (f : Color →+ Color) (G : Net) (d : OpenDiagram G) : OpenDiagram G where
  label e := extendColor f (d.label e)
  flag := d.flag
  valid v h := by
    obtain ⟨heq, htop⟩ := d.valid v h
    rw [← map_sum, ← map_sum, heq]
    refine ⟨rfl, ?_⟩
    change WithTop.map f (∑ e ∈ outgoing G v, d.label e) ≠ ⊤
    rw [← heq]
    simpa using htop

/-- The tensor unit is on every edge and its identity is at every vertex. -/
def unitDiagram (G : Net) : OpenDiagram G where
  label _ := 0
  flag _ := true
  valid _ _ := by simp

/-- The adjoined tensor zero is on every edge and the zero arrow is at every vertex. -/
def zeroDiagram (G : Net) : OpenDiagram G where
  label _ := ⊤
  flag _ := false
  valid _ := by simp

/-- An edge receives the tensor of the labels of the paths traversing it. -/
def CauMap.edgeAction {G H : Net} (f : CauMap G H) {A : Type*} [AddCommMonoid A]
    (label : Fin G.m → A) (e : Fin H.m) : A :=
  ∑ a ∈ Finset.univ.filter (fun a => e ∈ (f.path a).edges), label a

/-- Gauge coordinates of the open action. The flag combines original vertex
    arrows and the identities inserted at the intermediate path vertices. -/
def CauMap.openAction {G H : Net} (f : CauMap G H) (d : OpenData G) : OpenData H where
  label := f.edgeAction d.label
  flag v := decide ((∀ u, f.vertex u = v → d.flag u = true) ∧
    (∀ e, v ∈ (f.path e).interior → d.label e ≠ ⊤))

/-- The directed path with three vertices and two edges. -/
def witness : Net where
  n := 3
  m := 2
  source e := ⟨e.val, by omega⟩
  target e := ⟨e.val + 1, by omega⟩
  forward e := by change e.val < e.val + 1; omega

theorem main :
    (∃ a b : Color →+ Color, a ≠ b ∧ ∀ G, mapFlow a G = mapFlow b G) ∧
    (∃ app : (G : Net) → OpenData G → OpenData G,
      (∀ {G H : Net} (f : CauMap G H) (d : OpenData G),
        f.openAction (app G d) = app H (f.openAction d)) ∧
      (∀ G (d : OpenDiagram G), app G d.toOpenData = (unitDiagram G).toOpenData) ∧
      (∀ a : Color →+ Color,
        app witness (zeroDiagram witness).toOpenData ≠
          (mapOpen a witness (zeroDiagram witness)).toOpenData)) := by
  sorry

end OMA.S_mo_448771
