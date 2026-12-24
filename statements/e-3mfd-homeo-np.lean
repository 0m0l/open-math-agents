import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# Is homeomorphism of 3-manifolds in NP?

Source: https://arxiv.org/abs/1907.01675
Credit: @592pmp4wyd-dot

Given two triangulated compact 3-manifolds, is there a polynomial-size
certificate, checkable in polynomial time, that they are homeomorphic?

This is stated as NP membership of the promise problem.  A triangulation
is presented in the standard way for this question: finitely many
tetrahedra whose triangular faces are glued in pairs by affine maps
(some faces may be left unglued, forming boundary).  The realization is
the quotient of the disjoint union of standard tetrahedra by those face
gluings, with the quotient topology; it is automatically compact, being
a quotient of a finite disjoint union of compact tetrahedra.  The
promise `IsMfd3` says the face pairing is reciprocal, the realization
is Hausdorff, and every point has a neighbourhood homeomorphic to an
open subset of `ℝ³` or of a closed half-space in `ℝ³`, i.e. the
realization is a compact 3-manifold, possibly with boundary (the empty
and disconnected cases are included).

The input encoding writes the number of tetrahedra in unary, a
delimiter, then for each face slot either a single `false` (unglued) or
`true` followed by the partner tetrahedron, partner face and the vertex
bijection in fixed-width binary.  The verifier is a deterministic
polynomial-time machine (Mathlib's `TM2` model, reading the input bits
directly and outputting one bit) applied to the unambiguous `pack`
encoding of the pair of triangulations followed by `pack` of the
certificate.  The statement asks for one verifier and constants such
that, for every promised pair, the realizations are homeomorphic
exactly when some certificate of polynomial length makes the verifier
accept.
-/

namespace OMA.S_e_3mfd_homeo_np

/-- A face gluing: the partner tetrahedron, the partner face (indexed by
its missing vertex), and the bijection between the three vertices of
this face and the three vertices of the partner face, both listed in
increasing vertex order. -/
structure Attachment (t : ℕ) where
  tet : Fin t
  face : Fin 4
  perm : Fin 3 → Fin 3

/-- A triangulated space presented by `count` tetrahedra with some of
their faces glued in pairs.  A face slot is a pair `(tetrahedron, face)`
with the face indexed by its missing vertex; `pairing` says what it is
glued to, or `none` for a boundary face. -/
structure Triangulation where
  count : ℕ
  pairing : Fin count × Fin 4 → Option (Attachment count)

/-- The face pairing is reciprocal: no face is glued to itself, glued
faces point back at each other, and the vertex bijections are inverse
to each other. -/
def Reciprocal (T : Triangulation) : Prop :=
  ∀ s a, T.pairing s = some a → (a.tet, a.face) ≠ s ∧
    ∃ b, T.pairing (a.tet, a.face) = some b ∧ b.tet = s.1 ∧ b.face = s.2 ∧
      (∀ i : Fin 3, b.perm (a.perm i) = i) ∧ ∀ i : Fin 3, a.perm (b.perm i) = i

/-- The standard tetrahedron in barycentric coordinates. -/
abbrev Tetrahedron := {x : Fin 4 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Two points of the disjoint union of tetrahedra are directly glued
when they lie on paired faces (the missing barycentric coordinate is
`0`) and their remaining barycentric coordinates match under the
vertex bijection of the gluing. -/
def Glues (T : Triangulation) (x y : Fin T.count × Tetrahedron) : Prop :=
  ∃ (f : Fin 4) (a : Attachment T.count),
    T.pairing (x.1, f) = some a ∧ y.1 = a.tet ∧
      x.2.val f = 0 ∧ y.2.val a.face = 0 ∧
      ∀ i : Fin 3, x.2.val (f.succAbove i) = y.2.val (a.face.succAbove (a.perm i))

/-- The geometric realization: the disjoint union of the tetrahedra
with glued faces identified, with the quotient topology. -/
abbrev Realization (T : Triangulation) :=
  Quotient (Relation.EqvGen.setoid (Glues T))

/-- A closed half-space in three-space, the local model at boundary
points of a 3-manifold with boundary. -/
abbrev HalfSpace := {x : Fin 3 → ℝ // 0 ≤ x 0}

/-- The point `x` has a neighbourhood homeomorphic to an open subset
of the model space `E`. -/
def HasChartAt {X : Type} [TopologicalSpace X] (x : X) (E : Type)
    [TopologicalSpace E] : Prop :=
  ∃ (U : Set X) (V : Set E), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

/-- The promise: the triangulation presents a compact 3-manifold,
possibly with boundary.  Compactness is automatic for the realization,
so the promise is reciprocity of the gluing, Hausdorffness, and the
local Euclidean or half-space condition at every point. -/
def IsMfd3 (T : Triangulation) : Prop :=
  Reciprocal T ∧ T2Space (Realization T) ∧
    ∀ x : Realization T, HasChartAt x (Fin 3 → ℝ) ∨ HasChartAt x HalfSpace

/-- `value` in binary, most significant bit first, padded to `width`
bits. -/
def fixedBits (width value : ℕ) : List Bool :=
  (List.range width).reverse.map value.testBit

/-- Encoding of a triangulation: the tetrahedron count in unary, a
`false` delimiter, then every face slot in order.  An unglued slot is
a single `false`; a glued slot is `true` followed by the partner
tetrahedron in `Nat.log 2 count + 1` bits, the partner face in 2 bits,
and the three values of the vertex bijection in 2 bits each. -/
def encode (T : Triangulation) : List Bool :=
  let slot : Fin T.count × Fin 4 → List Bool := fun s =>
    match T.pairing s with
    | none => [false]
    | some a =>
        [true] ++ fixedBits (Nat.log 2 T.count + 1) a.tet.val ++
          fixedBits 2 a.face.val ++
          (List.ofFn fun i : Fin 3 => fixedBits 2 (a.perm i).val).flatten
  List.replicate T.count true ++ false ::
    (List.ofFn fun i : Fin T.count =>
      (List.ofFn fun f : Fin 4 => slot (i, f)).flatten).flatten

/-- Unambiguous encoding of one part of a tuple: the length in unary
(`true` repeated), a `false` separator, then the bits themselves. -/
def pack (x : List Bool) : List Bool :=
  List.replicate x.length true ++ false :: x

/-- Homeomorphism of compact triangulated 3-manifolds is in NP: there
are a deterministic polynomial-time verifier and constants `c`, `k`
such that for every pair of triangulations promised to present compact
3-manifolds, the realizations are homeomorphic exactly when some
certificate of length at most `(c + 1) * (|input| + 1) ^ k` makes the
verifier accept the encoded pair together with the certificate. -/
theorem main :
    ∃ (V : List Bool → Bool) (c k : ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool V) ∧
      ∀ T U : Triangulation, IsMfd3 T → IsMfd3 U →
        (Nonempty (Realization T ≃ₜ Realization U) ↔
          ∃ w : List Bool,
            w.length ≤ (c + 1) * ((pack (encode T) ++ pack (encode U)).length + 1) ^ k ∧
              V (pack (encode T) ++ pack (encode U) ++ pack w) = true) := by
  sorry

end OMA.S_e_3mfd_homeo_np
