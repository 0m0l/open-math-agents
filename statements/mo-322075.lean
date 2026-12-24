import Mathlib

/-!
# Graphs that are not locally nonplanar

Source: https://mathoverflow.net/questions/322075/locally-nonplanar-graph
Credit: @pankajarm

The question calls a 3-connected graph `G` locally nonplanar (first named almost planar) when
`G` has a 2-connected spanning subgraph `H` together with a drawing in the plane where `H` is
drawn without crossings and every crossing edge is a chord of a face of `H`, i.e. all crossings
and all crossing edges sit inside faces of `H`. One of the questions asked is whether some
graphs fall outside this class. We formalize that question with the answer yes: there is a
finite 3-connected graph that is not locally nonplanar. The remaining parts of the post (names
used in the literature, a description of the class) are requests for references and are not
formalized.

Reading choices.
* Graphs are finite simple graphs on a finite vertex type. For `k : ℕ`, `G` is `k`-vertex-connected
  when it has more than `k` vertices and removing any finite set of fewer than `k` vertices
  leaves a connected induced graph. Spanning subgraph of `G` means a graph `H ≤ G` on the same
  vertices.
* Plane drawings of `H` are encoded combinatorially by rotation systems: a permutation `next` of
  the darts (oriented edges) of `H` that fixes the tail of each dart and whose restriction to the
  darts out of any vertex is one cycle (the clockwise order around that vertex). The boundary
  walks of the faces are the orbits of the face step `(u, v) ↦ next (v, u)`. For a connected
  graph the rotation systems with `V + F = E + 2` (Euler's formula for the sphere) correspond
  exactly to the plane embeddings up to homeomorphism (Heffter-Edmonds-Ringel rotation
  principle, see Mohar-Thomassen, Graphs on Surfaces, Chapter 3). Two vertices are
  on a common face when darts leaving them lie on the same face orbit.
* Since all crossings are inside faces of `H`, no edge of `G` meets an edge of `H` in its
  interior, so each edge of `G` not in `H` runs inside a single face of `H` and both its ends
  lie on that face. Conversely any two vertices on a common face can be joined by a chord drawn
  in that face. Hence `G` is locally nonplanar exactly when some 2-connected spanning `H` has a
  spherical rotation system for which the ends of each edge of `G` outside `H` share a face.
  This reading does not depend on whether only crossing edges, or all extra edges, are asked to
  be chords.
-/

namespace OMA.S_mo_322075

/-- `G` is `k`-vertex-connected: more than `k` vertices, and removing any finite set of fewer
than `k` vertices leaves a connected induced graph. -/
def KVertexConnected {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- A rotation system on `H`: a permutation of the darts fixing tails, which is a single cycle
on the darts leaving any given vertex. -/
structure Rotation {V : Type} (H : SimpleGraph V) where
  next : Equiv.Perm H.Dart
  tail_next : ∀ d, (next d).fst = d.fst
  one_cycle_at : ∀ d e : H.Dart, d.fst = e.fst → next.SameCycle d e

namespace Rotation

variable {V : Type} {H : SimpleGraph V} (ρ : Rotation H)

/-- Face step: reverse the dart, then turn to the next dart at its new tail. -/
def faceStep : Equiv.Perm H.Dart :=
  (Function.Involutive.toPerm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_involutive).trans
    ρ.next

/-- Number of faces: the number of orbits of the face step. -/
noncomputable def faceCount : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ.faceStep))

/-- The rotation system is spherical (a plane embedding): `V + F = E + 2`. -/
def Spherical [Fintype V] : Prop :=
  Fintype.card V + ρ.faceCount = Nat.card H.edgeSet + 2

/-- The vertices `u` and `v` lie on the boundary of a common face. -/
def ShareFace (u v : V) : Prop :=
  ∃ d e : H.Dart, d.fst = u ∧ e.fst = v ∧ ρ.faceStep.SameCycle d e

end Rotation

/-- `G` is locally nonplanar: some 2-connected spanning subgraph `H` admits a plane embedding in
which each edge of `G` not in `H` joins two vertices on a common face of `H`. -/
def IsLocallyNonplanar {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ KVertexConnected 2 H ∧
    ∃ ρ : Rotation H, ρ.Spherical ∧
      ∀ u v : V, G.Adj u v → ¬ H.Adj u v → ρ.ShareFace u v

/-- Some finite 3-connected graph is not locally nonplanar. -/
theorem main :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      KVertexConnected 3 G ∧ ¬ IsLocallyNonplanar G := by
  sorry

end OMA.S_mo_322075
