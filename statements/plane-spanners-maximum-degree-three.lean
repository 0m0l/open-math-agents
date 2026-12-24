import Mathlib

/-!
# Universal constant stretch for plane spanners of maximum degree three

Source: https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html
Credit: @SkylerIreland

Does there exist a real constant `C` such that every finite point set `P` in the Euclidean plane
has a plane straight-line graph with vertex set exactly `P` and maximum degree at most `3` in which
every two vertices `u, v` are joined by a path of Euclidean length at most `C |uv|`? A plane
straight-line graph has straight segments as edges, meeting only at common endpoints; no extra
(Steiner) vertices are allowed.

The plane is `EuclideanSpace ℝ (Fin 2)`. A graph on `P` is a simple graph on the points of `P`, the
edge `uv` being the segment from `u` to `v`. The length of a walk is the sum of the lengths of its
edges; a shortest walk between two vertices is a path, so asking for a walk changes nothing.
-/

namespace OMA.S_plane_spanners_maximum_degree_three

/-- The Euclidean plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- `G` is plane: two different edges meet only in common endpoints. -/
def IsPlane {P : Finset E} (G : SimpleGraph P) : Prop :=
  ∀ a b c d : P, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    segment ℝ (a : E) b ∩ segment ℝ (c : E) d ⊆ ({(a : E), (b : E)} : Set E) ∩ {(c : E), (d : E)}

/-- The Euclidean length of a walk. -/
noncomputable def len {P : Finset E} {G : SimpleGraph P} {u v : P} (w : G.Walk u v) : ℝ :=
  (w.darts.map fun d => dist (d.fst : E) d.snd).sum

theorem main : ∃ C : ℝ, ∀ P : Finset E, ∃ G : SimpleGraph P, IsPlane G ∧
    (∀ v, (G.neighborSet v).ncard ≤ 3) ∧
      ∀ u v : P, ∃ w : G.Walk u v, len w ≤ C * dist (u : E) v := by
  sorry

end OMA.S_plane_spanners_maximum_degree_three
