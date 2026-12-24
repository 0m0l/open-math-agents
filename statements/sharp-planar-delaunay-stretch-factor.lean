import Mathlib

/-!
# The exact stretch factor of planar Delaunay triangulations

Source: https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html
Credit: @nlhoahiep

Question, as the problem states it: "For a finite noncollinear set S in the Euclidean plane, let T be
a Delaunay triangulation of S, allowing every valid choice of diagonals in cocircular cells. Give
each edge its Euclidean length. For distinct u,v in S, let d_T(u,v) be their shortest-path distance
in T. Determine the supremum of d_T(u,v)/‖u−v‖₂ over all such S,T,u,v."
The problem reports that an unreviewed December 2026 deposit "claims to characterise the exact value,
between 1.5934986018 and 1.5934986019"; `main` states that the supremum lies in that interval
(the general bounds in the literature are 1.5932 from below and 1.5949 from above).

Conventions:
* Points are in `EuclideanSpace ℝ (Fin 2)`; `S : Finset` is noncollinear when three of its points
  are affinely independent.
* A triangulation is given by its edge set: a symmetric, loopless relation `E` on the points of `S`.
  `IsDelaunay S E` asks the defining empty-circle property on both sides: every edge of `E` has some
  open disk through its endpoints containing no point of `S` (so cocircular cells may be cut either
  way), and no pair of points with such a disk is missing from `E`.
* `distT S E u v` is the shortest-path distance in the graph `E` with Euclidean edge lengths, as the
  infimum over walks of the sum of the lengths of their edges.
* `stretch` is the supremum, over all `S`, `E`, and distinct `u, v ∈ S`, of
  `distT S E u v / ‖u − v‖`.

`main` states the claimed value of the supremum. Its negation disproves that claim.
-/

namespace OMA.S_sharp_planar_delaunay_stretch_factor

/-- Points of the plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The open disk with centre `o` and radius `r`. -/
def openDisk (o : Pt) (r : ℝ) : Set Pt := {x | dist x o < r}

/-- Some open disk through `u` and `v` contains no point of `S`. -/
def HasEmptyDisk (S : Finset Pt) (u v : Pt) : Prop :=
  ∃ (o : Pt) (r : ℝ), dist u o = r ∧ dist v o = r ∧ ∀ w ∈ S, w ∉ openDisk o r

/-- `E` is (the edge set of) a Delaunay triangulation of `S`, with either diagonal allowed in a
cocircular cell. -/
def IsDelaunay (S : Finset Pt) (E : Pt → Pt → Prop) : Prop :=
  (∀ u v, E u v → E v u) ∧ (∀ u, ¬ E u u) ∧ (∀ u v, E u v → u ∈ S ∧ v ∈ S) ∧
    (∀ u v, E u v → HasEmptyDisk S u v) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → HasEmptyDisk S u v → E u v

/-- The length of a walk along edges of `E`. -/
noncomputable def walkLength : List Pt → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: w => dist u v + walkLength (v :: w)

/-- `p` is a walk from `u` to `v` along edges of `E`. -/
def IsWalk (E : Pt → Pt → Prop) (u v : Pt) (p : List Pt) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ ∀ i : ℕ, ∀ h : i + 1 < p.length, E p[i] p[i + 1]

open Classical in
/-- The shortest-path distance from `u` to `v` in the triangulation. -/
noncomputable def distT (E : Pt → Pt → Prop) (u v : Pt) : ℝ :=
  sInf {d | ∃ p, IsWalk E u v p ∧ d = walkLength p}

open Classical in
/-- The stretch factor of planar Delaunay triangulations. -/
noncomputable def stretch : ℝ :=
  sSup {t | ∃ (S : Finset Pt) (E : Pt → Pt → Prop) (u : Pt) (v : Pt),
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, AffineIndependent ℝ ![p, q, r]) ∧ IsDelaunay S E ∧
      u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ t = distT E u v / dist u v}

/-- The exact stretch factor, as the December 2026 deposit characterises it. -/
theorem main : 1.5934986018 ≤ stretch ∧ stretch ≤ 1.5934986019 := by
  sorry

end OMA.S_sharp_planar_delaunay_stretch_factor
