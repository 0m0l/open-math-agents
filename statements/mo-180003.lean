import Mathlib

/-!
# Piecewise linear disks in flat graph embeddings

Source: https://mathoverflow.net/questions/180003 (Hooman, 2014-09-03; CC BY-SA).
Credit: @Toolbloxindex

For a fixed piecewise linear embedding of a graph in real three-space, suppose each
cycle bounds a topologically embedded disk whose interior misses the embedded graph.
“Can I assume that these disks are also embedded in $\mathbb{R}^3$ piece-wise linearly?”
The claim is that each cycle has such a disk with a piecewise linear embedding.

Conventions: A finite graph is represented by Mathlib's `SimpleGraph` on `Fin n` for
`n : ℕ`, with subdivisions available to represent loops and parallel edges. Its
geometric realization has coordinate unit vectors as vertices and straight segments
as edges. Cycles are closed Mathlib walks satisfying `IsCycle`. Real three-space is
`Fin 3 → ℝ`. A disk is parametrized by the closed real triangle with vertices
`(0, 0)`, `(1, 0)`, and `(0, 1)`, with its three sides as boundary. Embeddings
are expressed as continuous injective maps on their compact domains. Piecewise linear
means affine on each member of a finite cover by convex polytopes, using Mathlib's
`convexHull` and `AffineMap`.

Not stated here: The linkless embedding theorem and the application of Dehn's lemma
suggested in the comments.
-/

namespace OMA.S_mo_180003

/-- Real three-space with its product topology. -/
abbrev Space := Fin 3 → ℝ

/-- The coordinate unit vector for a vertex in the graph realization. -/
def vertexPoint {n : ℕ} (u : Fin n) : Fin n → ℝ :=
  fun v => if v = u then 1 else 0

/-- The standard geometric realization, including isolated vertices. -/
def graphRealization {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  Set.range vertexPoint ∪
    {x | ∃ u v, G.Adj u v ∧ x ∈ segment ℝ (vertexPoint u) (vertexPoint v)}

/-- The union of the realized edge segments traversed by a walk. -/
def walkRealization {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) : Set (Fin n → ℝ) :=
  {x | ∃ e ∈ p.darts, x ∈ segment ℝ (vertexPoint e.fst) (vertexPoint e.snd)}

/-- The standard closed triangle used as the model of the closed disk. -/
def disk : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- The three closed sides of the model triangle. -/
def diskBoundary : Set (ℝ × ℝ) :=
  {x ∈ disk | x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 1}

/-- A map on a polyhedron is piecewise affine if it is affine on each of finitely
many convex polytopes covering the domain. -/
def IsPiecewiseAffineOn {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (s : Set E) (f : E → F) : Prop :=
  ∃ pieces : Finset (Finset E),
    s = {x | ∃ t ∈ pieces, x ∈ convexHull ℝ (↑t : Set E)} ∧
      ∀ t ∈ pieces, ∃ a : E →ᵃ[ℝ] F, Set.EqOn f a (convexHull ℝ (↑t : Set E))

/-- A topologically embedded disk with the given cycle as its boundary and with
interior disjoint from the realized graph. -/
def IsSpanningDisk (graph cycle : Set Space) (d : ℝ × ℝ → Space) : Prop :=
  ContinuousOn d disk ∧ Set.InjOn d disk ∧ d '' diskBoundary = cycle ∧
    Disjoint (d '' (disk \ diskBoundary)) graph

/-- Every cycle of the given spatial graph bounds a topologically embedded disk
whose interior is disjoint from the graph. -/
def IsFlat {n : ℕ} (G : SimpleGraph (Fin n)) (f : (Fin n → ℝ) → Space) : Prop :=
  ∀ (v : Fin n) (p : G.Walk v v),
    (p.IsCycle → ∃ d : ℝ × ℝ → Space,
      IsSpanningDisk (f '' graphRealization G) (f '' walkRealization p) d)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : (Fin n → ℝ) → Space),
      ((ContinuousOn f (graphRealization G) ∧ Set.InjOn f (graphRealization G) ∧
        IsPiecewiseAffineOn (graphRealization G) f) →
        (IsFlat G f →
          ∀ (v : Fin n) (p : G.Walk v v),
            (p.IsCycle → ∃ d : ℝ × ℝ → Space,
              IsSpanningDisk (f '' graphRealization G) (f '' walkRealization p) d ∧
                IsPiecewiseAffineOn disk d))) := by
  sorry

end OMA.S_mo_180003
