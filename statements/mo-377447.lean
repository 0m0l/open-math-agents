import Mathlib

/-!
# Finding the nearest Apollonian gasket

Source: https://mathoverflow.net/questions/377447
Credit: @sturdy4days

Manfred Weis asks for a minimum-total-length displacement of arbitrary
distinct points. We use the precise disk and Delaunay conditions in the
question. The statement asks for existence of the requested optimizer in
general. A negative answer obstructs any algorithm required to return
one for every input.

The output centers q determine the vectors uniquely by v i = q i - p i.
The cost is therefore the sum of lengths. Radii are strictly positive.
Interiors must be disjoint, and each edge must be covered by the union
of all closed disks. In particular, endpoint tangency is not assumed.

Use a Delaunay triangulation of the centers in their affine span. In the
plane choose any tiling by triangles with empty open circumdisks, using
all the centers. The sides must have no other center in their relative
interior. This is expressed by strict triangle inequalities in Clear.
A family is represented by a set of triples of indices. In dimension one
the edges are precisely the consecutive segments, also picked out by
Clear. The empty set and singleton have no edges. Ties in the Delaunay
triangulation may be resolved in favor of feasibility.
-/

namespace OMA.S_mo_377447
noncomputable section

abbrev Pt := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ}

def cost (p q : Fin n → Pt) : ℝ := ∑ i, dist (p i) (q i)

def OnLine (q : Fin n → Pt) : Prop :=
  ∃ s c b : ℝ, s^2 + c^2 = 1 ∧ ∀ i, s * q i 0 + c * q i 1 + b = 0

def Packing (q : Fin n → Pt) (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i j, i ≠ j → r i + r j ≤ dist (q i) (q j)

def Clear (q : Fin n → Pt) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → dist (q i) (q j) < dist (q i) (q k) + dist (q k) (q j)

def Covered (q : Fin n → Pt) (r : Fin n → ℝ) (i j : Fin n) : Prop :=
  ∀ x ∈ segment ℝ (q i) (q j), ∃ k, dist x (q k) ≤ r k


abbrev Face (n : ℕ) := Fin n × Fin n × Fin n
def vertices (t : Face n) : Set (Fin n) := {t.1, t.2.1, t.2.2}
def tile (q : Fin n → Pt) (t : Face n) : Set Pt :=
  convexHull ℝ (q '' vertices t)

-- Indexed form of the empty circle and tiling conditions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/statements/mo-500316.lean#L37-L39 (via LTS Wiki)
def DelaunayFace (q : Fin n → Pt) (t : Face n) : Prop :=
  Clear q t.1 t.2.1 ∧ Clear q t.2.1 t.2.2 ∧ Clear q t.2.2 t.1 ∧
    ∃ (o : Pt) (ρ : ℝ), (∀ i ∈ vertices t, dist (q i) o = ρ) ∧
      ∀ j, ρ ≤ dist (q j) o

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/statements/mo-500316.lean#L43-L48 (via LTS Wiki)
def Tiling (q : Fin n → Pt) (T : Set (Face n)) : Prop :=
  T.Nonempty ∧ (∀ t ∈ T, DelaunayFace q t) ∧
  (⋃ t ∈ T, tile q t) = convexHull ℝ (Set.range q) ∧
  (∀ i, ∃ t ∈ T, i ∈ vertices t) ∧
  ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint (interior (tile q t)) (interior (tile q u))

def Feasible (q : Fin n → Pt) : Prop :=
  ∃ r, Packing q r ∧
    ((OnLine q ∧ ∀ i j, Clear q i j → Covered q r i j) ∨
     (¬ OnLine q ∧ ∃ T, Tiling q T ∧ ∀ t ∈ T,
       Covered q r t.1 t.2.1 ∧ Covered q r t.2.1 t.2.2 ∧ Covered q r t.2.2 t.1))

/-- For every input there exists an admissible displacement with least total length. -/
theorem main : ∀ (n : ℕ) (p : Fin n → Pt), Function.Injective p →
    ∃ q, Feasible q ∧ ∀ q', Feasible q' → cost p q ≤ cost p q' := by
  sorry

end
end OMA.S_mo_377447
