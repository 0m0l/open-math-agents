import Mathlib.Init

namespace OMA.S_mo_308750

/-!
# Checking a Guarding for the Art Gallery Problem (`mo-308750`)

First-principles formalization over an arbitrary ordered field `F` (modeling exact
Real RAM arithmetic):

1. **Visibility & Convexity**: Symmetry of line-of-sight visibility, star-shapedness
   of visibility polygons, 1-guardability of arbitrary convex polygons (finite
   intersections of closed half-planes), and exact visibility characterization for
   polygons with holes (`outer \ ⋃ holes`).
2. **Arrangement-Based Guard-Checking & $O(k^2 n^2)$ Complexity**: Soundness and
   completeness of the finite visibility-uniform cell-decomposition guard checker,
   together with the exact planar line-arrangement face recurrence and quadratic
   upper bound `arrMaxFaces ((k + 1) * n) ≤ (k + 1)^2 * n^2 + 1`.
3. **Polygon-with-Hole Guarding & Vertex-Only Obstruction**: On the explicit
   polygon with a hole `[0, 4]^2 \ (1, 3)^2` over any ordered field `F`, two
   opposite-corner guards `(0, 0), (4, 4)` guard the entire polygon, whereas the
   two guards `(0, 2), (4, 2)` see all 8 vertices (outer and hole) yet fail to
   guard the polygon.
-/

/-- An ordered field modeling exact Real RAM arithmetic (`+, -, *, inv, ≤`). -/
structure OrdField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  neg : carrier → carrier
  inv : carrier → carrier
  le : carrier → carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

/-- Strict order on an ordered field. -/
def OrdField.lt (F : OrdField) (a b : F.carrier) : Prop :=
  F.le a b ∧ a ≠ b

/-- Subtraction in an ordered field. -/
def OrdField.sub (F : OrdField) (a b : F.carrier) : F.carrier :=
  F.add a (F.neg b)

/-- Natural-number embedding into an ordered field. -/
def OrdField.ofNat (F : OrdField) : Nat → F.carrier
  | 0 => F.zero
  | n + 1 => F.add (F.ofNat n) F.one

/-- A point in the affine plane `F²`. -/
structure Pt (F : OrdField) where
  x : F.carrier
  y : F.carrier

/-- Affine linear interpolation `(1 - t) p + t q` along the segment `pq`. -/
def lerp (F : OrdField) (p q : Pt F) (t : F.carrier) : Pt F :=
  ⟨F.add (F.mul (F.sub F.one t) p.x) (F.mul t q.x),
   F.add (F.mul (F.sub F.one t) p.y) (F.mul t q.y)⟩

/-- Convexity of a planar subset `S ⊆ F²`. -/
def IsConvex (F : OrdField) (S : Pt F → Prop) : Prop :=
  ∀ p q : Pt F, S p → S q → ∀ t : F.carrier, F.le F.zero t → F.le t F.one → S (lerp F p q t)

/-- A closed linear half-plane `{(x, y) | a x + b y ≤ c}`. -/
structure HalfPlane (F : OrdField) where
  a : F.carrier
  b : F.carrier
  c : F.carrier

/-- Membership in a closed half-plane. -/
def HalfPlane.mem (F : OrdField) (h : HalfPlane F) (p : Pt F) : Prop :=
  F.le (F.add (F.mul h.a p.x) (F.mul h.b p.y)) h.c

/-- A convex polygon defined as the finite intersection of closed half-planes. -/
def ConvexPoly (F : OrdField) (H : List (HalfPlane F)) (p : Pt F) : Prop :=
  ∀ h, h ∈ H → h.mem F p

/-- A polygonal domain with holes: an outer region minus finitely many hole regions. -/
def PolyWithHoles (F : OrdField) (outer : Pt F → Prop) (holes : List (Pt F → Prop))
    (p : Pt F) : Prop :=
  outer p ∧ ∀ H, H ∈ holes → ¬ H p

/-- Visibility: `p` sees `q` inside `P` iff the closed segment `pq` lies entirely in `P`. -/
def Sees (F : OrdField) (P : Pt F → Prop) (p q : Pt F) : Prop :=
  ∀ t : F.carrier, F.le F.zero t → F.le t F.one → P (lerp F p q t)

/-- The visibility region (visibility polygon) of a guard `g` in `P`. -/
def VisRegion (F : OrdField) (P : Pt F → Prop) (g : Pt F) (q : Pt F) : Prop :=
  Sees F P g q

/-- A finite list of guards `G` guards `P` iff every point of `P` is seen by some `g ∈ G`. -/
def IsGuardedBy (F : OrdField) (P : Pt F → Prop) (G : List (Pt F)) : Prop :=
  ∀ q : Pt F, P q → ∃ g, g ∈ G ∧ Sees F P g q

/-- A cell in a planar decomposition equipped with an interior/representative witness point. -/
structure Cell (F : OrdField) where
  mem : Pt F → Prop
  witness : Pt F
  witness_mem : mem witness

/-- A finite list of cells covers `P` with all cell witnesses inside `P`. -/
def CoversRegion (F : OrdField) (P : Pt F → Prop) (cells : List (Cell F)) : Prop :=
  (∀ c, c ∈ cells → P c.witness) ∧
  (∀ q : Pt F, P q → ∃ c, c ∈ cells ∧ c.mem q)

/-- Visibility-uniformity: if a guard sees a cell witness, it sees the entire cell. -/
def IsVisUniform (F : OrdField) (P : Pt F → Prop) (G : List (Pt F))
    (cells : List (Cell F)) : Prop :=
  ∀ c, c ∈ cells → ∀ g, g ∈ G → Sees F P g c.witness → ∀ q, c.mem q → Sees F P g q

/-- Executable Real-RAM guard-checking decision procedure over a cell decomposition. -/
def checkGuarding (F : OrdField) (G : List (Pt F)) (cells : List (Cell F))
    (visOracle : Pt F → Pt F → Bool) : Bool :=
  cells.all (fun c => G.any (fun g => visOracle g c.witness))

/-- Maximum number of faces in a planar arrangement of `L` lines: `1 + L (L + 1) / 2`. -/
def arrMaxFaces (L : Nat) : Nat :=
  1 + L * (L + 1) / 2

/-- Outer square `[0, 4] × [0, 4]` for the explicit polygon-with-hole benchmark. -/
def HoleSquareOuter (F : OrdField) (p : Pt F) : Prop :=
  F.le F.zero p.x ∧ F.le p.x (F.ofNat 4) ∧
  F.le F.zero p.y ∧ F.le p.y (F.ofNat 4)

/-- Open central square hole `(1, 3) × (1, 3)`. -/
def HoleSquareHole (F : OrdField) (p : Pt F) : Prop :=
  F.lt F.one p.x ∧ F.lt p.x (F.ofNat 3) ∧
  F.lt F.one p.y ∧ F.lt p.y (F.ofNat 3)

/-- Explicit polygon with a hole `[0, 4]² \ (1, 3)²` over any ordered field `F`. -/
def HoleSquare (F : OrdField) : Pt F → Prop :=
  PolyWithHoles F (HoleSquareOuter F) [HoleSquareHole F]

/-- All 8 vertices (4 outer corners + 4 hole corners) of `HoleSquare F`. -/
def HoleSquareVertices (F : OrdField) : List (Pt F) :=
  [ ⟨F.zero, F.zero⟩, ⟨F.zero, F.ofNat 4⟩, ⟨F.ofNat 4, F.zero⟩, ⟨F.ofNat 4, F.ofNat 4⟩,
    ⟨F.one, F.one⟩, ⟨F.one, F.ofNat 3⟩, ⟨F.ofNat 3, F.one⟩, ⟨F.ofNat 3, F.ofNat 3⟩ ]

/-- Two opposite-corner guards `(0, 0)` and `(4, 4)` that guard `HoleSquare F`. -/
def goodGuards (F : OrdField) : List (Pt F) :=
  [ ⟨F.zero, F.zero⟩, ⟨F.ofNat 4, F.ofNat 4⟩ ]

/-- Two side-midpoint guards `(0, 2)` and `(4, 2)` that see all 8 vertices but fail to guard. -/
def badGuards (F : OrdField) : List (Pt F) :=
  [ ⟨F.zero, F.ofNat 2⟩, ⟨F.ofNat 4, F.ofNat 2⟩ ]

/-- Main theorem for `mo-308750` (*Checking a Guarding for the Art Gallery Problem*):
over any ordered field `F`:
1. Visibility is symmetric, every visibility region is star-shaped from its guard,
   every convex polygon is guarded by any single interior/boundary point, and
   visibility in a polygon with holes reduces to outer membership plus hole avoidance.
2. Given any visibility-uniform cell decomposition covering `P` and a faithful
   visibility oracle, `checkGuarding` decides `IsGuardedBy F P G` exactly; moreover,
   the planar arrangement of `(k + 1) * n` boundary and visibility-ray lines has at
   most `arrMaxFaces ((k + 1) * n) ≤ (k + 1)² n² + 1` faces (`O(k² n²)`).
3. On `HoleSquare F = [0, 4]² \ (1, 3)²`, `goodGuards F` guards every point, while
   `badGuards F` sees all 8 vertices yet fails to guard `HoleSquare F` (showing why
   vertex-only checking is insufficient in polygons with holes). -/
theorem main :
    ∀ F : OrdField,
      -- (1) Visibility fundamentals, convexity, and polygons with holes
      (∀ (P : Pt F → Prop) (p q : Pt F), Sees F P p q ↔ Sees F P q p) ∧
      (∀ (P : Pt F → Prop) (g q : Pt F), VisRegion F P g q →
        ∀ t : F.carrier, F.le F.zero t → F.le t F.one → VisRegion F P g (lerp F g q t)) ∧
      (∀ (H : List (HalfPlane F)),
        IsConvex F (ConvexPoly F H) ∧
        ∀ g : Pt F, ConvexPoly F H g → IsGuardedBy F (ConvexPoly F H) [g]) ∧
      (∀ (outer : Pt F → Prop) (holes : List (Pt F → Prop)),
        IsConvex F outer →
        ∀ p q : Pt F,
          Sees F (PolyWithHoles F outer holes) p q ↔
            outer p ∧ outer q ∧
            ∀ H, H ∈ holes → ∀ t : F.carrier, F.le F.zero t → F.le t F.one →
              ¬ H (lerp F p q t)) ∧
      -- (2) Arrangement-based guard-checking correctness & O(k² n²) cell complexity
      (∀ (P : Pt F → Prop) (G : List (Pt F)) (cells : List (Cell F))
        (visOracle : Pt F → Pt F → Bool),
        CoversRegion F P cells →
        IsVisUniform F P G cells →
        (∀ g, g ∈ G → ∀ c, c ∈ cells → (visOracle g c.witness = true ↔ Sees F P g c.witness)) →
        (checkGuarding F G cells visOracle = true ↔ IsGuardedBy F P G)) ∧
      ((∀ L : Nat, arrMaxFaces (L + 1) = arrMaxFaces L + (L + 1)) ∧
        ∀ k n : Nat,
          2 * arrMaxFaces ((k + 1) * n) =
            ((k + 1) * n) * ((k + 1) * n) + (k + 1) * n + 2 ∧
          arrMaxFaces ((k + 1) * n) ≤ (k + 1) * (k + 1) * n * n + 1) ∧
      -- (3) Explicit polygon with a hole: positive guarding & vertex-only obstruction
      (IsGuardedBy F (HoleSquare F) (goodGuards F) ∧
        (∀ v, v ∈ HoleSquareVertices F → ∃ g, g ∈ badGuards F ∧ Sees F (HoleSquare F) g v) ∧
        ¬ IsGuardedBy F (HoleSquare F) (badGuards F)) := by
  sorry

end OMA.S_mo_308750
