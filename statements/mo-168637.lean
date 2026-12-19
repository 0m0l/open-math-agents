import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Slow face-flip mixing on a square-octagon subgraph

Source: https://mathoverflow.net/questions/168637

The subgraph is an even cycle with disjoint square faces attached to exterior
edges. The first half of the cycle follows the truncated square lattice path
with steps east, north, east, south (repeated), followed by a south step.
The second half is its half-turn image. One square is retained in each
excursion of either half. The unweighted graph has 16n + 6 rim vertices
and 4n further vertices. The ambient vertices with directions 0, 1, 2, 3
lie one unit east, north, west, and south of their grid center (4x, 4y).
The straight segments of the ambient edges do not cross. The extra
three-edge path of each square reaches a point above or below the rim,
so it is on the exterior of the rim cycle. The bounded faces are exactly
the rim cycle and the 2n attached squares. In the matching encoding,
square flips change one bit, and the big face links the two all-zero
vectors. Thus the face-flip chain is connected and has holding moves.
-/

namespace OMA.S_mo_168637

abbrev CycleLength (n : ℕ) := 2 * (8 * n + 3)
abbrev Rim (n : ℕ) := Fin (CycleLength n)
abbrev Ears (n : ℕ) := Bool × Fin n

def rimZero (n : ℕ) : Rim n := ⟨0, by unfold CycleLength; omega⟩

def cycleNext {n : ℕ} (i : Rim n) : Rim n :=
  if h : i.val + 1 < CycleLength n then ⟨i.val + 1, h⟩ else rimZero n

def earBase {n : ℕ} (j : Ears n) : Rim n :=
  ⟨8 * j.2.val + 4 + (if j.1 then 8 * n + 3 else 0), by
     have hj := j.2.isLt
     unfold CycleLength
     split <;> omega⟩

def bit (b : Bool) : ℕ := if b then 1 else 0

def selected {n : ℕ} (b : Bool) (i : Rim n) : Bool :=
  decide (i.val % 2 = bit b)

/-- At an ear, the two outer edges have the same occupancy because each
interior vertex has degree two. The middle edge has the opposite occupancy.
Here an active detour occupies the two outer edges. -/
structure Matching (n : ℕ) where
  base : Rim n → Bool
  detour : Ears n → Bool

noncomputable def extra {n : ℕ} (d : Ears n → Bool) (i : Rim n) : Bool :=
  decide (∃ j, earBase j = i ∧ d j = true)

noncomputable def coverage {n : ℕ} (m : Matching n) (i : Rim n) : ℕ :=
  bit (m.base i) + bit (extra m.detour i)

/-- The degree condition at the endpoints on the rim. The two edges
incident to a rim vertex in the projected cycle contribute their base
edge and any attached detour to the degree of that vertex. -/
def Matching.Perfect {n : ℕ} (m : Matching n) : Prop :=
  ∀ i, coverage m i + coverage m (cycleNext i) = 1

noncomputable def encode {n : ℕ} (s : Bool × (Fin n → Bool)) : Matching n :=
  let d : Ears n → Bool := fun j => decide (j.1 = s.1) && s.2 j.2
  ⟨fun i => selected s.1 i && !(extra d i), d⟩

/-- Choose the central face or one of the square faces. A blocked rotation
leaves the matching unchanged. The unbounded face is excluded. -/
noncomputable def rotate {n : ℕ} (f : Option (Ears n)) (m : Matching n) : Matching n :=
  match f with
  | none =>
    if ∀ j, m.detour j = false then ⟨fun i => !(m.base i), m.detour⟩ else m
  | some j =>
    if (m.base (earBase j) || m.detour j) then
      ⟨Function.update m.base (earBase j) (!(m.base (earBase j))),
        Function.update m.detour j (!(m.detour j))⟩
    else m

/-- Probability of observing the odd phase after the given number of faces
are chosen independently and uniformly, starting at a specified matching. -/
noncomputable def oddProbability (n : ℕ) : ℕ → Matching n → ℚ
  | 0, m => if coverage m (rimZero n) = 0 then 1 else 0
  | t + 1, m => ((∑ j : Ears n, oddProbability n t (rotate (some j) m)) +
      oddProbability n t (rotate none m)) / (2 * (n : ℚ) + 1)

abbrev GeoVertex := ℤ × ℤ × Fin 4

def GeoStep (a b : GeoVertex) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 + 1 = b.2.2) ∨
  (a.1 + 1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = 0 ∧ b.2.2 = 2) ∨
  (a.1 = b.1 ∧ a.2.1 + 1 = b.2.1 ∧ a.2.2 = 1 ∧ b.2.2 = 3)

def GeoAdj (a b : GeoVertex) : Prop := GeoStep a b ∨ GeoStep b a

/-- Height in the straight-line embedding of the lattice. -/
def geoHeight (v : GeoVertex) : ℤ :=
  4 * v.2.1 + (if v.2.2 = 1 then 1 else if v.2.2 = 3 then -1 else 0)

/-- The cycle and the three extra edges of each square embed into the
truncated square lattice. The cyclic order is the geometric one in the
staircase construction described above. -/
def LatticeRealization (n : ℕ) : Prop :=
  ∃ (v : Rim n → GeoVertex) (p : Ears n → Bool → GeoVertex),
    Function.Injective v ∧
    Function.Injective (fun a : Ears n × Bool => p a.1 a.2) ∧
    (∀ i j b, v i ≠ p j b) ∧
    (∀ i, GeoAdj (v i) (v (cycleNext i))) ∧
    (∀ j, GeoAdj (v (earBase j)) (p j false) ∧
      GeoAdj (p j false) (p j true) ∧
      GeoAdj (p j true) (v (cycleNext (earBase j)))) ∧
    (∀ i, -8 ≤ geoHeight (v i) ∧ geoHeight (v i) ≤ 4) ∧
    (∀ j, geoHeight (p j true) = if j.1 then -9 else 5)

/-- The uniform measure on perfect matchings is stationary under the bounded
face rotations, as each rotation is an involution. Exactly half of all
matchings are in the odd phase, via the bijective encoding by a phase and
a bit vector. Up to the exponential time shown, some deterministic start
gives the odd phase probability less than one quarter. This event
witnesses total variation distance greater than one quarter. -/
theorem main : ∀ n ≥ 2,
    LatticeRealization n ∧
    Function.Injective (@encode n) ∧
    (∀ m, Matching.Perfect m ↔ ∃ s, encode (n := n) s = m) ∧
    (∀ f m, Matching.Perfect m → Matching.Perfect (rotate f m) ∧
      rotate f (rotate f m) = (m : Matching n)) ∧
    ∀ t ≤ 2 ^ (n - 2), ∃ m : Matching n, m.Perfect ∧ oddProbability n t m < 1 / 4 := by
  sorry

end OMA.S_mo_168637
