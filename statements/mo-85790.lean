import Mathlib

/-!
# Symmetric difference of temperate zone and inscribed disk

Source: https://mathoverflow.net/questions/85790 (James Propp)
Credit: @guiwi

The question: for random domino tilings of the Aztec diamond of order `n`, or random lozenge tilings
of the regular hexagon of order `n`, what is the typical order of magnitude of (1) the area of the
symmetric difference between the temperate zone and the inscribed disk, and (2) the maximal outward
and inward radial fluctuations `R⁺ - R` and `R - R⁻`, where `R⁺` is the radius of the smallest
centered disk containing the temperate zone, `R⁻` the radius of the largest centered disk contained
in it, and `R` the radius of the inscribed disk?

Conventions (the standard ones of the papers the question refers to):
* Aztec diamond of order `n`: the union of the unit squares `[i, i+1] × [j, j+1]` whose centres
  satisfy `|x| + |y| ≤ n`; its inscribed circle has radius `n / √2` and is centred at the origin.
  Dominoes get a heading as in Jockusch–Propp–Shor, "Random domino tilings and the arctic circle
  theorem" (arXiv:math/9801068, §1): dot the lattice vertices reachable from the middle vertex
  `(0, n)` of the northern border by lattice paths of even length; each domino has a dot at the
  midpoint of exactly one of its two long sides, and its heading (north, south, east, west) names
  that side. A domino is frozen when a (possibly trivial) sequence of dominoes with the same heading,
  each sharing an edge with the one before, leads from it to a domino of that heading sharing an
  edge with the boundary of the diamond. The temperate zone is the union of the closed squares
  of the dominoes that are not frozen.
* Regular hexagon of order `n`: side length `n` in the triangular lattice spanned by `(1, 0)` and
  `(1/2, √3/2)`, centred at the origin; its inscribed circle has radius `n √3 / 2`. Following
  Cohn–Larsen–Propp, "The shape of a typical boxed plane partition" (arXiv:math/9801059, §6), the
  arctic region is the set of lozenges connected to the boundary by sequences of adjacent lozenges
  of the same orientation (adjacent: sharing an edge); the temperate zone is the union of the
  closed lozenges outside it.
* "Random" means uniformly random among all tilings; areas and lengths are in lattice units (unit
  squares, unit-side triangles), the disks are the open disks bounded by the inscribed circles, and
  `R⁻` is the supremum of the radii `r` with the open centred disk of radius `r` inside the
  temperate zone.
* "Typical order of magnitude" is read as an exponent: a quantity `Q n` has typical order `n ^ α`
  when, for every `ε > 0`, the probability that `n ^ (α - ε) ≤ Q n ≤ n ^ (α + ε)` tends to `1`.
  The statement asserts that such an exponent exists for each of the three quantities, in each of
  the two models (separately); answering the question means identifying these exponents. Factors
  smaller than any power of `n` (such as powers of `log n`) are not resolved by this reading.
-/

namespace OMA.S_mo_85790

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

/-! ### Generic notions: frozen tiles, temperate zone, the three quantities -/

/-- A tile `d` of the tiling `T` is frozen when a chain of tiles of `T` of the same type, each
sharing an edge with the one before, leads from `d` to a tile touching the boundary. -/
def Frozen {τ ι : Type*} (T : Finset τ) (type : τ → ι) (adj : τ → τ → Prop)
    (touchesBoundary : τ → Prop) (d : τ) : Prop :=
  ∃ e, Relation.ReflTransGen (fun x y => y ∈ T ∧ type y = type x ∧ adj x y) d e ∧
    touchesBoundary e

/-- The temperate zone: the union of the closed shapes of the tiles that are not frozen. -/
def temperate {τ ι : Type*} (T : Finset τ) (type : τ → ι) (adj : τ → τ → Prop)
    (touchesBoundary : τ → Prop) (shape : τ → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ d ∈ T, ⋃ (_ : ¬ Frozen T type adj touchesBoundary d), shape d

/-- Euclidean distance to the origin. -/
def radius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- Area of the symmetric difference of `Z` with the open centred disk of radius `R`. -/
def symmDiffArea (Z : Set (ℝ × ℝ)) (R : ℝ) : ℝ :=
  (volume (symmDiff Z {p : ℝ × ℝ | radius p < R})).toReal

/-- `R⁺`: the radius of the smallest centred disk containing `Z`. -/
def outerRadius (Z : Set (ℝ × ℝ)) : ℝ := sSup (radius '' Z)

/-- `R⁻`: the radius of the largest centred (open) disk contained in `Z`. -/
def innerRadius (Z : Set (ℝ × ℝ)) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ p : ℝ × ℝ, radius p < r → p ∈ Z}

/-- The quantity `Q n` (a function of the tiling) has typical order `n ^ α` under the uniform
measure on the finite set `S n` of tilings, for some exponent `α`. -/
def HasTypicalPowerOrder {σ : Type*} (S : ℕ → Finset σ) (Q : ℕ → σ → ℝ) : Prop :=
  ∃ α : ℝ, ∀ ε > 0, Tendsto (fun n : ℕ =>
    (((S n).filter fun s => (n : ℝ) ^ (α - ε) ≤ Q n s ∧ Q n s ≤ (n : ℝ) ^ (α + ε)).card : ℝ) /
      (S n).card) atTop (𝓝 1)

/-! ### Domino tilings of the Aztec diamond -/

/-- Unit squares `[i, i+1] × [j, j+1]`, named by their lower-left corner `(i, j)`. -/
abbrev Cell := ℤ × ℤ

/-- The squares of the Aztec diamond of order `n`: centre `(i + 1/2, j + 1/2)` with
`|x| + |y| ≤ n`. -/
def aztec (n : ℕ) : Finset Cell :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun c =>
    |2 * c.1 + 1| + |2 * c.2 + 1| ≤ 2 * n

/-- A domino `(c, true)` covers `c` and the square to its right; `(c, false)` covers `c` and the
square above it. -/
abbrev Domino := Cell × Bool

def Domino.cells (d : Domino) : Finset Cell :=
  if d.2 then {d.1, (d.1.1 + 1, d.1.2)} else {d.1, (d.1.1, d.1.2 + 1)}

/-- The dominoes lying inside the Aztec diamond of order `n`. -/
def aztecDominoes (n : ℕ) : Finset Domino :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) ×ˢ {true, false}).filter fun d =>
    d.cells ⊆ aztec n

/-- The domino tilings of the Aztec diamond of order `n`: every square covered exactly once. -/
def aztecTilings (n : ℕ) : Finset (Finset Domino) :=
  (aztecDominoes n).powerset.filter fun T =>
    ∀ c ∈ aztec n, (T.filter fun d => c ∈ d.cells).card = 1

/-- The dotted lattice vertices: reachable from `(0, n)` by lattice paths of even length. -/
def dotted (n : ℕ) (v : ℤ × ℤ) : Prop := Even (v.1 + v.2 - n)

/-- The heading of a domino: (horizontal?, dot on the north resp. east side?), i.e. north/south
for horizontal dominoes and east/west for vertical ones. The north side of a horizontal domino at
`(i, j)` has midpoint `(i + 1, j + 1)` and its south side `(i + 1, j)`; the east side of a vertical
domino at `(i, j)` has midpoint `(i + 1, j + 1)` and its west side `(i, j + 1)`; exactly one of the
two midpoints is dotted. -/
def heading (n : ℕ) (d : Domino) : Bool × Bool := (d.2, decide (dotted n (d.1.1 + 1, d.1.2 + 1)))

/-- Two squares share an edge. -/
def SideAdj (a b : Cell) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

/-- Two distinct dominoes share an edge. -/
def DominoAdj (d e : Domino) : Prop := d ≠ e ∧ ∃ a ∈ d.cells, ∃ b ∈ e.cells, SideAdj a b

/-- A domino shares an edge with the boundary of the Aztec diamond. -/
def DominoAtBoundary (n : ℕ) (d : Domino) : Prop :=
  ∃ a ∈ d.cells, ∃ b : Cell, SideAdj a b ∧ b ∉ aztec n

/-- The closed region covered by a domino. -/
def Domino.shape (d : Domino) : Set (ℝ × ℝ) :=
  ⋃ c ∈ d.cells, Set.Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Icc (c.2 : ℝ) (c.2 + 1)

/-- The temperate zone of a domino tiling of the Aztec diamond of order `n`. -/
def aztecTemperate (n : ℕ) (T : Finset Domino) : Set (ℝ × ℝ) :=
  temperate T (heading n) DominoAdj (DominoAtBoundary n) Domino.shape

/-- The radius `n / √2` of the inscribed circle of the Aztec diamond. -/
def aztecR (n : ℕ) : ℝ := n / Real.sqrt 2

/-! ### Lozenge tilings of the regular hexagon -/

/-- Unit triangles of the triangular lattice, in the coordinates `x (1, 0) + y (1/2, √3/2)`:
`(a, b, true)` has vertices `(a, b), (a+1, b), (a, b+1)` (pointing up) and `(a, b, false)` has
vertices `(a+1, b), (a, b+1), (a+1, b+1)` (pointing down). -/
abbrev Tri := ℤ × ℤ × Bool

def Tri.vertices (t : Tri) : Finset (ℤ × ℤ) :=
  if t.2.2 then {(t.1, t.2.1), (t.1 + 1, t.2.1), (t.1, t.2.1 + 1)}
  else {(t.1 + 1, t.2.1), (t.1, t.2.1 + 1), (t.1 + 1, t.2.1 + 1)}

/-- The three triangles sharing an edge with `t`. -/
def Tri.nbrs (t : Tri) : Finset Tri :=
  if t.2.2 then {(t.1, t.2.1, false), (t.1 - 1, t.2.1, false), (t.1, t.2.1 - 1, false)}
  else {(t.1, t.2.1, true), (t.1 + 1, t.2.1, true), (t.1, t.2.1 + 1, true)}

/-- Lattice points of the closed regular hexagon of side `n` centred at the origin. -/
def InHexagon (n : ℕ) (v : ℤ × ℤ) : Prop := |v.1| ≤ n ∧ |v.2| ≤ n ∧ |v.1 + v.2| ≤ n

/-- The unit triangles of the regular hexagon of order `n`. -/
def hexagon (n : ℕ) : Finset Tri :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ {true, false}).filter fun t =>
    ∀ v ∈ t.vertices, InHexagon n v

/-- A lozenge `(a, b, k)` is the up triangle `(a, b)` together with one of its three neighbours;
`k` is its orientation. -/
abbrev Lozenge := ℤ × ℤ × Fin 3

def Lozenge.tris (d : Lozenge) : Finset Tri :=
  {(d.1, d.2.1, true),
   if d.2.2 = 0 then (d.1, d.2.1, false)
   else if d.2.2 = 1 then (d.1 - 1, d.2.1, false) else (d.1, d.2.1 - 1, false)}

/-- The lozenges lying inside the hexagon of order `n`. -/
def hexLozenges (n : ℕ) : Finset Lozenge :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.univ : Finset (Fin 3))).filter
    fun d => d.tris ⊆ hexagon n

/-- The lozenge tilings of the hexagon of order `n`: every triangle covered exactly once. -/
def hexTilings (n : ℕ) : Finset (Finset Lozenge) :=
  (hexLozenges n).powerset.filter fun T =>
    ∀ t ∈ hexagon n, (T.filter fun d => t ∈ d.tris).card = 1

/-- Two distinct lozenges share an edge. -/
def LozengeAdj (d e : Lozenge) : Prop := d ≠ e ∧ ∃ s ∈ d.tris, ∃ t ∈ e.tris, t ∈ s.nbrs

/-- A lozenge shares an edge with the boundary of the hexagon. -/
def LozengeAtBoundary (n : ℕ) (d : Lozenge) : Prop :=
  ∃ s ∈ d.tris, ∃ t ∈ s.nbrs, t ∉ hexagon n

/-- The Euclidean position of the lattice point `x (1, 0) + y (1/2, √3/2)`. -/
def embed (v : ℤ × ℤ) : ℝ × ℝ := ((v.1 : ℝ) + v.2 / 2, v.2 * Real.sqrt 3 / 2)

/-- The closed region covered by a lozenge. -/
def Lozenge.shape (d : Lozenge) : Set (ℝ × ℝ) :=
  ⋃ t ∈ d.tris, convexHull ℝ (embed '' (t.vertices : Set (ℤ × ℤ)))

/-- The temperate zone of a lozenge tiling of the hexagon of order `n`. -/
def hexTemperate (n : ℕ) (T : Finset Lozenge) : Set (ℝ × ℝ) :=
  temperate T (fun d : Lozenge => d.2.2) LozengeAdj (LozengeAtBoundary n) Lozenge.shape

/-- The radius `n √3 / 2` of the inscribed circle of the regular hexagon of side `n`. -/
def hexR (n : ℕ) : ℝ := n * Real.sqrt 3 / 2

/-- Each of the three quantities has a typical order of magnitude `n ^ α` (for some exponent `α`,
depending on the quantity and the model), for uniformly random domino tilings of the Aztec diamond
and for uniformly random lozenge tilings of the regular hexagon. -/
theorem main :
    (HasTypicalPowerOrder aztecTilings
        (fun n T => symmDiffArea (aztecTemperate n T) (aztecR n)) ∧
      HasTypicalPowerOrder aztecTilings
        (fun n T => outerRadius (aztecTemperate n T) - aztecR n) ∧
      HasTypicalPowerOrder aztecTilings
        (fun n T => aztecR n - innerRadius (aztecTemperate n T))) ∧
    (HasTypicalPowerOrder hexTilings
        (fun n T => symmDiffArea (hexTemperate n T) (hexR n)) ∧
      HasTypicalPowerOrder hexTilings
        (fun n T => outerRadius (hexTemperate n T) - hexR n) ∧
      HasTypicalPowerOrder hexTilings
        (fun n T => hexR n - innerRadius (hexTemperate n T))) := by
  sorry

end

end OMA.S_mo_85790
