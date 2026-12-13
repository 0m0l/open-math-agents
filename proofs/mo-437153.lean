import OMAStatements.S_mo_437153
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Sign

/-!
# Nonexistence of a 5-Cell-600-Cell Honeycomb and of Partial Diminishings of `{3,3,3,5}`

We resolve MathOverflow question 437153 (Daniel Sebald, December 24, 2022), showing that
there is no convex uniform tiling of hyperbolic 4-space with regular 5-cells and regular
600-cells as facets and a snub 24-cell as vertex figure; in fact no face-to-face locally
finite convex tiling exists even without assuming uniformity. We establish:

1. Exact closed-form hyperbolic dihedral angles for regular 5-cells and regular 600-cells
   of arbitrary edge length `s > 0` in hyperbolic 4-space, and uniqueness of the edge
   length `s = arcosh (2 + sqrt 5)` solving both snub-24-cell 2-face holonomy equations
   (`theta_5 = 2 * pi / 5`, `theta_600 = 4 * pi / 5`).
2. Existence of the compact regular order-5 5-cell honeycomb `{3,3,3,5}` in hyperbolic
   4-space under the exact same `IsConvexUniformHoneycomb` and `HasVertexFigure`
   predicates, constructed via the arithmetic Lorentzian Coxeter group `[3,3,3,5]`.
3. Positive lower-dimensional structure: exact 25 inscribed 24-cells and 10 chiral
   5-colorings of the 600-cell `{3,3,5}` (producing the 96-vertex snub 24-cell at `k = 1`
   and all `k`-diminishings for `0 <= k <= 5`), and 4-coloring of the icosahedron `{3,5}`.
4. Sharp local extension threshold around a 600-cell facet (`5` on a vertex, `5` on an
   edge, `1` on a triangle, `0` on any tetrahedral facet via `3` not dividing `8` and the
   nonexistence of an all-3-cycle tournament on 4 vertices), proving complete metric
   nonexistence of any 5-cell-600-cell honeycomb with snub 24-cell vertex figures.
5. Complete classification of `k`-fold 24-cell partial diminishings of `{3,3,3,5}` for
   `0 <= k <= 6` (existing if and only if `k = 0` or `k = 6`), refuting all five
   intermediate conjectures `k = 1, 2, 3, 4, 5` (W. Krieger, 2013; R. Klitzing) and
   ruling out any 24-cell-linked 6-coloring of `{3,3,3,5}`.
-/

namespace Mathoverflow437153

/-- The standard Minkowski bilinear form of signature `(1, 4)` on `Fin 5 -> R`. -/
def minkowskiInner (x y : Fin 5 → ℝ) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4

/-- The upper-sheet hyperboloid model of hyperbolic 4-space of sectional curvature `-1`. -/
def H4 : Set (Fin 5 → ℝ) := {x | minkowskiInner x x = -1 ∧ 0 < x 0}

/-- Hyperbolic distance on `H4`. -/
noncomputable def hypDist (x y : Fin 5 → ℝ) : ℝ := Real.arcosh (-minkowskiInner x y)

/-- A global hyperbolic isometry of `H4`. -/
def IsHypIsometry (g : (Fin 5 → ℝ) → (Fin 5 → ℝ)) : Prop := (∀ x, x ∈ H4 → g x ∈ H4) ∧
  (∀ y ∈ H4, ∃ x ∈ H4, g x = y) ∧
  ∀ x y, x ∈ H4 → y ∈ H4 → hypDist (g x) (g y) = hypDist x y

/-- Closed geodesic convex hull in `H4` of a finite vertex set `P`. -/
def hypHull (P : Finset (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  {x | x ∈ H4 ∧ ∃ w : (Fin 5 → ℝ) → ℝ, (∀ v ∈ P, 0 ≤ w v) ∧ x = ∑ v ∈ P, w v • v}

/-- Metric interior of a subset `S` inside `H4`. -/
def hypInterior (S : Set (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  {x | x ∈ H4 ∧ ∃ r > 0, ∀ y ∈ H4, hypDist x y < r → y ∈ S}

/-- `F` is a proper exposed face of the hyperbolic polytope `P`, cut out by a unit
spacelike supporting hyperplane `minkowskiInner n . = 0`. -/
def IsSupportingFace (P F : Finset (Fin 5 → ℝ)) : Prop :=
  F ⊆ P ∧ ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧ (∀ v ∈ P, 0 ≤ minkowskiInner n v) ∧
    ∀ v ∈ P, v ∈ F ↔ minkowskiInner n v = 0

/-- `{u, v}` is a 1-dimensional edge (exposed 2-vertex face) of the polytope `P`. -/
def IsPolytopeEdge (P : Finset (Fin 5 → ℝ)) (u v : Fin 5 → ℝ) : Prop :=
  u ∈ P ∧ v ∈ P ∧ u ≠ v ∧ ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧
    (∀ w ∈ P, 0 ≤ minkowskiInner n w) ∧
    ∀ w ∈ P, (w = u ∨ w = v) ↔ minkowskiInner n w = 0

/-- The vertex set of a honeycomb `T` in `H4`. -/
def honeycombVertices (T : Set (Finset (Fin 5 → ℝ))) : Set (Fin 5 → ℝ) := {v | ∃ P ∈ T, v ∈ P}

/-- A locally finite face-to-face convex tiling (honeycomb) of `H4` by compact geodesic
convex 4-polytopes with nonempty interior and exposed vertices. -/
def IsConvexHoneycomb (T : Set (Finset (Fin 5 → ℝ))) : Prop := T.Nonempty ∧
  (∀ P ∈ T, (↑P : Set (Fin 5 → ℝ)) ⊆ H4 ∧ (hypInterior (hypHull P)).Nonempty ∧
    ∀ v ∈ P, ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧ (∀ w ∈ P, 0 ≤ minkowskiInner n w) ∧
      ∀ w ∈ P, w = v ↔ minkowskiInner n w = 0) ∧
  (∀ x ∈ H4, ∃ P ∈ T, x ∈ hypHull P) ∧
  (∀ P₁ ∈ T, ∀ P₂ ∈ T, P₁ ≠ P₂ → Disjoint (hypInterior (hypHull P₁)) (hypInterior (hypHull P₂))) ∧
  (∀ x ∈ H4, ∃ r > 0, {P ∈ T | ∃ y ∈ hypHull P, hypDist x y < r}.Finite) ∧
  ∀ P₁ ∈ T, ∀ P₂ ∈ T, P₁ ≠ P₂ → ∃ F : Finset (Fin 5 → ℝ), (∀ v, v ∈ F ↔ v ∈ P₁ ∧ v ∈ P₂) ∧
      hypHull P₁ ∩ hypHull P₂ = hypHull F ∧
      (F.Nonempty → IsSupportingFace P₁ F ∧ IsSupportingFace P₂ F)

/-- A convex uniform honeycomb of `H4`: a face-to-face locally finite convex honeycomb
whose hyperbolic isometry group acts transitively on its vertices. -/
def IsConvexUniformHoneycomb (T : Set (Finset (Fin 5 → ℝ))) : Prop := IsConvexHoneycomb T ∧
  ∀ u ∈ honeycombVertices T, ∀ v ∈ honeycombVertices T,
    ∃ g : (Fin 5 → ℝ) → (Fin 5 → ℝ), IsHypIsometry g ∧ g u = v ∧ ∀ P : Finset (Fin 5 → ℝ), P ∈ T ↔
        ∃ Q ∈ T, g '' (↑Q : Set (Fin 5 → ℝ)) = (↑P : Set (Fin 5 → ℝ))

/-- An orthonormal frame `e 0, e 1, e 2, e 3` of the tangent space `T_o H4`. -/
def IsOrthonormalTangentFrame (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ) : Prop := o ∈ H4 ∧
  (∀ i : Fin 4, minkowskiInner o (e i) = 0) ∧
  (∀ i : Fin 4, minkowskiInner (e i) (e i) = 1) ∧
  ∀ i j : Fin 4, i ≠ j → minkowskiInner (e i) (e j) = 0

/-- Exponential-map lift of a unit direction `u : Fin 4 -> R` to the hyperbolic 3-sphere
of radius `R` centered at `o` in the orthonormal tangent frame `e`. -/
noncomputable def sphereLift (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ)
    (R : ℝ) (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  fun k => Real.cosh R * o k + Real.sinh R * (u 0 * e 0 k + u 1 * e 1 k + u 2 * e 2 k + u 3 * e 3 k)

/-- `P` is the vertex set of a regular hyperbolic 5-cell `{3,3,3}` of edge length `s`. -/
def IsRegularFiveCell (s : ℝ) (P : Finset (Fin 5 → ℝ)) : Prop :=
  0 < s ∧ P.card = 5 ∧ (↑P : Set (Fin 5 → ℝ)) ⊆ H4 ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → hypDist x y = s

/-- Unit-sphere vertices of the standard inscribed regular 24-cell `{3,4,3}` in `R^4`
(the 24 elements of the binary tetrahedral group: 8 signed basis vectors and 16
half-integer hypercube vertices). -/
def IsTwentyFourCellDir (u : Fin 4 → ℝ) : Prop :=
  (∃ i : Fin 4, |u i| = 1 ∧ ∀ j : Fin 4, j ≠ i → u j = 0) ∨
  ∀ i : Fin 4, |u i| = 1 / 2

/-- Unit-sphere vertices of the uniform snub 24-cell in `R^4` (the 96 even permutations
of `(+-phi/2, +-(phi - 1)/2, +-1/2, 0)`, where `phi = (1 + sqrt 5) / 2`). -/
def IsSnub24CellDir (u : Fin 4 → ℝ) : Prop := ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧
    |u (σ 0)| = (1 + Real.sqrt 5) / 4 ∧
    |u (σ 1)| = (Real.sqrt 5 - 1) / 4 ∧
    |u (σ 2)| = 1 / 2 ∧
    u (σ 3) = 0

/-- Unit-sphere vertices of the regular 600-cell `{3,3,5}` in `R^4` (all 120 elements of
the binary icosahedral group, decomposed as an inscribed 24-cell and a snub 24-cell). -/
def IsSixHundredCellDir (u : Fin 4 → ℝ) : Prop := IsTwentyFourCellDir u ∨ IsSnub24CellDir u

/-- `P` is the vertex set of a regular hyperbolic 600-cell `{3,3,5}` of edge length `s`. -/
def IsRegularSixHundredCell (s : ℝ) (P : Finset (Fin 5 → ℝ)) : Prop :=
  0 < s ∧ ∃ (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame o e ∧
    (↑P : Set (Fin 5 → ℝ)) = sphereLift o e R '' {u | IsSixHundredCellDir u} ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → s ≤ hypDist x y) ∧
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ hypDist x y = s

/-- The honeycomb `T` has vertex figure congruent to `U` (allowing both chiralities via
arbitrary orthonormal frames in `O(T_v H4)`) at vertex `v`. -/
def HasVertexFigure (U : Set (Fin 4 → ℝ)) (T : Set (Finset (Fin 5 → ℝ)))
    (v : Fin 5 → ℝ) : Prop :=
  ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
    {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' U

/-- Standard Euclidean inner product on `Fin 4 -> R`. -/
def euclidDot (u v : Fin 4 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Internal dihedral angle between two adjacent tetrahedral facets of a regular
hyperbolic 5-cell `{3,3,3}` of edge length `s > 0` in `H4`. -/
noncomputable def fiveCellDihedral (s : ℝ) : ℝ := Real.arccos (Real.cosh s / (3 * Real.cosh s + 1))

/-- Internal dihedral angle between two adjacent tetrahedral facets of a regular
hyperbolic 600-cell `{3,3,5}` of edge length `s > 0` in `H4`. -/
noncomputable def sixHundredCellDihedral (s : ℝ) : ℝ :=
  Real.arccos (-(Real.sqrt 5 * Real.cosh s + (1 + Real.sqrt 5) / 2) / (3 * Real.cosh s + 1))

/-- `C` is a congruent inscribed regular 24-cell inside the 120-vertex 600-cell in `R^4`. -/
def IsInscribed24Cell (C : Set (Fin 4 → ℝ)) : Prop := C ⊆ {u | IsSixHundredCellDir u} ∧
  ∃ f : (Fin 4 → ℝ) → (Fin 4 → ℝ), (∀ u v, euclidDot (f u) (f v) = euclidDot u v) ∧
    C = f '' {u | IsTwentyFourCellDir u}

/-- `U` is a union of exactly `m` pairwise disjoint inscribed 24-cells of `{3,3,5}`. -/
def IsDisjoint24CellUnion (m : ℕ) (U : Set (Fin 4 → ℝ)) : Prop := ∃ C : Fin m → Set (Fin 4 → ℝ),
    (∀ i, IsInscribed24Cell (C i)) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    U = ⋃ i, C i

/-- `S` is a `k`-fold 24-cell partial diminishing (`k-pd{3,3,3,5}`, `0 <= k <= 6`) of a
`{3,3,3,5}` honeycomb `T`: at every surviving vertex `v ∉ S`, `S` removes `k` pairwise
disjoint inscribed 24-cells from the 600-cell vertex link of `v` (yielding the
`k`-icositetradiminished 600-cell `k-id{3,3,5}` as new vertex figure), and at every
removed vertex `v ∈ S`, `S` removes `k - 1` pairwise disjoint inscribed 24-cells from the
600-cell vertex link of `v` (leaving a `(k - 1)-id{3,3,5}` replacement cell). -/
def IsPartialDiminishing3335 (T : Set (Finset (Fin 5 → ℝ))) (k : ℕ)
    (S : Set (Fin 5 → ℝ)) : Prop :=
  S ⊆ honeycombVertices T ∧
  (∀ v ∈ honeycombVertices T, v ∉ S →
    ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
      {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' {u | IsSixHundredCellDir u} ∧
      IsDisjoint24CellUnion k
        {u | IsSixHundredCellDir u ∧ sphereLift v e R u ∈ S}) ∧
  ∀ v ∈ S, ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
      {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' {u | IsSixHundredCellDir u} ∧
      IsDisjoint24CellUnion (k - 1)
        {u | IsSixHundredCellDir u ∧ sphereLift v e R u ∈ S}

/-- A 24-cell-linked 6-coloring of a `{3,3,3,5}` honeycomb `T`: a coloring of the vertices
by `Fin 6` such that around every vertex `v`, each of the five colors distinct from `c v`
cuts the 600-cell vertex link of `v` in an inscribed 24-cell. -/
def IsSixColoring3335 (T : Set (Finset (Fin 5 → ℝ)))
    (c : (Fin 5 → ℝ) → Fin 6) : Prop :=
  ∀ v ∈ honeycombVertices T,
    ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
      {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' {u | IsSixHundredCellDir u} ∧
      ∀ a : Fin 6, a ≠ c v →
        IsInscribed24Cell {u | IsSixHundredCellDir u ∧ c (sphereLift v e R u) = a}

/-- A 4-vertex regular tetrahedral facet of the unit-sphere 600-cell `{3,3,5}` in `R^4`. -/
def IsTet600 (K : Finset (Fin 4 → ℝ)) : Prop := K.card = 4 ∧ (∀ u ∈ K, IsSixHundredCellDir u) ∧
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → euclidDot u v = (1 + Real.sqrt 5) / 4

/-- Vertex-star dual mapping each tetrahedral facet `K = {v, w_1, w_2, w_3}` of `{3,3,5}`
containing `v` to its dual vertex `((sqrt 5 - 1) / 2) * (w_1 + w_2 + w_3) - v` in the
20-vertex dodecahedron `{d | IsSixHundredCellDir d ∧ euclidDot v d = 1 / 2}`. -/
noncomputable def tetDual (v : Fin 4 → ℝ) (K : Finset (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  fun k => ((Real.sqrt 5 - 1) / 2) * (∑ w ∈ K.erase v, w k) - v k

/-! ### Part 1: Golden-ratio algebra, Lorentz geometry, and hyperbolic dihedral rigidity -/
private abbrev R4 := Fin 4 → ℝ
private abbrev R5 := Fin 5 → ℝ
private abbrev mI := minkowskiInner
private abbrev eD := euclidDot
private noncomputable abbrev sL := sphereLift
private abbrev D6 := IsSixHundredCellDir
private abbrev D24 := IsTwentyFourCellDir
private abbrev D96 := IsSnub24CellDir
private abbrev OTF := IsOrthonormalTangentFrame
private abbrev I24 := IsInscribed24Cell
private abbrev U24 := IsDisjoint24CellUnion
private abbrev hV := honeycombVertices
private abbrev pE := IsPolytopeEdge
private abbrev F5 := IsRegularFiveCell
private abbrev S6 := IsRegularSixHundredCell
private abbrev HI := IsHypIsometry
private abbrev hH := hypHull
private noncomputable abbrev hD := hypDist
private abbrev VF := HasVertexFigure
private abbrev CH := IsConvexHoneycomb
private abbrev UH := IsConvexUniformHoneycomb
open Real Finset Equiv Function
private lemma mI_ : @minkowskiInner = @mI := rfl
private lemma mE {x y : R5} {z : ℝ} (h : minkowskiInner x y = z) : mI x y = z := h
private lemma eE {x y : R4} {z : ℝ} (h : euclidDot x y = z) : eD x y = z := h
private lemma eD_ : @euclidDot = @eD := rfl
private lemma sL_ : @sphereLift = @sL := rfl
private lemma hD_ : @hypDist = @hD := rfl
private noncomputable def phi : ℝ := (1 + sqrt 5) / 2
private noncomputable def iq : ℝ := (sqrt 5 - 1) / 2
private noncomputable def sS : ℝ := arcosh (2 + sqrt 5)
private lemma sq_s5 : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
private lemma s5_bd : (2 : ℝ) < sqrt 5 ∧ sqrt 5 < 5 / 2 := by
  have h := sq_s5; have hp : 0 ≤ sqrt 5 := sqrt_nonneg 5; exact ⟨by nlinarith, by nlinarith⟩
private lemma ph_sq : phi ^ 2 = phi + 1 := by
  dsimp only [phi]; nlinarith [sq_s5]
private lemma ip_eq : iq = phi - 1 := by dsimp only [phi, iq]; ring
private lemma ph_ip : phi * iq = 1 := by
  dsimp only [phi, iq]; nlinarith [sq_s5]
private lemma ipsq : iq ^ 2 = 1 - iq := by
  dsimp only [iq]; nlinarith [sq_s5]
private lemma ph_2 : phi * phi = phi + 1 := by simpa only [sq] using ph_sq
private lemma ph_p : 0 < phi := by
  dsimp only [phi]; linarith [s5_bd.1]
private lemma ip_p : 0 < iq := by
  dsimp only [iq]; linarith [s5_bd.1]
private lemma ch_sS : cosh sS = 2 + sqrt 5 := cosh_arcosh (by linarith [s5_bd.1])
private lemma sS_p : 0 < sS := by
  have h1 : (1 : ℝ) < 2 + sqrt 5 := by linarith [s5_bd.1]
  exact arcosh_pos h1
private lemma cotwp : Real.cos (2 * Real.pi / 5) = (sqrt 5 - 1) / 4 := by
  set θ : ℝ := 2 * Real.pi / 5; set c : ℝ := Real.cos θ
  have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    have : 3 * θ = 2 * Real.pi - 2 * θ := by dsimp only [θ]; ring
    rw [this, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfac : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
  have hc_pos : 0 < c :=
    cos_pos_of_mem_Ioo ⟨by dsimp only [θ]; linarith [pi_pos], by dsimp only [θ]; linarith [pi_pos]⟩
  have hc_lt : c < 1 := by
    have h0 : Real.cos θ < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (by dsimp [θ]; linarith [pi_pos]) (by dsimp [θ]; linarith [pi_pos])
    rw [Real.cos_zero] at h0; exact h0
  have hq : 4 * c ^ 2 + 2 * c - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have hsq : (4 * c + 1) ^ 2 = sqrt 5 ^ 2 := by rw [sq_s5]; linarith
  have hpos : 0 < 4 * c + 1 := by linarith
  have hs5 : 0 < sqrt 5 := by linarith [s5_bd.1]
  have heq : 4 * c + 1 = sqrt 5 := by nlinarith
  linarith
private lemma cofop :
    Real.cos (4 * Real.pi / 5) = -(1 + sqrt 5) / 4 := by
  have : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [this, Real.cos_two_mul, cotwp]; nlinarith [sq_s5]
private lemma mI_c (x y : R5) :
    mI x y = mI y x := by
  dsimp only [mI, minkowskiInner]; ring
private lemma mI_al (x y z : R5) :
    mI (x + y) z = mI x z + mI y z := by
  dsimp only [mI, minkowskiInner, Pi.add_apply]; ring
private lemma mI_sl (a : ℝ) (x y : R5) :
    mI (a • x) y = a * mI x y := by
  dsimp only [mI, minkowskiInner, Pi.smul_apply, smul_eq_mul]; ring
private lemma mI_sr {ι : Type*} (s : Finset ι) (x : R5)
    (f : ι → R5) :
    mI x (∑ i ∈ s, f i) = ∑ i ∈ s, mI x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkowskiInner]
  | @insert a s ha ih =>
    rw [sum_insert ha, mI_c, mI_al, mI_c (f a), mI_c _ x, ih, sum_insert ha]
private lemma h4inl {x y : R5} (hx : x ∈ H4) (hy : y ∈ H4) :
    mI x y ≤ -1 := by
  have ex : -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + 1 = 0 := by
    have := hx.1; dsimp only [mI, minkowskiInner] at this; linarith
  have ey : -y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + 1 = 0 := by
    have := hy.1; dsimp only [mI, minkowskiInner] at this; linarith
  have hx1 : 1 ≤ x 0 := by
    nlinarith [hx.2, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hy1 : 1 ≤ y 0 := by
    nlinarith [hy.2, sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]
  set S : ℝ := x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4
  have hlag : (x 0 * y 0 - 1) ^ 2 - S ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2 +
      (x 1 * y 4 - x 4 * y 1) ^ 2 + (x 2 * y 3 - x 3 * y 2) ^ 2 +
      (x 2 * y 4 - x 4 * y 2) ^ 2 + (x 3 * y 4 - x 4 * y 3) ^ 2 := by
    have ex' : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + 1 := by linarith
    have ey' : y 0 ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + 1 := by linarith
    have : (x 0 * y 0 - 1) ^ 2 - S ^ 2 =
        (x 0 ^ 2 - 1) * (y 0 ^ 2 - 1) + (x 0 - y 0) ^ 2 - S ^ 2 := by ring
    rw [this]; dsimp only [S]; rw [ex', ey']; ring
  have hge : 0 ≤ (x 0 * y 0 - 1) ^ 2 - S ^ 2 := by
    rw [hlag]
    positivity
  have hnn : 0 ≤ x 0 * y 0 - 1 := by nlinarith
  have hle : S ≤ x 0 * y 0 - 1 := by nlinarith [sq_nonneg (x 0 * y 0 - 1 - S)]
  dsimp only [mI, minkowskiInner]; linarith
private lemma h4ine {x y : R5} (hx : x ∈ H4) (hy : y ∈ H4) :
    mI x y = -1 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ hx.1⟩
  have ex : -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + 1 = 0 := by
    have := hx.1; dsimp only [mI, minkowskiInner] at this; linarith
  have ey : -y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + 1 = 0 := by
    have := hy.1; dsimp only [mI, minkowskiInner] at this; linarith
  have eh : -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + 1 = 0 := by
    dsimp only [mI, minkowskiInner] at h; linarith
  have h0 : x 0 = y 0 := by
    have ex' : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + 1 := by linarith
    have ey' : y 0 ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + 1 := by linarith
    have eh' : x 0 * y 0 - 1 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by linarith
    have hlag : (x 0 - y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 +
        (x 1 * y 3 - x 3 * y 1) ^ 2 + (x 1 * y 4 - x 4 * y 1) ^ 2 +
        (x 2 * y 3 - x 3 * y 2) ^ 2 + (x 2 * y 4 - x 4 * y 2) ^ 2 +
        (x 3 * y 4 - x 4 * y 3) ^ 2 = 0 := by
      have h1 : (x 0 * y 0 - 1) ^ 2 = (x 0 ^ 2 - 1) * (y 0 ^ 2 - 1) + (x 0 - y 0) ^ 2 := by ring
      rw [eh'] at h1; rw [ex', ey'] at h1; linarith
    have hnn : 0 ≤ (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2 +
        (x 1 * y 4 - x 4 * y 1) ^ 2 + (x 2 * y 3 - x 3 * y 2) ^ 2 +
        (x 2 * y 4 - x 4 * y 2) ^ 2 + (x 3 * y 4 - x 4 * y 3) ^ 2 := by positivity
    nlinarith
  have hsp : (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 + (x 4 - y 4) ^ 2 = 0 := by
    have : -(x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 +
        (x 3 - y 3) ^ 2 + (x 4 - y 4) ^ 2 = 0 := by
      linarith [ex, ey, eh]
    rw [h0] at this; linarith
  have h1 : x 1 = y 1 := by
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3), sq_nonneg (x 4 - y 4)]
  have h2 : x 2 = y 2 := by
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 3 - y 3), sq_nonneg (x 4 - y 4)]
  have h3 : x 3 = y 3 := by
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2), sq_nonneg (x 4 - y 4)]
  have h4 : x 4 = y 4 := by
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  funext i; fin_cases i <;> assumption
private lemma ch_d {x y : R5} (hx : x ∈ H4) (hy : y ∈ H4) :
    cosh (hD x y) = -mI x y :=
  cosh_arcosh (by linarith [h4inl hx hy])
private lemma hd_nn {x y : R5} (hx : x ∈ H4) (hy : y ∈ H4) :
    0 ≤ hD x y :=
  Real.arcosh_nonneg (by linarith [h4inl hx hy])
private lemma hyse {x : R5} (hx : x ∈ H4) : hD x x = 0 := by
  simp [hypDist, hx.1]
private lemma hyeqi {x y : R5} {s : ℝ} (hx : x ∈ H4) (hy : y ∈ H4)
    (hs : 0 ≤ s) :
    hD x y = s ↔ -mI x y = cosh s := by
  refine ⟨fun h => by rw [← h, ch_d hx hy], fun h => ?_⟩
  rw [hD, hypDist, h, Real.arcosh_cosh hs]
private lemma hylti {x y : R5} {s : ℝ} (hx : x ∈ H4) (hy : y ∈ H4)
    (hs : 0 ≤ s) :
    hD x y < s ↔ -mI x y < cosh s := by
  rw [← cosh_strictMonoOn.lt_iff_lt (hd_nn hx hy) hs, ch_d hx hy]
private lemma fr_ti {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) (u v : R4) :
    mI (fun k => u 0 * e 0 k + u 1 * e 1 k + u 2 * e 2 k + u 3 * e 3 k)
      (fun k => v 0 * e 0 k + v 1 * e 1 k + v 2 * e 2 k + v 3 * e 3 k) =
    eD u v := by
  have d : ∀ i : Fin 4, mI (e i) (e i) = 1 := hf.2.2.1
  have o1 : ∀ i j : Fin 4, i ≠ j → mI (e i) (e j) = 0 := hf.2.2.2
  have hlin : ∀ a b : Fin 4, a ≠ b →
      -e a 0 * e b 0 + e a 1 * e b 1 + e a 2 * e b 2 + e a 3 * e b 3 + e a 4 * e b 4 = 0 :=
    fun a b h => o1 a b h
  have e01 := hlin 0 1 (by simp); have e02 := hlin 0 2 (by simp)
  have e03 := hlin 0 3 (by simp); have e12 := hlin 1 2 (by simp)
  have e13 := hlin 1 3 (by simp); have e23 := hlin 2 3 (by simp)
  have d0 := d 0; have d1 := d 1; have d2 := d 2; have d3 := d 3
  dsimp only [mI, minkowskiInner, eD, euclidDot] at d0 d1 d2 d3 ⊢
  have z := congrArg (u 0 * v 0 * ·) d0
  have z1 := congrArg (u 1 * v 1 * ·) d1; have z2 := congrArg (u 2 * v 2 * ·) d2
  have z3 := congrArg (u 3 * v 3 * ·) d3; have w1 := congrArg ((u 0 * v 1 + u 1 * v 0) * ·) e01
  have w2 := congrArg ((u 0 * v 2 + u 2 * v 0) * ·) e02
  have w3 := congrArg ((u 0 * v 3 + u 3 * v 0) * ·) e03
  have w4 := congrArg ((u 1 * v 2 + u 2 * v 1) * ·) e12
  have w5 := congrArg ((u 1 * v 3 + u 3 * v 1) * ·) e13
  have w6 := congrArg ((u 2 * v 3 + u 3 * v 2) * ·) e23
  linarith [z, z1, z2, z3, w1, w2, w3, w4, w5, w6]
private lemma fr_ot {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) (u : R4) :
    mI o (fun k => u 0 * e 0 k + u 1 * e 1 k + u 2 * e 2 k + u 3 * e 3 k) = 0 := by
  have z0 := hf.2.1 0; have z1 := hf.2.1 1; have z2 := hf.2.1 2; have z3 := hf.2.1 3
  dsimp only [mI, minkowskiInner] at z0 z1 z2 z3 ⊢
  linarith [congrArg (u 0 * ·) z0, congrArg (u 1 * ·) z1,
    congrArg (u 2 * ·) z2, congrArg (u 3 * ·) z3]
private lemma sL_in {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) (R₁ R₂ : ℝ) (u v : R4) :
    mI (sL o e R₁ u) (sL o e R₂ v) = -cosh R₁ * cosh R₂ + sinh R₁ * sinh R₂ * eD u v := by
  have h1 := fr_ti hf u v; have h2 := fr_ot hf u; have h3 := fr_ot hf v; have h0 := hf.1.1
  dsimp only [sL, sphereLift, mI, minkowskiInner] at h0 h1 h2 h3 ⊢
  linarith [congrArg (cosh R₁ * cosh R₂ * ·) h0, congrArg (sinh R₁ * sinh R₂ * ·) h1,
    congrArg (cosh R₂ * sinh R₁ * ·) h2,
    congrArg (cosh R₁ * sinh R₂ * ·) h3]
private lemma sl_0lt {o t : R5} (ho : o ∈ H4)
    (hot : mI o t = 0) (htt : mI t t = 1) :
    |t 0| < o 0 := by
  have eo : -o 0 ^ 2 + o 1 ^ 2 + o 2 ^ 2 + o 3 ^ 2 + o 4 ^ 2 + 1 = 0 := by
    have := ho.1; dsimp only [mI, minkowskiInner] at this; linarith
  have et : -t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 + t 4 ^ 2 - 1 = 0 := by
    dsimp only [mI, minkowskiInner] at htt; linarith
  have eot : -o 0 * t 0 + o 1 * t 1 + o 2 * t 2 + o 3 * t 3 + o 4 * t 4 = 0 := by
    dsimp only [mI, minkowskiInner] at hot; linarith
  have hcs : (o 0 * t 0) ^ 2 ≤ (o 0 ^ 2 - 1) * (t 0 ^ 2 + 1) := by
    have hid : (o 0 ^ 2 - 1) * (t 0 ^ 2 + 1) - (o 0 * t 0) ^ 2 =
        (o 1 * t 2 - o 2 * t 1) ^ 2 + (o 1 * t 3 - o 3 * t 1) ^ 2 +
        (o 1 * t 4 - o 4 * t 1) ^ 2 + (o 2 * t 3 - o 3 * t 2) ^ 2 +
        (o 2 * t 4 - o 4 * t 2) ^ 2 + (o 3 * t 4 - o 4 * t 3) ^ 2 := by
      have eo' : o 0 ^ 2 = o 1 ^ 2 + o 2 ^ 2 + o 3 ^ 2 + o 4 ^ 2 + 1 := by linarith
      have et' : t 0 ^ 2 = t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 + t 4 ^ 2 - 1 := by linarith
      have eot' : o 0 * t 0 = o 1 * t 1 + o 2 * t 2 + o 3 * t 3 + o 4 * t 4 := by linarith
      rw [eot', eo', et']; ring
    have : 0 ≤ (o 0 ^ 2 - 1) * (t 0 ^ 2 + 1) - (o 0 * t 0) ^ 2 := by rw [hid]; positivity
    linarith
  have : t 0 ^ 2 < o 0 ^ 2 := by nlinarith
  exact abs_lt.mpr ⟨by nlinarith [ho.2], by nlinarith [ho.2]⟩
private lemma sL_H4 {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) (R : ℝ) {u : R4} (hu : eD u u = 1) :
    sL o e R u ∈ H4 := by
  refine ⟨?_, ?_⟩
  · simp only [mI_]; rw [sL_in hf R R u u, hu]
    linarith [cosh_sq_sub_sinh_sq R]
  · set t : R5 := fun k => u 0 * e 0 k + u 1 * e 1 k + u 2 * e 2 k + u 3 * e 3 k
    have ht0 := abs_lt.mp (sl_0lt hf.1 (fr_ot hf u) ((fr_ti hf u u).trans hu))
    have hc : |sinh R| < cosh R := by
      have hsq := cosh_sq_sub_sinh_sq R; have hcp := cosh_pos R
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    dsimp only [sL, sphereLift]
    have hmul : |sinh R * t 0| < cosh R * o 0 := by
      rw [abs_mul]; exact mul_lt_mul'' hc (abs_lt.mpr ht0) (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_lt.mp hmul).1]
private lemma sL_inj {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) {R : ℝ} (hR : 0 < R) :
    Injective (sL o e R) := by
  intro u v huv; have hsh : sinh R ≠ 0 := (sinh_pos_iff.mpr hR).ne'; funext i
  have hei : mI (sL o e R u) (e i) = mI (sL o e R v) (e i) := by rw [huv]
  have eval_i : ∀ w : R4,
      mI (sL o e R w) (e i) = sinh R * w i := by
    intro w; have z := hf.2.1 i
    have hi : ∀ j : Fin 4, mI (e j) (e i) = if j = i then 1 else 0 := fun j => by
      by_cases h : j = i
      · rw [if_pos h, h]; exact hf.2.2.1 i
      · rw [if_neg h]; exact hf.2.2.2 j i h
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
    have eq1 : mI (sL o e R w) (e i) = cosh R * mI o (e i) +
        sinh R * (w 0 * mI (e 0) (e i) + w 1 * mI (e 1) (e i) +
          w 2 * mI (e 2) (e i) + w 3 * mI (e 3) (e i)) := by
      dsimp only [sL, sphereLift, mI, minkowskiInner]; ring
    rw [eq1, mE z, h0, h1, h2, h3]
    fin_cases i <;> simp
  rw [eval_i u, eval_i v] at hei; exact mul_left_cancel₀ hsh hei
private def st : R5 := fun k => if k = 0 then 1 else 0
private def st1 (i : Fin 4) : R5 := fun k => if k.val = i.val + 1 then 1 else 0
private lemma sF_on : OTF st st1 := by
  refine ⟨⟨by simp [minkowskiInner, st], by simp [st]⟩,
    fun i => by fin_cases i <;> simp [minkowskiInner, st, st1],
    fun i => by fin_cases i <;> norm_num [minkowskiInner, st1],
    fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | norm_num [minkowskiInner, st1]⟩

/-- Strict antitonicity and unique `2 * pi` holonomy root `s = arcosh (2 + sqrt 5)` for the
internal dihedral angles of regular hyperbolic 5-cells and regular hyperbolic 600-cells. -/
theorem fiveCellDihedral_strictAnti : StrictAntiOn fiveCellDihedral (Set.Ioi 0) := by
  intro a ha b hb hab; dsimp only [fiveCellDihedral]
  have hca : 1 < cosh a := one_lt_cosh.mpr (ne_of_gt ha)
  have hcb : 1 < cosh b := one_lt_cosh.mpr (ne_of_gt hb)
  have hlt : cosh a < cosh b :=
    cosh_strictMonoOn (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr hb.le) hab
  have da : 0 < 3 * cosh a + 1 := by linarith
  have db : 0 < 3 * cosh b + 1 := by linarith
  apply arccos_lt_arccos
  · rw [le_div_iff₀ da]; linarith
  · rw [div_lt_div_iff₀ da db]; nlinarith
  · rw [div_le_iff₀ db]; linarith

/-- The internal dihedral angle of a regular hyperbolic 600-cell is strictly decreasing
in its edge length `s > 0`. -/
theorem sixHundredCellDihedral_strictAnti :
    StrictAntiOn sixHundredCellDihedral (Set.Ioi 0) := by
  intro a ha b hb hab; dsimp only [sixHundredCellDihedral]
  have hca : 1 < cosh a := one_lt_cosh.mpr (ne_of_gt ha)
  have hcb : 1 < cosh b := one_lt_cosh.mpr (ne_of_gt hb)
  have hlt : cosh a < cosh b :=
    cosh_strictMonoOn (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr hb.le) hab
  have da : 0 < 3 * cosh a + 1 := by linarith
  have db : 0 < 3 * cosh b + 1 := by linarith
  have hs5 := s5_bd; apply arccos_lt_arccos
  · rw [le_div_iff₀ da]; nlinarith [sq_s5]
  · rw [div_lt_div_iff₀ da db]; nlinarith [sq_s5]
  · rw [div_le_iff₀ db]; nlinarith [sq_s5]
private lemma fisS : fiveCellDihedral sS = 2 * Real.pi / 5 := by
  dsimp only [fiveCellDihedral]; rw [ch_sS]
  have harg : (2 + sqrt 5) / (3 * (2 + sqrt 5) + 1) = (sqrt 5 - 1) / 4 := by
    have hd : 3 * (2 + sqrt 5) + 1 ≠ 0 := by linarith [s5_bd.1]
    rw [div_eq_div_iff hd (by norm_num)]; nlinarith [sq_s5]
  rw [harg, ← cotwp]; exact arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])
private lemma sisS :
    sixHundredCellDihedral sS = 4 * Real.pi / 5 := by
  dsimp only [sixHundredCellDihedral]; rw [ch_sS]
  have harg : -(sqrt 5 * (2 + sqrt 5) + (1 + sqrt 5) / 2) /
      (3 * (2 + sqrt 5) + 1) = -(1 + sqrt 5) / 4 := by
    have hd : 3 * (2 + sqrt 5) + 1 ≠ 0 := by linarith [s5_bd.1]
    rw [div_eq_div_iff hd (by norm_num)]; nlinarith [sq_s5]
  rw [harg, ← cofop]; exact arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])

/-- Exact hyperbolic dihedral-angle rigidity: among all positive edge lengths `s > 0`,
`s = arcosh (2 + sqrt 5)` is the unique solution to each of the two snub-24-cell
triangle-link holonomy equations `2 * theta_600(s) + theta_5(s) = 2 * pi` and
`theta_600(s) + 3 * theta_5(s) = 2 * pi`, as well as to the `{3,3,3,5}` equation
`5 * theta_5(s) = 2 * pi`, with `theta_5 = 2 * pi / 5` and `theta_600 = 4 * pi / 5`. -/
theorem snub24_holonomy_unique_edgeLength :
    fiveCellDihedral (Real.arcosh (2 + Real.sqrt 5)) = 2 * Real.pi / 5 ∧
    sixHundredCellDihedral (Real.arcosh (2 + Real.sqrt 5)) = 4 * Real.pi / 5 ∧
    (∀ s : ℝ, 0 < s → (2 * sixHundredCellDihedral s + fiveCellDihedral s = 2 * Real.pi ↔
        s = Real.arcosh (2 + Real.sqrt 5))) ∧
    (∀ s : ℝ, 0 < s → (sixHundredCellDihedral s + 3 * fiveCellDihedral s = 2 * Real.pi ↔
        s = Real.arcosh (2 + Real.sqrt 5))) ∧
    (∀ s : ℝ, 0 < s → (5 * fiveCellDihedral s = 2 * Real.pi ↔
        s = Real.arcosh (2 + Real.sqrt 5))) := by
  have hs : 0 < sS := sS_p; have f5 := fisS; have f6 := sisS
  refine ⟨f5, f6,
    fun s hsp => ⟨fun heq => ?_, fun h => by change s = sS at h; rw [h, f5, f6]; ring⟩,
    fun s hsp => ⟨fun heq => ?_, fun h => by change s = sS at h; rw [h, f5, f6]; ring⟩,
    fun s hsp => ⟨fun heq => ?_, fun h => by change s = sS at h; rw [h, f5]; ring⟩⟩
  · rcases lt_trichotomy s sS with hlt | rfl | hgt
    · have a1 := sixHundredCellDihedral_strictAnti hsp hs hlt
      have a2 := fiveCellDihedral_strictAnti hsp hs hlt; linarith
    · rfl
    · have a1 := sixHundredCellDihedral_strictAnti hs hsp hgt
      have a2 := fiveCellDihedral_strictAnti hs hsp hgt; linarith
  · rcases lt_trichotomy s sS with hlt | rfl | hgt
    · have a1 := sixHundredCellDihedral_strictAnti hsp hs hlt
      have a2 := fiveCellDihedral_strictAnti hsp hs hlt; linarith
    · rfl
    · have a1 := sixHundredCellDihedral_strictAnti hs hsp hgt
      have a2 := fiveCellDihedral_strictAnti hs hsp hgt; linarith
  · rcases lt_trichotomy s sS with hlt | rfl | hgt
    · linarith [fiveCellDihedral_strictAnti hsp hs hlt]
    · rfl
    · linarith [fiveCellDihedral_strictAnti hs hsp hgt]
private lemma exnoc :
    ∀ (n : ℕ) (v : Fin (n + 1) → Fin n → ℝ), ∃ g : Fin (n + 1) → ℝ,
      (∃ i, g i ≠ 0) ∧ ∑ i : Fin (n + 1), g i • v i = 0
  | 0, _ => ⟨fun _ => 1, ⟨0, one_ne_zero⟩, funext fun k => Fin.elim0 k⟩
  | n + 1, v => by
    by_cases h0 : v 0 = 0
    · exact ⟨fun i => if i = 0 then 1 else 0, ⟨0, by simp⟩, by simp [h0]⟩
    · have hk : ∃ k : Fin (n + 1), v 0 k ≠ 0 := by
        by_contra hall; exact h0 (funext fun k => by_contra fun h => hall ⟨k, h⟩)
      obtain ⟨k, hvk⟩ := hk
      let w : Fin (n + 1) → Fin n → ℝ := fun j r =>
        v j.succ (k.succAbove r) - (v j.succ k / v 0 k) * v 0 (k.succAbove r)
      obtain ⟨c, ⟨j₀, hj₀⟩, hcw⟩ := exnoc n w
      let g : Fin (n + 2) → ℝ := Fin.cases (-(∑ j : Fin (n + 1), c j * (v j.succ k / v 0 k))) c
      refine ⟨g, ⟨j₀.succ, by simpa [g] using hj₀⟩, funext fun m => ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Fin.sum_univ_succ]; simp only [g, Fin.cases_zero, Fin.cases_succ]
      by_cases hmk : m = k
      · subst hmk
        have : (-(∑ j : Fin (n + 1), c j * (v j.succ m / v 0 m))) * v 0 m =
            -(∑ j : Fin (n + 1), c j * v j.succ m) := by
          rw [neg_mul, sum_mul]; congr 1; refine sum_congr rfl fun j _ => ?_
          rw [mul_assoc, div_mul_cancel₀ _ hvk]
        linarith
      · obtain ⟨r, rfl⟩ : ∃ r : Fin n, k.succAbove r = m := by
          by_cases hlt : m < k
          · refine ⟨⟨m.val, by omega⟩, ?_⟩
            have hlt' : (⟨m.val, by omega⟩ : Fin n).castSucc < k := Fin.lt_def.mpr hlt
            simp only [Fin.succAbove, hlt', ↓reduceIte]; rfl
          · have hgt : k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmk)
            refine ⟨⟨m.val - 1, by omega⟩, ?_⟩
            have hge : ¬ (⟨m.val - 1, by omega⟩ : Fin n).castSucc < k := by
              simp [Fin.lt_def]; omega
            simp only [Fin.succAbove, hge, ↓reduceIte, Fin.ext_iff, Fin.val_succ]; omega
        have hr := congrFun hcw r
        simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          mul_sub, sum_sub_distrib, ← sum_mul, ← mul_assoc] at hr
        linarith
private lemma freqz {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) {d : R5}
    (hdo : mI o d = 0) (hde : ∀ i : Fin 4, mI (e i) d = 0) :
    d = 0 := by
  let b : Fin 5 → R5 := Fin.cases o e; have hbd : ∀ j : Fin 5, mI (b j) d = 0 := Fin.cases hdo hde
  have hbb : ∀ j m : Fin 5, mI (b j) (b m) =
      if m = j then (if j = 0 then -1 else 1) else 0 := fun j m => by
    refine Fin.cases ?_ (fun k => ?_) j
    · refine Fin.cases (by simp [b, hf.1.1]) (fun r => by simp [b, hf.2.1 r]) m
    · refine Fin.cases (by simp [b, (Fin.succ_ne_zero k).symm, mI_c _ o, hf.2.1 k])
        (fun r => ?_) m
      by_cases e' : r = k
      · subst e'; simp [b, hf.2.2.1 r]
      · dsimp only [b, Fin.cases_succ]; rw [if_neg (Fin.succ_inj.not.mpr e')]
        exact hf.2.2.2 k r (Ne.symm e')
  by_contra hd
  have hli6 : LinearIndependent ℝ (Fin.cases d b : Fin 6 → R5) :=
    Fintype.linearIndependent_iff.mpr fun g hg => by
      have h0 : ∀ j : Fin 5, g j.succ = 0 := fun j => by
        have h1 : mI (b j) (∑ r : Fin 6, g r • (Fin.cases d b : Fin 6 → R5) r) =
            0 := by rw [hg]; simp [minkowskiInner]
        rw [mI_sr, Fin.sum_univ_succ] at h1
        have hterm : ∀ m : Fin 5, mI (b j) (g m.succ • b m) =
            if m = j then g m.succ * (if j = 0 then -1 else 1) else 0 := fun m => by
          rw [mI_c, mI_sl, mI_c, hbb j m]
          by_cases h : m = j <;> simp [h]
        have h00 : mI (b j) (g 0 • d) = 0 := by rw [mI_c, mI_sl, mI_c, hbd j, mul_zero]
        simp only [Fin.cases_zero, Fin.cases_succ, h00, zero_add, hterm,
          Finset.sum_ite_eq', mem_univ, ↓reduceIte] at h1
        by_cases hj : j = 0
        · rw [if_pos hj] at h1; linarith
        · rw [if_neg hj] at h1; linarith
      rw [Fin.sum_univ_succ] at hg
      simp only [Fin.cases_zero, Fin.cases_succ, h0, zero_smul, sum_const_zero, add_zero] at hg
      exact Fin.cases ((smul_eq_zero.mp hg).resolve_right hd) h0
  obtain ⟨g, ⟨i, hi⟩, hg⟩ := exnoc 5 (Fin.cases d b)
  exact hi (Fintype.linearIndependent_iff.mp hli6 g hg i)
private lemma frex {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) (x : R5) :
    x = (-mI o x) • o + ∑ i : Fin 4, mI (e i) x • e i := by
  let y : R5 := (-mI o x) • o + ∑ i : Fin 4, mI (e i) x • e i
  have hsum_o : mI o (∑ i : Fin 4, mI (e i) x • e i) = 0 := by
    rw [mI_sr]
    have : ∀ i : Fin 4, mI o (mI (e i) x • e i) = 0 := fun i => by
      rw [mI_c o, mI_sl, mI_c _ o, mE (hf.2.1 i), mul_zero]
    simp [this]
  have hsum_e : ∀ i : Fin 4, mI (e i) (∑ j : Fin 4, mI (e j) x • e j) =
      mI (e i) x := fun i => by
    rw [mI_sr]
    have : ∀ j : Fin 4, mI (e i) (mI (e j) x • e j) =
        if j = i then mI (e i) x else 0 := fun j => by
      rw [mI_c (e i), mI_sl]
      by_cases h : j = i
      · subst h; rw [if_pos rfl, mE (hf.2.2.1 j), mul_one]
      · rw [if_neg h, mE (hf.2.2.2 j i h), mul_zero]
    simp [this]
  have hd : x + (-1 : ℝ) • y = 0 := freqz hf
    (by
      have h1 : mI o y = mI o x := by
        dsimp only [y]; rw [mI_c, mI_al, mI_sl, mE hf.1.1, mI_c _ o, hsum_o]
        ring
      rw [mI_c, mI_al, mI_sl, mI_c y o, h1, mI_c x o]; ring)
    (fun i => by
      have h1 : mI (e i) y = mI (e i) x := by
        dsimp only [y]; rw [mI_c, mI_al, mI_sl, mI_c o, mE (hf.2.1 i), mI_c _ (e i), hsum_e i]; ring
      rw [mI_c, mI_al, mI_sl, mI_c y (e i), h1, mI_c x (e i)]; ring)
  funext k; have := congrFun hd k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this; linarith
private lemma oreqz {E : Fin 4 → R4}
    (hE : ∀ i j : Fin 4, eD (E i) (E j) = if i = j then 1 else 0)
    {d : R4} (hd : ∀ i : Fin 4, eD (E i) d = 0) : d = 0 := by
  by_contra hne
  have hli : LinearIndependent ℝ (Fin.cases d E : Fin 5 → R4) :=
    Fintype.linearIndependent_iff.mpr fun g hg => by
      have hs : ∀ i : Fin 4, g i.succ = 0 := fun i => by
        have h1 : eD (E i) (∑ r : Fin 5, g r • (Fin.cases d E : Fin 5 → R4) r) =
            0 := by rw [hg]; simp [euclidDot]
        have hexp : eD (E i) (∑ r : Fin 5, g r • (Fin.cases d E : Fin 5 → R4) r) =
            ∑ r : Fin 5, g r * eD (E i) ((Fin.cases d E : Fin 5 → R4) r) := by
          simp only [euclidDot, Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hexp, Fin.sum_univ_succ] at h1
        simp only [Fin.cases_zero, Fin.cases_succ, hd i, mul_zero, zero_add, hE i,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte] at h1
        exact h1
      rw [Fin.sum_univ_succ] at hg
      simp only [Fin.cases_zero, Fin.cases_succ, hs, zero_smul, sum_const_zero, add_zero] at hg
      exact Fin.cases ((smul_eq_zero.mp hg).resolve_right hne) hs
  obtain ⟨g, ⟨i, hi⟩, hg⟩ := exnoc 4 (Fin.cases d E)
  exact hi (Fintype.linearIndependent_iff.mp hli g hg i)
/-! ### Part 2: Exact `Z[phi]` quaternion model of `2I`, 25 inscribed 24-cells, 10 chiral
5-colorings, snub 24-cell, dodecahedral cubes, and the `5, 5, 1, 0` corona threshold -/
private abbrev ZP := ℤ × ℤ
private def zA (x y : ZP) : ZP := (x.1 + y.1, x.2 + y.2)
private def zS (x y : ZP) : ZP := (x.1 - y.1, x.2 - y.2)
private def zM (x y : ZP) : ZP := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
private noncomputable def zR (x : ZP) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * phi
private noncomputable def zC (x : ZP) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * (1 - phi)
private lemma zR_a (x y : ZP) : zR (zA x y) = zR x + zR y := by
  dsimp only [zR, zA]; push_cast; ring
private lemma zR_s (x y : ZP) : zR (zS x y) = zR x - zR y := by
  dsimp only [zR, zS]; push_cast; ring
private lemma zR_m (x y : ZP) : zR (zM x y) = zR x * zR y := by
  dsimp only [zR, zM]; push_cast; linarith [congrArg ((x.2 : ℝ) * (y.2 : ℝ) * ·) ph_sq]
private lemma zC_a (x y : ZP) : zC (zA x y) = zC x + zC y := by
  dsimp only [zC, zA]; push_cast; ring
private lemma zC_m (x y : ZP) : zC (zM x y) = zC x * zC y := by
  have hpsi : (1 - phi) ^ 2 = (1 - phi) + 1 := by linarith [ph_sq]
  dsimp only [zC, zM]; push_cast; linarith [congrArg ((x.2 : ℝ) * (y.2 : ℝ) * ·) hpsi]
private lemma insqn {p q : ℤ} (hq : q ≠ 0) : p ^ 2 ≠ 5 * q ^ 2 := by
  have hwf : ∀ n : ℕ, ∀ a b : ℤ, b.natAbs = n → b ≠ 0 → a ^ 2 ≠ 5 * b ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hbn hb heq
      have h5a : (5 : ℤ) ∣ a := by
        have h5 : (5 : ℤ) ∣ a ^ 2 := ⟨b ^ 2, heq⟩
        have hr : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
        rcases hr with r | r | r | r | r
        · omega
        all_goals
          exfalso; have : a ^ 2 % 5 = (a % 5 * (a % 5)) % 5 := by rw [sq, Int.mul_emod]
          rw [r] at this; omega
      rcases h5a with ⟨a', rfl⟩; have heq' : b ^ 2 = 5 * a' ^ 2 := by linarith
      have ha' : a' ≠ 0 := fun h => hb (by rw [h] at heq'; nlinarith)
      have hlt : a'.natAbs < n := by
        rw [← hbn]
        have h1 : (a'.natAbs : ℤ) ^ 2 < (b.natAbs : ℤ) ^ 2 := by
          rw [Int.natAbs_sq, Int.natAbs_sq]; have : 0 < a' ^ 2 := sq_pos_of_ne_zero ha'; linarith
        have h2 : (a'.natAbs : ℤ) < (b.natAbs : ℤ) := by
          nlinarith [Int.natCast_nonneg a'.natAbs, Int.natCast_nonneg b.natAbs]
        exact Int.ofNat_lt.mp h2
      exact ih a'.natAbs hlt b a' rfl ha' heq'
  exact hwf q.natAbs p q rfl hq
private lemma zpin : Injective zR := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; dsimp only [zR, phi] at h
  by_cases hb : b₁ = b₂
  · subst hb; have : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
    exact Prod.ext (Int.cast_injective this) rfl
  · exfalso
    have hq : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
    have hre : ((2 * (a₂ - a₁) - (b₁ - b₂) : ℤ) : ℝ) =
        ((b₁ - b₂ : ℤ) : ℝ) * sqrt 5 := by push_cast; linarith
    have hsq : ((2 * (a₂ - a₁) - (b₁ - b₂)) ^ 2 : ℤ) = 5 * (b₁ - b₂) ^ 2 := by
      apply Int.cast_injective (α := ℝ)
      have : (((2 * (a₂ - a₁) - (b₁ - b₂)) ^ 2 : ℤ) : ℝ) =
          (((2 * (a₂ - a₁) - (b₁ - b₂) : ℤ) : ℝ)) ^ 2 := by push_cast; ring
      rw [this, hre, mul_pow, sq_s5]; push_cast; ring
    exact insqn hq hsq

private def qM (u v : R4) : R4
  | 0 => u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3
  | 1 => u 0 * v 1 + u 1 * v 0 + u 2 * v 3 - u 3 * v 2
  | 2 => u 0 * v 2 - u 1 * v 3 + u 2 * v 0 + u 3 * v 1
  | 3 => u 0 * v 3 + u 1 * v 2 - u 2 * v 1 + u 3 * v 0
private def qK (u : R4) : R4
  | 0 => u 0
  | 1 => -u 1
  | 2 => -u 2
  | 3 => -u 3
private def qU : R4
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
private lemma qM_a (a b c : R4) : qM (qM a b) c = qM a (qM b c) := by
  funext k; fin_cases k <;> (dsimp [qM]; ring)
private lemma qM_1r (a : R4) : qM a qU = a := by
  funext k; fin_cases k <;> (dsimp [qM, qU]; ring)
private lemma qM_1l (a : R4) : qM qU a = a := by
  funext k; fin_cases k <;> (dsimp [qM, qU]; ring)
private lemma qMqC {a : R4} (ha : eD a a = 1) :
    qM a (qK a) = qU := by
  dsimp only [eD, euclidDot] at ha; funext k; fin_cases k <;> (dsimp [qM, qK, qU]; linarith)
private lemma qCqM {a : R4} (ha : eD a a = 1) :
    qM (qK a) a = qU := by
  dsimp only [eD, euclidDot] at ha; funext k; fin_cases k <;> (dsimp [qM, qK, qU]; linarith)
private lemma qC_m (a b : R4) :
    qK (qM a b) = qM (qK b) (qK a) := by
  funext k; fin_cases k <;> (dsimp [qM, qK]; ring)
private lemma qC_i (a : R4) : qK (qK a) = a := by
  funext k; fin_cases k <;> simp [qK]
private lemma eD_ql {a : R4} (ha : eD a a = 1)
    (b c : R4) : eD (qM a b) (qM a c) = eD b c := by
  dsimp [eD, euclidDot, qM] at ha ⊢
  linarith [congrArg ((b 0 * c 0 + b 1 * c 1 + b 2 * c 2 + b 3 * c 3) * ·) ha]
private lemma eD_qr {a : R4} (ha : eD a a = 1)
    (b c : R4) : eD (qM b a) (qM c a) = eD b c := by
  dsimp [eD, euclidDot, qM] at ha ⊢
  linarith [congrArg ((b 0 * c 0 + b 1 * c 1 + b 2 * c 2 + b 3 * c 3) * ·) ha]
private lemma eD_qc (b c : R4) :
    eD (qK b) (qK c) = eD b c := by
  dsimp [eD, euclidDot, qK]; ring
private lemma eD_c (a b : R4) : eD a b = eD b a := by
  dsimp only [eD, euclidDot]; ring
private def ep12 (m : Fin 12) : Fin 4 → Fin 4 :=
  match m with
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 1 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  | 2 => fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  | 3 => fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  | 4 => fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
  | 5 => fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0
  | 6 => fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3
  | 7 => fun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0
  | 8 => fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  | 9 => fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1
  | 10 => fun | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2
  | 11 => fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
private lemma ditwu {u : R4} (hu : D24 u) :
    eD u u = 1 := by
  have hsq : ∀ x a : ℝ, |x| = a → x ^ 2 = a ^ 2 := fun x a h => by rw [← sq_abs, h]
  rcases hu with ⟨i, hi, hj⟩ | hall
  · have hs : ∀ j : Fin 4, u j ^ 2 = if j = i then 1 else 0 := fun j => by
      by_cases h : j = i
      · subst h; simpa using hsq _ _ hi
      · simp [h, hj j h]
    have s0 := hs 0; have s1 := hs 1; have s2 := hs 2; have s3 := hs 3
    have eqd : eD u u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by dsimp [eD, euclidDot]; ring
    rw [eqd, s0, s1, s2, s3]; fin_cases i <;> simp
  · have s0 := hsq _ _ (hall 0); have s1 := hsq _ _ (hall 1)
    have s2 := hsq _ _ (hall 2); have s3 := hsq _ _ (hall 3); dsimp only [eD, euclidDot]; linarith
private lemma disnu {u : R4} (hu : D96 u) :
    eD u u = 1 := by
  rcases hu with ⟨σ, _, h0, h1, h2, h3⟩
  have hsum : eD u u = ∑ i : Fin 4, u i ^ 2 := by simp [euclidDot, Fin.sum_univ_four, sq]
  rw [hsum, ← Equiv.sum_comp σ, Fin.sum_univ_four]
  have s0 : u (σ 0) ^ 2 = ((1 + sqrt 5) / 4) ^ 2 := by rw [← sq_abs, h0]
  have s1 : u (σ 1) ^ 2 = ((sqrt 5 - 1) / 4) ^ 2 := by rw [← sq_abs, h1]
  have s2 : u (σ 2) ^ 2 = (1 / 2) ^ 2 := by rw [← sq_abs, h2]
  rw [s0, s1, s2, h3]; nlinarith [sq_s5]
private lemma d6_u {u : R4} (hu : D6 u) :
    eD u u = 1 :=
  hu.elim ditwu disnu
private lemma twdis {u : R4}
    (h24 : D24 u) (h96 : D96 u) : False := by
  rcases h96 with ⟨σ, _, h0, _, _, h3⟩; have hs5 := s5_bd; rcases h24 with ⟨i, hi, hj⟩ | hall
  · by_cases he : σ 0 = i
    · rw [he, hi] at h0; linarith
    · rw [hj (σ 0) he, abs_zero] at h0; linarith
  · have := hall (σ 3); rw [h3, abs_zero] at this; norm_num at this
/-! ### Part 2b: The `2I` group, 25 inscribed 24-cells, 10 chiral 5-colorings, the antipode
parity identity, and the sharp `5, 5, 1, 0` corona threshold -/
private noncomputable def g5 : R4
  | 0 => iq / 2
  | 1 => 1 / 2
  | 2 => phi / 2
  | 3 => 0
private noncomputable def g5P : Fin 5 → R4
  | 0 => qU
  | 1 => g5
  | 2 => fun | 0 => -phi / 2 | 1 => iq / 2 | 2 => 1 / 2 | 3 => 0
  | 3 => fun | 0 => -phi / 2 | 1 => -iq / 2 | 2 => -1 / 2 | 3 => 0
  | 4 => fun | 0 => iq / 2 | 1 => -1 / 2 | 2 => -phi / 2 | 3 => 0
private lemma g5P_a (a b : Fin 5) : qM (g5P a) (g5P b) = g5P (a + b) := by
  fin_cases a <;> fin_cases b <;> (funext k; fin_cases k <;>
    (dsimp [g5P, g5, qU, qM]
     simp only [ip_eq, neg_div, neg_mul, mul_neg, mul_zero, zero_mul, div_mul_div_comm, sub_mul,
       mul_sub, one_mul, mul_one, ph_2]; ring1))
private lemma qCg5 (a : Fin 5) : qK (g5P a) = g5P (-a) := by
  have r : ∀ b c : Fin 5, c = -b → (∀ k : Fin 4, qK (g5P b) k = g5P c k) →
      qK (g5P b) = g5P (-b) := fun b c h hk => h ▸ funext hk
  fin_cases a
  · exact r 0 0 rfl fun k => by fin_cases k <;> simp [g5P, qU, qK]
  · exact r 1 4 rfl fun k => by fin_cases k <;> simp [g5P, g5, qK, neg_div]
  · exact r 2 3 rfl fun k => by fin_cases k <;> simp [g5P, qK, neg_div]
  · exact r 3 2 rfl fun k => by fin_cases k <;> simp [g5P, qK, neg_div]
  · exact r 4 1 rfl fun k => by fin_cases k <;> simp [g5P, g5, qK, neg_div]
private lemma g5P_6 (a : Fin 5) : D6 (g5P a) := by
  have hp : |phi / 2| = (1 + sqrt 5) / 4 := by
    rw [abs_of_pos (by linarith [ph_p])]; dsimp only [phi]; ring
  have hnp : |-phi / 2| = (1 + sqrt 5) / 4 := by
    rw [show -phi / 2 = -(phi / 2) by ring, abs_neg, hp]
  have hi : |iq / 2| = (sqrt 5 - 1) / 4 := by
    rw [abs_of_pos (by linarith [ip_p])]; dsimp only [iq]; ring
  have hni : |-iq / 2| = (sqrt 5 - 1) / 4 := by rw [show -iq / 2 = -(iq / 2) by ring, abs_neg, hi]
  let σ1 : Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hs1 : Perm.sign σ1 = 1 := by simp [σ1, Perm.sign_mul]
  have s10 : σ1 0 = 2 := rfl; have s11 : σ1 1 = 0 := rfl
  have s12 : σ1 2 = 1 := rfl; have s13 : σ1 3 = 3 := rfl
  fin_cases a
  · exact Or.inl (Or.inl ⟨0, by simp [g5P, qU], fun j hj => by fin_cases j <;> simp_all [g5P, qU]⟩)
  · exact Or.inr ⟨σ1, hs1, by rw [s10]; exact hp, by rw [s11]; exact hi,
      by rw [s12]; dsimp [g5P, g5]; norm_num, by rw [s13]; rfl⟩
  · exact Or.inr ⟨Equiv.refl _, Perm.sign_refl, hnp, hi, by dsimp [g5P]; norm_num, rfl⟩
  · exact Or.inr ⟨Equiv.refl _, Perm.sign_refl, hnp, hni, by dsimp [g5P]; norm_num, rfl⟩
  · exact Or.inr ⟨σ1, hs1, by rw [s10]; exact hnp, by rw [s11]; exact hi,
      by rw [s12]; dsimp [g5P]; norm_num, by rw [s13]; rfl⟩
private lemma g5P_u (a : Fin 5) : eD (g5P a) (g5P a) = 1 := d6_u (g5P_6 a)
private lemma g5me2 (a : Fin 5) : D24 (g5P a) ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by
    subst h
    exact Or.inl ⟨0, by norm_num [g5P, qU], fun j hj => by fin_cases j <;> simp_all [g5P, qU]⟩⟩
  fin_cases a
  · rfl
  all_goals
    exfalso
    exact twdis h
      ((g5P_6 _).resolve_left fun h' => by
        rcases h' with ⟨i, hi, hj⟩ | hall
        · have hs5 := s5_bd
          fin_cases i <;>
            (dsimp [g5P, g5, phi, iq] at hi
             rw [abs_eq (by norm_num)] at hi; rcases hi with hi | hi <;> linarith)
        · have := hall 3; norm_num [g5P, g5] at this)
private lemma d24_1 : D24 qU := (g5me2 0).mpr rfl
private lemma d24_cj {u : R4} (hu : D24 u) :
    D24 (qK u) := by
  have habs : ∀ i : Fin 4, |qK u i| = |u i| := fun i => by
    fin_cases i <;> simp [qK]
  rcases hu with ⟨i, hi, hj⟩ | hall
  · refine Or.inl ⟨i, (habs i).trans hi, fun j hji => ?_⟩
    exact abs_eq_zero.mp ((habs j).trans (by rw [hj j hji, abs_zero]))
  · exact Or.inr fun i => (habs i).trans (hall i)
private lemma snqC {u : R4} (hu : D96 u) :
    D96 (qK u) := by
  have habs : ∀ i : Fin 4, |qK u i| = |u i| := fun i => by
    fin_cases i <;> simp [qK]
  rcases hu with ⟨σ, hs, h0, h1, h2, h3⟩
  exact ⟨σ, hs, (habs _).trans h0, (habs _).trans h1, (habs _).trans h2,
    abs_eq_zero.mp ((habs _).trans (by rw [h3, abs_zero]))⟩
private lemma d6_cj {u : R4} (hu : D6 u) :
    D6 (qK u) :=
  hu.elim (fun h => Or.inl (d24_cj h)) (fun h => Or.inr (snqC h))
private lemma ab_pm {x a : ℝ} (ha : 0 ≤ a) (h : |x| = a) : x = a ∨ x = -a := (abs_eq ha).mp h
private lemma d24_mb (i : Fin 4) {v : R4}
    (hv : D24 v) :
    D24 (qM (fun k => if k = i then (1 : ℝ) else 0) v) := by
  let σ : Fin 4 → Perm (Fin 4)
    | 0 => Equiv.refl (Fin 4)
    | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
    | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
    | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
  have habs : ∀ k : Fin 4,
      |qM (fun m => if m = i then (1 : ℝ) else 0) v k| = |v (σ i k)| := fun k => by
    fin_cases i <;> fin_cases k <;> simp [qM, σ, Equiv.swap_apply_def]
  rcases hv with ⟨j, hj, h0⟩ | hall
  · refine Or.inl ⟨(σ i).symm j, by rw [habs, apply_symm_apply, hj], fun k hk => ?_⟩
    have hne : σ i k ≠ j := fun h => hk (by rw [← h, symm_apply_apply])
    exact abs_eq_zero.mp ((habs k).trans (by rw [h0 _ hne, abs_zero]))
  · exact Or.inr fun k => (habs k).trans (hall _)
private lemma d24_n {u : R4} (hu : D24 u) :
    D24 (fun k => -u k) := by
  rcases hu with ⟨i, hi, hj⟩ | hall
  · exact Or.inl ⟨i, by rw [abs_neg, hi], fun j hji => by dsimp only; rw [hj j hji, neg_zero]⟩
  · exact Or.inr fun i => by rw [abs_neg, hall i]
private lemma snne {u : R4} (hu : D96 u) :
    D96 (fun k => -u k) := by
  rcases hu with ⟨σ, hs, h0, h1, h2, h3⟩
  exact ⟨σ, hs, by rw [abs_neg, h0], by rw [abs_neg, h1], by rw [abs_neg, h2],
    by dsimp only; rw [h3, neg_zero]⟩
private lemma qM_nl (u v : R4) :
    qM (fun k => -u k) v = fun k => -qM u v k := by
  funext k; fin_cases k <;> (dsimp [qM]; ring)
private lemma d24_m {u v : R4} (hu : D24 u) (hv : D24 v) : D24 (qM u v) := by
  let eb (i : Fin 4) : R4 := fun k => if k = i then 1 else 0
  have hr : ∀ (i : Fin 4) {w : R4}, D24 w → D24 (qM w (eb i)) := fun i {w} hw => by
    rw [← qC_i (qM w _), qC_m]
    by_cases h0 : i = 0
    · subst h0; rw [show qK (eb 0) = qU by funext k; fin_cases k <;> simp [qK, eb, qU],
        qM_1l, qC_i]; exact hw
    · rw [show qK (eb i) = fun k => -eb i k by funext k; fin_cases i <;> fin_cases k <;>
        simp_all [qK, eb], qM_nl]; exact d24_cj (d24_n (d24_mb i (d24_cj hw)))
  have hax : ∀ {x : R4} (i : Fin 4), |x i| = 1 → (∀ k, k ≠ i → x k = 0) →
      x = eb i ∨ x = fun k => -eb i k := fun {x} i hi hj =>
    (ab_pm (by norm_num) hi).imp
      (fun h => funext fun k => by by_cases e : k = i <;> simp_all [eb])
      (fun h => funext fun k => by by_cases e : k = i <;> simp_all [eb])
  rcases hu with ⟨i, hi, hj⟩ | hallu
  · rcases hax i hi hj with rfl | rfl
    · exact d24_mb i hv
    · rw [qM_nl]; exact d24_n (d24_mb i hv)
  · rcases hv with ⟨j, hj, h0⟩ | hallv
    · rcases hax j hj h0 with rfl | rfl
      · exact hr j (Or.inr hallu)
      · rw [show qM u (fun k => -eb j k) = fun k => -qM u (eb j) k by
          funext k; fin_cases k <;> (dsimp [qM]; ring)]; exact d24_n (hr j (Or.inr hallu))
    · have hpm : ∀ x : ℝ, |x| = 1 / 2 → ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ x = a / 2 := fun x hx =>
        (ab_pm (by norm_num) hx).elim (fun h => ⟨1, Or.inl rfl, by norm_num [h]⟩)
          (fun h => ⟨-1, Or.inr rfl, by norm_num [h]⟩)
      choose a ha using fun k => hpm (u k) (hallu k)
      choose b hb using fun k => hpm (v k) (hallv k)
      let g : Fin 4 → ℤ := fun
        | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
        | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
        | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
        | 3 => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0
      have hg : ∀ k, qM u v k = (g k : ℝ) / 4 := fun k => by
        fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, qM, g,
          (ha _).2, (hb _).2]; push_cast; ring)
      have pm (i j) : (a i * b j - a i - b j + 1) % 4 = 0 := by
        rcases (ha i).1 with e | e <;> rcases (hb j).1 with f | f <;> norm_num [e, f]
      have oa (i) : a i % 2 = 1 := by rcases (ha i).1 with e | e <;> omega
      have ob (i) : b i % 2 = 1 := by rcases (hb i).1 with e | e <;> omega
      have hm : g 0 % 2 = 0 ∧ ∀ k, g k % 4 = g 0 % 4 := by
        have s0 : (g 0 - (a 0 - a 1 - a 2 - a 3 + b 0 - b 1 - b 2 - b 3 + 2)) % 4 = 0 := by
          have := pm 0 0; have := pm 1 1; have := pm 2 2; have := pm 3 3; dsimp [g]; omega
        have := oa 1; have := oa 2; have := oa 3; have := ob 1; have := ob 2; have := ob 3
        refine ⟨by have := oa 0; have := ob 0; omega, fun k => by
          fin_cases k
          · rfl
          · have : (g 1 - (a 0 + a 1 + a 2 - a 3 + b 0 + b 1 - b 2 + b 3 - 2)) % 4 = 0 := by
              have := pm 0 1; have := pm 1 0; have := pm 2 3; have := pm 3 2; dsimp [g]; omega
            change g 1 % 4 = g 0 % 4; omega
          · have : (g 2 - (a 0 - a 1 + a 2 + a 3 + b 0 + b 1 + b 2 - b 3 - 2)) % 4 = 0 := by
              have := pm 0 2; have := pm 1 3; have := pm 2 0; have := pm 3 1; dsimp [g]; omega
            change g 2 % 4 = g 0 % 4; omega
          · have : (g 3 - (a 0 + a 1 - a 2 + a 3 + b 0 - b 1 + b 2 + b 3 - 2)) % 4 = 0 := by
              have := pm 0 3; have := pm 1 2; have := pm 2 1; have := pm 3 0; dsimp [g]; omega
            change g 3 % 4 = g 0 % 4; omega⟩
      have hq : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2 = 16 := by
        have h1 : eD (qM u v) (qM u v) = 1 :=
          (eD_ql (ditwu (Or.inr hallu)) v v).trans (ditwu (Or.inr hallv))
        simp only [eD, euclidDot, hg] at h1
        exact_mod_cast (show ((g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2 : ℤ) : ℝ) = 16 by
          push_cast; linarith)
      by_cases h4 : g 0 % 4 = 0
      · have hd : ∀ k, g k = 4 * (g k / 4) := fun k => by have := hm.2 k; omega
        have hnz : ∃ i : Fin 4, g i / 4 ≠ 0 := by
          by_contra hn
          have z : ∀ i, g i = 0 := fun i => by rw [hd i, not_not.mp fun h => hn ⟨i, h⟩, mul_zero]
          simp [z] at hq
        obtain ⟨i, hi⟩ := hnz
        have hgi : 16 ≤ g i ^ 2 := by
          rw [hd i]; have : 1 ≤ (g i / 4) ^ 2 := by
            rcases (by omega : g i / 4 ≤ -1 ∨ 1 ≤ g i / 4) with h | h <;> nlinarith
          nlinarith
        have hsum : g i ^ 2 + ∑ j ∈ univ.erase i, g j ^ 2 = 16 := by
          rw [Finset.add_sum_erase univ (fun j => g j ^ 2) (mem_univ i), Fin.sum_univ_four]
          exact hq
        have hge : 0 ≤ ∑ j ∈ univ.erase i, g j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have hi2 : g i ^ 2 = 16 := by linarith
        refine Or.inl ⟨i, by rw [hg i, abs_div, show |(4 : ℝ)| = 4 by norm_num]
                             have : |g i| = 4 := by
                               rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show g i ^ 2 = 4 ^ 2 by
                                 linarith) with e | e <;> simp [e]
                             have r : |(g i : ℝ)| = 4 := by exact_mod_cast this
                             rw [r]; norm_num, fun j hj => ?_⟩
        have he0 : ∑ k ∈ univ.erase i, g k ^ 2 = 0 := by linarith
        have hj0 := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          he0 j (mem_erase.mpr ⟨hj, mem_univ j⟩))
        simp [hg j, hj0]
      · have hge : ∀ k, 4 ≤ g k ^ 2 := fun k => by
          have : g k % 4 = 2 := by have := hm.2 k; have := hm.1; omega
          rcases (by omega : g k ≤ -2 ∨ 2 ≤ g k) with h | h <;> nlinarith
        refine Or.inr fun k => ?_
        have hk2 : g k ^ 2 = 4 := by
          have := hge 0; have := hge 1; have := hge 2; have := hge 3
          fin_cases k <;> linarith
        have : |g k| = 2 := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show g k ^ 2 = 2 ^ 2 by
          linarith) with e | e <;> simp [e]
        rw [hg k, abs_div, show |(g k : ℝ)| = 2 from by exact_mod_cast this]; norm_num
private lemma snqMb (i : Fin 4) {v : R4} (hv : D96 v) :
    D96 (qM (fun k => if k = i then (1 : ℝ) else 0) v) := by
  let τ : Fin 4 → Perm (Fin 4)
    | 0 => Equiv.refl (Fin 4)
    | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
    | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
    | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
  have hsign : ∀ m : Fin 4, Perm.sign (τ m) = 1 := fun m => by
    fin_cases m
    · exact Perm.sign_refl
    all_goals
      dsimp only [τ]; rw [Perm.sign_mul, Perm.sign_swap (by simp), Perm.sign_swap (by simp)]
      norm_num
  have habs : ∀ k : Fin 4,
      |qM (fun m => if m = i then (1 : ℝ) else 0) v k| = |v (τ i k)| := fun k => by
    fin_cases i <;> fin_cases k <;> simp [qM, τ, Equiv.swap_apply_def]
  rcases hv with ⟨σ, hs, h0, h1, h2, h3⟩
  refine ⟨(τ i).symm * σ, by simp [Perm.sign_mul, hsign i, hs], ?_, ?_, ?_, ?_⟩
  · simpa [Perm.mul_apply, habs] using h0
  · simpa [Perm.mul_apply, habs] using h1
  · simpa [Perm.mul_apply, habs] using h2
  · exact abs_eq_zero.mp (by simpa [Perm.mul_apply, habs] using h3)
private lemma eveq (m : Fin 12) :
    ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧ ∀ k, σ k = ep12 m k := by
  have g : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → (∀ k,
    (Equiv.swap a b * Equiv.swap c d) k = ep12 m k) →
      ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧ ∀ k, σ k = ep12 m k := fun a b c d ab cd h =>
    ⟨_, by rw [Perm.sign_mul, Perm.sign_swap ab, Perm.sign_swap cd]; norm_num, h⟩
  fin_cases m
  exacts [⟨1, Perm.sign_one, fun k => by fin_cases k <;> rfl⟩,
    g 1 3 1 2 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 1 2 1 3 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 1 2 3 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 2 0 1 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 3 0 1 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 1 0 2 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 3 0 2 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 2 1 3 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 1 0 3 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 2 0 3 (by simp) (by simp) fun k => by fin_cases k <;> rfl,
    g 0 3 1 2 (by simp) (by simp) fun k => by fin_cases k <;> rfl]
private lemma sn_mk (m : Fin 12) {u : R4}
    (h0 : |u (ep12 m 0)| = phi / 2)
    (h1 : |u (ep12 m 1)| = iq / 2)
    (h2 : |u (ep12 m 2)| = 1 / 2)
    (h3 : u (ep12 m 3) = 0) : D96 u := by
  obtain ⟨σ, hs, heq⟩ := eveq m; refine ⟨σ, hs, ?_, ?_, ?_, ?_⟩
  · rw [heq 0, h0]; dsimp only [phi]; ring
  · rw [heq 1, h1]; dsimp only [iq]; ring
  · rw [heq 2, h2]
  · rw [heq 3, h3]
private lemma g5qMo (a : Fin 5) (ha : a ≠ 0) :
    D96 (qM (g5P a) (fun _ => 1 / 2)) := by
  have hp : phi ^ 2 = phi + 1 := ph_sq; have hi : iq = phi - 1 := ip_eq; have hpp : 0 < phi := ph_p
  have hip : 0 < iq := ip_p
  have mk_abs : ∀ x y : ℝ, 0 < y → (x = y ∨ x = -y) → |x| = y := fun x y hy h => by
    rcases h with rfl | rfl <;> [exact abs_of_pos hy; rw [abs_neg, abs_of_pos hy]]
  fin_cases a
  · exact (ha rfl).elim
  · refine sn_mk 4 (mk_abs _ _ (by linarith) (Or.inl ?_))
      (mk_abs _ _ (by linarith) (Or.inl ?_)) (mk_abs _ _ (by norm_num) (Or.inr ?_)) ?_
    all_goals dsimp [ep12, qM, g5P, g5]; linarith
  · refine sn_mk 1 (mk_abs _ _ (by linarith) (Or.inr ?_))
      (mk_abs _ _ (by linarith) (Or.inr ?_)) (mk_abs _ _ (by norm_num) (Or.inr ?_)) ?_
    all_goals dsimp [ep12, qM, g5P]; linarith
  · refine sn_mk 5 (mk_abs _ _ (by linarith) (Or.inr ?_))
      (mk_abs _ _ (by linarith) (Or.inr ?_)) (mk_abs _ _ (by norm_num) (Or.inr ?_)) ?_
    all_goals dsimp [ep12, qM, g5P]; linarith
  · refine sn_mk 2 (mk_abs _ _ (by linarith) (Or.inl ?_))
      (mk_abs _ _ (by linarith) (Or.inl ?_)) (mk_abs _ _ (by norm_num) (Or.inr ?_)) ?_
    all_goals dsimp [ep12, qM, g5P]; linarith
private lemma g5qM1 (a : Fin 5) (ha : a ≠ 0) :
    D96 (qM (g5P a) (qK (fun _ => 1 / 2))) := by
  have hp := ph_sq; have hi := ip_eq; have hpp := ph_p; have hip := ip_p
  have mk_abs : ∀ x y : ℝ, 0 < y → (x = y ∨ x = -y) → |x| = y := fun x y hy h => by
    rcases h with rfl | rfl <;> [exact abs_of_pos hy; rw [abs_neg, abs_of_pos hy]]
  fin_cases a
  · exact (ha rfl).elim
  · refine sn_mk 0 (mk_abs _ _ (by linarith) (Or.inl ?_))
      (mk_abs _ _ (by linarith) (Or.inr ?_)) (mk_abs _ _ (by norm_num) (Or.inl ?_)) ?_
    all_goals dsimp [ep12, qM, qK, g5P, g5]; linarith
  · refine sn_mk 7 (mk_abs _ _ (by linarith) (Or.inl ?_))
      (mk_abs _ _ (by linarith) (Or.inl ?_)) (mk_abs _ _ (by norm_num) (Or.inl ?_)) ?_
    all_goals dsimp [ep12, qM, qK, g5P]; linarith
  · refine sn_mk 2 (mk_abs _ _ (by linarith) (Or.inr ?_))
      (mk_abs _ _ (by linarith) (Or.inl ?_)) (mk_abs _ _ (by norm_num) (Or.inl ?_)) ?_
    all_goals dsimp [ep12, qM, qK, g5P]; linarith
  · refine sn_mk 8 (mk_abs _ _ (by linarith) (Or.inr ?_))
      (mk_abs _ _ (by linarith) (Or.inr ?_)) (mk_abs _ _ (by norm_num) (Or.inr ?_)) ?_
    all_goals dsimp [ep12, qM, qK, g5P]; linarith
private lemma g5qM2 (a : Fin 5) (ha : a ≠ 0) {t : R4} (ht : D24 t) : D96 (qM (g5P a) t) := by
  let eB (i : Fin 4) : R4 := fun k => if k = i then 1 else 0
  have hax : ∀ {w u : R4}, D96 w → (∃ i, |u i| = 1 ∧ ∀ j, j ≠ i → u j = 0) → D96 (qM w u) := by
    rintro w u hw ⟨i, hi, hj⟩
    have hbr : D96 (qM w (eB i)) := by
      rw [← qC_i (qM w _), qC_m]
      by_cases h0 : i = 0
      · subst h0; rw [show qK (eB 0) = qU by funext k; fin_cases k <;> simp [eB, qK, qU],
          qM_1l, qC_i]; exact hw
      · rw [show qK (eB i) = fun k => -eB i k by funext k; fin_cases i <;> fin_cases k <;>
          simp_all [eB, qK], qM_nl]; exact snqC (snne (snqMb i (snqC hw)))
    rcases ab_pm zero_le_one hi with h | h
    · rwa [show u = eB i from funext fun k => by by_cases e : k = i <;> simp_all [eB]]
    · rw [show u = fun k => -eB i k from funext fun k => by by_cases e : k = i <;> simp_all [eB],
        show qM w (fun k => -eB i k) = fun k => -qM w (eB i) k by
          funext k; fin_cases k <;> (dsimp [qM]; ring)]; exact snne hbr
  rcases ht with h1 | hall
  · refine hax ?_ h1
    have ap := abs_of_pos (half_pos ph_p); have ai := abs_of_pos (half_pos ip_p)
    have anp : |-phi / 2| = phi / 2 := by rw [neg_div, abs_neg, ap]
    have ani : |-iq / 2| = iq / 2 := by rw [neg_div, abs_neg, ai]
    fin_cases a <;> first
      | exact (ha rfl).elim
      | exact sn_mk 6 ap ai (by norm_num [g5P, g5, ep12]) rfl
      | exact sn_mk 0 anp ai (by norm_num [g5P, ep12]) rfl
      | exact sn_mk 0 anp ani (by norm_num [g5P, ep12]) rfl
      | exact sn_mk 6 anp ai (by norm_num [g5P, ep12]) rfl
  · let ω : R4 := fun _ => 1 / 2
    have hω : D24 ω := Or.inr fun _ => by norm_num [ω]
    have uω : eD ω ω = 1 := ditwu hω
    rcases d24_m (d24_cj hω) (Or.inr hall) with h1 | hA
    · rw [show qM (g5P a) t = qM (qM (g5P a) ω) (qM (qK ω) t) by
        rw [qM_a, ← qM_a ω, qMqC uω, qM_1l]]; exact hax (g5qMo a ha) h1
    · rcases d24_m hω (Or.inr hall) with h2 | hB
      · rw [show qM (g5P a) t = qM (qM (g5P a) (qK ω)) (qM ω t) by
          rw [qM_a, ← qM_a (qK ω), qCqM uω, qM_1l]]; exact hax (g5qM1 a ha) h2
      · exfalso; have es : qM (qK ω) t 0 + qM ω t 0 = t 0 := by dsimp [qM, qK, ω]; ring
        rcases ab_pm (by norm_num) (hA 0) with a0 | a0 <;>
          rcases ab_pm (by norm_num) (hB 0) with b0 | b0 <;>
          rcases ab_pm (by norm_num) (hall 0) with t0 | t0 <;> linarith
private lemma g50 : g5P 0 = qU := rfl
private def c24 (a b : Fin 5) : Set R4 := {u | ∃ t, D24 t ∧ u = qM (qM (g5P a) t) (g5P b)}
private lemma cezes (a : Fin 5) :
    c24 a 0 ⊆ {u | D6 u} := by
  rintro _ ⟨t, ht, rfl⟩
  rw [show g5P 0 = qU from rfl, qM_1r]
  by_cases ha : a = 0
  · subst ha; rw [show g5P 0 = qU from rfl, qM_1l]; exact Or.inl ht
  · exact Or.inr (g5qM2 a ha ht)
private lemma cezed {a b : Fin 5} (hab : a ≠ b) :
    Disjoint (c24 a 0) (c24 b 0) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  simp only [show g5P 0 = qU from rfl, qM_1r] at heq
  have h1 : g5P (a - b) = qM t₂ (qK t₁) := by
    have k : qM (g5P (-b)) (qM (qM (g5P a) t₁) (qK t₁)) =
        qM (g5P (-b)) (qM (qM (g5P b) t₂) (qK t₁)) := by rw [heq]
    rw [qM_a (g5P a), qMqC (ditwu ht₁), qM_1r, g5P_a,
      ← qM_a (g5P (-b)), ← qM_a (g5P (-b)), g5P_a, neg_add_cancel,
      show g5P 0 = qU from rfl, qM_1l] at k
    rw [show a - b = -b + a by abel, k]
  exact hab (sub_eq_zero.mp ((g5me2 (a - b)).mp (h1 ▸ d24_m ht₂ (d24_cj ht₁))))
/-! ### Part 2c: Cardinalities, closure of `2I`, classification of the 25 inscribed
24-cells and 10 chiral 5-colorings, the antipode parity identity, and the corona threshold -/
private noncomputable def fi : Finset R4 :=
  (univ.biUnion fun i : Fin 4 =>
    ({(fun k : Fin 4 => if k = i then (1 : ℝ) else 0),
      (fun k : Fin 4 => if k = i then (-1 : ℝ) else 0)} : Finset R4)) ∪
  (univ.image fun s : Fin 4 → Bool => fun k : Fin 4 => if s k then (1 / 2 : ℝ) else -1 / 2)
private lemma mefii (u : R4) : u ∈ fi ↔ D24 u := by
  classical
  simp only [fi, mem_union, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, mem_image]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨i, rfl | rfl⟩ | ⟨s, rfl⟩
    · exact Or.inl ⟨i, by simp, fun j hj => if_neg hj⟩
    · exact Or.inl ⟨i, by simp, fun j hj => if_neg hj⟩
    · exact Or.inr fun k => by dsimp only; cases s k <;> norm_num
  · rcases h with ⟨i, hi, hj⟩ | hall
    · rcases ab_pm (by norm_num) hi with hp | hn
      · refine Or.inl ⟨i, Or.inl (funext fun k => ?_)⟩
        by_cases hk : k = i <;> [rw [hk, hp, if_pos rfl]; rw [hj k hk, if_neg hk]]
      · refine Or.inl ⟨i, Or.inr (funext fun k => ?_)⟩
        by_cases hk : k = i <;> [rw [hk, hn, if_pos rfl]; rw [hj k hk, if_neg hk]]
    · refine Or.inr ⟨fun k => (if 0 ≤ u k then true else false), funext fun k => ?_⟩
      change (if (if 0 ≤ u k then true else false) = true then (1 / 2 : ℝ) else -1 / 2) = u k
      rcases ab_pm (by norm_num) (hall k) with h | h <;> rw [h] <;> norm_num
private lemma cafi : fi.card = 24 := by
  classical
  let A : Finset R4 := univ.biUnion fun i : Fin 4 =>
    ({(fun k : Fin 4 => if k = i then (1 : ℝ) else 0),
      (fun k : Fin 4 => if k = i then (-1 : ℝ) else 0)} : Finset R4)
  let B : Finset R4 := univ.image fun s : Fin 4 → Bool =>
    fun k : Fin 4 => if s k then (1 / 2 : ℝ) else -1 / 2
  change (A ∪ B).card = 24
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro u huA huB
    simp only [A, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton] at huA
    simp only [B, mem_image, mem_univ, true_and] at huB
    rcases huA with ⟨i, rfl | rfl⟩ <;> rcases huB with ⟨s, hs⟩ <;>
      (have h1 := congrFun hs.symm i; rw [if_pos rfl] at h1
       cases h2 : s i <;> rw [h2] at h1 <;> norm_num at h1)
  have hA : A.card = 8 := by
    rw [card_biUnion]
    · have hc : ∀ i : Fin 4,
          ({(fun k : Fin 4 => if k = i then (1 : ℝ) else 0),
            (fun k : Fin 4 => if k = i then (-1 : ℝ) else 0)} : Finset R4).card = 2 := by
        intro i; rw [card_pair]; intro h; have := congrFun h i; norm_num at this
      simp [hc]
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun u hu hv => ?_
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with h | h <;>
        (have := congrFun h i; simp [hij] at this)
  have hB : B.card = 16 := by
    rw [card_image_of_injective]
    · simp
    · intro s₁ s₂ h; funext k
      have := congrFun h k
      cases e1 : s₁ k <;> cases e2 : s₂ k <;> simp_all <;> norm_num at this
  rw [card_union_of_disjoint hdisj, hA, hB]
private noncomputable def mk2 (p : Fin 12 × Bool × Bool × Bool) : R4 := let σ := ep12 p.1
  let v0 : ℝ := if p.2.1 then phi / 2 else -phi / 2
  let v1 : ℝ := if p.2.2.1 then iq / 2 else -iq / 2; let v2 : ℝ := if p.2.2.2 then 1 / 2 else -1 / 2
  fun k => if k = σ 0 then v0 else if k = σ 1 then v1 else if k = σ 2 then v2 else 0
private noncomputable def fi1 : Finset R4 := univ.image mk2
private lemma ep12_c (σ : Perm (Fin 4)) (hs : Perm.sign σ = 1) :
    ∃ m : Fin 12, ∀ k, σ k = ep12 m k := by
  have h12 : (univ.image fun m : Fin 12 => (eveq m).choose) =
      univ.filter fun τ : Perm (Fin 4) => Perm.sign τ = 1 := by
    refine eq_of_subset_of_card_le (fun τ hτ => ?_) ?_
    · rcases mem_image.mp hτ with ⟨m, _, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (eveq m).choose_spec.1⟩
    · have hc : (univ.image fun m : Fin 12 => (eveq m).choose).card = 12 := by
        rw [card_image_of_injective _ fun a b e => ?_]; · simp
        have ea : ∀ k, ep12 a k = ep12 b k := fun k => by
          rw [← (eveq a).choose_spec.2, e, (eveq b).choose_spec.2]
        have := ea 0; have := ea 1; have := ea 2
        fin_cases a <;> fin_cases b <;> first | rfl | simp [ep12] at *
      have hle : (univ.filter fun τ : Perm (Fin 4) => Perm.sign τ = 1).card ≤ 12 := by
        have htot : (univ.filter fun τ : Perm (Fin 4) => Perm.sign τ = 1).card +
            (univ.filter fun τ : Perm (Fin 4) => Perm.sign τ ≠ 1).card = 24 := by
          have := Finset.card_filter_add_card_filter_not (fun τ : Perm (Fin 4) => Perm.sign τ = 1)
            (s := univ)
          rwa [card_univ, Fintype.card_perm, Fintype.card_fin] at this
        have hbij : (univ.filter fun τ : Perm (Fin 4) => Perm.sign τ = 1).card ≤
            (univ.filter fun τ : Perm (Fin 4) => Perm.sign τ ≠ 1).card := by
          rw [← card_image_of_injective _ (mul_left_injective (Equiv.swap (0 : Fin 4) 1))]
          exact card_le_card fun τ hτ => by
            rcases mem_image.mp hτ with ⟨ρ, hρ, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, by
              rw [Perm.sign_mul, Perm.sign_swap (by simp), (mem_filter.mp hρ).2]; simp⟩
        omega
      omega
  have : σ ∈ univ.image fun m : Fin 12 => (eveq m).choose :=
    h12.symm ▸ mem_filter.mpr ⟨mem_univ σ, hs⟩
  rcases mem_image.mp this with ⟨m, _, rfl⟩; exact ⟨m, (eveq m).choose_spec.2⟩
private lemma mefi1 (u : R4) : u ∈ fi1 ↔ D96 u := by
  classical
  simp only [fi1, mem_image, mem_univ, true_and]
  have eph : (1 + sqrt 5) / 4 = phi / 2 := by dsimp [phi]; ring
  have eip : (sqrt 5 - 1) / 4 = iq / 2 := by dsimp [iq]; ring
  have ap := abs_of_pos (half_pos ph_p); have ai := abs_of_pos (half_pos ip_p)
  refine ⟨by
    rintro ⟨⟨m, b0, b1, b2⟩, rfl⟩
    obtain ⟨σ, hs, hσ⟩ := eveq m
    have ne : ∀ i j, i ≠ j → ep12 m i ≠ ep12 m j := fun i j n e =>
      n (σ.injective ((hσ i).trans (e.trans (hσ j).symm)))
    refine sn_mk m ?_ ?_ ?_ ?_
    · change |if ep12 m 0 = ep12 m 0 then _ else _| = _; rw [if_pos rfl]
      cases b0 <;> simp [neg_div, ap]
    · dsimp only [mk2]; rw [if_neg (ne 1 0 (by simp)), if_pos rfl]; cases b1 <;> simp [neg_div, ai]
    · dsimp only [mk2]; rw [if_neg (ne 2 0 (by simp)), if_neg (ne 2 1 (by simp)), if_pos rfl]
      cases b2 <;> norm_num
    · dsimp only [mk2]; simp [ne 3 0 (by simp), ne 3 1 (by simp), ne 3 2 (by simp)],
    fun ⟨σ, hs, s0, s1, s2, s3⟩ => by
      obtain ⟨m, hm⟩ := ep12_c σ hs
      rw [hm 0, eph] at s0; rw [hm 1, eip] at s1; rw [hm 2] at s2; rw [hm 3] at s3
      have ne : ∀ i j, i ≠ j → ep12 m i ≠ ep12 m j := fun i j n e =>
        n (σ.injective ((hm i).trans (e.trans (hm j).symm)))
      have sb : ∀ {x c : ℝ}, 0 ≤ c → |x| = c → ∃ b : Bool, (if b then c else -c) = x :=
        fun hc h => (ab_pm hc h).elim (⟨true, ·.symm⟩) (fun e => ⟨false, by simp [e]⟩)
      obtain ⟨b0, e0⟩ := sb (half_pos ph_p).le s0; obtain ⟨b1, e1⟩ := sb (half_pos ip_p).le s1
      obtain ⟨b2, e2⟩ := sb (by norm_num) s2
      refine ⟨(m, b0, b1, b2), funext fun k => ?_⟩
      obtain ⟨r, rfl⟩ := σ.surjective k; rw [hm r]; dsimp only [mk2]
      fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        if_neg (ne 1 0 (by simp)), if_neg (ne 2 0 (by simp)), if_neg (ne 2 1 (by simp)),
        if_neg (ne 3 0 (by simp)), if_neg (ne 3 1 (by simp)), if_neg (ne 3 2 (by simp))]
      exacts [by simpa [neg_div] using e0, by simpa [neg_div] using e1,
        by simpa [neg_div] using e2, s3.symm]⟩
private lemma cafi1 : fi1.card = 96 := by
  rw [fi1, card_image_of_injective]; · simp
  rintro ⟨m₁, a₁, b₁, c₁⟩ ⟨m₂, a₂, b₂, c₂⟩ h; have hs5 := s5_bd
  have hp := half_pos ph_p; have hi := half_pos ip_p
  have va : ∀ m a b c (r : Fin 4), |mk2 (m, a, b, c) (ep12 m r)| =
      match r with | 0 => phi / 2 | 1 => iq / 2 | 2 => 1 / 2 | 3 => 0 := fun m a b c r => by
    obtain ⟨τ, _, hτ⟩ := eveq m
    have ne : ∀ i j, i ≠ j → ep12 m i ≠ ep12 m j := fun i j n e =>
      n (τ.injective ((hτ i).trans (e.trans (hτ j).symm)))
    change |(if ep12 m r = ep12 m 0 then _ else if ep12 m r = ep12 m 1 then _
      else if ep12 m r = ep12 m 2 then _ else (0 : ℝ))| = _
    fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
      if_neg (ne 1 0 (by simp)), if_neg (ne 2 0 (by simp)), if_neg (ne 2 1 (by simp)),
      if_neg (ne 3 0 (by simp)), if_neg (ne 3 1 (by simp)), if_neg (ne 3 2 (by simp)), abs_zero]
    · cases a <;> simp [neg_div, abs_of_pos hp]
    · cases b <;> simp [neg_div, abs_of_pos hi]
    · cases c <;> norm_num
  have eqr : ∀ r : Fin 4, ep12 m₁ r = ep12 m₂ r := fun r => by
    obtain ⟨τ, _, hτ⟩ := eveq m₂
    obtain ⟨s, hs⟩ := τ.surjective (ep12 m₁ r); rw [hτ] at hs
    have ev := (va m₁ a₁ b₁ c₁ r).symm.trans ((congrArg (|· (ep12 m₁ r)|) h).trans
      (hs ▸ va m₂ a₂ b₂ c₂ s))
    suffices r = s by rw [← hs, this]
    fin_cases r <;> fin_cases s <;>
      first | rfl | (exfalso; dsimp [phi, iq] at ev; linarith [hs5.1, hs5.2])
  have hm : m₁ = m₂ := by
    have e0 := eqr 0; have e1 := eqr 1; have e2 := eqr 2
    fin_cases m₁ <;> fin_cases m₂ <;> first | rfl | simp [ep12] at e0 e1 e2
  subst hm; obtain ⟨τ, _, hτ⟩ := eveq m₁
  have ne : ∀ i j, i ≠ j → ep12 m₁ i ≠ ep12 m₁ j := fun i j n e =>
    n (τ.injective ((hτ i).trans (e.trans (hτ j).symm)))
  have e0 := congrFun h (ep12 m₁ 0); have e1 := congrFun h (ep12 m₁ 1)
  have e2 := congrFun h (ep12 m₁ 2)
  dsimp only [mk2] at e0 e1 e2
  simp only [↓reduceIte, if_neg (ne 1 0 (by simp)), if_neg (ne 2 0 (by simp)),
    if_neg (ne 2 1 (by simp))] at e0 e1 e2
  have ha : a₁ = a₂ := by cases a₁ <;> cases a₂ <;> simp at e0 <;> first | rfl | linarith
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at e1 <;> first | rfl | linarith
  have hc : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> simp at e2 <;> first | rfl | linarith
  simp [ha, hb, hc]
private noncomputable def f2I : Finset R4 := fi ∪ fi1
private lemma m_f2I (u : R4) :
    u ∈ f2I ↔ D6 u := by
  classical
  rw [f2I, mem_union, mefii, mefi1, D6, IsSixHundredCellDir]
private lemma cafi2 : f2I.card = 120 := by
  classical
  rw [f2I, card_union_of_disjoint, cafi, cafi1]; rw [Finset.disjoint_left]; intro u hu hv
  exact twdis ((mefii u).mp hu) ((mefi1 u).mp hv)
private lemma sieql :
    ∀ u, D6 u ↔ ∃ a : Fin 5, u ∈ c24 a 0 := by
  classical
  let U : Finset R4 := univ.biUnion fun a : Fin 5 => fi.image fun t => qM (g5P a) t
  have hmemU : ∀ u, u ∈ U ↔ ∃ a : Fin 5, u ∈ c24 a 0 := fun u => by
    simp only [U, mem_biUnion, mem_univ, true_and, mem_image,
      mefii, c24, show g5P 0 = qU from rfl, qM_1r]
    exact ⟨fun ⟨a, t, ht, he⟩ => ⟨a, t, ht, he.symm⟩, fun ⟨a, t, ht, he⟩ => ⟨a, t, ht, he.symm⟩⟩
  have hsub : U ⊆ f2I := fun u hu => by
    rcases (hmemU u).mp hu with ⟨a, ha⟩; exact (m_f2I u).mpr (cezes a ha)
  have hcard : U.card = 120 := by
    rw [card_biUnion]
    · have hc : ∀ a : Fin 5, (fi.image fun t => qM (g5P a) t).card = 24 := fun a => by
        rw [card_image_of_injective, cafi]; intro t₁ t₂ heq; have := congrArg (qM (qK (g5P a))) heq
        rwa [← qM_a, ← qM_a, qCqM (g5P_u a), qM_1l, qM_1l] at this
      simp [hc]
    · intro a _ b _ hab; refine Finset.disjoint_left.mpr ?_
      intro u hua hub; simp only [mem_image, mefii] at hua hub
      rcases hua with ⟨t₁, ht₁, rfl⟩; rcases hub with ⟨t₂, ht₂, he⟩
      exact Set.disjoint_left.mp (cezed hab)
        ⟨t₁, ht₁, by rw [show g5P 0 = qU from rfl, qM_1r]⟩
        ⟨t₂, ht₂, by rw [show g5P 0 = qU from rfl, qM_1r, he]⟩
  have heq : U = f2I := eq_of_subset_of_card_le hsub (by rw [cafi2, hcard])
  intro u; rw [← m_f2I, ← heq, hmemU]
private lemma snqM2 {u : R4} (hu : D96 u)
    {t : R4} (ht : D24 t) : D96 (qM u t) := by
  rcases (sieql u).mp (Or.inr hu) with ⟨a, s, hs, rfl⟩; rw [show g5P 0 = qU from rfl, qM_1r] at hu ⊢
  have ha : a ≠ 0 := fun h => twdis
    (by subst h; rwa [show g5P 0 = qU from rfl, qM_1l]) hu
  rw [qM_a]; exact g5qM2 a ha (d24_m hs ht)
private lemma snqM1 {t : R4} (ht : D24 t)
    {u : R4} (hu : D96 u) : D96 (qM t u) := by
  rw [← qC_i (qM t u), qC_m]; exact snqC (snqM2 (snqC hu) (d24_cj ht))
private lemma d6_m {u v : R4}
    (hu : D6 u) (hv : D6 v) :
    D6 (qM u v) := by
  obtain ⟨a, t₁, ht₁, rfl⟩ := (sieql u).mp hu; obtain ⟨b, t₂, ht₂, rfl⟩ := (sieql v).mp hv
  simp only [show g5P 0 = qU from rfl, qM_1r]
  have hmid : D6 (qM t₁ (g5P b)) := by
    by_cases hb : b = 0
    · subst hb; rw [show g5P 0 = qU from rfl, qM_1r]; exact Or.inl ht₁
    · exact Or.inr (snqM1 ht₁ ((g5P_6 b).resolve_left fun h => hb ((g5me2 b).mp h)))
  obtain ⟨c, t₃, ht₃, hmid_eq⟩ := (sieql _).mp hmid; rw [show g5P 0 = qU from rfl, qM_1r] at hmid_eq
  have hassoc : qM (qM (g5P a) t₁) (qM (g5P b) t₂) =
      qM (g5P (a + c)) (qM t₃ t₂) := by
    rw [qM_a, ← qM_a t₁, hmid_eq, qM_a (g5P c), ← qM_a (g5P a), g5P_a]
  rw [hassoc]
  exact cezes (a + c) ⟨qM t₃ t₂, d24_m ht₃ ht₂, by simp [show g5P 0 = qU from rfl, qM_1r]⟩
private noncomputable def fi2 (a b : Fin 5) : Finset R4 :=
  fi.image fun t => qM (qM (g5P a) t) (g5P b)
private lemma mefi2 (a b : Fin 5) (u : R4) :
    u ∈ fi2 a b ↔ u ∈ c24 a b := by
  simp only [fi2, mem_image, mefii, c24]
  exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩⟩
private lemma cafi3 (a b : Fin 5) : (fi2 a b).card = 24 := by
  rw [fi2, card_image_of_injective, cafi]; intro t₁ t₂ heq
  have h1 := congrArg (fun x => qM (qK (g5P a)) (qM x (qK (g5P b)))) heq
  rwa [qM_a (qM (g5P a) t₁), qMqC (g5P_u b), qM_1r, ← qM_a, qCqM (g5P_u a), qM_1l,
    qM_a (qM (g5P a) t₂), qMqC (g5P_u b), qM_1r,
    ← qM_a, qCqM (g5P_u a), qM_1l] at h1
private lemma c24_in (a b : Fin 5) : I24 (c24 a b) := by
  refine ⟨?_, fun t => qM (qM (g5P a) t) (g5P b), fun u v => ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact d6_m (d6_m (g5P_6 a) (Or.inl ht)) (g5P_6 b)
  · simp only [eD_]; rw [eD_qr (g5P_u b), eD_ql (g5P_u a)]
  · ext u; simp only [c24, Set.mem_image]
    exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩⟩
private lemma qMleg (c a b : Fin 5) :
    qM (g5P c) '' c24 a b = c24 (c + a) b := by
  ext u; simp only [Set.mem_image, c24]
  refine ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
             exact ⟨t, ht, by rw [← qM_a, ← qM_a, g5P_a]⟩,
    by rintro ⟨t, ht, rfl⟩; exact ⟨qM (qM (g5P a) t) (g5P b), ⟨t, ht, rfl⟩,
      by rw [← qM_a, ← qM_a, g5P_a]⟩⟩
private lemma qMrig (c a b : Fin 5) :
    (fun x => qM x (g5P c)) '' c24 a b = c24 a (b + c) := by
  ext u; simp only [Set.mem_image, c24]
  refine ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by rw [qM_a, g5P_a]⟩,
    by rintro ⟨t, ht, rfl⟩; exact ⟨qM (qM (g5P a) t) (g5P b), ⟨t, ht, rfl⟩, by rw [qM_a, g5P_a]⟩⟩
private def c24_P (x y : Fin 5) : Prop :=
  ∃ t₁ t₂ : R4, D24 t₁ ∧ D24 t₂ ∧ qM t₁ (g5P y) = qM (g5P x) t₂
private lemma c24_21 : c24_P 2 1 :=
  ⟨fun | 1 => 1 | _ => 0, fun | 0 => 1 / 2 | 1 => -1 / 2 | 2 => 1 / 2 | 3 => -1 / 2,
    Or.inl ⟨1, by norm_num, fun j hj => by fin_cases j <;> simp_all⟩,
    Or.inr fun j => by fin_cases j <;> norm_num,
    by funext i; fin_cases i <;> (dsimp [qM, g5P, g5]; simp only [ip_eq]; ring)⟩
private lemma c24_p {c d : Fin 5} (hc : c ≠ 0) (hd : d ≠ 0) : c24_P c d := by
  let e3 : R4 := fun | 3 => 1 | _ => 0
  have he3 : D24 e3 := Or.inl ⟨3, by norm_num [e3], fun j hj => by fin_cases j <;> simp_all [e3]⟩
  have hc3 (k : Fin 5) : qM e3 (g5P k) = qM (g5P (-k)) e3 := by
    have hz : g5P k 3 = 0 := by fin_cases k <;> rfl
    rw [← qCg5]; funext i; fin_cases i <;> (dsimp [qM, qK, e3]; simp only [hz]; ring)
  have nr {x y} : c24_P x y → c24_P x (-y) := fun ⟨t₁, t₂, h1, h2, e⟩ =>
    ⟨qM t₁ e3, qM t₂ e3, d24_m h1 he3, d24_m h2 he3, by rw [qM_a, hc3, neg_neg, ← qM_a, e, qM_a]⟩
  have nl {x y} : c24_P x y → c24_P (-x) y := fun ⟨t₁, t₂, h1, h2, e⟩ =>
    ⟨qM e3 t₁, qM e3 t₂, d24_m he3 h1, d24_m he3 h2, by rw [qM_a, e, ← qM_a, hc3, qM_a]⟩
  have sy {x y} : c24_P x y → c24_P y x := fun ⟨t₁, t₂, h1, h2, e⟩ => ⟨qK t₁, qK t₂,
    d24_cj h1, d24_cj h2, by
      have h := congrArg (fun z => qM (qK t₁) (qM z (qK t₂))) e
      rw [qM_a t₁, ← qM_a (qK t₁) t₁, qCqM (ditwu h1), qM_1l,
        qM_a (g5P x), qMqC (ditwu h2), qM_1r] at h
      exact h.symm⟩
  have pd (k) : c24_P k k := ⟨qU, qU, d24_1, d24_1, by rw [qM_1l, qM_1r]⟩
  have p14 : c24_P 1 4 := nr (pd 1); have p23 : c24_P 2 3 := nr (pd 2)
  have p24 : c24_P 2 4 := nr c24_21; have p31 : c24_P 3 1 := nl c24_21
  have p34 : c24_P 3 4 := nl p24
  fin_cases c <;> fin_cases d
  exacts [(hc rfl).elim, (hc rfl).elim, (hc rfl).elim, (hc rfl).elim, (hc rfl).elim,
    (hd rfl).elim, pd 1, sy c24_21, sy p31, p14,
    (hd rfl).elim, c24_21, pd 2, p23, p24,
    (hd rfl).elim, p31, sy p23, pd 3, p34,
    (hd rfl).elim, sy p14, sy p24, sy p34, pd 4]
private lemma c24_dj (a₁ b₁ a₂ b₂ : Fin 5) :
    Disjoint (c24 a₁ b₁) (c24 a₂ b₂) ↔ (a₁ = a₂ ∧ b₁ ≠ b₂) ∨ (a₁ ≠ a₂ ∧ b₁ = b₂) := by
  refine ⟨fun hd => ?_, fun h => Set.disjoint_left.mpr ?_⟩
  · by_cases ha : a₁ = a₂
    · subst ha; exact Or.inl ⟨rfl, fun hb => by
        subst hb; exact Set.disjoint_left.mp hd ⟨qU, d24_1, rfl⟩ ⟨qU, d24_1, rfl⟩⟩
    · by_cases hb : b₁ = b₂
      · exact Or.inr ⟨ha, hb⟩
      · exfalso
        obtain ⟨t₁, t₂, h1, h2, e⟩ := c24_p (sub_ne_zero.mpr (Ne.symm ha)) (sub_ne_zero.mpr hb)
        exact Set.disjoint_left.mp hd ⟨t₁, h1, rfl⟩ ⟨t₂, h2, by
          rw [show b₁ = (b₁ - b₂) + b₂ by abel, ← g5P_a, ← qM_a _ (g5P _), qM_a (g5P a₁), e,
            ← qM_a (g5P a₁), g5P_a, show a₁ + (a₂ - a₁) = a₂ by abel]⟩
  · have ng (k : Fin 5) (hk : k ≠ 0) (h24 : D24 (g5P k)) : False := by
      have hs5 := s5_bd
      have h0 : g5P k 0 = 0 ∨ |g5P k 0| = 1 ∨ |g5P k 0| = 1 / 2 := by
        rcases h24 with ⟨i, hi, hj⟩ | hall
        · exact if e : (0 : Fin 4) = i then Or.inr (Or.inl (e ▸ hi)) else Or.inl (hj 0 e)
        · exact Or.inr (Or.inr (hall 0))
      have hi0 : (0 : ℝ) < |iq / 2| ∧ |iq / 2| < 1 / 2 := by
        rw [abs_of_pos (half_pos ip_p)]; dsimp [iq]; constructor <;> linarith
      have hp0 : (1 / 2 : ℝ) < |-phi / 2| ∧ |-phi / 2| < 1 := by
        rw [neg_div, abs_neg, abs_of_pos (half_pos ph_p)]; dsimp [phi]; constructor <;> linarith
      have hb : (1 / 2 : ℝ) < |g5P k 0| ∧ |g5P k 0| < 1 ∨
          0 < |g5P k 0| ∧ |g5P k 0| < 1 / 2 := by
        fin_cases k; exacts [(hk rfl).elim, Or.inr hi0, Or.inl hp0, Or.inl hp0, Or.inr hi0]
      rcases h0 with e | e | e <;> rcases hb with ⟨l, u⟩ | ⟨l, u⟩ <;> simp [e] at l u <;> linarith
    rintro _ ⟨t₁, h1, rfl⟩ ⟨t₂, h2, e⟩
    rcases h with ⟨rfl, hne⟩ | ⟨hne, rfl⟩
    · apply ng (b₁ - b₂) (sub_ne_zero.mpr hne)
      have := congrArg (fun x => qM (qK t₁) (qM (qK (g5P a₁)) (qM x (g5P (-b₂))))) e
      rw [qM_a (qM (g5P a₁) t₁), g5P_a, qM_a (qM (g5P a₁) t₂), g5P_a, add_neg_cancel, g50,
        qM_1r, ← qM_a (qK (g5P a₁)), ← qM_a (qK (g5P a₁)) (g5P a₁), qCqM (g5P_u a₁), qM_1l,
        ← qM_a (qK (g5P a₁)) (g5P a₁), qCqM (g5P_u a₁), qM_1l,
        ← qM_a (qK t₁), qCqM (ditwu h1), qM_1l] at this
      rw [show b₁ - b₂ = b₁ + -b₂ by abel, this]; exact d24_m (d24_cj h1) h2
    · apply ng (a₁ - a₂) (sub_ne_zero.mpr hne)
      have := congrArg (fun x => qM (g5P (-a₂)) (qM (qM x (qK (g5P b₁))) (qK t₁))) e
      rw [qM_a (qM (g5P a₁) t₁), qMqC (g5P_u b₁), qM_1r, qM_a, qMqC (ditwu h1), qM_1r,
        qM_a (qM (g5P a₂) t₂), qMqC (g5P_u b₁), qM_1r, ← qM_a (g5P (-a₂)),
        ← qM_a (g5P (-a₂)) (g5P a₂), g5P_a, g5P_a, neg_add_cancel, g50, qM_1l] at this
      rw [show a₁ - a₂ = -a₂ + a₁ by abel, this]; exact d24_m h2 (d24_cj h1)
private lemma cein {a₁ b₁ a₂ b₂ : Fin 5} (h : c24 a₁ b₁ = c24 a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have nd : ∀ a b, ¬ Disjoint (c24 a b) (c24 a b) := fun a b d =>
    Set.disjoint_left.mp d ⟨qU, d24_1, rfl⟩ ⟨qU, d24_1, rfl⟩
  by_contra hn; by_cases ha : a₁ = a₂
  · exact nd a₂ b₂ (h ▸ (c24_dj a₁ b₁ a₂ b₂).mpr (Or.inl ⟨ha, fun hb => hn ⟨ha, hb⟩⟩))
  · by_cases hb : b₁ = b₂
    · exact nd a₂ b₂ (h ▸ (c24_dj a₁ b₁ a₂ b₂).mpr (Or.inr ⟨ha, hb⟩))
    · let b₃ : Fin 5 := if b₁ + 1 = b₂ then b₁ + 2 else b₁ + 1
      have h1 : b₁ ≠ b₃ := by dsimp [b₃]; split_ifs <;> fin_cases b₁ <;> simp
      have h2 : b₃ ≠ b₂ := by
        dsimp [b₃]; split_ifs with e
        · subst e; fin_cases b₁ <;> simp
        · exact e
      have d1 : Disjoint (c24 a₁ b₃) (c24 a₂ b₂) :=
        h ▸ ((c24_dj a₁ b₁ a₁ b₃).mpr (Or.inl ⟨rfl, h1⟩)).symm
      exact ((c24_dj a₁ b₃ a₂ b₂).mp d1).elim (fun e => ha e.1) (fun e => h2 e.2)
private lemma qOmec (a b : Fin 5) : qU ∈ c24 a b ↔ b = -a := by
  refine ⟨fun ⟨t, ht, heq⟩ => ?_, fun h => ?_⟩
  · have : t = g5P (-a - b) := by
      have k := congrArg (fun x => qM (g5P (-a)) (qM x (g5P (-b)))) heq
      rw [qM_1l, g5P_a, qM_a (qM (g5P a) t), g5P_a, add_neg_cancel,
        show g5P 0 = qU from rfl, qM_1r, ← qM_a, g5P_a, neg_add_cancel,
        show g5P 0 = qU from rfl, qM_1l, show -a + -b = -a - b by abel] at k
      exact k.symm
    have h0 := (g5me2 _).mp (this ▸ ht)
    calc b = -a - (-a - b) := by abel
      _ = -a := by rw [h0, sub_zero]
  · subst h
    exact ⟨qU, d24_1, by
      rw [qM_1r, g5P_a, add_neg_cancel]; rfl⟩
private lemma i24_z0 (w : R4) (hw : D6 w) (hw0 : w 0 = 0) : ∃ a : Fin 5, w ∈ c24 a (-a) := by
  classical
  let eB (i : Fin 4) : R4 := fun k => if k = i then 1 else 0
  let im6 : Finset R4 := (({1, 2, 3} : Finset (Fin 4)) ×ˢ ({true, false} : Finset Bool)).image
    fun p => fun k => if k = p.1 then (if p.2 then (1 : ℝ) else -1) else 0
  have him6_24 : ∀ e ∈ im6, D24 e ∧ e 0 = 0 := fun e he => by
    rcases mem_image.mp he with ⟨⟨r, s⟩, hr, rfl⟩
    have hr0 : (0 : Fin 4) ≠ r := by
      rcases (show r = 1 ∨ r = 2 ∨ r = 3 by simpa using (Finset.mem_product.mp hr).1) with
        rfl | rfl | rfl <;> simp
    exact ⟨Or.inl ⟨r, by cases s <;> simp, fun j hj => by simp [hj]⟩, by simp [hr0]⟩
  have him6_c : im6.card = 6 := by
    rw [card_image_of_injective]; · rfl
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    have hr : r₁ = r₂ := by
      by_contra hne; have := congrFun h r₁; cases s₁ <;> simp [hne] at this
    subst hr; have := congrFun h r₁; simp only [↓reduceIte] at this
    cases s₁ <;> cases s₂ <;> first | rfl | (exfalso; norm_num at this)
  let Sa (a : Fin 5) : Finset R4 := im6.image fun e => qM (qM (g5P a) e) (g5P (-a))
  have hSa_c (a) : (Sa a).card = 6 := by
    rw [card_image_of_injective _ fun x y h => by
      simpa [qM_a, ← qM_a (g5P (-a)), g5P_a, neg_add_cancel, add_neg_cancel, g50, qM_1l, qM_1r]
        using congrArg (fun z => qM (qM (g5P (-a)) z) (g5P a)) h, him6_c]
  have hSa_disj (a b : Fin 5) (hab : a ≠ b) : Disjoint (Sa a) (Sa b) := by
    have hnot (d : Fin 5) (r : Fin 4) (hd : d ≠ 0) (hr : r = 1 ∨ r = 2 ∨ r = 3)
        (h24 : D24 (qM (qM (g5P d) (eB r)) (g5P (-d)))) : False := by
      have hs5 := s5_bd
      have bad (i : Fin 4) (ha : |qM (qM (g5P d) (eB r)) (g5P (-d)) i| = phi / 2) : False := by
        have hb : (1 / 2 : ℝ) < phi / 2 ∧ phi / 2 < 1 := by dsimp [phi]; constructor <;> linarith
        rcases h24 with ⟨k, hk, h0⟩ | hall
        · by_cases ei : i = k <;> [rw [← ei, ha] at hk; rw [h0 i ei, abs_zero] at ha] <;> linarith
        · rw [hall i] at ha; linarith
      have ap : |phi / 2| = phi / 2 := abs_of_pos (half_pos ph_p)
      let ix : Fin 4 → Fin 5 → Fin 4
        | 1, 1 | 1, 4 | 2, 2 | 2, 3 => 2
        | 2, 1 | 2, 4 | 3, 2 | 3, 3 => 1
        | _, _ => 3
      refine bad (ix r d) ?_; rw [← qCg5]
      rcases hr with rfl | rfl | rfl <;> fin_cases d <;>
        first
        | exact (hd rfl).elim
        | (dsimp [ix, g5P, g5, eB, qM, qK]
           simp only [ip_eq, neg_div, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
             sub_zero, zero_sub, neg_mul, mul_neg, div_mul_div_comm, sub_mul, mul_sub, ph_2]
           first | (convert ap using 2; ring1) | (rw [← abs_neg]; convert ap using 2; ring1))
    rw [Finset.disjoint_left]; intro z hza hzb; rcases mem_image.mp hza with ⟨e₁, m1, rfl⟩
    rcases mem_image.mp hzb with ⟨e₂, m2, he⟩
    have h24 : D24 (qM (qM (g5P (a - b)) e₁) (g5P (-(a - b)))) := by
      have k := congrArg (fun z => qM (qM (g5P (-b)) z) (g5P b)) he
      have kl : qM (qM (g5P (-b)) (qM (qM (g5P a) e₁) (g5P (-a)))) (g5P b) =
          qM (qM (g5P (a - b)) e₁) (g5P (-(a - b))) := by
        rw [qM_a (g5P (-b)), qM_a (qM (g5P a) e₁), g5P_a, show -a + b = -(a - b) by abel,
          ← qM_a (g5P (-b)), ← qM_a (g5P (-b)), g5P_a, show -b + a = a - b by abel]
      have kr : qM (qM (g5P (-b)) (qM (qM (g5P b) e₂) (g5P (-b)))) (g5P b) = e₂ := by
        simp only [qM_a, g5P_a, neg_add_cancel, g50, qM_1r]
        rw [← qM_a, g5P_a, neg_add_cancel, g50, qM_1l]
      change qM _ _ = qM _ _ at k; rw [kl, kr] at k; exact k.symm ▸ (him6_24 e₂ m2).1
    rcases mem_image.mp m1 with ⟨⟨r, s⟩, hr, he1⟩
    have hr123 : r = 1 ∨ r = 2 ∨ r = 3 := by simpa using (Finset.mem_product.mp hr).1
    cases s
    · have : e₁ = fun k => -eB r k := by rw [← he1]; funext k; by_cases e : k = r <;> simp [eB, e]
      have hneg : qM (qM (g5P (a - b)) e₁) (g5P (-(a - b))) =
          fun k => -qM (qM (g5P (a - b)) (eB r)) (g5P (-(a - b))) k := by
        rw [this]; funext k; fin_cases k <;> (dsimp [qM]; ring)
      have h24' := d24_n h24; rw [hneg] at h24'; simp only [neg_neg] at h24'
      exact hnot (a - b) r (sub_ne_zero.mpr hab) hr123 h24'
    · have : e₁ = eB r := by rw [← he1]; funext k; by_cases e : k = r <;> simp [eB, e]
      exact hnot (a - b) r (sub_ne_zero.mpr hab) hr123 (this ▸ h24)
  let U30 := univ.biUnion Sa
  have hUsub : U30 ⊆ f2I.filter fun z => z 0 = 0 := fun z hz => by
    rcases mem_biUnion.mp hz with ⟨a, _, hza⟩; rcases mem_image.mp hza with ⟨e, me, rfl⟩
    refine mem_filter.mpr ⟨(m_f2I _).mpr ((c24_in a (-a)).1 ⟨e, (him6_24 e me).1, rfl⟩), ?_⟩
    have hd : eD (qM (qM (g5P a) qU) (g5P (-a))) (qM (qM (g5P a) e) (g5P (-a))) = eD qU e :=
      (eD_qr (g5P_u (-a)) _ _).trans (eD_ql (g5P_u a) _ _)
    rw [qM_1r, g5P_a, add_neg_cancel, g50] at hd
    have := (him6_24 e me).2; dsimp [eD, euclidDot, qU] at hd; linarith
  have h30_le : (f2I.filter fun z => z 0 = 0).card ≤ 30 := by
    have h1 : (fi.filter fun z => z 0 = 0) ⊆ im6 := fun z hz => by
      rcases mem_filter.mp hz with ⟨hw2, hz0⟩; rcases (mefii z).mp hw2 with ⟨r, hr, hj⟩ | hall
      · have hr0 : r ≠ 0 := fun e => by subst e; rw [hz0, abs_zero] at hr; norm_num at hr
        have hr123 : r ∈ ({1, 2, 3} : Finset (Fin 4)) := by
          fin_cases r <;> first | exact (hr0 rfl).elim | simp
        rcases ab_pm (by norm_num) hr with hp | hn
        · exact mem_image.mpr ⟨(r, true), Finset.mem_product.mpr ⟨hr123, by simp⟩,
            funext fun k => by by_cases e : k = r <;> [simp [e, hp]; simp [e, hj k e]]⟩
        · exact mem_image.mpr ⟨(r, false), Finset.mem_product.mpr ⟨hr123, by simp⟩,
            funext fun k => by by_cases e : k = r <;> [simp [e, hn]; simp [e, hj k e]]⟩
      · have := hall 0; rw [hz0, abs_zero] at this; norm_num at this
    have h2 : (fi1.filter fun z => z 0 = 0) ⊆
        (({5, 7, 11} : Finset (Fin 12)) ×ˢ (univ : Finset (Bool × Bool × Bool))).image
          fun p => mk2 (p.1, p.2) := fun z hz => by
      rcases mem_filter.mp hz with ⟨hs, hz0⟩; rcases mem_image.mp hs with ⟨⟨m, b0, b1, b2⟩, _, rfl⟩
      have a1 : (if b0 then phi / 2 else -phi / 2) ≠ 0 := by cases b0 <;> simp [ph_p.ne']
      have a2 : (if b1 then iq / 2 else -iq / 2) ≠ 0 := by cases b1 <;> simp [ip_p.ne']
      have a3 : (if b2 then (1 / 2 : ℝ) else -1 / 2) ≠ 0 := by cases b2 <;> norm_num
      have hm : m ∈ ({5, 7, 11} : Finset (Fin 12)) := by
        fin_cases m <;> (dsimp [mk2, ep12] at hz0; first
          | (simp; done) | exact (a1 hz0).elim | exact (a2 hz0).elim | exact (a3 hz0).elim)
      exact mem_image.mpr ⟨(m, b0, b1, b2), Finset.mem_product.mpr ⟨hm, mem_univ _⟩, rfl⟩
    calc (f2I.filter fun z => z 0 = 0).card
        ≤ (fi.filter fun z => z 0 = 0).card + (fi1.filter fun z => z 0 = 0).card := by
            dsimp [f2I]; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      _ ≤ im6.card + (({5, 7, 11} : Finset (Fin 12)) ×ˢ
          (univ : Finset (Bool × Bool × Bool))).card :=
            Nat.add_le_add (card_le_card h1) ((card_le_card h2).trans Finset.card_image_le)
      _ = 30 := by rw [him6_c]; simp
  have hUeq : U30 = f2I.filter fun z => z 0 = 0 := eq_of_subset_of_card_le hUsub
    (h30_le.trans (by rw [card_biUnion fun a _ b _ h => hSa_disj a b h]; simp [hSa_c]))
  have : w ∈ U30 := hUeq ▸ mem_filter.mpr ⟨(m_f2I w).mpr hw, hw0⟩
  rcases mem_biUnion.mp this with ⟨a, _, hza⟩; rcases mem_image.mp hza with ⟨e, me, rfl⟩
  exact ⟨a, e, (him6_24 e me).1, rfl⟩
private lemma i24_e (C : Set R4) :
    I24 C ↔ ∃ a b : Fin 5, C = c24 a b := by
  classical
  refine ⟨fun ⟨hC6, f, hf, hCf⟩ => ?_, by rintro ⟨a, b, rfl⟩; exact c24_in a b⟩
  let u₀ : R4 := f qU; have hu₀ : D6 u₀ := hC6 (hCf ▸ ⟨qU, d24_1, rfl⟩); have uu₀ := d6_u hu₀
  let g (x : R4) : R4 := qM (qK u₀) (f x)
  have hg6 : ∀ t, D24 t → D6 (g t) := fun t ht => d6_m (d6_cj hu₀) (hC6 (hCf ▸ ⟨t, ht, rfl⟩))
  have hgd : ∀ x y, eD (g x) (g y) = eD x y := fun x y =>
    (eD_ql ((eD_qc u₀ u₀).trans uu₀) _ _).trans (hf x y)
  have hg0 : g qU = qU := qCqM uu₀; let eB (i : Fin 4) : R4 := fun k => if k = i then 1 else 0
  have heB : ∀ i, D24 (eB i) := fun i => Or.inl ⟨i, by simp [eB], fun j hj => by simp [eB, hj]⟩
  have heB0 : eB 0 = qU := by funext k; fin_cases k <;> simp [eB, qU]
  have hge : ∀ i j : Fin 4, eD (g (eB i)) (g (eB j)) = if i = j then 1 else 0 :=
    fun i j => (hgd _ _).trans (by fin_cases i <;> fin_cases j <;> simp [euclidDot, eB])
  have hglin : ∀ t : R4, g t = ∑ i : Fin 4, t i • g (eB i) := fun t => by
    let d : R4 := g t - ∑ i : Fin 4, t i • g (eB i)
    have hd : d = 0 := oreqz hge fun i => by
      have h1 : eD (g (eB i)) (g t) = t i := by
        rw [hgd]; fin_cases i <;> simp [euclidDot, eB]
      have h2 : eD (g (eB i)) (∑ j : Fin 4, t j • g (eB j)) = t i := by
        have : eD (g (eB i)) (∑ j : Fin 4, t j • g (eB j)) =
            ∑ j : Fin 4, t j * eD (g (eB i)) (g (eB j)) := by
          simp only [Fin.sum_univ_four, euclidDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this]; simp [hge i]
      have : eD (g (eB i)) d =
          eD (g (eB i)) (g t) - eD (g (eB i)) (∑ j : Fin 4, t j • g (eB j)) := by
        dsimp [d, eD, euclidDot]; ring
      linarith
    exact sub_eq_zero.mp hd
  have hv10 : g (eB 1) 0 = 0 := by
    have := hge 0 1; rw [heB0, hg0] at this; dsimp [eD, euclidDot, qU] at this; linarith
  obtain ⟨a, ha1⟩ := i24_z0 _ (hg6 _ (heB 1)) hv10
  let g' (x : R4) : R4 := qM (qM (g5P (-a)) (g x)) (g5P a)
  have hg'6 : ∀ t, D24 t → D6 (g' t) := fun t ht => d6_m (d6_m (g5P_6 _) (hg6 t ht)) (g5P_6 _)
  have hg'e : ∀ i j : Fin 4, eD (g' (eB i)) (g' (eB j)) = if i = j then 1 else 0 :=
    fun i j => (eD_qr (g5P_u a) _ _).trans ((eD_ql (g5P_u (-a)) _ _).trans (hge i j))
  have hg'0 : g' (eB 0) = qU := by
    dsimp [g']; rw [heB0, hg0, qM_1r, g5P_a, neg_add_cancel]; rfl
  have hv'1_24 : D24 (g' (eB 1)) := by
    rcases ha1 with ⟨t, ht, he⟩; dsimp [g']; rw [he]
    simpa [qM_a, ← qM_a (g5P (-a)), g5P_a, neg_add_cancel,
      show g5P 0 = qU from rfl, qM_1l, qM_1r] using ht
  have hv'1_0 : g' (eB 1) 0 = 0 := by
    have := hg'e 0 1; rw [hg'0] at this; dsimp [eD, euclidDot, qU] at this; linarith
  obtain ⟨r₁, hr1_abs, hr1_0⟩ : ∃ r₁ : Fin 4, |g' (eB 1) r₁| = 1 ∧ ∀ k, k ≠ r₁ → g' (eB 1) k = 0 :=
    hv'1_24.resolve_right fun hall => by
      have := hall 0; rw [hv'1_0, abs_zero] at this; norm_num at this
  have hr1_ne0 : r₁ ≠ 0 := fun e => by
    subst e; rw [hv'1_0, abs_zero] at hr1_abs; norm_num at hr1_abs
  have hv'_basis : ∀ i : Fin 4, ∃ r : Fin 4, |g' (eB i) r| = 1 ∧ ∀ k, k ≠ r → g' (eB i) k = 0 := by
    have h23 (m : Fin 4) (n0 : (0 : Fin 4) ≠ m) (n1 : (1 : Fin 4) ≠ m) :
        ∃ r : Fin 4, |g' (eB m) r| = 1 ∧ ∀ k, k ≠ r → g' (eB m) k = 0 := by
      have z0 : g' (eB m) 0 = 0 := by
        have := hg'e 0 m; rw [if_neg n0, hg'0] at this; dsimp [eD, euclidDot, qU] at this
        linarith only [this]
      have zr : g' (eB m) r₁ = 0 := by
        have hd := hg'e 1 m; rw [if_neg n1] at hd
        have : eD (g' (eB 1)) (g' (eB m)) = g' (eB 1) r₁ * g' (eB m) r₁ := by
          fin_cases r₁ <;> simp [eD, euclidDot, hr1_0]
        exact (mul_eq_zero.mp (this ▸ hd)).resolve_left fun h => by norm_num [h] at hr1_abs
      refine ((hg'6 _ (heB m)).resolve_right fun ⟨σ, _, s0, s1, s2, _⟩ => ?_).resolve_right
        fun hall => by have := hall 0; norm_num [z0] at this
      have nz (k) (hk : g' (eB m) k = 0) : k = σ 3 := by
        obtain ⟨j, rfl⟩ := σ.surjective k; have b := s5_bd.1
        fin_cases j
        · exfalso; change g' _ (σ 0) = 0 at hk; rw [hk, abs_zero] at s0; linarith only [s0, b]
        · exfalso; change g' _ (σ 1) = 0 at hk; rw [hk, abs_zero] at s1; linarith only [s1, b]
        · exfalso; change g' _ (σ 2) = 0 at hk; rw [hk, abs_zero] at s2; linarith only [s2]
        · rfl
      exact hr1_ne0 ((nz r₁ zr).trans (nz 0 z0).symm)
    intro i; fin_cases i
    exacts [⟨0, by change |g' (eB 0) 0| = 1; rw [hg'0]; simp [qU], fun k hk => by
        change g' (eB 0) k = 0; rw [hg'0]; fin_cases k <;> first | exact (hk rfl).elim | rfl⟩,
      ⟨r₁, hr1_abs, hr1_0⟩, h23 2 (by simp) (by simp), h23 3 (by simp) (by simp)]
  choose rf hrf using hv'_basis
  have hrf_inj : Injective rf := fun i j hij => by
    by_contra hne; have hd := hg'e i j; rw [if_neg hne] at hd
    have : eD (g' (eB i)) (g' (eB j)) = g' (eB i) (rf i) * g' (eB j) (rf i) := by
      have z := (hrf i).2; set r := rf i; clear_value r
      fin_cases r <;> (dsimp only [eD, euclidDot]; simp [z])
    rw [this] at hd; rcases mul_eq_zero.mp hd with h | h
    · have := (hrf i).1; rw [h, abs_zero] at this; norm_num at this
    · have := (hrf j).1; rw [← hij, h, abs_zero] at this; norm_num at this
  have hg'_24 : ∀ t, D24 t → D24 (g' t) := fun t ht => by
    have hlin : g' t = ∑ i : Fin 4, t i • g' (eB i) := by
      dsimp only [g']; rw [hglin t]
      funext k; simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases k <;> (dsimp [qM]; ring)
    have hcoord : ∀ i : Fin 4, |g' t (rf i)| = |t i| := fun i => by
      have : g' t (rf i) = t i * g' (eB i) (rf i) := by
        rw [hlin]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_eq_single i (fun j _ hji => by rw [(hrf j).2 _ fun h => hji
          (hrf_inj h.symm), mul_zero])
          (fun h => (h (mem_univ i)).elim)]
      rw [this, abs_mul, (hrf i).1, mul_one]
    rcases ht with ⟨i, hi, hj⟩ | hall
    · refine Or.inl ⟨rf i, (hcoord i).trans hi, fun k hk => ?_⟩
      obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hrf_inj k
      exact abs_eq_zero.mp ((hcoord j).trans (by rw [hj j fun h => hk (h ▸ rfl), abs_zero]))
    · refine Or.inr fun k => ?_
      obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hrf_inj k; exact (hcoord j).trans (hall j)
  have hu₀_col : ∃ c : Fin 5, u₀ ∈ c24 c (-a) := by
    rcases (sieql (qM u₀ (g5P a))).mp (d6_m hu₀ (g5P_6 a)) with ⟨c, t₀, ht₀, he⟩
    rw [show g5P 0 = qU from rfl, qM_1r] at he; refine ⟨c, t₀, ht₀, ?_⟩
    rw [← he, qM_a, g5P_a, add_neg_cancel, show g5P 0 = qU from rfl, qM_1r]
  obtain ⟨c, t₀, ht₀, hu₀_eq⟩ := hu₀_col
  have hfinC : c24 c (-a) = (fi2 c (-a) : Set _) := by
    ext; simp [mefi2]
  refine ⟨c, -a, Set.eq_of_subset_of_ncard_le ?_ ?_ (hfinC ▸ (fi2 c (-a)).finite_toSet)⟩
  · rw [hCf]; rintro _ ⟨t, ht, rfl⟩
    have hft : f t = qM u₀ (qM (qM (g5P a) (g' t)) (g5P (-a))) := by
      dsimp only [g']
      rw [← qM_a (g5P a), ← qM_a (g5P a), g5P_a, add_neg_cancel,
        show g5P 0 = qU from rfl, qM_1l, qM_a (g t), g5P_a, add_neg_cancel,
        show g5P 0 = qU from rfl, qM_1r]
      dsimp only [g]; rw [← qM_a, qMqC uu₀, qM_1l]
    rw [hft, hu₀_eq]; refine ⟨qM t₀ (g' t), d24_m ht₀ (hg'_24 t ht), ?_⟩
    simp only [qM_a, ← qM_a (g5P (-a)) (g5P a), g5P_a, neg_add_cancel,
      show g5P 0 = qU from rfl, qM_1l]
  · have hfin2T : {u | D24 u} = (fi : Set _) := by
      ext u; exact (mefii u).symm
    have hfinj : Injective f := fun x y hxy => by
      have : ∀ z₁ z₂, eD (f z₁ - f z₂) (f z₁ - f z₂) = eD (z₁ - z₂) (z₁ - z₂) := by
        intro z₁ z₂; have d11 := hf z₁ z₁; have d12 := hf z₁ z₂; have d22 := hf z₂ z₂
        dsimp [eD, euclidDot] at d11 d12 d22 ⊢; linarith
      have hz := this x y; rw [hxy, sub_self] at hz
      have h0 : eD (x - y) (x - y) = 0 := by simpa [euclidDot] using hz.symm
      dsimp [eD, euclidDot] at h0
      have eq0 : ∀ {a : ℝ}, a ^ 2 ≤ 0 → a = 0 := fun h =>
        sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
      have s0 := sq_nonneg (x 0 - y 0); have s1 := sq_nonneg (x 1 - y 1)
      have s2 := sq_nonneg (x 2 - y 2); have s3 := sq_nonneg (x 3 - y 3); simp only [← sq] at h0
      have e0 := sub_eq_zero.mp (eq0 (a := x 0 - y 0) (by linarith))
      have e1 := sub_eq_zero.mp (eq0 (a := x 1 - y 1) (by linarith))
      have e2 := sub_eq_zero.mp (eq0 (a := x 2 - y 2) (by linarith))
      have e3 := sub_eq_zero.mp (eq0 (a := x 3 - y 3) (by linarith))
      funext k; fin_cases k <;> assumption
    rw [hCf, hfin2T, hfinC, Set.ncard_coe_finset, cafi3,
      Set.ncard_image_of_injective _ hfinj, Set.ncard_coe_finset, cafi]
/-! ### Part 2d: Chiral 5-colorings, row/column disjointness, the antipode parity identity,
and the sharp `5, 5, 1, 0` corona extension threshold -/
private lemma dicer {ι : Type*} (C : ι → Set R4)
    (hC : ∀ i, I24 (C i))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    (∃ a : Fin 5, ∀ i, ∃ b : Fin 5, C i = c24 a b) ∨
    (∃ b : Fin 5, ∀ i, ∃ a : Fin 5, C i = c24 a b) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    choose fa fb hfab using fun i => (i24_e (C i)).mp (hC i)
    have hpair : ∀ i j, i ≠ j → fa i = fa j ∨ fb i = fb j := fun i j hij => by
      have := (c24_dj (fa i) (fb i) (fa j) (fb j)).mp
        (by rw [← hfab i, ← hfab j]; exact hd i j hij)
      exact this.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    by_cases hall_a : ∀ i, fa i = fa i₀
    · exact Or.inl ⟨fa i₀, fun i => ⟨fb i, by rw [hfab i, hall_a i]⟩⟩
    · obtain ⟨i₁, hi₁⟩ : ∃ i₁, fa i₁ ≠ fa i₀ := by
        by_contra h; exact hall_a fun i => by_contra fun h' => h ⟨i, h'⟩
      have hb1 : fb i₁ = fb i₀ := (hpair i₁ i₀ fun h => hi₁ (h ▸ rfl)).resolve_left hi₁
      refine Or.inr ⟨fb i₀, fun i => ⟨fa i, ?_⟩⟩
      rw [hfab i]; congr 1
      by_cases e0 : i = i₀
      · exact e0 ▸ rfl
      · by_cases e1 : i = i₁
        · exact e1 ▸ hb1
        · rcases hpair i i₀ e0 with ea | eb
          · exact ((hpair i i₁ e1).resolve_left fun ea1 => hi₁ (ea1.symm.trans ea)).trans hb1
          · exact eb
  · exact Or.inl ⟨0, fun i => (hne ⟨i⟩).elim⟩
private lemma ropa (a : Fin 5) (u : R4) :
    D6 u ↔ ∃ b : Fin 5, u ∈ c24 a b := by
  refine ⟨fun hu => ?_, fun ⟨b, hb⟩ => (c24_in a b).1 hb⟩
  have hu' : D6 (qK (qM (g5P (-a)) u)) := d6_cj (d6_m (g5P_6 (-a)) hu)
  obtain ⟨c, t, ht, heq⟩ := (sieql _).mp hu'; rw [show g5P 0 = qU from rfl, qM_1r] at heq
  refine ⟨-c, qK t, d24_cj ht, ?_⟩
  have h1 := congrArg qK heq; rw [qC_i, qC_m, qCg5] at h1; have h2 := congrArg (qM (g5P a)) h1
  rwa [← qM_a, g5P_a, add_neg_cancel, show g5P 0 = qU from rfl, qM_1l, ← qM_a] at h2
private lemma copa (b : Fin 5) (u : R4) :
    D6 u ↔ ∃ a : Fin 5, u ∈ c24 a b := by
  refine ⟨fun hu => ?_, fun ⟨a, ha⟩ => (c24_in a b).1 ha⟩
  obtain ⟨a, t, ht, heq⟩ := (sieql (qM u (g5P (-b)))).mp (d6_m hu (g5P_6 (-b)))
  rw [show g5P 0 = qU from rfl, qM_1r] at heq; refine ⟨a, t, ht, ?_⟩
  have h1 := congrArg (fun x => qM x (g5P b)) heq
  rwa [qM_a, g5P_a, neg_add_cancel, show g5P 0 = qU from rfl, qM_1r] at h1
private lemma isco {m : ℕ} {U : Set R4}
    (hU : U24 m U) :
    U24 (5 - m) {u | D6 u ∧ u ∉ U} := by
  classical
  rcases hU with ⟨C, hC, hd, rfl⟩
  have mk_from_grid : ∀ (G : Fin 5 → Set R4), (∀ x, I24 (G x)) →
      (∀ x y, x ≠ y → Disjoint (G x) (G y)) →
      (∀ u, D6 u ↔ ∃ x, u ∈ G x) →
      (∀ i : Fin m, ∃ x : Fin 5, C i = G x) →
      U24 (5 - m) {u | D6 u ∧ u ∉ ⋃ i, C i} := by
    intro G hG hGd hGp hex
    choose f hf using hex
    have hinj : Injective f := fun i j he => by
      by_contra hij
      have hdis := hd i j hij; rw [hf i, hf j, he] at hdis
      rcases (i24_e (G (f j))).mp (hG (f j)) with ⟨a, b, hab⟩; rw [hab] at hdis
      exact Set.disjoint_left.mp hdis ⟨qU, d24_1, rfl⟩ ⟨qU, d24_1, rfl⟩
    let S : Finset (Fin 5) := univ.image f
    have hSc : S.card = m := by rw [card_image_of_injective _ hinj]; simp
    let R : Finset (Fin 5) := univ \ S
    have hRc : R.card = 5 - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), card_univ, Fintype.card_fin, hSc]
    let e : Fin (5 - m) ≃ {x : Fin 5 // x ∈ R} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRc])).symm
    refine ⟨fun j => G (e j).1, fun j => hG _,
      fun j₁ j₂ hne => hGd _ _ fun h => hne (e.injective (Subtype.ext h)), ?_⟩
    ext u; simp only [Set.mem_iUnion]; refine ⟨fun ⟨hu, hnot⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
    · obtain ⟨x, hx⟩ := (hGp u).mp hu
      have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_univ x, fun hxS => by
        rcases mem_image.mp hxS with ⟨i, _, rfl⟩
        exact hnot ⟨i, (hf i).symm ▸ hx⟩⟩
      exact ⟨e.symm ⟨x, hxR⟩, by simpa using hx⟩
    · refine ⟨(hGp u).mpr ⟨(e j).1, hj⟩, fun ⟨i, hi⟩ => ?_⟩
      rw [hf i] at hi
      have hne : (e j).1 ≠ f i := fun h =>
        (mem_sdiff.mp (e j).2).2 (h ▸ mem_image_of_mem f (mem_univ i))
      exact Set.disjoint_left.mp (hGd _ _ hne) hj hi
  rcases dicer C hC hd with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact mk_from_grid (fun b => c24 a b) (fun b => c24_in a b)
      (fun b₁ b₂ h => (c24_dj a b₁ a b₂).mpr (Or.inl ⟨rfl, h⟩))
      (ropa a) ha
  · exact mk_from_grid (fun a => c24 a b) (fun a => c24_in a b)
      (fun a₁ a₂ h => (c24_dj a₁ b a₂ b).mpr (Or.inr ⟨h, rfl⟩))
      (copa b) hb

/-- Positive lower-dimensional structure of the 600-cell `{3,3,5}` and icosahedron `{3,5}`:
there are 120 vertices in `{3,3,5}`, decomposing into a 24-vertex regular 24-cell and a
96-vertex snub 24-cell; exactly 25 inscribed 24-cells; exactly 10 unordered partitions
(chiral 5-colorings) of `{3,3,5}` into 5 pairwise disjoint inscribed 24-cells; nonempty
`k`-icositetradiminishings of cardinality `120 - 24 * k` for every `0 <= k <= 5`; and a
4-coloring of the 12-vertex icosahedral link into 4 independent sets of cardinality 3. -/
theorem sixHundredCell_five_colorings :
    Set.ncard {u | IsSixHundredCellDir u} = 120 ∧
    Set.ncard {u | IsTwentyFourCellDir u} = 24 ∧
    Set.ncard {u | IsSnub24CellDir u} = 96 ∧
    Set.ncard {C : Set (Fin 4 → ℝ) | IsInscribed24Cell C} = 25 ∧
    Set.ncard {P : Set (Set (Fin 4 → ℝ)) |
      (∀ C ∈ P, IsInscribed24Cell C) ∧
      (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      ⋃₀ P = {u | IsSixHundredCellDir u}} = 10 ∧
    (∀ k ≤ 5, ∃ U : Set (Fin 4 → ℝ), IsDisjoint24CellUnion k U ∧
      Set.ncard {u | IsSixHundredCellDir u ∧ u ∉ U} = 120 - 24 * k) ∧
    ∃ c : (Fin 4 → ℝ) → Fin 4, (∀ u v, IsSixHundredCellDir u → IsSixHundredCellDir v →
        u 0 = (1 + Real.sqrt 5) / 4 →
        v 0 = (1 + Real.sqrt 5) / 4 →
        euclidDot u v = (1 + Real.sqrt 5) / 4 → c u ≠ c v) ∧
      ∀ a : Fin 4, Set.ncard {u | IsSixHundredCellDir u ∧
        u 0 = (1 + Real.sqrt 5) / 4 ∧ c u = a} = 3 := by
  classical
  have hc120 : Set.ncard {u | D6 u} = 120 := by
    rw [show {u | IsSixHundredCellDir u} = (↑f2I : Set R4) by
      ext u; simp [m_f2I], Set.ncard_coe_finset, cafi2]
  have hc24 : Set.ncard {u | D24 u} = 24 := by
    rw [show {u | IsTwentyFourCellDir u} = (↑fi : Set R4) by
      ext u; simp [mefii], Set.ncard_coe_finset, cafi]
  have hc96 : Set.ncard {u | D96 u} = 96 := by
    rw [show {u | IsSnub24CellDir u} = (↑fi1 : Set R4) by
      ext u; simp [mefi1], Set.ncard_coe_finset, cafi1]
  have hc25 : Set.ncard {C : Set R4 | I24 C} = 25 := by
    let F25 : Finset (Set R4) := univ.image fun p : Fin 5 × Fin 5 => c24 p.1 p.2
    have heq : {C : Set R4 | I24 C} = (↑F25 : Set _) := by
      ext C; simp only [F25, coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range, Prod.exists, i24_e]
      exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩
    rw [heq, Set.ncard_coe_finset, card_image_of_injective]
    · simp
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      rcases cein h with ⟨rfl, rfl⟩; rfl
  have hc10 : Set.ncard {P : Set (Set R4) | (∀ C ∈ P, I24 C) ∧
      (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      ⋃₀ P = {u | D6 u}} = 10 := by
    let rowP : Fin 5 → Set (Set R4) := fun a => {C | ∃ b : Fin 5, C = c24 a b}
    let colP : Fin 5 → Set (Set R4) := fun b => {C | ∃ a : Fin 5, C = c24 a b}
    let f10 : Bool × Fin 5 → Set (Set R4) := fun p => if p.1 then rowP p.2 else colP p.2
    let F10 : Finset (Set (Set R4)) := univ.image f10
    have heq : {P : Set (Set R4) | (∀ C ∈ P, I24 C) ∧
        (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
        ⋃₀ P = {u | D6 u}} = (↑F10 : Set _) := by
      ext P
      simp only [F10, coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Prod.exists, Bool.exists_bool, f10]
      refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun h => ?_⟩
      · have hrc := dicer (fun x : P => x.1) (fun x => h1 x.1 x.2)
          (fun x y hxy => h2 x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h))
        rcases hrc with ⟨a, ha⟩ | ⟨b, hb⟩
        · refine Or.inr ⟨a, (Set.ext fun C => ⟨fun hCP => ?_, fun hCr => ?_⟩).symm⟩
          · obtain ⟨b, hb⟩ := ha ⟨C, hCP⟩; exact ⟨b, hb⟩
          · rcases hCr with ⟨b, rfl⟩
            have hu : qM (g5P a) (g5P b) ∈ ⋃₀ P := by
              rw [h3]; exact d6_m (g5P_6 a) (g5P_6 b)
            rcases Set.mem_sUnion.mp hu with ⟨D, hDP, huD⟩; obtain ⟨b', rfl⟩ := ha ⟨D, hDP⟩
            by_cases hbb : b = b'
            · exact hbb ▸ hDP
            · exact (Set.disjoint_left.mp ((c24_dj a b a b').mpr (Or.inl ⟨rfl, hbb⟩))
                ⟨qU, d24_1, by rw [qM_1r]⟩ huD).elim
        · refine Or.inl ⟨b, (Set.ext fun C => ⟨fun hCP => ?_, fun hCc => ?_⟩).symm⟩
          · obtain ⟨a, ha⟩ := hb ⟨C, hCP⟩; exact ⟨a, ha⟩
          · rcases hCc with ⟨a, rfl⟩
            have hu : qM (g5P a) (g5P b) ∈ ⋃₀ P := by
              rw [h3]; exact d6_m (g5P_6 a) (g5P_6 b)
            rcases Set.mem_sUnion.mp hu with ⟨D, hDP, huD⟩; obtain ⟨a', rfl⟩ := hb ⟨D, hDP⟩
            by_cases haa : a = a'
            · exact haa ▸ hDP
            · exact (Set.disjoint_left.mp ((c24_dj a b a' b).mpr (Or.inr ⟨haa, rfl⟩))
                ⟨qU, d24_1, by rw [qM_1r]⟩ huD).elim
      · rcases h with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨a, rfl⟩; exact c24_in a b
          · rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩ hne
            exact (c24_dj a₁ b a₂ b).mpr (Or.inr ⟨fun h => hne (h ▸ rfl), rfl⟩)
          · ext u; simp only [Set.mem_sUnion, colP, copa b]
            exact ⟨fun ⟨_, ⟨a, rfl⟩, hu⟩ => ⟨a, hu⟩, fun ⟨a, hu⟩ => ⟨c24 a b, ⟨a, rfl⟩, hu⟩⟩
        · refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨b, rfl⟩; exact c24_in a b
          · rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ hne
            exact (c24_dj a b₁ a b₂).mpr (Or.inl ⟨rfl, fun h => hne (h ▸ rfl)⟩)
          · ext u; simp only [Set.mem_sUnion, rowP, ropa a]
            exact ⟨fun ⟨_, ⟨b, rfl⟩, hu⟩ => ⟨b, hu⟩, fun ⟨b, hu⟩ => ⟨c24 a b, ⟨b, rfl⟩, hu⟩⟩
    rw [heq, Set.ncard_coe_finset, card_image_of_injective]
    · simp
    · rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h
      cases t₁ <;> cases t₂ <;> dsimp only [f10, rowP, colP, if_true, if_false] at h
      · have : c24 0 x₁ ∈ {C | ∃ a, C = c24 a x₂} := h.subset ⟨0, rfl⟩
        rcases this with ⟨a, ha⟩; exact Prod.ext rfl (cein ha).2
      · exfalso
        have m0 : c24 0 x₁ ∈ {C | ∃ b, C = c24 x₂ b} := h.subset ⟨0, rfl⟩
        have m1 : c24 1 x₁ ∈ {C | ∃ b, C = c24 x₂ b} := h.subset ⟨1, rfl⟩
        rcases m0 with ⟨b₀, e0⟩; rcases m1 with ⟨b₁, e1⟩
        have : (0 : Fin 5) = 1 := (cein e0).1.trans (cein e1).1.symm
        simp at this
      · exfalso
        have m0 : c24 x₁ 0 ∈ {C | ∃ a, C = c24 a x₂} := h.subset ⟨0, rfl⟩
        have m1 : c24 x₁ 1 ∈ {C | ∃ a, C = c24 a x₂} := h.subset ⟨1, rfl⟩
        rcases m0 with ⟨a₀, e0⟩; rcases m1 with ⟨a₁, e1⟩
        have : (0 : Fin 5) = 1 := (cein e0).2.trans (cein e1).2.symm
        simp at this
      · have : c24 x₁ 0 ∈ {C | ∃ b, C = c24 x₂ b} := h.subset ⟨0, rfl⟩
        rcases this with ⟨b, hb⟩; exact Prod.ext rfl (cein hb).1
  have hdim : ∀ k ≤ 5, ∃ U : Set R4, U24 k U ∧
      Set.ncard {u | D6 u ∧ u ∉ U} = 120 - 24 * k := by
    intro k hk; let C : Fin k → Set R4 := fun i => c24 ⟨i.val, by omega⟩ 0
    refine ⟨⋃ i, C i, ⟨C, fun i => c24_in _ 0, fun i j hij =>
      (c24_dj _ 0 _ 0).mpr (Or.inr ⟨fun h => hij (Fin.ext (Fin.mk.inj h)), rfl⟩),
      rfl⟩, ?_⟩
    let Fk : Finset R4 := (univ.filter fun a : Fin 5 => k ≤ a.val).biUnion
      fun a => fi2 a 0
    have heq : {u | D6 u ∧ u ∉ ⋃ i, C i} = (↑Fk : Set _) := by
      ext u; simp only [Fk, mem_coe, mem_biUnion, mem_filter,
        mem_univ, true_and, mefi2, Set.mem_iUnion, C,
        sieql]
      refine ⟨fun ⟨⟨a, ha⟩, hnot⟩ => ⟨a, by
          by_contra hlt
          exact hnot ⟨⟨a.val, by omega⟩, ha⟩, ha⟩,
        fun ⟨a, hka, ha⟩ => ⟨⟨a, ha⟩, fun ⟨i, hi⟩ =>
          Set.disjoint_left.mp ((c24_dj a 0 ⟨i.val, by omega⟩ 0).mpr
            (Or.inr ⟨fun h => by have := Fin.mk.inj h.symm; omega, rfl⟩)) ha hi⟩⟩
    rw [heq, Set.ncard_coe_finset, card_biUnion]
    · have hfc : (univ.filter fun a : Fin 5 => k ≤ a.val).card = 5 - k := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          rw [Finset.card_filter, Fin.sum_univ_five]; norm_num
      simp only [cafi3, Finset.sum_const, hfc, smul_eq_mul]; omega
    · intro a _ b _ hab; refine Finset.disjoint_left.mpr ?_
      intro u hua hub
      exact Set.disjoint_left.mp (cezed hab) ((mefi2 a 0 u).mp hua) ((mefi2 b 0 u).mp hub)
  have hcell_no_edge : ∀ (a b : Fin 5) {u v : R4},
      u ∈ c24 a b → v ∈ c24 a b → eD u v ≠ (1 + sqrt 5) / 4 := by
    rintro a b _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ heq
    rw [eD_qr (g5P_u b), eD_ql (g5P_u a)] at heq
    have ht : D24 (qM (qK t₁) t₂) := d24_m (d24_cj ht₁) ht₂
    have h0 : qM (qK t₁) t₂ 0 = (1 + sqrt 5) / 4 := by
      have : eD qU (qM (qK t₁) t₂) = eD t₁ t₂ := by
        rw [← qCqM (ditwu ht₁), eD_ql (by rw [eD_qc]; exact ditwu ht₁)]
      have hq0 : eD qU (qM (qK t₁) t₂) = qM (qK t₁) t₂ 0 := by
        dsimp [eD, euclidDot, qU]; ring
      linarith
    have hs5 := s5_bd; rcases ht with ⟨i, hi, hj⟩ | hall
    · by_cases hi0 : (0 : Fin 4) = i
      · rw [← hi0, h0, abs_of_pos (by linarith)] at hi; linarith
      · rw [hj 0 hi0] at h0; linarith
    · have := hall 0; rw [h0, abs_of_pos (by linarith)] at this; linarith
  let col4 : R4 → Fin 4 := fun u =>
    if u ∈ c24 1 0 then 0 else if u ∈ c24 2 0 then 1
    else if u ∈ c24 3 0 then 2 else 3
  have hcol4_cell : ∀ u, D6 u → u 0 = (1 + sqrt 5) / 4 →
      u ∈ c24 ⟨(col4 u).val + 1, by omega⟩ 0 := by
    intro u hu hdu
    have hnot0 : u ∉ c24 0 0 := fun h0 =>
      hcell_no_edge 0 0 ((qOmec 0 0).mpr rfl) h0
        (by dsimp [eD, euclidDot, qU]; linarith)
    obtain ⟨a, ha⟩ := (sieql u).mp hu
    have hdis : ∀ x y : Fin 5, x ≠ y → u ∈ c24 x 0 → u ∉ c24 y 0 :=
      fun x y h hx hy => Set.disjoint_left.mp (cezed h) hx hy
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha
    · exact (hnot0 ha).elim
    · simp only [col4, if_pos ha]; exact ha
    · simp only [col4, if_neg (hdis 2 1 (by simp) ha), if_pos ha]; exact ha
    · simp only [col4, if_neg (hdis 3 1 (by simp) ha), if_neg (hdis 3 2 (by simp) ha),
        if_pos ha]; exact ha
    · simp only [col4, if_neg (hdis 4 1 (by simp) ha), if_neg (hdis 4 2 (by simp) ha),
        if_neg (hdis 4 3 (by simp) ha)]; exact ha
  have hicosa_3 : ∀ a : Fin 5, a ≠ 0 →
      (f2I.filter fun u => u ∈ c24 a 0 ∧ u 0 = (1 + sqrt 5) / 4).card = 3 := by
    intro a ha
    have hge3 (x : Fin 5) (hx : x ≠ 0) :
        3 ≤ (f2I.filter fun u => u ∈ c24 x 0 ∧ u 0 = (1 + sqrt 5) / 4).card := by
      let mh (a b c d : ℝ) : R4 := fun | 0 => a | 1 => b | 2 => c | 3 => d
      have hn : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have hp' : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have hh {a b c d : ℝ} (h0 : |a| = 1/2) (h1 : |b| = 1/2) (h2 : |c| = 1/2) (h3 : |d| = 1/2) :
          D24 (mh a b c d) := Or.inr fun i => by fin_cases i <;> assumption
      let ax (i : Fin 4) (v : ℝ) : R4 := fun k => if k = i then v else 0
      have da (i : Fin 4) {v : ℝ} (hv : |v| = 1) : D24 (ax i v) :=
        Or.inl ⟨i, by simp [ax, hv], fun j hj => by simp [ax, hj]⟩
      have ne (a b : R4) (i : Fin 4) (h : a i ≠ b i) : a ≠ b := fun e => h (congrFun e i)
      have go (t₁ t₂ t₃ : R4) (d1 : D24 t₁) (d2 : D24 t₂) (d3 : D24 t₃)
          (n12 : t₁ ≠ t₂) (n13 : t₁ ≠ t₃) (n23 : t₂ ≠ t₃) (e1 : qM (g5P x) t₁ 0 = phi / 2)
          (e2 : qM (g5P x) t₂ 0 = phi / 2) (e3 : qM (g5P x) t₃ 0 = phi / 2) :
          3 ≤ (f2I.filter fun u => u ∈ c24 x 0 ∧ u 0 = (1 + sqrt 5) / 4).card := by
        have ep : phi / 2 = (1 + sqrt 5) / 4 := by dsimp [phi]; ring
        have inj : Injective (qM (g5P x)) := fun a b h => by
          simpa only [← qM_a, qCqM (g5P_u x), qM_1l] using congrArg (qM (qK (g5P x))) h
        have sub : ({t₁, t₂, t₃} : Finset R4).image (qM (g5P x)) ⊆
            f2I.filter fun u => u ∈ c24 x 0 ∧ u 0 = (1 + sqrt 5) / 4 := fun u hu => by
          rcases mem_image.mp hu with ⟨t, ht, rfl⟩
          rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨(m_f2I _).mpr (d6_m (g5P_6 x) (Or.inl d1)),
              ⟨t, d1, by rw [g50, qM_1r]⟩, ep ▸ e1⟩
          · rcases mem_insert.mp ht with rfl | ht
            · exact mem_filter.mpr ⟨(m_f2I _).mpr (d6_m (g5P_6 x) (Or.inl d2)),
                ⟨t, d2, by rw [g50, qM_1r]⟩, ep ▸ e2⟩
            · rw [mem_singleton.mp ht]
              exact mem_filter.mpr ⟨(m_f2I _).mpr (d6_m (g5P_6 x) (Or.inl d3)),
                ⟨t₃, d3, by rw [g50, qM_1r]⟩, ep ▸ e3⟩
        have hc : (({t₁, t₂, t₃} : Finset R4).image (qM (g5P x))).card = 3 := by
          rw [card_image_of_injective _ inj, card_insert_of_notMem (by simp [n12, n13]),
            card_pair n23]
        exact hc.symm.le.trans (card_le_card sub)
      fin_cases x
      · exact (hx rfl).elim
      · exact go (ax 2 (-1)) (mh (1/2) (-1/2) (-1/2) (-1/2)) (mh (1/2) (-1/2) (-1/2) (1/2))
          (da 2 (by norm_num)) (hh hp' hn hn hn) (hh hp' hn hn hp')
          (ne _ _ 0 (by dsimp [ax, mh]; norm_num)) (ne _ _ 0 (by dsimp [ax, mh]; norm_num))
          (ne _ _ 3 (by norm_num [mh])) (by dsimp [qM, g5P, g5, ax]; ring)
          (by dsimp [qM, g5P, g5, mh]; rw [ip_eq]; ring)
          (by dsimp [qM, g5P, g5, mh]; rw [ip_eq]; ring)
      · exact go (ax 0 (-1)) (mh (-1/2) (-1/2) (-1/2) (-1/2)) (mh (-1/2) (-1/2) (-1/2) (1/2))
          (da 0 (by norm_num)) (hh hn hn hn hn) (hh hn hn hn hp')
          (ne _ _ 0 (by norm_num [ax, mh])) (ne _ _ 0 (by norm_num [ax, mh]))
          (ne _ _ 3 (by norm_num [mh])) (by dsimp [qM, g5P, ax]; ring)
          (by dsimp [qM, g5P, mh]; rw [ip_eq]; ring) (by dsimp [qM, g5P, mh]; rw [ip_eq]; ring)
      · exact go (ax 0 (-1)) (mh (-1/2) (1/2) (1/2) (-1/2)) (mh (-1/2) (1/2) (1/2) (1/2))
          (da 0 (by norm_num)) (hh hn hp' hp' hn) (hh hn hp' hp' hp')
          (ne _ _ 0 (by norm_num [ax, mh])) (ne _ _ 0 (by norm_num [ax, mh]))
          (ne _ _ 3 (by norm_num [mh])) (by dsimp [qM, g5P, ax]; ring)
          (by dsimp [qM, g5P, mh]; rw [ip_eq]; ring) (by dsimp [qM, g5P, mh]; rw [ip_eq]; ring)
      · exact go (ax 2 1) (mh (1/2) (1/2) (1/2) (-1/2)) (mh (1/2) (1/2) (1/2) (1/2))
          (da 2 (by norm_num)) (hh hp' hp' hp' hn) (hh hp' hp' hp' hp')
          (ne _ _ 0 (by dsimp [ax, mh]; norm_num)) (ne _ _ 0 (by dsimp [ax, mh]; norm_num))
          (ne _ _ 3 (by norm_num [mh])) (by dsimp [qM, g5P, g5, ax]; ring)
          (by dsimp [qM, g5P, g5, mh]; rw [ip_eq]; ring)
          (by dsimp [qM, g5P, g5, mh]; rw [ip_eq]; ring)
    have hle12 : (f2I.filter fun u => u 0 = (1 + sqrt 5) / 4).card ≤ 12 := by
      let mI : Fin 3 → Fin 12 | 0 => 0 | 1 => 1 | 2 => 2
      refine (card_le_card (t := (univ : Finset (Fin 3 × Bool × Bool)).image
          fun q => mk2 (mI q.1, true, q.2.1, q.2.2)) fun u hu => ?_).trans
        (Finset.card_image_le.trans (by simp))
      rcases mem_filter.mp hu with ⟨hu2I, hdu⟩
      have hsn : u ∈ fi1 := (mem_union.mp hu2I).resolve_left fun h24 =>
        hcell_no_edge 0 0 ((qOmec 0 0).mpr rfl) ⟨u, (mefii u).mp h24, by rw [g50, qM_1l, qM_1r]⟩
          (by dsimp [eD, euclidDot, qU]; linarith)
      rcases mem_image.mp hsn with ⟨⟨m, b0, b1, b2⟩, _, rfl⟩
      have hm : (m = 0 ∨ m = 1 ∨ m = 2) ∧ b0 = true := by
        have hs5 := s5_bd
        fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hdu ⊢ <;>
          (dsimp only [mk2, ep12] at hdu; simp only [↓reduceIte, Fin.reduceEq] at hdu
           first | (cases b0 <;> [exact absurd hdu (by simp [phi]; linarith); exact ⟨by simp, rfl⟩])
                 | (exfalso; cases b1 <;> (simp [iq] at hdu; linarith))
                 | (exfalso; cases b2 <;> (simp at hdu; linarith))
                 | (exfalso; linarith))
      simp only [mem_image, mem_univ, true_and, hm.2]
      rcases hm.1 with rfl | rfl | rfl <;>
        [exact ⟨(0, b1, b2), rfl⟩; exact ⟨(1, b1, b2), rfl⟩; exact ⟨(2, b1, b2), rfl⟩]
    let cF : Fin 5 → ℕ := fun x => (f2I.filter fun u => u ∈ c24 x 0 ∧ u 0 = (1 + sqrt 5) / 4).card
    have hsum : cF 1 + cF 2 + cF 3 + cF 4 ≤ 12 := by
      let S4 : Finset (Fin 5) := {1, 2, 3, 4}
      have hsub : S4.biUnion (fun x => f2I.filter fun u => u ∈ c24 x 0 ∧ u 0 = (1 + sqrt 5) / 4) ⊆
          f2I.filter fun u => u 0 = (1 + sqrt 5) / 4 := by
        intro u hu; rcases mem_biUnion.mp hu with ⟨x, _, hux⟩
        exact mem_filter.mpr ⟨(mem_filter.mp hux).1, (mem_filter.mp hux).2.2⟩
      have hcb : (S4.biUnion fun x => f2I.filter fun u => u ∈ c24 x 0 ∧
            u 0 = (1 + sqrt 5) / 4).card = cF 1 + cF 2 + cF 3 + cF 4 := by
        rw [card_biUnion]
        · simp [S4, cF]; ring
        · intro x _ y _ hxy; refine Finset.disjoint_left.mpr fun u hux huy => ?_
          exact Set.disjoint_left.mp (cezed hxy) (mem_filter.mp hux).2.1 (mem_filter.mp huy).2.1
      rw [← hcb]; exact (card_le_card hsub).trans hle12
    have g1 : 3 ≤ cF 1 := hge3 1 (by simp); have g2 : 3 ≤ cF 2 := hge3 2 (by simp)
    have g3 : 3 ≤ cF 3 := hge3 3 (by simp); have g4 : 3 ≤ cF 4 := hge3 4 (by simp)
    change cF a = 3
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha ⊢ <;>
      first | exact (ha rfl).elim | omega
  refine ⟨hc120, hc24, hc96, hc25, hc10, hdim, col4, ?_, ?_⟩
  · intro u v hu hv hdu hdv hduv heq
    have mu := hcol4_cell u hu hdu; have mv := hcol4_cell v hv hdv
    have hidx : (⟨(col4 u).val + 1, by omega⟩ : Fin 5) = ⟨(col4 v).val + 1, by omega⟩ := by
      simp [heq]
    rw [hidx] at mu; exact hcell_no_edge _ 0 mu mv hduv
  · intro j
    let a : Fin 5 := ⟨j.val + 1, by omega⟩
    have heq : {u | D6 u ∧ u 0 = (1 + sqrt 5) / 4 ∧ col4 u = j} =
        (↑(f2I.filter fun u => u ∈ c24 a 0 ∧ u 0 = (1 + sqrt 5) / 4) : Set _) := by
      ext u; simp only [mem_coe, mem_filter, m_f2I]
      refine ⟨fun ⟨hu, hd, hc⟩ => ⟨hu, by
          have := hcol4_cell u hu hd; simpa [hc, a] using this, hd⟩,
        fun ⟨hu, hca, hd⟩ => ⟨hu, hd, ?_⟩⟩
      have hm := hcol4_cell u hu hd
      by_contra hne
      have hne' : a ≠ ⟨(col4 u).val + 1, by omega⟩ := fun h =>
        hne (Fin.ext (by have := Fin.mk.inj h; omega))
      exact Set.disjoint_left.mp (cezed hne') hca hm
    rw [heq, Set.ncard_coe_finset]
    exact hicosa_3 a (fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega)
/-! ### Part 2e: Inner-product spectrum of `2I`, the antipode parity identity, dodecahedral
cubes, and the sharp `5, 5, 1, 0` corona threshold -/
private lemma d6_sp {u v : R4}
    (hu : D6 u) (hv : D6 v) :
    eD u v = 1 ∨ eD u v = phi / 2 ∨ eD u v = 1 / 2 ∨
    eD u v = iq / 2 ∨ eD u v = 0 ∨ eD u v = -iq / 2 ∨
    eD u v = -1 / 2 ∨ eD u v = -phi / 2 ∨ eD u v = -1 := by
  have heq : eD u v = qM (qK u) v 0 := by
    have : eD qU (qM (qK u) v) = eD u v := by
      rw [← qCqM (d6_u hu), eD_ql (by rw [eD_qc]; exact d6_u hu)]
    have hq0 : ∀ z : R4, eD qU z = z 0 := fun z => by dsimp [eD, euclidDot, qU]; ring
    rw [hq0] at this; linarith
  rw [heq]; have hw6 : D6 (qM (qK u) v) := d6_m (d6_cj hu) hv
  generalize qM (qK u) v = w at hw6 ⊢
  rcases hw6 with h24 | hsn
  · rcases h24 with ⟨i, hi, hj⟩ | hall
    · by_cases hi0 : (0 : Fin 4) = i
      · rw [← hi0] at hi; rcases ab_pm (by norm_num) hi with e | e <;> (rw [e]; norm_num)
      · rw [hj 0 hi0]; norm_num
    · rcases ab_pm (by norm_num) (hall 0) with e | e <;> (rw [e]; norm_num)
  · rcases hsn with ⟨σ, _, h0, h1, h2, h3⟩
    have hr : (0 : Fin 4) = σ 0 ∨ (0 : Fin 4) = σ 1 ∨ (0 : Fin 4) = σ 2 ∨ (0 : Fin 4) = σ 3 := by
      obtain ⟨r, hr⟩ := σ.surjective 0
      fin_cases r
      · exact Or.inl hr.symm
      · exact Or.inr (Or.inl hr.symm)
      · exact Or.inr (Or.inr (Or.inl hr.symm))
      · exact Or.inr (Or.inr (Or.inr hr.symm))
    rcases hr with e | e | e | e
    · rw [← e, show (1 + sqrt 5) / 4 = phi / 2 by dsimp [phi]; ring] at h0
      rcases ab_pm (by linarith [ph_p]) h0 with g | g <;>
        [exact Or.inr (Or.inl g); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl (by linarith))))))))]
    · rw [← e, show (sqrt 5 - 1) / 4 = iq / 2 by dsimp [iq]; ring] at h1
      rcases ab_pm (by linarith [ip_p]) h1 with g | g <;>
        [exact Or.inr (Or.inr (Or.inr (Or.inl g)));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))]
    · rw [← e] at h2
      rcases ab_pm (by norm_num) h2 with g | g <;> (rw [g]; norm_num)
    · rw [← e] at h3; rw [h3]; norm_num
private lemma undoe {u v : R4}
    (hu : eD u u = 1) (hv : eD v v = 1) :
    eD u v = 1 ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ hu⟩
  dsimp only [eD, euclidDot] at hu hv h
  have hsum : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2 = 0 := by
    linarith
  have eq0 : ∀ {a : ℝ}, a ^ 2 ≤ 0 → a = 0 := fun h' =>
    sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _))
  have s0 := sq_nonneg (u 0 - v 0); have s1 := sq_nonneg (u 1 - v 1)
  have s2 := sq_nonneg (u 2 - v 2); have s3 := sq_nonneg (u 3 - v 3)
  have e0 := sub_eq_zero.mp (eq0 (a := u 0 - v 0) (by linarith))
  have e1 := sub_eq_zero.mp (eq0 (a := u 1 - v 1) (by linarith))
  have e2 := sub_eq_zero.mp (eq0 (a := u 2 - v 2) (by linarith))
  have e3 := sub_eq_zero.mp (eq0 (a := u 3 - v 3) (by linarith))
  funext k; fin_cases k <;> assumption
private lemma d6_le {u v : R4}
    (hu : D6 u) (hv : D6 v) (huv : u ≠ v) :
    eD u v ≤ phi / 2 := by
  have hs5 := s5_bd; rcases d6_sp hu hv with h | h | h | h | h | h | h | h | h
  · exact (huv ((undoe (d6_u hu) (d6_u hv)).mp h)).elim
  · exact h.le
  all_goals (rw [h]; linarith [show phi = (1 + sqrt 5) / 2 from rfl,
    show iq = (sqrt 5 - 1) / 2 from rfl])
private lemma sidog {u v : R4}
    (hu : D6 u) (hv : D6 v) (huv : u ≠ v)
    (hgt : 1 / 2 < eD u v) : eD u v = phi / 2 := by
  have hs5 := s5_bd; rcases d6_sp hu hv with h | h | h | h | h | h | h | h | h
  · exact (huv ((undoe (d6_u hu) (d6_u hv)).mp h)).elim
  · exact h
  all_goals (exfalso; rw [h] at hgt; linarith [show phi = (1 + sqrt 5) / 2 from rfl,
    show iq = (sqrt 5 - 1) / 2 from rfl])
private lemma indor {C : Set R4} (hC : I24 C)
    {u v : R4} (hu : u ∈ C) (hv : v ∈ C) :
    eD u v = 1 ∨ eD u v = 1 / 2 ∨ eD u v = 0 ∨
    eD u v = -1 / 2 ∨ eD u v = -1 := by
  rcases hC with ⟨_, f, hf, rfl⟩; rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
  dsimp only [eD]; rw [hf x y]
  have heq : euclidDot x y = qM (qK x) y 0 := by
    have : eD qU (qM (qK x) y) = eD x y := by
      rw [← qCqM (ditwu hx), eD_ql (by rw [eD_qc]; exact ditwu hx)]
    have hq0 : ∀ z : R4, eD qU z = z 0 := fun z => by dsimp [eD, euclidDot, qU]; ring
    rw [hq0] at this; linarith
  rw [heq]; rcases d24_m (d24_cj hx) hy with ⟨i, hi, hj⟩ | hall
  · by_cases hi0 : (0 : Fin 4) = i
    · rcases ab_pm (by norm_num) (hi0 ▸ hi) with e | e <;> simp [e]
    · simp [hj 0 hi0]
  · rcases ab_pm (by norm_num) (hall 0) with e | e <;> (simp only [e]; norm_num)
private lemma i24_nd {C : Set R4} (hC : I24 C)
    {u v : R4} (hu : u ∈ C) (hv : v ∈ C) :
    eD u v ≠ phi / 2 ∧ eD u v ≠ iq / 2 ∧
    eD u v ≠ -iq / 2 ∧ eD u v ≠ -phi / 2 := by
  have hs5 := s5_bd
  rcases indor hC hu hv with h | h | h | h | h <;>
    (rw [h]; dsimp only [phi, iq]; refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
private noncomputable def pSt (x y : R4) : R4 := fun k => phi * y k - x k
private lemma pheqq {x y : R4} (hy : eD y y = 1)
    (hxy : eD x y = phi / 2) :
    pSt x y = qM y (qM (qK x) y) := by
  dsimp only [eD, euclidDot] at hy hxy
  have hp2 : phi = 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) := by linarith
  have e : ∀ z : ℝ, phi * z = 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) * z :=
    fun z => by rw [hp2]
  funext k; fin_cases k
  · calc phi * y 0 - x 0 = phi * y 0 - (y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3) * x 0 :=
          by rw [hy, one_mul]
      _ = qM y (qM (qK x) y) 0 := by rw [e]; dsimp [qM, qK]; ring
  · calc phi * y 1 - x 1 = phi * y 1 - (y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3) * x 1 :=
          by rw [hy, one_mul]
      _ = qM y (qM (qK x) y) 1 := by rw [e]; dsimp [qM, qK]; ring
  · calc phi * y 2 - x 2 = phi * y 2 - (y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3) * x 2 :=
          by rw [hy, one_mul]
      _ = qM y (qM (qK x) y) 2 := by rw [e]; dsimp [qM, qK]; ring
  · calc phi * y 3 - x 3 = phi * y 3 - (y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3) * x 3 :=
          by rw [hy, one_mul]
      _ = qM y (qM (qK x) y) 3 := by rw [e]; dsimp [qM, qK]; ring
private lemma pSt_6 {x y : R4}
    (hx : D6 x) (hy : D6 y)
    (hxy : eD x y = phi / 2) : D6 (pSt x y) := by
  rw [pheqq (d6_u hy) hxy]; exact d6_m hy (d6_m (d6_cj hx) hy)
private lemma pSt_d {x y : R4} (hx : eD x x = 1) (hy : eD y y = 1)
    (hxy : eD x y = phi / 2) :
    eD y (pSt x y) = phi / 2 ∧
    eD x (pSt x y) = iq / 2 ∧
    eD (pSt y x) (pSt x y) = -iq / 2 := by
  have hp := ph_sq; have hi := ip_eq; dsimp only [eD, euclidDot, pSt] at hx hy hxy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Shared `O(4)` symmetry group of `{3,3,5}`, icosahedral link, and triangle-link `P_5` -/
private def cRef (i : Fin 4) (u : R4) : R4 := fun k => if k = i then -u k else u k
private lemma cRef_i (i : Fin 4) (u : R4) :
    cRef i (cRef i u) = u := by
  funext k; dsimp only [cRef]; by_cases h : k = i <;> simp [h]
private lemma cRef_d (i : Fin 4) (u v : R4) :
    eD (cRef i u) (cRef i v) = eD u v := by
  fin_cases i <;> (dsimp [eD, euclidDot, cRef]; ring)
private lemma co24 (i : Fin 4) {u : R4} (hu : D24 u) :
    D24 (cRef i u) := by
  have habs : ∀ k, |cRef i u k| = |u k| := fun k => by
    dsimp only [cRef]; by_cases h : k = i <;> simp [h]
  rcases hu with ⟨j, hj, hk⟩ | hall
  · refine Or.inl ⟨j, (habs j).trans hj, fun k hkj => ?_⟩
    dsimp only [cRef]; rw [hk k hkj]; simp
  · exact Or.inr fun k => (habs k).trans (hall k)
private lemma cRef_6 (i : Fin 4) {u : R4} (hu : D6 u) :
    D6 (cRef i u) := by
  have habs : ∀ k, |cRef i u k| = |u k| := fun k => by
    dsimp only [cRef]; by_cases h : k = i <;> simp [h]
  rcases hu with h24 | ⟨σ, hs, h0, h1, h2, h3⟩
  · exact Or.inl (co24 i h24)
  · refine Or.inr ⟨σ, hs, (habs _).trans h0, (habs _).trans h1, (habs _).trans h2, ?_⟩
    dsimp only [cRef]; rw [h3]; simp
private def Is (Φ Ψ : R4 → R4) : Prop := (∀ x, Ψ (Φ x) = x) ∧ (∀ x, Φ (Ψ x) = x) ∧
  (∀ x, D6 x → D6 (Φ x)) ∧
  (∀ x, D6 x → D6 (Ψ x)) ∧
  (∀ x y, eD (Φ x) (Φ y) = eD x y) ∧
  (∀ x y, Φ (x + y) = Φ x + Φ y) ∧
  (∀ (c : ℝ) x, Φ (c • x) = c • Φ x)
private lemma ausy {Φ Ψ : R4 → R4} (h : Is Φ Ψ) :
    Is Ψ Φ :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1,
    fun x y => by rw [← h.2.2.2.2.1 (Ψ x) (Ψ y), h.2.1, h.2.1],
    fun x y => by apply_fun Φ using Function.LeftInverse.injective h.1
                  rw [h.2.1, h.2.2.2.2.2.1, h.2.1, h.2.1],
    fun c x => by apply_fun Φ using Function.LeftInverse.injective h.1
                  rw [h.2.1, h.2.2.2.2.2.2, h.2.1]⟩
private lemma a6_cp {Φ₁ Ψ₁ Φ₂ Ψ₂ : R4 → R4}
    (h1 : Is Φ₁ Ψ₁) (h2 : Is Φ₂ Ψ₂) :
    Is (Φ₁ ∘ Φ₂) (Ψ₂ ∘ Ψ₁) :=
  ⟨fun x => by simp [h1.1, h2.1], fun x => by simp [h1.2.1, h2.2.1],
    fun x hx => h1.2.2.1 _ (h2.2.2.1 x hx), fun x hx => h2.2.2.2.1 _ (h1.2.2.2.1 x hx),
    fun x y => (h1.2.2.2.2.1 _ _).trans (h2.2.2.2.2.1 x y),
    fun x y => by dsimp only [Function.comp_apply]; rw [h2.2.2.2.2.2.1, h1.2.2.2.2.2.1],
    fun c x => by dsimp only [Function.comp_apply]; rw [h2.2.2.2.2.2.2, h1.2.2.2.2.2.2]⟩
private lemma auqM {a b : R4}
    (ha : D6 a) (hb : D6 b) :
    Is (fun x => qM (qM a x) b) (fun x => qM (qM (qK a) x) (qK b)) := by
  have ua := d6_u ha; have ub := d6_u hb
  refine ⟨fun x => by
      dsimp only; rw [← qM_a (qK a), ← qM_a (qK a) a x, qCqM ua, qM_1l, qM_a x b, qMqC ub, qM_1r],
    fun x => by
      dsimp only; rw [← qM_a a, ← qM_a a (qK a) x, qMqC ua, qM_1l, qM_a x (qK b), qCqM ub, qM_1r],
    fun x hx => d6_m (d6_m ha hx) hb,
    fun x hx => d6_m (d6_m (d6_cj ha) hx) (d6_cj hb),
    fun x y => (eD_qr ub _ _).trans (eD_ql ua x y),
    fun x y => by funext k; fin_cases k <;> (dsimp [qM]; ring),
    fun c x => by funext k; fin_cases k <;> (dsimp [qM]; ring)⟩
private lemma auco (i : Fin 4) : Is (cRef i) (cRef i) :=
  ⟨cRef_i i, cRef_i i, fun _ => cRef_6 i, fun _ => cRef_6 i, cRef_d i,
    fun x y => by funext k; dsimp only [cRef, Pi.add_apply]; by_cases h : k = i <;>
      simp [h, add_comm],
    fun c x => by funext k; dsimp only [cRef, Pi.smul_apply, smul_eq_mul]
                  by_cases h : k = i <;> simp [h]⟩
private lemma auin {Φ Ψ : R4 → R4} (h : Is Φ Ψ)
    {C : Set R4} (hC : I24 C) : I24 (Φ '' C) := by
  rcases hC with ⟨hsub, f, hf, rfl⟩
  exact ⟨by rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact h.2.2.1 _ (hsub ⟨u, hu, rfl⟩),
    Φ ∘ f, fun u v => (h.2.2.2.2.1 _ _).trans (hf u v), by rw [Set.image_image]; rfl⟩
private noncomputable def iC (j : Fin 12) : R4 := let s1 : ℝ := if j.val % 2 = 0 then 1 else -1
  let s2 : ℝ := if (j.val / 2) % 2 = 0 then 1 else -1
  if j.val / 4 = 0 then fun | 0 => phi / 2 | 1 => s1 * (iq / 2) | 2 => s2 * (1 / 2) | 3 => 0
  else if j.val / 4 = 1 then
    fun | 0 => phi / 2 | 1 => 0 | 2 => s1 * (iq / 2) | 3 => s2 * (1 / 2)
  else fun | 0 => phi / 2 | 1 => s2 * (1 / 2) | 2 => 0 | 3 => s1 * (iq / 2)
private lemma icme (j : Fin 12) : D6 (iC j) ∧ eD qU (iC j) = phi / 2 := by
  have ap := abs_of_pos (half_pos ph_p); have ai := abs_of_pos (half_pos ip_p)
  have an : |-iq / 2| = iq / 2 := by rw [neg_div, abs_neg, ai]
  refine ⟨Or.inr ?_, by fin_cases j <;> simp [iC, euclidDot, qU]⟩
  have mi : ∀ s : ℝ, s = 1 ∨ s = -1 → |s * (iq / 2)| = iq / 2 := fun s h => by
    rcases h with rfl | rfl <;> simp [ai]
  have mh : ∀ s : ℝ, s = 1 ∨ s = -1 → |s * (1 / 2)| = 1 / 2 := fun s h => by
    rcases h with rfl | rfl <;> norm_num
  fin_cases j <;> first
    | exact sn_mk 0 ap (mi _ (by simp)) (mh _ (by simp)) rfl
    | exact sn_mk 1 ap (mi _ (by simp)) (mh _ (by simp)) rfl
    | exact sn_mk 2 ap (mi _ (by simp)) (mh _ (by simp)) rfl
private lemma icin : Injective iC := by
  intro a b hab; have h1 := congrFun hab 1; have h2 := congrFun hab 2; have h3 := congrFun hab 3
  have hi := ip_p
  fin_cases a <;> fin_cases b <;>
    first | rfl | (exfalso; dsimp [iC] at h1 h2 h3; linarith)
private lemma meici (w : R4) : (D6 w ∧ eD qU w = phi / 2) ↔ ∃ j : Fin 12, w = iC j := by
  refine ⟨fun ⟨hw, hd⟩ => ?_, fun ⟨j, hj⟩ => hj ▸ icme j⟩
  have hw0 : w 0 = phi / 2 := by dsimp [eD, euclidDot, qU] at hd; linarith
  have hs5 := s5_bd; have hi0 := (half_pos ip_p).le
  rcases hw.resolve_left (fun h24 => (i24_nd (c24_in 0 0) ⟨qU, d24_1, by simp [g5P, qM_1l]⟩
    ⟨w, h24, by simp [g5P, qM_1l, qM_1r]⟩).1 hd) with ⟨σ, hs, s0, s1, s2, s3⟩
  obtain ⟨m, hm⟩ := ep12_c σ hs; rw [hm 0] at s0; rw [hm 1] at s1; rw [hm 2] at s2; rw [hm 3] at s3
  rw [show (sqrt 5 - 1) / 4 = iq / 2 by dsimp [iq]; ring] at s1
  have fx : ∀ j : Fin 12, w 1 = iC j 1 → w 2 = iC j 2 → w 3 = iC j 3 → ∃ j, w = iC j :=
    fun j e1 e2 e3 => ⟨j, funext fun k => by
      fin_cases k
      exacts [by change w 0 = iC j 0; rw [hw0]; dsimp [iC]; split_ifs <;> rfl, e1, e2, e3]⟩
  fin_cases m <;> dsimp only [ep12] at s0 s1 s2 s3
  · rcases ab_pm hi0 s1 with a | a <;> rcases ab_pm (by norm_num) s2 with b | b
    exacts [fx 0 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith) s3,
      fx 2 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith) s3,
      fx 1 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith) s3,
      fx 3 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith) s3]
  · rcases ab_pm hi0 s1 with a | a <;> rcases ab_pm (by norm_num) s2 with b | b
    exacts [fx 4 s3 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith),
      fx 6 s3 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith),
      fx 5 s3 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith),
      fx 7 s3 (by dsimp [iC]; linarith) (by dsimp [iC]; linarith)]
  · rcases ab_pm hi0 s1 with a | a <;> rcases ab_pm (by norm_num) s2 with b | b
    exacts [fx 8 (by dsimp [iC]; linarith) s3 (by dsimp [iC]; linarith),
      fx 10 (by dsimp [iC]; linarith) s3 (by dsimp [iC]; linarith),
      fx 9 (by dsimp [iC]; linarith) s3 (by dsimp [iC]; linarith),
      fx 11 (by dsimp [iC]; linarith) s3 (by dsimp [iC]; linarith)]
  all_goals
    exfalso; simp only [hw0, abs_of_pos (half_pos ph_p)] at s1 s2 s3
    dsimp [phi, iq] at s0 s1 s2 s3; linarith [hs5.1, hs5.2]
private noncomputable def g10 : R4
  | 0 => phi / 2
  | 1 => iq / 2
  | 2 => 1 / 2
  | 3 => 0
private lemma g1eqn : g10 = fun k => -g5P 3 k := by
  funext k; fin_cases k <;> (dsimp [g10, g5P]; ring)
private lemma g10_6 : D6 g10 := by
  rw [g1eqn]; exact (g5P_6 3).elim (fun h => Or.inl (d24_n h)) (fun h => Or.inr (snne h))
private lemma edau {v₀ v₁ : R4} (h0 : D6 v₀) (h1 : D6 v₁) (hd : eD v₀ v₁ = phi / 2) :
    ∃ Φ Ψ, Is Φ Ψ ∧ Φ qU = v₀ ∧ Φ g10 = v₁ := by
  have u0 := d6_u h0
  obtain ⟨j, hj⟩ := (meici (qM (qK v₀) v₁)).mp ⟨d6_m (d6_cj h0) h1,
    by rw [← qCqM u0, eD_ql ((eD_qc v₀ v₀).trans u0)]; exact hd⟩
  obtain ⟨t, ht, htj⟩ : ∃ t, D24 t ∧ qM (qM t g10) (qK t) = iC j := by
    let om : R4 := fun _ => 1 / 2; have ho : D24 om := Or.inr fun _ => by norm_num [om]
    let eB (i : Fin 4) : R4 := fun k => if k = i then 1 else 0
    have he (i) : D24 (eB i) := Or.inl ⟨i, by simp [eB], fun k hk => by simp [eB, hk]⟩
    let w : Fin 12 → R4
      | 0 => qU | 1 => eB 2 | 2 => eB 1 | 3 => eB 3
      | 4 => om | 5 => qM (eB 3) om | 6 => qM (eB 2) om | 7 => qM (eB 1) om
      | 8 => qK om | 9 => qM (eB 1) (qK om) | 10 => qM (eB 3) (qK om) | 11 => qM (eB 2) (qK om)
    refine ⟨w j, ?_, ?_⟩
    · fin_cases j <;> dsimp only [w, Fin.isValue] <;> first
        | exact d24_1 | exact he _ | exact ho
        | exact d24_cj ho | exact d24_m (he _) ho | exact d24_m (he _) (d24_cj ho)
    · fin_cases j <;> (funext k; fin_cases k <;> (dsimp [w, qM, qK, qU, eB, om, g10, iC]; ring))
  exact ⟨_, _, auqM (d6_m h0 (Or.inl ht)) (Or.inl (d24_cj ht)),
    by rw [qM_1r, qM_a, qMqC (ditwu ht), qM_1r],
    by rw [qM_a v₀ t, qM_a v₀, htj, ← hj, ← qM_a, qMqC u0, qM_1l]⟩
private noncomputable def p52 : Fin 5 → R4
  | 0 => iC 1
  | 1 => iC 4
  | 2 => iC 8
  | 3 => iC 9
  | 4 => iC 6
private lemma p5co (a k : Fin 5) :
    qM (qM (g5P (3 * a)) (p52 k)) (g5P (-(3 * a))) = p52 (k + a) := by
  have step : ∀ m : Fin 5, qM (qM (g5P 3) (p52 m)) (g5P 2) = p52 (m + 1) := fun m => by
    fin_cases m <;> (funext r; fin_cases r <;>
      (dsimp [p52, iC, g5P, qM]
       simp only [ip_eq, neg_div, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
         add_mul, sub_mul, mul_sub, neg_mul, mul_neg, div_mul_div_comm, one_mul, mul_one, ph_2]
       ring1))
  have comp : ∀ b m : Fin 5, qM (qM (g5P (3 * b)) (p52 m)) (g5P (-(3 * b))) = p52 (m + b) →
      qM (qM (g5P (3 * (b + 1))) (p52 m)) (g5P (-(3 * (b + 1)))) =
        p52 (m + (b + 1)) := fun b m ih => by
    have e1 : 3 * (b + 1) = 3 + 3 * b := by fin_cases b <;> rfl
    have e2 : -(3 + 3 * b) = -(3 * b) + 2 := by fin_cases b <;> rfl
    rw [e1, e2, ← g5P_a 3, ← g5P_a (-(3 * b))]
    calc qM (qM (qM (g5P 3) (g5P (3 * b))) (p52 m))
           (qM (g5P (-(3 * b))) (g5P 2))
        = qM (qM (g5P 3) (qM (qM (g5P (3 * b)) (p52 m)) (g5P (-(3 * b)))))
            (g5P 2) := by simp only [qM_a]
      _ = p52 (m + (b + 1)) := by rw [ih, step, add_assoc]
  have h0 : ∀ m, qM (qM (g5P (3 * 0)) (p52 m)) (g5P (-(3 * 0))) = p52 (m + 0) :=
    fun m => by change qM (qM qU (p52 m)) qU = _; rw [qM_1l, qM_1r, add_zero]
  have h1 := fun m => comp 0 m (h0 m); have h2 := fun m => comp 1 m (h1 m)
  have h3 := fun m => comp 2 m (h2 m); have h4 := fun m => comp 3 m (h3 m)
  fin_cases a
  · exact h0 k
  · exact h1 k
  · exact h2 k
  · exact h3 k
  · exact h4 k
private lemma p5in : Injective p52 := by
  intro a b h
  have : (match a with | 0 => (1 : Fin 12) | 1 => 4 | 2 => 8 | 3 => 9 | 4 => 6) =
      (match b with | 0 => 1 | 1 => 4 | 2 => 8 | 3 => 9 | 4 => 6) :=
    icin (by fin_cases a <;> fin_cases b <;> exact h)
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd this (by simp)
private lemma mep5i (w : R4) :
    (D6 w ∧ eD qU w = phi / 2 ∧ eD g10 w = phi / 2) ↔ ∃ k : Fin 5, w = p52 k := by
  refine ⟨fun ⟨hw, h0, h1⟩ => ?_, fun ⟨k, hk⟩ => by
    subst hk; fin_cases k <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p52]; refine ⟨(icme _).1, (icme _).2,
         by dsimp [iC, g10, eD, euclidDot]
            simp only [ip_eq, neg_mul, mul_neg, mul_zero, zero_mul, div_mul_div_comm, sub_mul,
              mul_sub, one_mul, mul_one, ph_2]; ring1⟩)⟩
  obtain ⟨j, rfl⟩ := (meici w).mp ⟨hw, h0⟩
  have b1 : (1 : ℝ) < phi := by dsimp [phi]; linarith [s5_bd.1]
  have b2 : phi < 2 := by dsimp [phi]; linarith [s5_bd.2]
  fin_cases j <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
    | (exfalso; dsimp [eD, euclidDot, g10, iC] at h1
       simp only [ip_eq, neg_mul, mul_neg, mul_zero, zero_mul, div_mul_div_comm, sub_mul,
         mul_sub, one_mul, mul_one, ph_2] at h1; linarith only [h1, b1, b2])
private lemma p5adi (a b : Fin 5) :
    eD (p52 a) (p52 b) = phi / 2 ↔ b = a + 1 ∨ b = a + 4 := by
  have b1 : (1 : ℝ) < phi := by dsimp [phi]; linarith [s5_bd.1]
  have b2 : phi < 2 := by dsimp [phi]; linarith [s5_bd.2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · fin_cases a <;> fin_cases b <;>
      first
      | exact Or.inl rfl | exact Or.inr rfl
      | (exfalso; dsimp [p52, iC, eD, euclidDot] at h
         simp only [ip_eq, neg_mul, mul_neg, mul_zero, zero_mul, div_mul_div_comm, sub_mul,
           mul_sub, one_mul, mul_one, ph_2] at h; linarith only [h, b1, b2])
  · rcases h with rfl | rfl <;> (fin_cases a <;>
      (dsimp [p52, iC, eD, euclidDot]
       simp only [ip_eq, neg_mul, mul_neg, mul_zero, zero_mul, div_mul_div_comm, sub_mul,
         mul_sub, one_mul, mul_one, ph_2]; ring1))
private lemma teau {v₀ v₁ v₂ v₃ : R4}
    (h0 : D6 v₀) (h1 : D6 v₁)
    (h2 : D6 v₂) (h3 : D6 v₃)
    (d01 : eD v₀ v₁ = phi / 2) (d02 : eD v₀ v₂ = phi / 2)
    (d03 : eD v₀ v₃ = phi / 2) (d12 : eD v₁ v₂ = phi / 2)
    (d13 : eD v₁ v₃ = phi / 2) (d23 : eD v₂ v₃ = phi / 2) :
    ∃ Φ Ψ, Is Φ Ψ ∧ Φ qU = v₀ ∧ Φ g10 = v₁ ∧ Φ (p52 0) = v₂ ∧ Φ (p52 1) = v₃ := by
  obtain ⟨Φ₁, Ψ₁, ha1, e0, e1⟩ := edau h0 h1 d01; have ha1s := ausy ha1
  obtain ⟨k, hk⟩ := (mep5i (Ψ₁ v₂)).mp ⟨ha1.2.2.2.1 v₂ h2,
    by rw [← ha1.1 qU, ha1s.2.2.2.2.1, e0]; exact d02,
    by rw [← ha1.1 g10, ha1s.2.2.2.2.1, e1]; exact d12⟩
  let rot : R4 → R4 := fun x => qM (qM (g5P (3 * k)) x) (g5P (-(3 * k)))
  have hrot : Is rot (fun x => qM (qM (qK (g5P (3 * k))) x) (qK (g5P (-(3 * k))))) :=
    auqM (g5P_6 (3 * k)) (g5P_6 (-(3 * k)))
  have r0 : rot qU = qU := by
    dsimp only [rot]; rw [qM_1r, g5P_a, add_neg_cancel]; rfl
  have r1 : rot g10 = g10 := by
    dsimp only [rot]; rw [g1eqn]
    have neg_r : ∀ a b : R4, qM a (fun r => -b r) = fun r => -qM a b r :=
      fun a b => by funext r; fin_cases r <;> (dsimp [qM]; ring)
    rw [neg_r, qM_nl, g5P_a, g5P_a, show 3 * k + 3 + -(3 * k) = (3 : Fin 5) by fin_cases k <;> rfl]
  have r2 : rot (p52 0) = p52 k := by simpa using p5co k 0
  have ha2 := a6_cp ha1 hrot; have ha2s := ausy ha2
  have e20 : (Φ₁ ∘ rot) qU = v₀ := by dsimp only [Function.comp_apply]; rw [r0, e0]
  have e21 : (Φ₁ ∘ rot) g10 = v₁ := by dsimp only [Function.comp_apply]; rw [r1, e1]
  have e22 : (Φ₁ ∘ rot) (p52 0) = v₂ := by
    dsimp only [Function.comp_apply]; rw [r2, ← hk, ha1.2.1]
  set Ψ₂ := (fun x => qM (qM (qK (g5P (3 * k))) x) (qK (g5P (-(3 * k))))) ∘ Ψ₁
  obtain ⟨m, hm⟩ := (mep5i (Ψ₂ v₃)).mp ⟨ha2.2.2.2.1 v₃ h3,
    by rw [← ha2.1 qU, ha2s.2.2.2.2.1, e20]; exact d03,
    by rw [← ha2.1 g10, ha2s.2.2.2.2.1, e21]; exact d13⟩
  have hm14 : m = 1 ∨ m = 4 := by
    have : eD (p52 0) (p52 m) = phi / 2 := by
      rw [← hm, ← ha2.1 (p52 0), ha2s.2.2.2.2.1, e22]; exact d23
    simpa using (p5adi 0 m).mp this
  rcases hm14 with rfl | rfl
  · exact ⟨_, _, ha2, e20, e21, e22, by rw [← hm]; exact ha2.2.1 v₃⟩
  · have ha3 := a6_cp ha2 (auco 3)
    have c0 : cRef 3 qU = qU := by funext r; fin_cases r <;> simp [cRef, qU]
    have c1 : cRef 3 g10 = g10 := by funext r; fin_cases r <;> simp [cRef, g10]
    have c2 : cRef 3 (p52 0) = p52 0 := by
      funext r; fin_cases r <;> simp [cRef, p52, iC]
    have c3 : cRef 3 (p52 1) = p52 4 := by
      funext r; fin_cases r <;> simp [cRef, p52, iC]
    exact ⟨_, _, ha3,
      by change (Φ₁ ∘ rot) (cRef 3 qU) = v₀; rw [c0, e20],
      by change (Φ₁ ∘ rot) (cRef 3 g10) = v₁; rw [c1, e21],
      by change (Φ₁ ∘ rot) (cRef 3 (p52 0)) = v₂; rw [c2, e22],
      by change (Φ₁ ∘ rot) (cRef 3 (p52 1)) = v₃; rw [c3, ← hm]; exact ha2.2.1 v₃⟩
private lemma o4st6 {F : R4 → R4} {u₀ v₀ : R4}
    (hFd : ∀ x y, eD (F x) (F y) = eD x y)
    (hu₀ : D6 u₀) (hv₀ : D6 v₀) (hF₀ : F u₀ = v₀)
    (hlink : ∀ w, D6 w → eD u₀ w = phi / 2 → D6 (F w)) :
    ∀ w, D6 w → D6 (F w) := by
  let u₁ : R4 := qM u₀ g10; have hu₁ : D6 u₁ := d6_m hu₀ (g10_6)
  have hd01 : eD u₀ u₁ = phi / 2 := by
    have : eD (qM u₀ qU) (qM u₀ g10) = eD qU g10 := eD_ql (d6_u hu₀) qU g10
    rw [qM_1r] at this; rw [this]; dsimp [eD, euclidDot, qU, g10]; ring
  obtain ⟨Φu, Ψu, hau, eu0, eu1⟩ := edau hu₀ hu₁ hd01
  have hu2 : D6 (Φu (p52 0)) := hau.2.2.1 _ (icme 1).1
  have hu3 : D6 (Φu (p52 1)) := hau.2.2.1 _ (icme 4).1
  have d02 : eD u₀ (Φu (p52 0)) = phi / 2 := by
    rw [← eu0, hau.2.2.2.2.1]; exact (icme 1).2
  have d03 : eD u₀ (Φu (p52 1)) = phi / 2 := by
    rw [← eu0, hau.2.2.2.2.1]; exact (icme 4).2
  have d12 : eD u₁ (Φu (p52 0)) = phi / 2 := by
    rw [← eu1, hau.2.2.2.2.1]; exact ((mep5i _).mpr ⟨0, rfl⟩).2.2
  have d13 : eD u₁ (Φu (p52 1)) = phi / 2 := by
    rw [← eu1, hau.2.2.2.2.1]; exact ((mep5i _).mpr ⟨1, rfl⟩).2.2
  have d23 : eD (Φu (p52 0)) (Φu (p52 1)) = phi / 2 := by
    rw [hau.2.2.2.2.1]; exact (p5adi 0 1).mpr (Or.inl rfl)
  obtain ⟨Φv, Ψv, hav, ev0, ev1, ev2, ev3⟩ := teau hv₀ (hlink u₁ hu₁ hd01)
    (hlink _ hu2 d02) (hlink _ hu3 d03)
    (by rw [← hF₀, hFd]; exact hd01) (by rw [← hF₀, hFd]; exact d02)
    (by rw [← hF₀, hFd]; exact d03) (by rw [hFd]; exact d12)
    (by rw [hFd]; exact d13) (by rw [hFd]; exact d23)
  let G : R4 → R4 := fun x => Ψv (F (Φu x)); have havs := ausy hav
  have hGd : ∀ x y, eD (G x) (G y) = eD x y := fun x y =>
    (havs.2.2.2.2.1 _ _).trans ((hFd _ _).trans (hau.2.2.2.2.1 x y))
  have hG_id : ∀ x, G x = x := fun x => by
    have eq_dot : ∀ b, G b = b → eD b (G x) = eD b x := fun b hb => by
      have := hGd b x; rwa [hb] at this
    have e0 := eq_dot qU (by dsimp [G]; rw [eu0, hF₀, ← ev0, hav.1])
    have e1 := eq_dot g10 (by dsimp [G]; rw [eu1, ← ev1, hav.1])
    have e2 := eq_dot (p52 0) (by dsimp [G]; rw [← ev2, hav.1])
    have e3 := eq_dot (p52 1) (by dsimp [G]; rw [← ev3, hav.1])
    have p50 : ∀ z, eD (p52 0) z = phi / 2 * z 0 - iq / 2 * z 1 + 1 / 2 * z 2 :=
      fun z => by dsimp [eD, euclidDot, p52, iC]; ring
    have p51 : ∀ z, eD (p52 1) z = phi / 2 * z 0 + iq / 2 * z 2 + 1 / 2 * z 3 :=
      fun z => by dsimp [eD, euclidDot, p52, iC]; ring
    have pg : ∀ z, eD g10 z = phi / 2 * z 0 + iq / 2 * z 1 + 1 / 2 * z 2 :=
      fun z => by dsimp [eD, euclidDot, g10]; ring
    have pq : ∀ z, eD qU z = z 0 := fun z => by dsimp [eD, euclidDot, qU]; ring
    rw [pq, pq] at e0; rw [pg, pg] at e1; rw [p50, p50] at e2; rw [p51, p51] at e3; have hi := ip_p
    have d0 : G x 0 = x 0 := by linarith
    rw [d0] at e1 e2 e3; have d2 : G x 2 = x 2 := by linarith
    rw [d2] at e1 e3
    have d1 : G x 1 = x 1 := by
      have : iq * (G x 1 - x 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt hi))
    have d3 : G x 3 = x 3 := by linarith
    funext r; fin_cases r <;> assumption
  intro w hw
  have hFw : F w = Φv (Ψu w) := by
    have := congrArg Φv (hG_id (Ψu w)); dsimp only [G] at this; rwa [hau.2.1, hav.2.1] at this
  rw [hFw]; exact hav.2.2.1 _ (hau.2.2.2.1 w hw)
private lemma ico_24 {x : R4} (hx : D6 x)
    (C : Set R4) [DecidablePred (· ∈ C)] (hC : I24 C) (hxC : x ∉ C)
    (hcard12 : (f2I.filter fun w => eD x w = phi / 2).card = 12) :
    (f2I.filter fun w => eD x w = phi / 2 ∧ w ∈ C).card = 3 ∧
    ∀ w₁ w₂, w₁ ∈ C → w₂ ∈ C → w₁ ≠ w₂ →
      eD x w₁ = phi / 2 → eD x w₂ = phi / 2 → eD w₁ w₂ = 1 / 2 := by
  classical
  have hxu : eD x x = 1 := d6_u hx; have hp := ph_sq; have hs5 := s5_bd
  have hhalf : ∀ {D}, I24 D → ∀ w₁ ∈ D, ∀ w₂ ∈ D, w₁ ≠ w₂ →
      eD x w₁ = phi / 2 → eD x w₂ = phi / 2 → eD w₁ w₂ = 1 / 2 := by
    intro D hD w₁ hw₁ w₂ hw₂ hne d1 d2; have h16 := hD.1 hw₁; have h26 := hD.1 hw₂
    have hno := i24_nd hD hw₁ hw₂
    have hpos : 0 < eD w₁ w₂ := by
      let z : R4 := fun k => w₁ k + w₂ k - phi * x k
      have hnn : 0 ≤ eD z z := by
        dsimp only [eD, euclidDot]
        linarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      have hid : eD z z = eD w₁ w₁ + eD w₂ w₂ + 2 * eD w₁ w₂ -
          2 * phi * (eD x w₁ + eD x w₂) + phi ^ 2 * eD x x := by
        dsimp only [z, eD, euclidDot]; ring
      rw [hid, d6_u h16, d6_u h26, d1, d2, hxu] at hnn
      nlinarith [hp, show phi = (1 + sqrt 5) / 2 from rfl]
    rcases d6_sp h16 h26 with e | e | e | e | e | e | e | e | e
    · exact (hne ((undoe (d6_u h16) (d6_u h26)).mp e)).elim
    · exact (hno.1 e).elim
    · exact e
    · exact (hno.2.1 e).elim
    all_goals (exfalso; linarith [show phi = (1 + sqrt 5) / 2 from rfl,
      show iq = (sqrt 5 - 1) / 2 from rfl])
  have hle3 : ∀ {D}, I24 D →
      (f2I.filter fun w => eD x w = phi / 2 ∧ w ∈ D).card ≤ 3 := by
    intro D hD
    by_contra hgt
    obtain ⟨T, hTsub, hT4⟩ := Finset.exists_subset_card_eq (s := f2I.filter
      fun w => eD x w = phi / 2 ∧ w ∈ D) (show 4 ≤ _ by omega)
    let e4 : Fin 4 ≃ {w // w ∈ T} := (Fintype.equivFinOfCardEq (by simp [hT4])).symm
    let w : Fin 4 → R4 := fun i => (e4 i).1
    have hw : ∀ i, eD x (w i) = phi / 2 ∧ w i ∈ D := fun i => (mem_filter.mp (hTsub (e4 i).2)).2
    have hu : ∀ i, eD (w i) (w i) = 1 := fun i => d6_u (hD.1 (hw i).2)
    have hd : ∀ i j, i ≠ j → eD (w i) (w j) = 1 / 2 := fun i j hij =>
      hhalf hD _ (hw i).2 _ (hw j).2 (fun h => hij (e4.injective (Subtype.ext h)))
        (hw i).1 (hw j).1
    let S : R4 := fun k => w 0 k + w 1 k + w 2 k + w 3 k - 2 * phi * x k
    have hnn : 0 ≤ eD S S := by
      dsimp only [eD, euclidDot]
      linarith [sq_nonneg (S 0), sq_nonneg (S 1), sq_nonneg (S 2), sq_nonneg (S 3)]
    have hval : eD S S = 6 - 4 * phi := by
      have hid : eD S S = eD (w 0) (w 0) + eD (w 1) (w 1) + eD (w 2) (w 2) + eD (w 3) (w 3) +
          2 * (eD (w 0) (w 1) + eD (w 0) (w 2) + eD (w 0) (w 3) +
               eD (w 1) (w 2) + eD (w 1) (w 3) + eD (w 2) (w 3)) -
          4 * phi * (eD x (w 0) + eD x (w 1) + eD x (w 2) + eD x (w 3)) + 4 * phi ^ 2 * eD x x := by
        dsimp only [S, eD, euclidDot]; ring
      rw [hid, hu 0, hu 1, hu 2, hu 3, hd 0 1 (by simp), hd 0 2 (by simp), hd 0 3 (by simp),
        hd 1 2 (by simp), hd 1 3 (by simp), hd 2 3 (by simp), (hw 0).1, (hw 1).1, (hw 2).1,
        (hw 3).1, hxu]; nlinarith [hp]
    dsimp [phi] at hval; linarith
  refine ⟨?_, fun w₁ w₂ h1 h2 => hhalf hC w₁ h1 w₂ h2⟩
  obtain ⟨a, b, rfl⟩ := (i24_e C).mp hC; obtain ⟨b₀, hb₀⟩ := (ropa a x).mp hx
  have hne : b ≠ b₀ := fun h => hxC (h ▸ hb₀)
  let F (c : Fin 5) := f2I.filter fun w => eD x w = phi / 2 ∧ w ∈ c24 a c
  have hF0 : F b₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
    have ⟨hd, hwc⟩ := (mem_filter.mp hw).2; exact (i24_nd (c24_in a b₀) hb₀ hwc).1 hd
  have hunion : (f2I.filter fun w => eD x w = phi / 2) = univ.biUnion F := by
    ext w; simp only [F, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨h1, h2⟩ =>
        let ⟨c, hc⟩ := (ropa a w).mp ((m_f2I w).mp h1); ⟨c, h1, h2, hc⟩,
      fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  have hsum : ∑ c : Fin 5, (F c).card = 12 := by
    rw [← hcard12, hunion, card_biUnion]
    intro c₁ _ c₂ _ h12; refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    exact Set.disjoint_left.mp ((c24_dj a c₁ a c₂).mpr (Or.inl ⟨rfl, h12⟩))
      (mem_filter.mp hw1).2.2 (mem_filter.mp hw2).2.2
  have hc0 : (F b₀).card = 0 := by rw [hF0]; rfl
  have l0 := hle3 (c24_in a 0); have l1 := hle3 (c24_in a 1)
  have l2 := hle3 (c24_in a 2); have l3 := hle3 (c24_in a 3); have l4 := hle3 (c24_in a 4)
  change (F 0).card ≤ 3 at l0; change (F 1).card ≤ 3 at l1; change (F 2).card ≤ 3 at l2
  change (F 3).card ≤ 3 at l3; change (F 4).card ≤ 3 at l4
  have hFb : (F b).card = 3 := by
    simp only [Fin.sum_univ_five] at hsum
    fin_cases b₀ <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne hc0 ⊢ <;>
      first | exact (hne rfl).elim | omega
  convert hFb

private lemma ico_f {x : R4} (hx : D6 x) :
    (f2I.filter fun w => eD x w = phi / 2).card = 12 ∧
    (∀ y, D6 y → eD x y = phi / 2 →
      (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2).card = 5) ∧
    (∀ y z, D6 y → D6 z → eD x y = phi / 2 → eD x z = phi / 2 → (z = pSt y x ↔ eD y z = iq / 2) ∧
      (eD y z = iq / 2 ↔ y ≠ z ∧ eD y z ≠ phi / 2 ∧ ¬ ∃ w, D6 w ∧ eD x w = phi / 2 ∧
          eD y w = phi / 2 ∧ eD z w = phi / 2)) ∧
    ∀ C [DecidablePred (· ∈ C)], I24 C → x ∉ C →
      (f2I.filter fun w => eD x w = phi / 2 ∧ w ∈ C).card = 3 ∧
      ∀ w₁ w₂, w₁ ∈ C → w₂ ∈ C → w₁ ≠ w₂ →
        eD x w₁ = phi / 2 → eD x w₂ = phi / 2 → eD w₁ w₂ = 1 / 2 := by
  classical
  have hxu : eD x x = 1 := d6_u hx; have hp := ph_sq; have hi := ip_eq; have hs5 := s5_bd
  have hcard12 : (f2I.filter fun w => eD x w = phi / 2).card = 12 := by
    have heq : (f2I.filter fun w => eD x w = phi / 2) =
        univ.image (fun j : Fin 12 => qM x (iC j)) := by
      ext w; simp only [mem_filter, m_f2I, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨hw, hd⟩ => ?_, by
        rintro ⟨j, rfl⟩
        refine ⟨d6_m hx (icme j).1, ?_⟩
        have := eD_ql hxu qU (iC j)
        rw [qM_1r] at this; exact this.trans (icme j).2⟩
      have hd' : eD qU (qM (qK x) w) = phi / 2 := by
        rw [← qCqM hxu, eD_ql ((eD_qc x x).trans hxu)]; exact hd
      obtain ⟨j, hj⟩ := (meici _).mp ⟨d6_m (d6_cj hx) hw, hd'⟩
      exact ⟨j, by rw [← hj, ← qM_a, qMqC hxu, qM_1l]⟩
    rw [heq, card_image_of_injective]
    · simp
    · intro a b h
      exact icin (by
        have := congrArg (qM (qK x)) h
        simpa [← qM_a, qCqM hxu, qM_1l] using this)
  have hcard5 : ∀ y, D6 y → eD x y = phi / 2 →
      (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2).card = 5 := by
    intro y hy hxy; obtain ⟨Φ, Ψ, ha, rfl, rfl⟩ := edau hx hy hxy
    have heq : (f2I.filter fun w =>
        eD (Φ qU) w = phi / 2 ∧ eD (Φ g10) w = phi / 2) =
        univ.image (fun k : Fin 5 => Φ (p52 k)) := by
      ext w; simp only [mem_filter, m_f2I, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨hw, d0, d1⟩ => ?_, by
        rintro ⟨k, rfl⟩
        have hk := (mep5i _).mpr ⟨k, rfl⟩
        exact ⟨ha.2.2.1 _ hk.1, (ha.2.2.2.2.1 _ _).trans hk.2.1, (ha.2.2.2.2.1 _ _).trans hk.2.2⟩⟩
      obtain ⟨k, hk⟩ := (mep5i (Ψ w)).mp ⟨ha.2.2.2.1 w hw,
        by rw [← ha.2.2.2.2.1, ha.2.1]; exact d0, by rw [← ha.2.2.2.2.1, ha.2.1]; exact d1⟩
      exact ⟨k, by rw [← hk, ha.2.1]⟩
    rw [heq, card_image_of_injective]
    · simp
    · intro a b h; exact p5in (Function.LeftInverse.injective ha.1 h)
  have hanti : ∀ y z, D6 y → D6 z → eD x y = phi / 2 → eD x z = phi / 2 →
      (z = pSt y x ↔ eD y z = iq / 2) ∧
      (eD y z = iq / 2 ↔ y ≠ z ∧ eD y z ≠ phi / 2 ∧ ¬ ∃ w, D6 w ∧ eD x w = phi / 2 ∧
          eD y w = phi / 2 ∧ eD z w = phi / 2) := by
    intro y z hy hz hxy hxz; obtain ⟨Φ, Ψ, ha, rfl, rfl⟩ := edau hx hy hxy
    obtain ⟨j, hj⟩ := (meici (Ψ z)).mp
      ⟨ha.2.2.2.1 z hz, by rw [← ha.2.2.2.2.1, ha.2.1]; exact hxz⟩
    have hz_eq : z = Φ (iC j) := by rw [← hj, ha.2.1]
    have hps : pSt (Φ g10) (Φ qU) = Φ (iC 3) := by
      have : pSt (Φ g10) (Φ qU) = phi • Φ qU + (-1 : ℝ) • Φ g10 := by
        funext r; dsimp [pSt]; ring
      rw [this, ← ha.2.2.2.2.2.2, ← ha.2.2.2.2.2.2, ← ha.2.2.2.2.2.1]
      congr 1; funext r; fin_cases r <;> (dsimp [qU, g10, iC]; nlinarith)
    have hinj := Function.LeftInverse.injective ha.1; rw [hz_eq, hps, ha.2.2.2.2.1 g10 (iC j)]
    have hj3_dot : eD g10 (iC j) = iq / 2 ↔ j = 3 := by
      refine ⟨fun h => ?_, fun h => by
        subst h; dsimp [eD, euclidDot, g10, iC]; rw [hi]; nlinarith [hp]⟩
      fin_cases j <;> first
        | rfl
        | (exfalso; dsimp [eD, euclidDot, g10, iC, phi, iq] at h; nlinarith [sq_s5])
    refine ⟨⟨fun h => hj3_dot.mpr (icin (hinj h)),
        fun h => by rw [hj3_dot.mp h]⟩,
      ⟨fun h => ?_, fun ⟨hne, hnp, hnw⟩ => ?_⟩⟩
    · rw [hj3_dot.mp h]
      refine ⟨fun e => absurd (hinj e) fun e' => by
          have := congrFun e' 1; dsimp [g10, iC] at this; linarith [ip_p],
        fun e => by dsimp [eD, euclidDot, g10, iC, phi, iq] at e; nlinarith [sq_s5],
        by rintro ⟨w, hw, d0, d1, d2⟩
           obtain ⟨k, hk⟩ := (mep5i (Ψ w)).mp ⟨ha.2.2.2.1 w hw,
             by rw [← ha.2.2.2.2.1, ha.2.1]; exact d0, by rw [← ha.2.2.2.2.1, ha.2.1]; exact d1⟩
           have d2' : eD (iC 3) (p52 k) = phi / 2 := by
             rw [← hk, ← ha.2.2.2.2.1, ha.2.1]; exact d2
           fin_cases k <;>
             (dsimp [eD, euclidDot, iC, p52, phi, iq] at d2'; nlinarith [sq_s5])⟩
    · apply hj3_dot.mpr
      have hnp' : eD g10 (iC j) ≠ phi / 2 := hnp
      have nw : ∀ k : Fin 5, eD (iC j) (p52 k) ≠ phi / 2 := fun k hk => hnw <| by
        have pk := (mep5i _).mpr ⟨k, rfl⟩
        exact ⟨Φ (p52 k), ha.2.2.1 _ pk.1, (ha.2.2.2.2.1 _ _).trans pk.2.1,
          (ha.2.2.2.2.1 _ _).trans pk.2.2, (ha.2.2.2.2.1 _ _).trans hk⟩
      fin_cases j
      · exact (hne (congrArg Φ (by funext r; fin_cases r <;> simp [g10, iC]))).elim
      · exact (hnp' (by dsimp [eD, euclidDot, g10, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (nw 2 (by dsimp [eD, euclidDot, p52, iC]; rw [hi]; nlinarith [hp])).elim
      · rfl
      · exact (hnp' (by dsimp [eD, euclidDot, g10, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (nw 1 (by dsimp [eD, euclidDot, p52, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (hnp' (by dsimp [eD, euclidDot, g10, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (nw 4 (by dsimp [eD, euclidDot, p52, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (hnp' (by dsimp [eD, euclidDot, g10, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (hnp' (by dsimp [eD, euclidDot, g10, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (nw 0 (by dsimp [eD, euclidDot, p52, iC]; rw [hi]; nlinarith [hp])).elim
      · exact (nw 0 (by dsimp [eD, euclidDot, p52, iC]; rw [hi]; nlinarith [hp])).elim
  exact ⟨hcard12, hcard5, hanti, fun C _ hC hxC => ico_24 hx C hC hxC hcard12⟩
private lemma eucas (A B : R4) :
    eD A B ^ 2 ≤ eD A A * eD B B := by
  dsimp only [eD, euclidDot]
  nlinarith [sq_nonneg (A 0 * B 1 - A 1 * B 0), sq_nonneg (A 0 * B 2 - A 2 * B 0),
    sq_nonneg (A 0 * B 3 - A 3 * B 0), sq_nonneg (A 1 * B 2 - A 2 * B 1),
    sq_nonneg (A 1 * B 3 - A 3 * B 1), sq_nonneg (A 2 * B 3 - A 3 * B 2)]
private lemma ap_lo {x y : R4}
    (hx : D6 x) (hy : D6 y) (hxy : eD x y = phi / 2)
    {D : Set R4} [DecidablePred (· ∈ D)]
    (hD : I24 D) (hxD : x ∉ D) (hyD : y ∉ D) :
    1 + (if pSt y x ∈ D then 1 else 0) + (if pSt x y ∈ D then 1 else 0) ≤
      (f2I.filter fun w =>
        eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ D).card := by
  classical
  have hnot_both : ¬ (pSt y x ∈ D ∧ pSt x y ∈ D) := fun ⟨h1, h2⟩ =>
    (i24_nd hD h1 h2).2.2.1
      (pSt_d (d6_u hx) (d6_u hy) hxy).2.2
  have htwo : ∀ {a b : R4}, D6 a → D6 b → eD a b = phi / 2 → a ∉ D → b ∉ D → pSt b a ∈ D →
      2 ≤ (f2I.filter fun w =>
        eD a w = phi / 2 ∧ eD b w = phi / 2 ∧ w ∈ D).card := by
    intro a b ha hb hab haD hbD hrD; obtain ⟨hc3, hhalf⟩ := (ico_f ha).2.2.2 D hD haD
    set r := pSt b a
    have hrm : r ∈ f2I.filter fun w => eD a w = phi / 2 ∧ w ∈ D :=
      mem_filter.mpr ⟨(m_f2I _).mpr (pSt_6 hb ha (by rwa [eD_c])), (pSt_d (d6_u hb) (d6_u ha)
          (by rwa [eD_c])).1, hrD⟩
    have hsub : (f2I.filter fun w => eD a w = phi / 2 ∧ w ∈ D).erase r ⊆
        f2I.filter fun w =>
          eD a w = phi / 2 ∧ eD b w = phi / 2 ∧ w ∈ D := by
      intro w hw; rcases mem_erase.mp hw with ⟨hwr, hwf⟩
      rcases mem_filter.mp hwf with ⟨hw2, daw, hwD⟩; refine mem_filter.mpr ⟨hw2, daw, ?_, hwD⟩
      have hrw : eD r w = 1 / 2 := hhalf r w hrD hwD (Ne.symm hwr)
        (pSt_d (d6_u hb) (d6_u ha) (by rwa [eD_c])).1 daw
      have hexp : eD r w = phi * eD a w - eD b w := by
        dsimp only [r, pSt, eD, euclidDot]; ring
      rw [hexp, daw] at hrw; nlinarith [ph_sq]
    have her : ((f2I.filter fun w => eD a w = phi / 2 ∧ w ∈ D).erase r).card = 2 := by
      rw [card_erase_of_mem hrm, hc3]
    rw [← her]; exact card_le_card hsub
  have hone : 1 ≤ (f2I.filter fun w =>
      eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ D).card := by
    by_contra h0
    have hemp : ∀ w ∈ D, eD x w = phi / 2 → eD y w ≤ 1 / 2 := by
      intro w hwD dxw; have hw6 : D6 w := hD.1 hwD; have hne_yw : y ≠ w := fun h => hyD (h ▸ hwD)
      have hle := d6_le hy hw6 hne_yw
      by_contra hgt; replace hgt := not_le.mp hgt
      have heq := sidog hy hw6 hne_yw hgt
      have hm : w ∈ f2I.filter fun z =>
          eD x z = phi / 2 ∧ eD y z = phi / 2 ∧ z ∈ D :=
        mem_filter.mpr ⟨(m_f2I w).mpr hw6, dxw, heq, hwD⟩
      have : 0 < (f2I.filter fun z =>
          eD x z = phi / 2 ∧ eD y z = phi / 2 ∧ z ∈ D).card :=
        card_pos.mpr ⟨w, hm⟩
      omega
    obtain ⟨hc3, hhalf⟩ := (ico_f hx).2.2.2 D hD hxD
    let SD := f2I.filter fun w => eD x w = phi / 2 ∧ w ∈ D
    let e3 : Fin 3 ≃ {w // w ∈ SD} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hc3)).symm
    let w : Fin 3 → R4 := fun i => (e3 i).1
    have hw_d : ∀ i, eD x (w i) = phi / 2 ∧ w i ∈ D := fun i => (mem_filter.mp (e3 i).2).2
    have hwy : ∀ i, eD y (w i) ≤ 1 / 2 := fun i => hemp _ (hw_d i).2 (hw_d i).1
    have hww : ∀ i, eD (w i) (w i) = 1 := fun i => d6_u (hD.1 (hw_d i).2)
    have hwij : ∀ i j : Fin 3, i ≠ j → eD (w i) (w j) = 1 / 2 := fun i j hij =>
      hhalf _ _ (hw_d i).2 (hw_d j).2 (fun h => hij (e3.injective (Subtype.ext h)))
        (hw_d i).1 (hw_d j).1
    let A : R4 := fun k => y k - (phi / 2) * x k
    let B : R4 := fun k => w 0 k + w 1 k + w 2 k - (3 * phi / 2) * x k
    have hxu := d6_u hx; have hyu := d6_u hy
    have hAA : eD A A = (3 - phi) / 4 := by
      have hid : eD A A = eD y y - phi * eD x y +
          (phi ^ 2 / 4) * eD x x := by dsimp only [eD, euclidDot, A]; ring
      rw [hid, hyu, hxy, hxu]; nlinarith [ph_sq]
    have hBB : eD B B = (15 - 9 * phi) / 4 := by
      have hid : eD B B = eD (w 0) (w 0) + eD (w 1) (w 1) +
          eD (w 2) (w 2) + 2 * (eD (w 0) (w 1) + eD (w 0) (w 2) +
          eD (w 1) (w 2)) - 3 * phi * (eD x (w 0) + eD x (w 1) +
          eD x (w 2)) + (9 * phi ^ 2 / 4) * eD x x := by
        dsimp only [eD, euclidDot, B]; ring
      rw [hid, hww 0, hww 1, hww 2, hwij 0 1 (by simp), hwij 0 2 (by simp),
        hwij 1 2 (by simp), (hw_d 0).1, (hw_d 1).1, (hw_d 2).1, hxu]; nlinarith [ph_sq]
    have hAB : eD A B ≤ (3 - 3 * phi) / 4 := by
      have y0 := hwy 0; have y1 := hwy 1; have y2 := hwy 2
      have x0 := (hw_d 0).1; have x1 := (hw_d 1).1; have x2 := (hw_d 2).1
      have hexp : eD A B = eD y (w 0) + eD y (w 1) + eD y (w 2) -
          (phi / 2) * (eD x (w 0) + eD x (w 1) + eD x (w 2)) -
          (3 * phi / 2) * eD x y + (3 * phi ^ 2 / 4) * eD x x := by
        dsimp only [eD, euclidDot, A, B]; ring
      rw [hexp, x0, x1, x2, hxy, hxu]; nlinarith [ph_sq]
    have hcs := eucas A B
    have hneg : (3 - 3 * phi) / 4 < 0 := by linarith [s5_bd.1, show phi = (1 + sqrt 5) / 2 from rfl]
    have hsq_ge : ((3 - 3 * phi) / 4) ^ 2 ≤ eD A B ^ 2 := by nlinarith
    rw [hAA, hBB] at hcs; nlinarith [ph_sq, s5_bd.1, show phi = (1 + sqrt 5) / 2 from rfl]
  by_cases h1 : pSt y x ∈ D
  · have h2 : pSt x y ∉ D := fun h2 => hnot_both ⟨h1, h2⟩
    rw [if_pos h1, if_neg h2]; exact htwo hx hy hxy hxD hyD h1
  · by_cases h2 : pSt x y ∈ D
    · rw [if_neg h1, if_pos h2]
      have := htwo hy hx (by rwa [eD_c]) hyD hxD h2
      convert this using 2; ext w; simp [and_left_comm]
    · rw [if_neg h1, if_neg h2]; exact hone
private lemma ap_c {C : Set R4} [DecidablePred (· ∈ C)]
    (hC : I24 C)
    {x y : R4} (hx : D6 x) (hy : D6 y)
    (hxy : eD x y = phi / 2) (hxC : x ∉ C) (hyC : y ∉ C) :
    (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ C).card =
    1 + (if pSt y x ∈ C then 1 else 0) + (if pSt x y ∈ C then 1 else 0) := by
  classical
  have hlower : ∀ {D : Set R4}, I24 D → x ∉ D → y ∉ D →
      1 + (if pSt y x ∈ D then 1 else 0) + (if pSt x y ∈ D then 1 else 0) ≤
      (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ D).card :=
    fun hD hxD hyD => ap_lo hx hy hxy hD hxD hyD
  obtain ⟨a, b, rfl⟩ := (i24_e C).mp hC; obtain ⟨bx, hbx⟩ := (ropa a x).mp hx
  obtain ⟨by_, hby⟩ := (ropa a y).mp hy
  have hbxy : bx ≠ by_ := fun h => (i24_nd (c24_in a bx) hbx (h ▸ hby)).1 hxy
  have hbx_ne : b ≠ bx := fun h => hxC (h ▸ hbx); have hby_ne : b ≠ by_ := fun h => hyC (h ▸ hby)
  let lhs : Fin 5 → ℕ := fun j =>
    (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ c24 a j).card
  let rhs : Fin 5 → ℕ := fun j =>
    1 + (if pSt y x ∈ c24 a j then 1 else 0) + (if pSt x y ∈ c24 a j then 1 else 0)
  have hsum_lhs : ∑ j ∈ (univ.erase bx).erase by_, lhs j = 5 := by
    let LF : Fin 5 → Finset R4 := fun j =>
      f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ c24 a j
    change ∑ j ∈ (univ.erase bx).erase by_, (LF j).card = 5; rw [← card_biUnion]
    · refine (congrArg Finset.card ?_).trans ((ico_f hx).2.1 y hy hxy)
      ext w; simp only [LF, mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, m_f2I]
      refine ⟨fun ⟨j, _, hw, d1, d2, _⟩ => ⟨hw, d1, d2⟩, fun ⟨hw, d1, d2⟩ => ?_⟩
      obtain ⟨j, hj⟩ := (ropa a w).mp hw
      refine ⟨j, ⟨fun h => (i24_nd (c24_in a by_)
        hby (h ▸ hj)).1 d2, fun h => (i24_nd (c24_in a bx)
        hbx (h ▸ hj)).1 d1⟩, hw, d1, d2, hj⟩
    · intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun w m1 m2 => ?_
      exact Set.disjoint_left.mp ((c24_dj a j₁ a j₂).mpr (Or.inl ⟨rfl, hne⟩))
        (mem_filter.mp m1).2.2.2 (mem_filter.mp m2).2.2.2
  have hsum_ind : ∀ z, D6 z → z ∉ c24 a bx → z ∉ c24 a by_ →
      ∑ j ∈ (univ.erase bx).erase by_, (if z ∈ c24 a j then (1 : ℕ) else 0) = 1 := by
    intro z hz nzx nzy; obtain ⟨jz, hjz⟩ := (ropa a z).mp hz
    have hjz_mem : jz ∈ (univ.erase bx).erase by_ :=
      mem_erase.mpr ⟨fun h => nzy (h ▸ hjz), mem_erase.mpr ⟨fun h => nzx (h ▸ hjz), mem_univ jz⟩⟩
    rw [sum_eq_single jz]
    · simp [hjz]
    · intro j _ hne; rw [if_neg fun h =>
        Set.disjoint_left.mp ((c24_dj a j a jz).mpr (Or.inl ⟨rfl, hne⟩)) h hjz]
    · intro h; exact (h hjz_mem).elim
  have hr1_d := pSt_d (d6_u hy) (d6_u hx) (by rwa [eD_c])
  have hr2_d := pSt_d (d6_u hx) (d6_u hy) hxy
  have hsum_rhs : ∑ j ∈ (univ.erase bx).erase by_, rhs j = 5 := by
    have hcard3 : ((univ.erase bx).erase by_).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbxy.symm, mem_univ by_⟩),
        card_erase_of_mem (mem_univ bx)]; simp
    simp only [rhs, sum_add_distrib, Finset.sum_const, hcard3, smul_eq_mul, mul_one]
    rw [hsum_ind (pSt y x) (pSt_6 hy hx (by rwa [eD_c]))
        (fun h => (i24_nd (c24_in a bx) hbx h).1 hr1_d.1)
        (fun h => (i24_nd (c24_in a by_) hby h).2.1 hr1_d.2.1),
      hsum_ind (pSt x y) (pSt_6 hx hy hxy)
        (fun h => (i24_nd (c24_in a bx) hbx h).2.1 hr2_d.2.1)
        (fun h => (i24_nd (c24_in a by_) hby h).1 hr2_d.1)]
  have hle_all : ∀ j ∈ (univ.erase bx).erase by_, rhs j ≤ lhs j := by
    intro j hj; rcases mem_erase.mp hj with ⟨hjy, hj'⟩; have hjx := (mem_erase.mp hj').1
    exact hlower (c24_in a j)
      (fun h => Set.disjoint_left.mp ((c24_dj a j a bx).mpr (Or.inl ⟨rfl, hjx⟩)) h hbx)
      (fun h => Set.disjoint_left.mp ((c24_dj a j a by_).mpr (Or.inl ⟨rfl, hjy⟩)) h hby)
  have hbm : b ∈ (univ.erase bx).erase by_ :=
    mem_erase.mpr ⟨hby_ne, mem_erase.mpr ⟨hbx_ne, mem_univ b⟩⟩
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle_all).mp (hsum_rhs.trans hsum_lhs.symm)
  have hres : lhs b = rhs b := (heq_all b hbm).symm; dsimp only [lhs, rhs] at hres
  convert hres
/-! ### Part 2f: Asymmetric edges for `m = 1, 2`, dodecahedral cubes, and the sharp
`5, 5, 1, 0` corona threshold around a regular 600-cell -/
private lemma anpau {m : ℕ} {U : Set R4} [DecidablePred (· ∈ U)]
    (hU : U24 m U) {x y : R4}
    (hx : D6 x) (hy : D6 y)
    (hxy : eD x y = phi / 2) (hyU : y ∉ U) :
    (x ∉ U →
      (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ U).card =
      m + (if pSt y x ∈ U then 1 else 0) + (if pSt x y ∈ U then 1 else 0)) ∧
    (x ∈ U →
      (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ U).card =
      (m - 1) + (if pSt y x ∈ U then 1 else 0) + (if pSt x y ∈ U then 1 else 0)) := by
  classical
  rcases hU with ⟨C, hC, hd, rfl⟩
  have sum_over : ∀ S : Finset (Fin m), (∀ i ∈ S, x ∉ C i ∧ y ∉ C i) →
      (∀ i : Fin m, i ∉ S → ∀ w, eD x w = phi / 2 → w ∉ C i) →
      (∀ i : Fin m, i ∉ S → pSt y x ∉ C i ∧ pSt x y ∉ C i) →
      (f2I.filter fun w => eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ ⋃ i, C i).card =
      S.card + (if pSt y x ∈ ⋃ i, C i then 1 else 0) + (if pSt x y ∈ ⋃ i, C i then 1 else 0) := by
    intro S hnot hzero hstep
    have hlhs : (f2I.filter fun w =>
        eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ ⋃ i, C i).card =
        ∑ i ∈ S, (f2I.filter fun w =>
          eD x w = phi / 2 ∧ eD y w = phi / 2 ∧ w ∈ C i).card := by
      rw [← card_biUnion]
      · congr 1; ext w
        simp only [mem_filter, Set.mem_iUnion, mem_biUnion]
        refine ⟨fun ⟨hw, d1, d2, i, hi⟩ => ⟨i, by
            by_contra hni; exact hzero i hni w d1 hi, hw, d1, d2, hi⟩,
          fun ⟨i, _, hw, d1, d2, hi⟩ => ⟨hw, d1, d2, i, hi⟩⟩
      · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun w m1 m2 => ?_
        exact Set.disjoint_left.mp (hd i j hij) (mem_filter.mp m1).2.2.2 (mem_filter.mp m2).2.2.2
    have hind : ∀ z : R4, (∀ i, i ∉ S → z ∉ C i) →
        ∑ i ∈ S, (if z ∈ C i then (1 : ℕ) else 0) = if z ∈ ⋃ i, C i then 1 else 0 := by
      intro z hz
      by_cases h : z ∈ ⋃ i, C i
      · rw [if_pos h]
        rcases Set.mem_iUnion.mp h with ⟨i₀, hi₀⟩
        have hmem : i₀ ∈ S := by by_contra hn; exact hz i₀ hn hi₀
        rw [sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hij; rw [if_neg fun hi => Set.disjoint_left.mp (hd i i₀ hij) hi hi₀]
        · intro hn; exact (hn hmem).elim
      · rw [if_neg h]; refine sum_eq_zero fun i _ => if_neg fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
    rw [hlhs, sum_congr rfl fun i hi => ap_c (hC i) hx hy hxy (hnot i hi).1 (hnot i hi).2]
    simp only [sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hind (pSt y x) fun i hi => (hstep i hi).1, hind (pSt x y) fun i hi => (hstep i hi).2]
  refine ⟨fun hxU => ?_, fun hxU => ?_⟩
  · simpa using sum_over univ
      (fun i _ => ⟨fun h => hxU (Set.mem_iUnion.mpr ⟨i, h⟩),
        fun h => hyU (Set.mem_iUnion.mpr ⟨i, h⟩)⟩)
      (fun i hi => (hi (mem_univ i)).elim)
      (fun i hi => (hi (mem_univ i)).elim)
  · rcases Set.mem_iUnion.mp hxU with ⟨i₀, hxi₀⟩
    have hm1 : (univ.erase i₀).card = m - 1 := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have r1 := pSt_d (d6_u hy) (d6_u hx) (by rwa [eD_c])
    have r2 := pSt_d (d6_u hx) (d6_u hy) hxy; rw [← hm1]
    exact sum_over (univ.erase i₀)
      (fun i hi => ⟨fun h => Set.disjoint_left.mp (hd i i₀ (mem_erase.mp hi).1) h hxi₀,
        fun h => hyU (Set.mem_iUnion.mpr ⟨i, h⟩)⟩)
      (fun i hi w dxw hwi => by
        have : i = i₀ := by by_contra hne; exact hi (mem_erase.mpr ⟨hne, mem_univ i⟩)
        subst this; exact (i24_nd (hC i) hxi₀ hwi).1 dxw)
      (fun i hi => by
        have : i = i₀ := by by_contra hne; exact hi (mem_erase.mpr ⟨hne, mem_univ i⟩)
        subst this
        exact ⟨fun h => (i24_nd (hC i) hxi₀ h).1 r1.1, fun h => (i24_nd (hC i) hxi₀ h).2.1 r2.2.1⟩)
private lemma ex_ae {m : ℕ} (hm : m = 1 ∨ m = 2) {U : Set R4}
    (hU : U24 m U) :
    ∃ u v, D6 u ∧ D6 v ∧ u ∉ U ∧ v ∉ U ∧ eD u v = phi / 2 ∧ pSt v u ∈ U ∧ pSt u v ∉ U := by
  classical
  rcases hm with rfl | rfl
  · rcases hU with ⟨C, hC, _, rfl⟩
    have hU1 : (⋃ i : Fin 1, C i) = C 0 := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by fin_cases i; exact hi, fun h => ⟨0, h⟩⟩
    rw [hU1]
    obtain ⟨u, hu2, huC⟩ : ∃ u, D6 u ∧ u ∉ C 0 := by
      obtain ⟨a, b, hab⟩ := (i24_e (C 0)).mp (hC 0)
      refine ⟨qM (g5P (a + 1)) (g5P b), d6_m (g5P_6 _) (g5P_6 _), fun hm => ?_⟩
      rw [hab] at hm
      exact Set.disjoint_left.mp
        ((c24_dj (a + 1) b a b).mpr (Or.inr ⟨by simp, rfl⟩))
        ⟨qU, d24_1, by rw [qM_1r]⟩ hm
    obtain ⟨hc3, _⟩ := (ico_f hu2).2.2.2 (C 0) (hC 0) huC
    obtain ⟨r, hrm⟩ := card_pos.mp
      (show 0 < (f2I.filter fun w => eD u w = phi / 2 ∧ w ∈ C 0).card by omega)
    rcases mem_filter.mp hrm with ⟨hr2, dur, hrC⟩; have hr6 := (m_f2I r).mp hr2; set v := pSt r u
    have hv6 : D6 v := pSt_6 hr6 hu2 (by rwa [eD_c])
    have hdr := pSt_d (d6_u hr6) (d6_u hu2) (by rwa [eD_c])
    have hvu : pSt v u = r := by
      funext k; dsimp only [v, pSt]; ring
    have hvC : v ∉ C 0 := fun h => (i24_nd (hC 0) hrC h).2.1 hdr.2.1
    have hspC : pSt u v ∉ C 0 := fun h =>
      (i24_nd (hC 0) hrC h).2.2.1
        (by rw [← hvu]; exact (pSt_d (d6_u hu2) (d6_u hv6) hdr.1).2.2)
    exact ⟨u, v, hu2, hv6, huC, hvC, hdr.1, hvu ▸ hrC, hspC⟩
  · rcases hU with ⟨C, hC, hd, rfl⟩
    let ok (V : Set R4) : Prop := ∃ u v, D6 u ∧ D6 v ∧ u ∉ V ∧ v ∉ V ∧
      eD u v = phi / 2 ∧ pSt v u ∈ V ∧ pSt u v ∉ V
    have hU2 : (⋃ i : Fin 2, C i) = C 0 ∪ C 1 := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨i, hi⟩ => by fin_cases i; exacts [Or.inl hi, Or.inr hi],
        fun h => h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
    change ok _; rw [hU2]
    have hmp : ∀ {V W : Set R4} (F : R4 → R4), (∀ x, D6 x → D6 (F x)) →
        (∀ x y, eD (F x) (F y) = eD x y) → (∀ x y, F (pSt x y) = pSt (F x) (F y)) →
        (∀ x, F x ∈ W ↔ x ∈ V) → ok V → ok W :=
      fun F h6 hde hp hm ⟨u, v, hu, hv, nu, nv, duv, hi, ho⟩ =>
        ⟨F u, F v, h6 u hu, h6 v hv, mt (hm u).mp nu, mt (hm v).mp nv,
         (hde u v).trans duv, by rw [← hp]; exact (hm _).mpr hi,
         fun h => ho ((hm _).mp (by rwa [hp]))⟩
    have h0d : ∀ d : Fin 5, d ≠ 0 → ok (c24 0 0 ∪ c24 0 d) := fun d hd => by
      have hp := ph_sq; have hi := ip_eq
      have nm : ∀ {w : R4} (t : R4) (c : Fin 5), D24 t → c ≠ 0 → c ≠ d →
          w = qM t (g5P c) → w ∉ c24 0 0 ∪ c24 0 d := fun {w} t c ht c0 cd hw m => by
        have wc : w ∈ c24 0 c := ⟨t, ht, by rw [hw, g50, qM_1l]⟩
        exact m.elim (Set.disjoint_left.mp ((c24_dj 0 c 0 0).mpr (Or.inl ⟨rfl, c0⟩)) wc)
          (Set.disjoint_left.mp ((c24_dj 0 c 0 d).mpr (Or.inl ⟨rfl, cd⟩)) wc)
      have mk : ∀ (k : Fin 5) (t t₁ t₂ t₃ : R4) (c₁ c₂ c₃ : Fin 5),
          (k = 2 ∨ k = 3) → D24 t → D24 t₁ → D24 t₂ → D24 t₃ →
          c₁ ≠ 0 → c₁ ≠ d → c₂ ≠ 0 → c₂ ≠ d → c₃ ≠ 0 → c₃ ≠ d →
          qM (qM t (fun i => -g5P k i)) (qK t) = qM t₁ (g5P c₁) →
          qM (qM t (g5P (2 * k))) (qK t) = qM t₂ (g5P c₂) →
          qM (qM t (fun i => -g5P (3 * k) i)) (qK t) = qM t₃ (g5P c₃) →
          ok (c24 0 0 ∪ c24 0 d) := by
        intro k t t₁ t₂ t₃ c₁ c₂ c₃ hk ht h1 h2 h3 n10 n1d n20 n2d n30 n3d e1 e2 e3
        let cj (x : R4) : R4 := qM (qM t x) (qK t)
        let u0 : R4 := fun i => -g5P k i; let v0 := g5P (2 * k); have ut := ditwu ht
        have hcp : ∀ x y, pSt (cj x) (cj y) = cj (pSt x y) := fun x y => by
          funext i; fin_cases i <;> (dsimp [cj, pSt, qM]; ring)
        have hdk : eD u0 v0 = phi / 2 ∧ pSt v0 u0 = qU ∧ pSt u0 v0 = fun i => -g5P (3 * k) i := by
          rcases hk with rfl | rfl <;> refine ⟨by dsimp [eD, euclidDot, u0, v0, g5P, g5]; nlinarith,
            by funext i; fin_cases i <;> (dsimp [pSt, u0, v0, g5P, g5, qU]; nlinarith),
            by funext i; fin_cases i <;> (dsimp [pSt, u0, v0, g5P, g5]; nlinarith)⟩
        exact ⟨cj u0, cj v0, d6_m (d6_m (Or.inl ht) (by
            simpa [qM_nl, qM_1l] using d6_m (Or.inl (d24_n d24_1)) (g5P_6 k))) (Or.inl (d24_cj ht)),
          d6_m (d6_m (Or.inl ht) (g5P_6 _)) (Or.inl (d24_cj ht)),
          nm t₁ c₁ h1 n10 n1d e1, nm t₂ c₂ h2 n20 n2d e2,
          by dsimp [cj]; rw [eD_qr (by rwa [eD_qc]), eD_ql ut, hdk.1],
          Or.inl ⟨qU, d24_1, by rw [hcp, hdk.2.1]; dsimp [cj]; rw [qM_1r, qMqC ut, g50, qM_1l,
            qM_1r]⟩,
          by rw [hcp, hdk.2.2]; exact nm t₃ c₃ h3 n30 n3d e3⟩
      let e1 : R4 := fun | 1 => 1 | _ => 0
      have he1 : D24 e1 := Or.inl ⟨1, by norm_num [e1],
        fun j hj => by fin_cases j <;> simp_all [e1]⟩
      let nU : R4 := fun i => -qU i; have dnU := d24_n d24_1
      let mh (a b c r : ℝ) : R4 := fun | 0 => a | 1 => b | 2 => c | 3 => r
      have hh : ∀ a b c r : ℝ, |a| = 1/2 ∧ |b| = 1/2 ∧ |c| = 1/2 ∧ |r| = 1/2 →
          D24 (mh a b c r) := fun _ _ _ _ ⟨h0, h1, h2,
            h3⟩ => Or.inr fun i => by fin_cases i <;> assumption
      fin_cases d
      · exact (hd rfl).elim
      · exact mk 3 e1 (mh (1/2) (1/2) (1/2) (1/2)) (mh (-1/2) (-1/2) (1/2) (-1/2))
          (mh (1/2) (-1/2) (1/2) (1/2)) 4 2 3 (Or.inr rfl) he1
          (hh _ _ _ _ (by norm_num))
          (hh _ _ _ _ (by norm_num))
          (hh _ _ _ _ (by norm_num))
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by funext i; fin_cases i <;> (dsimp [qM, qK, e1, mh, g5P, g5]; simp only [hi]; ring))
          (by funext i; fin_cases i <;> (dsimp [qM, qK, e1, mh, g5P, g5]; simp only [hi]; ring))
          (by funext i; fin_cases i <;> (dsimp [qM, qK, e1, mh, g5P, g5]; simp only [hi]; ring))
      · exact mk 3 qU nU qU nU 3 1 4 (Or.inr rfl) d24_1 dnU d24_1 dnU
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by funext i; fin_cases i <;> simp [qM, qK, qU, nU])
          (by funext i; fin_cases i <;> simp [qM, qK, qU])
          (by funext i; fin_cases i <;> simp [qM, qK, qU, nU])
      · exact mk 2 qU nU qU nU 2 4 1 (Or.inl rfl) d24_1 dnU d24_1 dnU
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by funext i; fin_cases i <;> simp [qM, qK, qU, nU])
          (by funext i; fin_cases i <;> simp [qM, qK, qU])
          (by funext i; fin_cases i <;> simp [qM, qK, qU, nU])
      · exact mk 2 e1 (mh (1/2) (-1/2) (-1/2) (1/2)) (mh (-1/2) (1/2) (-1/2) (-1/2))
          (mh (1/2) (1/2) (-1/2) (1/2)) 1 3 2 (Or.inl rfl) he1
          (hh _ _ _ _ (by norm_num))
          (hh _ _ _ _ (by norm_num))
          (hh _ _ _ _ (by norm_num))
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by funext i; fin_cases i <;> (dsimp [qM, qK, e1, mh, g5P, g5]; simp only [hi]; ring))
          (by funext i; fin_cases i <;> (dsimp [qM, qK, e1, mh, g5P, g5]; simp only [hi]; ring))
          (by funext i; fin_cases i <;> (dsimp [qM, qK, e1, mh, g5P, g5]; simp only [hi]; ring))
    have hrow : ∀ a b₀ b₁ : Fin 5, b₀ ≠ b₁ → ok (c24 a b₀ ∪ c24 a b₁) := fun a b₀ b₁ hb => by
      let F (x : R4) : R4 := qM (qM (g5P a) x) (g5P b₀)
      have mc : ∀ d x, F x ∈ c24 a (d + b₀) ↔ x ∈ c24 0 d := fun d x =>
        ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, by
          have := congrArg (fun z => qM (qK (g5P a)) (qM z (g5P (-b₀)))) e
          simpa only [F, qM_a (qM (g5P a) _), g5P_a, add_neg_cancel, show d + b₀ + -b₀ = d by abel,
            g50, qM_1r, ← qM_a (qK (g5P a)), qCqM (g5P_u a), qM_1l] using this⟩,
         fun ⟨t, ht, e⟩ => ⟨t, ht, by simp only [F, e, g50, qM_1l, qM_a, g5P_a]⟩⟩
      exact hmp F (fun x hx => d6_m (d6_m (g5P_6 a) hx) (g5P_6 b₀))
        (fun x y => by dsimp [F]; rw [eD_qr (g5P_u b₀), eD_ql (g5P_u a)])
        (fun x y => by funext i; fin_cases i <;> (dsimp [F, pSt, qM]; ring))
        (fun x => or_congr (by simpa using mc 0 x) (by simpa using mc (b₁ - b₀) x))
        (h0d (b₁ - b₀) (sub_ne_zero.mpr hb.symm))
    obtain ⟨a₀, b₀, e0⟩ := (i24_e (C 0)).mp (hC 0)
    obtain ⟨a₁, b₁, e1⟩ := (i24_e (C 1)).mp (hC 1)
    rw [e0, e1]
    rcases (c24_dj a₀ b₀ a₁ b₁).mp (e0 ▸ e1 ▸ hd 0 1 (by simp)) with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · exact hrow a₀ b₀ b₁ hb
    · have mc : ∀ a x, qK x ∈ c24 a b₀ ↔ x ∈ c24 (-b₀) (-a) := fun a x =>
        ⟨fun ⟨t, ht, e⟩ => ⟨qK t, d24_cj ht, by
          have := congrArg qK e; rwa [qC_i, qC_m, qC_m, qCg5, qCg5, ← qM_a] at this⟩,
         fun ⟨t, ht, e⟩ => ⟨qK t, d24_cj ht, by
          rw [e, qC_m, qC_m, qCg5, qCg5, neg_neg, neg_neg, ← qM_a]⟩⟩
      exact hmp qK (fun _ => d6_cj) eD_qc
        (fun x y => by funext i; fin_cases i <;> dsimp [qK, pSt] <;> ring)
        (fun x => or_congr (mc a₀ x) (mc a₁ x)) (hrow (-b₀) (-a₀) (-a₁) fun e => ha (neg_inj.mp e))
/-! ### Part 2g: Vertex-star duality and the sharp `5, 5, 1, 0` corona threshold on `{3,3,5}` -/
private lemma teoft {v w₁ w₂ w₃ : R4}
    (hv : D6 v) (h1 : D6 w₁)
    (h2 : D6 w₂) (h3 : D6 w₃)
    (d01 : eD v w₁ = phi / 2) (d02 : eD v w₂ = phi / 2)
    (d03 : eD v w₃ = phi / 2) (d12 : eD w₁ w₂ = phi / 2)
    (d13 : eD w₁ w₃ = phi / 2) (d23 : eD w₂ w₃ = phi / 2) :
    let d : R4 := fun k => iq * (w₁ k + w₂ k + w₃ k) - v k
    D6 d ∧ eD v d = 1 / 2 ∧ eD w₁ d = phi / 2 ∧ eD w₂ d = phi / 2 ∧ eD w₃ d = phi / 2 := by
  intro d; have hp := ph_sq; have hi := ip_eq; have hpi := ph_ip
  obtain ⟨Φ, Ψ, ha, e0, e1, e2, e3⟩ := teau hv h1 h2 h3 d01 d02 d03 d12 d13 d23
  let d₀ : R4 := fun k => iq * (g10 k + p52 0 k + p52 1 k) - qU k
  have hd_eq : d = Φ d₀ := by
    have : d = iq • (w₁ + w₂ + w₃) + (-1 : ℝ) • v := by
      funext k; dsimp [d]; ring
    rw [this, ← e0, ← e1, ← e2, ← e3, ← ha.2.2.2.2.2.1, ← ha.2.2.2.2.2.1,
      ← ha.2.2.2.2.2.2, ← ha.2.2.2.2.2.2, ← ha.2.2.2.2.2.1]
    congr 1; funext k; dsimp [d₀]; ring
  have hd₀_val : d₀ = fun | 0 => 1 / 2 | 1 => 0 | 2 => phi / 2 | 3 => iq / 2 := by
    funext k; fin_cases k <;> (dsimp [d₀, g10, p52, iC, qU]; nlinarith)
  have hd₀_600 : D6 d₀ := Or.inr <| sn_mk 8
    (by rw [hd₀_val]; dsimp [ep12]; exact abs_of_nonneg (by linarith [ph_p]))
    (by rw [hd₀_val]; dsimp [ep12]; exact abs_of_nonneg (by linarith [ip_p]))
    (by rw [hd₀_val]; dsimp [ep12]; norm_num)
    (by rw [hd₀_val]; dsimp [ep12])
  refine ⟨hd_eq ▸ ha.2.2.1 _ hd₀_600, ?_, ?_, ?_, ?_⟩
  · rw [hd_eq, ← e0, ha.2.2.2.2.1, hd₀_val]; dsimp [eD, euclidDot, qU]; ring
  · rw [hd_eq, ← e1, ha.2.2.2.2.1, hd₀_val]; dsimp [eD, euclidDot, g10]; nlinarith
  · rw [hd_eq, ← e2, ha.2.2.2.2.1, hd₀_val]; dsimp [eD, euclidDot, p52, iC]; nlinarith
  · rw [hd_eq, ← e3, ha.2.2.2.2.1, hd₀_val]; dsimp [eD, euclidDot, p52, iC]; nlinarith
private lemma aute {Φ Ψ : R4 → R4} (ha : Is Φ Ψ)
    {K : Finset R4} (hK : IsTet600 K) : IsTet600 (K.image Φ) := by
  classical
  have hinj : Injective Φ := Function.LeftInverse.injective ha.1
  refine ⟨by rw [card_image_of_injective K hinj]; exact hK.1,
    fun _ hu => by rcases mem_image.mp hu with ⟨x, hx, rfl⟩; exact ha.2.2.1 x (hK.2.1 x hx),
    fun _ hu _ hv hne => ?_⟩
  rcases mem_image.mp hu with ⟨x, hx, rfl⟩; rcases mem_image.mp hv with ⟨y, hy, rfl⟩
  exact (ha.2.2.2.2.1 x y).trans (hK.2.2 x hx y hy fun h => hne (h ▸ rfl))
private lemma aute1 {Φ Ψ : R4 → R4} (ha : Is Φ Ψ)
    (v : R4) (K : Finset R4) :
    tetDual (Φ v) (K.image Φ) = Φ (tetDual v K) := by
  classical
  have hinj : Injective Φ := Function.LeftInverse.injective ha.1
  have hsum : ∀ s : Finset R4, Φ (∑ w ∈ s, w) = ∑ w ∈ s, Φ w := fun s => by
    induction s using Finset.induction_on with
    | empty => have := ha.2.2.2.2.2.2 0 0; simpa using this
    | @insert a s hna ih => rw [sum_insert hna, ha.2.2.2.2.2.1, ih, sum_insert hna]
  have heq : tetDual v K = ((sqrt 5 - 1) / 2) • (∑ w ∈ K.erase v, w) + (-1 : ℝ) • v := by
    funext k; simp [tetDual, Finset.sum_apply]; ring
  have hsum2 : ∑ x ∈ (K.image Φ).erase (Φ v), x = ∑ x ∈ K.erase v, Φ x := by
    rw [← Finset.image_erase hinj K v, Finset.sum_image fun a _ b _ h => hinj h]
  rw [heq, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2, ha.2.2.2.2.2.2, hsum, ← hsum2]
  funext k; simp [tetDual, Finset.sum_apply]; ring
private lemma tefo {a b c d : R4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    tetDual a ({a, b, c, d} : Finset R4) = fun k => iq * (b k + c k + d k) - a k := by
  classical
  have her : ({a, b, c, d} : Finset R4).erase a = {b, c, d} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => h.resolve_left hx,
      fun h => ⟨by rintro rfl; rcases h with rfl | rfl | rfl <;> contradiction, Or.inr h⟩⟩
  funext k; dsimp only [tetDual, iq]
  rw [her, sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]),
    sum_singleton]; simp [add_assoc]
private lemma eusus {a b : R4}
    (h : eD (fun k => a k - b k) (fun k => a k - b k) = 0) : a = b := by
  have h0 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 = 0 := by
    dsimp only [eD, euclidDot] at h; linarith
  funext k; have s0 := sq_nonneg (a 0 - b 0); have s1 := sq_nonneg (a 1 - b 1)
  have s2 := sq_nonneg (a 2 - b 2); have s3 := sq_nonneg (a 3 - b 3)
  have z : ∀ t : ℝ, t ^ 2 ≤ 0 → t = 0 := fun t ht => by nlinarith [sq_nonneg t]
  have z0 := sub_eq_zero.mp (z (a 0 - b 0) (by linarith))
  have z1 := sub_eq_zero.mp (z (a 1 - b 1) (by linarith))
  have z2 := sub_eq_zero.mp (z (a 2 - b 2) (by linarith))
  have z3 := sub_eq_zero.mp (z (a 3 - b 3) (by linarith))
  fin_cases k <;> assumption
private lemma ipadm {u₁ u₂ : R4}
    (h1 : D6 u₁) (h2 : D6 u₂)
    (hd : eD u₁ u₂ = iq / 2) :
    D6 (fun k => iq * (u₁ k + u₂ k)) := by
  have hp := ph_sq; have hi := ip_eq; have hs5 := s5_bd; let v := qM (qK u₁) u₂
  have hv6 : D6 v := d6_m (d6_cj h1) h2
  have hv0 : v 0 = iq / 2 := by
    have : eD qU v = iq / 2 := by
      dsimp only [v]; rwa [← qCqM (d6_u h1), eD_ql ((eD_qc u₁ u₁).trans (d6_u h1))]
    dsimp [eD, euclidDot, qU] at this; linarith
  have heq : (fun k => iq * (u₁ k + u₂ k)) = qM u₁ (fun k => iq * (qU k + v k)) := by
    have hu2 : u₂ = qM u₁ v := by
      dsimp only [v]; rw [← qM_a, qMqC (d6_u h1), qM_1l]
    rw [hu2]; funext k; fin_cases k <;> (dsimp [qM, qU]; ring)
  rw [heq]; refine d6_m h1 (Or.inr ?_)
  have hsn : D96 v := hv6.resolve_left fun h24 => by
    rcases h24 with ⟨i, hi', hj⟩ | hall
    · by_cases e : (0 : Fin 4) = i
      · rw [← e, hv0, abs_of_nonneg (by linarith [ip_p])] at hi'; dsimp [iq] at hi'; linarith
      · rw [hj 0 e] at hv0; dsimp [iq] at hv0; linarith
    · have := hall 0; rw [hv0, abs_of_nonneg (by linarith [ip_p])] at this
      dsimp [iq] at this; linarith
  rcases hsn with ⟨σ, hσ, s0, s1, s2, s3⟩
  have hσ1 : σ 1 = 0 := by
    obtain ⟨r, hr⟩ := σ.surjective 0
    fin_cases r
    · change σ 0 = 0 at hr
      rw [hr, hv0, abs_of_nonneg (by linarith [ip_p])] at s0; dsimp [iq] at s0; linarith
    · exact hr
    · change σ 2 = 0 at hr
      rw [hr, hv0, abs_of_nonneg (by linarith [ip_p])] at s2; dsimp [iq] at s2; linarith
    · change σ 3 = 0 at hr; rw [hr, hv0] at s3; dsimp [iq] at s3; linarith
  let τ : Perm (Fin 4) := σ * (Equiv.swap 0 1 * Equiv.swap 1 2)
  have hτ : Perm.sign τ = 1 := by simp [τ, hσ, Perm.sign_mul]
  have ne0 : ∀ r : Fin 4, r ≠ 1 → qU (σ r) = 0 := fun r hr => by
    have hne : σ r ≠ 0 := fun e => hr (σ.injective (e.trans hσ1.symm))
    have hq : ∀ k : Fin 4, k ≠ 0 → qU k = 0 := fun k hk => by fin_cases k <;> simp_all [qU]
    exact hq _ hne
  refine ⟨τ, hτ, ?_, ?_, ?_, ?_⟩
  · change |iq * (qU (σ 1) + v (σ 1))| = (1 + sqrt 5) / 4
    rw [hσ1, show qU 0 = 1 from rfl, hv0,
      show iq * (1 + iq / 2) = phi / 2 by rw [hi]; nlinarith [hp],
      abs_of_nonneg (by linarith [ph_p])]; dsimp [phi]; ring
  · change |iq * (qU (σ 2) + v (σ 2))| = (sqrt 5 - 1) / 4
    rw [ne0 2 (by simp), zero_add, abs_mul, abs_of_nonneg (by linarith [ip_p]), s2]
    dsimp [iq]; ring
  · change |iq * (qU (σ 0) + v (σ 0))| = 1 / 2
    rw [ne0 0 (by simp), zero_add, abs_mul, abs_of_nonneg (by linarith [ip_p]), s0,
      show (1 + sqrt 5) / 4 = phi / 2 by dsimp [phi]; ring, hi]; nlinarith [hp]
  · change iq * (qU (σ 3) + v (σ 3)) = 0
    rw [ne0 3 (by simp), s3]; ring

/-! ### Part 3: Full hyperbolic 4-space metric nonexistence of any 5-cell-600-cell honeycomb -/
private lemma fc_ei {s : ℝ} {P : Finset R5}
    (hP : F5 s P) {x y : R5} (hx : x ∈ P) (hy : y ∈ P) :
    pE P x y ↔ x ≠ y := by
  classical
  refine ⟨fun h => h.2.2.1, fun hxy => ⟨hx, hy, hxy, ?_⟩⟩
  obtain ⟨hs, hcard, hH4, hdist⟩ := hP; set c : ℝ := cosh s
  have hc : 1 < c := one_lt_cosh.mpr (ne_of_gt hs)
  have hinner : ∀ u ∈ P, ∀ v ∈ P, mI u v = if u = v then -1 else -c := by
    intro u hu v hv
    by_cases e : u = v
    · rw [if_pos e, e, mE ((hH4 hv)).1]
    · rw [if_neg e]
      have := (hyeqi (hH4 hu) (hH4 hv) (le_of_lt hs)).mp (hdist u hu v hv e); linarith
  let Q : Finset R5 := (P.erase x).erase y
  have hQc : Q.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hcard]
  let β : ℝ := 3 * c / (c + 1); let n₀ : R5 := (∑ z ∈ Q, z) + (-β) • (x + y)
  have hval : ∀ w ∈ P, mI n₀ w =
      if w = x ∨ w = y then 0 else (4 * c + 1) * (c - 1) / (c + 1) := by
    intro w hw
    have hexp : mI n₀ w = (∑ z ∈ Q, mI z w) -
        β * (mI x w + mI y w) := by
      dsimp only [n₀]; rw [mI_al, mI_sl, mI_al, mI_c _ w, mI_sr, sum_congr rfl fun z _ => mI_c w z]
      ring
    rw [hexp]; have hcd : c + 1 ≠ 0 := by linarith
    by_cases hxyw : w = x ∨ w = y
    · rw [if_pos hxyw]
      have hnotQ : ∀ z ∈ Q, z ≠ w := fun z hz e => by
        rcases mem_erase.mp hz with ⟨zy, hzx⟩; rcases hxyw with rfl | rfl
        · exact (mem_erase.mp hzx).1 e
        · exact zy e
      have hsumQ : ∑ z ∈ Q, mI z w = -3 * c := by
        rw [sum_congr rfl fun z hz => by
          rw [hinner z (mem_of_mem_erase (mem_of_mem_erase hz)) w hw,
            if_neg (hnotQ z hz)], Finset.sum_const, hQc, nsmul_eq_mul]; ring
      rw [hsumQ]; rcases hxyw with ew | ew
      · rw [ew, hinner x hx x hx, if_pos rfl, hinner y hy x hx, if_neg hxy.symm]
        dsimp [β]; field_simp [hcd]; ring
      · rw [ew, hinner x hx y hy, if_neg hxy, hinner y hy y hy, if_pos rfl]
        dsimp [β]; field_simp [hcd]; ring
    · rw [if_neg hxyw]
      have hwQ : w ∈ Q := mem_erase.mpr
        ⟨fun e => hxyw (Or.inr e), mem_erase.mpr ⟨fun e => hxyw (Or.inl e), hw⟩⟩
      have hsumQ : ∑ z ∈ Q, mI z w = -1 - 2 * c := by
        rw [← Finset.add_sum_erase _ _ hwQ, hinner w hw w hw, if_pos rfl,
          sum_congr rfl fun z hz => by
            rw [hinner z (mem_of_mem_erase (mem_of_mem_erase
              (mem_of_mem_erase hz))) w hw, if_neg (mem_erase.mp hz).1],
          Finset.sum_const, card_erase_of_mem hwQ, hQc, nsmul_eq_mul]; ring
      rw [hsumQ, hinner x hx w hw, if_neg fun e => hxyw (Or.inl e.symm),
        hinner y hy w hw, if_neg fun e => hxyw (Or.inr e.symm)]
      dsimp [β]; field_simp [hcd]; ring
  set δ : ℝ := (4 * c + 1) * (c - 1) / (c + 1)
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hn0 : mI n₀ n₀ = 3 * δ := by
    have : mI n₀ n₀ = (∑ z ∈ Q, mI n₀ z) -
        β * (mI n₀ x + mI n₀ y) := by
      conv_rhs => rw [← mI_sr]
      dsimp only [n₀]; rw [mI_c n₀, mI_al, mI_sl, mI_al, mI_c (∑ z ∈ Q, z), mI_c x, mI_c y]; ring
    rw [this, hval x hx, if_pos (Or.inl rfl), hval y hy, if_pos (Or.inr rfl),
      sum_congr rfl fun z hz => by
        rcases mem_erase.mp hz with ⟨zy, hzx⟩; rcases mem_erase.mp hzx with ⟨zx, zP⟩
        rw [hval z zP, if_neg fun h => h.elim zx zy],
      Finset.sum_const, hQc, nsmul_eq_mul]; ring
  have hsq : 0 < sqrt (3 * δ) := sqrt_pos.mpr (by linarith)
  refine ⟨(1 / sqrt (3 * δ)) • n₀, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [mI_]; rw [mI_sl, mI_c, mI_sl, mI_c, hn0, one_div, ← mul_assoc, ← sq]
    field_simp [hsq.ne']; rw [sq_sqrt (by linarith)]
  · simp only [mI_]; rw [mI_sl, hval w hw]
    split_ifs <;> positivity
  · have hnz : 1 / sqrt (3 * δ) ≠ 0 := one_div_ne_zero hsq.ne'
    simp only [mI_]; rw [mI_sl, mul_eq_zero, hval w hw]
    by_cases hw' : w = x ∨ w = y
    · rw [if_pos hw']; exact ⟨fun _ => Or.inr rfl, fun _ => hw'⟩
    · rw [if_neg hw']; exact ⟨fun h => (hw' h).elim, fun h => absurd (h.resolve_left hnz) hδ.ne'⟩
private lemma ceofs {c : R4} (hcu : eD c c = 1)
    {S12 : Finset R4} (hS12c : S12.card = 12)
    (hS12m : ∀ u ∈ S12, D96 u ∧ eD c u = phi / 2)
    {u₁ u₂ : R4} (m1 : u₁ ∈ S12) (m2 : u₂ ∈ S12)
    (du12 : eD u₁ u₂ = iq / 2) : D24 c := by
  have hc_eq : c = fun k => iq * (u₁ k + u₂ k) := by
    apply eusus; have uu1 := disnu (hS12m u₁ m1).1; have uu2 := disnu (hS12m u₂ m2).1
    have dc1 := (hS12m u₁ m1).2; have dc2 := (hS12m u₂ m2).2
    have hid : eD (fun k => c k - iq * (u₁ k + u₂ k))
        (fun k => c k - iq * (u₁ k + u₂ k)) =
        eD c c + iq ^ 2 * (eD u₁ u₁ + eD u₂ u₂ +
        2 * eD u₁ u₂) - 2 * iq * (eD c u₁ + eD c u₂) := by
      dsimp only [eD, euclidDot]; ring
    rw [hid, hcu, uu1, uu2, du12, dc1, dc2, ip_eq,
      show 1 + (phi - 1) ^ 2 * (1 + 1 + 2 * ((phi - 1) / 2)) -
        2 * (phi - 1) * (phi / 2 + phi / 2) = (phi - 2) * (phi ^ 2 - phi - 1) by ring,
      show phi ^ 2 - phi - 1 = 0 by linarith [ph_sq], mul_zero]
  have hc600 : D6 c := hc_eq ▸ ipadm (Or.inr (hS12m u₁ m1).1) (Or.inr (hS12m u₂ m2).1) du12
  refine hc600.resolve_right fun hcsn => ?_
  classical
  have heq_Ic : S12 = f2I.filter fun u => eD c u = phi / 2 := eq_of_subset_of_card_le
      (fun u hu => mem_filter.mpr ⟨(m_f2I u).mpr (Or.inr (hS12m u hu).1), (hS12m u hu).2⟩)
      (by rw [(ico_f hc600).1, hS12c])
  have hcell0 := (ico_f hc600).2.2.2 (c24 0 0) (c24_in 0 0)
    fun ⟨t, ht, hct⟩ => by
      simp only [show g5P 0 = qU from rfl, qM_1l, qM_1r] at hct; exact twdis (hct ▸ ht) hcsn
  obtain ⟨t, htm⟩ := card_pos.mp
    (show 0 < (f2I.filter fun u => eD c u = phi / 2 ∧ u ∈ c24 0 0).card by
      rw [hcell0.1]; norm_num)
  rcases mem_filter.mp htm with ⟨ht2, dct, t', ht24, htt⟩
  have heq_t : t = t' := by simpa [show g5P 0 = qU from rfl, qM_1l, qM_1r] using htt
  have htS : t ∈ S12 := heq_Ic.symm ▸ mem_filter.mpr ⟨ht2, dct⟩
  exact twdis (heq_t ▸ ht24) (hS12m t htS).1
private lemma spfri {v : R5} {e : Fin 4 → R5}
    (hf : OTF v e) (R : ℝ) (u : R4) (i : Fin 4) :
    mI (e i) (sL v e R u) = sinh R * u i := by
  have hi : ∀ j : Fin 4, mI (e i) (e j) = if j = i then 1 else 0 := fun j => by
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; exact hf.2.2.1 j
    · rw [if_neg h]; exact hf.2.2.2 i j (Ne.symm h)
  have eq1 : mI (e i) (sL v e R u) = cosh R * mI (e i) v +
      sinh R * (u 0 * mI (e i) (e 0) + u 1 * mI (e i) (e 1) +
        u 2 * mI (e i) (e 2) + u 3 * mI (e i) (e 3)) := by
    dsimp only [sL, sphereLift, mI, minkowskiInner]; ring
  rw [eq1, mI_c (e i) v, mE (hf.2.1 i), hi 0, hi 1, hi 2, hi 3]
  fin_cases i <;> simp

private lemma copop {M b0 b1 : ℝ} (hM : 0 < M)
    (hx1 : (13 / 20 : ℝ) * M ≤ b0) (hx2 : b0 ≤ (17 / 20 : ℝ) * M)
    (hy1 : (1 / 2 : ℝ) * M ≤ b1) (hy2 : b1 ≤ b0) (hy3 : b1 ≤ 2 * M - (8 / 5 : ℝ) * b0) :
    0 < 4 * M ^ 2 - 3 * (b0 ^ 2 + b1 ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * b1) ^ 2 +
      ((3 / 5) * b0 - (2 / 5) * b1) ^ 2) := by
  have conc : ∀ a b : ℝ, a ≤ b1 → b1 ≤ b →
      0 < 4 * M ^ 2 - 3 * (b0 ^ 2 + a ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * a) ^ 2 +
        ((3 / 5) * b0 - (2 / 5) * a) ^ 2) →
      0 < 4 * M ^ 2 - 3 * (b0 ^ 2 + b ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * b) ^ 2 +
        ((3 / 5) * b0 - (2 / 5) * b) ^ 2) →
      0 < 4 * M ^ 2 - 3 * (b0 ^ 2 + b1 ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * b1) ^ 2 +
        ((3 / 5) * b0 - (2 / 5) * b1) ^ 2) := fun a b ha hb ga gb => by
    by_cases he : b1 = a
    · rwa [he]
    · have hya : 0 < b1 - a := sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm he))
      have hba : 0 < b - a := by linarith
      set p := 4 * M ^ 2 - 3 * (b0 ^ 2 + a ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * a) ^ 2 +
        ((3 / 5) * b0 - (2 / 5) * a) ^ 2)
      set q := 4 * M ^ 2 - 3 * (b0 ^ 2 + b ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * b) ^ 2 +
        ((3 / 5) * b0 - (2 / 5) * b) ^ 2)
      set r := 4 * M ^ 2 - 3 * (b0 ^ 2 + b1 ^ 2 + (2 * M - (8 / 5) * b0 - (3 / 5) * b1) ^ 2 +
        ((3 / 5) * b0 - (2 / 5) * b1) ^ 2)
      have hid : (b - a) * r = (b - b1) * p + (b1 - a) * q +
          (114 / 25 : ℝ) * (b - a) * (b - b1) * (b1 - a) := by dsimp only [p, q, r]; ring
      have u1 : 0 ≤ (b - b1) * p := mul_nonneg (sub_nonneg.mpr hb) ga.le
      have u2 : 0 < (b1 - a) * q := mul_pos hya gb
      have u3 : 0 ≤ (114 / 25 : ℝ) * (b - a) * (b - b1) * (b1 - a) :=
        mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hb)) hya.le
      exact pos_of_mul_pos_right (by linarith) hba.le
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM; have m1 := mul_nonneg (sub_nonneg.mpr hx1) hM.le
  have m2 := mul_nonneg (sub_nonneg.mpr hx2) hM.le
  have hlo : 0 < 4 * M ^ 2 - 3 * (b0 ^ 2 + ((1 / 2) * M) ^ 2 +
      (2 * M - (8 / 5) * b0 - (3 / 5) * ((1 / 2) * M)) ^ 2 +
      ((3 / 5) * b0 - (2 / 5) * ((1 / 2) * M)) ^ 2) := by
    have q := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2); linarith
  by_cases hm : b0 ≤ (10 / 13 : ℝ) * M
  · refine conc ((1 / 2) * M) b0 hy1 hy2 hlo ?_
    have m3 := mul_nonneg (sub_nonneg.mpr hm) hM.le
    have q := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hm); linarith
  · refine conc ((1 / 2) * M) (2 * M - (8 / 5) * b0) hy1 hy3 hlo ?_
    have hx3 : 0 ≤ b0 - (10 / 13) * M := by linarith
    have m3 := mul_nonneg hx3 hM.le; have q := mul_nonneg hx3 (sub_nonneg.mpr hx2); linarith
private lemma cv_tb {M b0 b1 b2 b3 : ℝ}
    (hMpos : 0 < M) (hb0M : b0 ≤ M) (hb2nn : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (s10 : b1 ≤ b0) (s21 : b2 ≤ b1) (s32 : b3 ≤ b2)
    (h2 : (8 / 5 : ℝ) * b0 + b1 ≤ 2 * M)
    (h3 : (8 / 5 : ℝ) * b0 + (3 / 5 : ℝ) * b1 + b2 ≤ 2 * M)
    (hsum4 : b0 + b1 + b2 + b3 ≤ 2 * M) :
    3 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) < 4 * M ^ 2 := by
  have sqle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := fun hx hxy => by
    rw [sq, sq]; exact mul_le_mul hxy hxy hx (le_trans hx hxy)
  have hb1 : 0 ≤ b1 := le_trans hb2nn s21; have hb0 : 0 ≤ b0 := le_trans hb1 s10
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hMpos
  have q32 := sqle hb3 s32; have q21 := sqle hb2nn s21; have q10 := sqle hb1 s10
  have sqc : ∀ {x : ℝ} (r : ℝ), 0 ≤ x → x ≤ r * M → x ^ 2 ≤ r ^ 2 * M ^ 2 :=
    fun r hx h => by have q := sqle hx h; rwa [mul_pow] at q
  have mbd : ∀ {x : ℝ} (r : ℝ), 0 ≤ x → x ≤ r * M → x ^ 2 ≤ r * (M * x) := fun {x} r hx h => by
    have := mul_nonneg (sub_nonneg.mpr h) hx; linarith [show r * M * x = r * (M * x) by ring]
  by_cases c1 : b0 ≤ (13 / 20 : ℝ) * M
  · have p0 := mbd (13 / 20) hb0 c1
    have p1 := mbd (13 / 20) hb1 (le_trans s10 c1)
    have p2 := mbd (13 / 20) hb2nn (le_trans s21 (le_trans s10 c1))
    have p3 := mbd (13 / 20) hb3 (le_trans s32 (le_trans s21 (le_trans s10 c1)))
    have ms : M * b0 + M * b1 + M * b2 + M * b3 ≤ 2 * M ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsum4 hMpos.le; linarith
    linarith
  · by_cases c2 : (17 / 20 : ℝ) * M ≤ b0
    · by_cases c2a : b1 ≤ (8 / 25 : ℝ) * M
      · have q0 := sqle hb0 hb0M; have q1 := sqc (8 / 25) hb1 c2a
        norm_num at q1; linarith
      · have d0 := mul_nonneg (sub_nonneg.mpr hb0M) (sub_nonneg.mpr c2)
        have m2 := mul_le_mul_of_nonneg_left h2 hMpos.le
        have m3 := mul_le_mul_of_nonneg_left h3 hMpos.le
        have mc2a := mul_le_mul_of_nonneg_left (le_of_not_ge c2a) hMpos.le
        have mb2 := mul_nonneg hMpos.le hb2nn
        by_cases c2b : b1 ≤ (12 / 25 : ℝ) * M
        · have d0' : b0 ^ 2 ≤ (37 / 20 : ℝ) * (M * b0) - (17 / 20 : ℝ) * M ^ 2 := by linarith [d0]
          have d1 := mul_nonneg (sub_nonneg.mpr c2b) (sub_nonneg.mpr (le_of_not_ge c2a))
          have d1' : b1 ^ 2 ≤ (4 / 5 : ℝ) * (M * b1) - (96 / 625 : ℝ) * M ^ 2 := by linarith [d1]
          have p2 := mbd (56 / 125) hb2nn (by linarith)
          have mc2 := mul_le_mul_of_nonneg_left c2 hMpos.le
          have m0 := mul_le_mul_of_nonneg_left hb0M hMpos.le
          have mc2b := mul_le_mul_of_nonneg_left c2b hMpos.le; linarith
        · have d0' : b0 ^ 2 ≤ (37 / 20 : ℝ) * (M * b0) - (17 / 20 : ℝ) * M ^ 2 := by linarith [d0]
          have b1u : b1 ≤ (16 / 25 : ℝ) * M := by linarith
          have d1 := mul_nonneg (sub_nonneg.mpr b1u) (sub_nonneg.mpr (le_of_not_ge c2b))
          have d1' : b1 ^ 2 ≤ (28 / 25 : ℝ) * (M * b1) - (192 / 625 : ℝ) * M ^ 2 := by linarith [d1]
          have p2 := mbd (44 / 125) hb2nn (by linarith)
          have mc2 := mul_le_mul_of_nonneg_left c2 hMpos.le
          have m0 := mul_le_mul_of_nonneg_left hb0M hMpos.le
          have mc2b := mul_le_mul_of_nonneg_left (le_of_not_ge c2b) hMpos.le; linarith
    · by_cases c3 : b1 ≤ (1 / 2 : ℝ) * M
      · have q0 := sqc (17 / 20) hb0 (le_of_not_ge c2); norm_num at q0
        have q1 := sqc (1 / 2) hb1 c3; norm_num at q1
        by_cases c3a : b1 ≤ (2 / 5 : ℝ) * M
        · have p1 := mbd (2 / 5) hb1 c3a
          have p2 := mbd (2 / 5) hb2nn (le_trans s21 c3a)
          have p3 := mbd (2 / 5) hb3 (le_trans s32 (le_trans s21 c3a))
          have ms := mul_le_mul_of_nonneg_left
            (by linarith : b1 + b2 + b3 ≤ (27 / 20 : ℝ) * M) hMpos.le
          linarith
        · by_cases c3b : b0 ≤ (3 / 4 : ℝ) * M
          · have q0' := sqc (3 / 4) hb0 c3b; norm_num at q0'; linarith
          · by_cases c3c : b0 ≤ (4 / 5 : ℝ) * M
            · have q0' := sqc (4 / 5) hb0 c3c; norm_num at q0'
              have p2 := mbd (1 / 2) hb2nn (le_trans s21 c3)
              have p3 := mbd (1 / 2) hb3 (le_trans s32 (le_trans s21 c3))
              have ms := mul_le_mul_of_nonneg_left
                (by linarith : b2 + b3 ≤ (17 / 20 : ℝ) * M) hMpos.le
              linarith
            · have hb2u : b2 ≤ (12 / 25 : ℝ) * M := by linarith
              have p1 := mbd (1 / 2) hb1 c3; have p2 := mbd (12 / 25) hb2nn hb2u
              have p3 := mbd (12 / 25) hb3 (le_trans s32 hb2u)
              have ms := mul_le_mul_of_nonneg_left
                (by linarith : b1 + b2 + b3 ≤ (6 / 5 : ℝ) * M) hMpos.le
              have m1 := mul_le_mul_of_nonneg_left c3 hMpos.le; linarith
      · set ub : ℝ := 2 * M - (8 / 5 : ℝ) * b0 - (3 / 5 : ℝ) * b1
        set sb : ℝ := 2 * M - b0 - b1; have hub2 : b2 ≤ ub := by dsimp only [ub]; linarith
        have hsb : b2 + b3 ≤ sb := by dsimp only [sb]; linarith
        have hs23 : b2 ^ 2 + b3 ^ 2 ≤ ub ^ 2 + (sb - ub) ^ 2 := by
          by_cases h : b3 ≤ sb - ub
          · linarith [sqle hb2nn hub2, sqle hb3 h]
          · have p : 0 ≤ (ub - b2) * (b2 - (sb - ub)) :=
              mul_nonneg (sub_nonneg.mpr hub2) (by linarith)
            have q := sqle hb3 (by linarith : b3 ≤ sb - b2)
            linarith
        have hpos := copop hMpos (le_of_not_ge c1) (le_of_not_ge c2)
          (le_of_not_ge c3) s10 (by linarith)
        have hsu : sb - ub = (3 / 5) * b0 - (2 / 5) * b1 := by dsimp only [sb, ub]; ring
        rw [hsu] at hs23; dsimp only [ub] at hs23; linarith
private lemma sc_cb {m : R4} {M : ℝ} (hM : 0 ≤ M)
    (hm_ne : m ≠ 0) (hle : ∀ w, D6 w → eD m w ≤ M) :
    3 * eD m m < 4 * M ^ 2 := by
  have hs5 := s5_bd
  have heB : ∀ i : Fin 4, |m i| ≤ M := fun i => by
    have hpos : m i ≤ M := by
      have := hle (fun k => if k = i then 1 else 0)
        (Or.inl (Or.inl ⟨i, by simp, fun k hk => by simp [hk]⟩))
      fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, euclidDot,
                         Fin.isValue, Fin.reduceEq, ↓reduceIte] at this ⊢; linarith)
    have hneg : -m i ≤ M := by
      have := hle (fun k => if k = i then -1 else 0)
        (Or.inl (Or.inl ⟨i, by simp, fun k hk => by simp [hk]⟩))
      fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, euclidDot,
                         Fin.isValue, Fin.reduceEq, ↓reduceIte] at this ⊢; linarith)
    exact abs_le.mpr ⟨by linarith, hpos⟩
  have hsum4 : |m 0| + |m 1| + |m 2| + |m 3| ≤ 2 * M := by
    let s : R4 := fun k => if 0 ≤ m k then 1 / 2 else -1 / 2
    have hd := hle s (Or.inl (Or.inr fun k => by dsimp only [s]; split_ifs <;> norm_num))
    have hk : ∀ k : Fin 4, m k * s k = |m k| / 2 := fun k => by
      dsimp only [s]; by_cases h : 0 ≤ m k
      · simp [h, abs_of_nonneg h]; ring
      · simp [h, abs_of_neg (lt_of_not_ge h)]; ring
    dsimp only [eD, euclidDot] at hd; rw [hk 0, hk 1, hk 2, hk 3] at hd; linarith
  have hsn_le : ∀ r : Fin 12,
      phi * |m (ep12 r 0)| + iq * |m (ep12 r 1)| + |m (ep12 r 2)| ≤ 2 * M := by
    intro r; obtain ⟨σ, hσ, he⟩ := eveq r; let sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
    have hsgn_abs : ∀ x : ℝ, |sgn x| = 1 := fun x => by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_mul : ∀ x a : ℝ, x * (sgn x * a) = |x| * a := fun x a => by
      dsimp only [sgn]; by_cases h : 0 ≤ x
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    let w : R4 := fun k =>
      if k = σ 0 then sgn (m k) * (phi / 2)
      else if k = σ 1 then sgn (m k) * (iq / 2)
      else if k = σ 2 then sgn (m k) * (1 / 2) else 0
    have n01 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by simp)
    have n02 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by simp)
    have n12 : σ 2 ≠ σ 1 := fun h => absurd (σ.injective h) (by simp)
    have n03 : σ 3 ≠ σ 0 := fun h => absurd (σ.injective h) (by simp)
    have n13 : σ 3 ≠ σ 1 := fun h => absurd (σ.injective h) (by simp)
    have n23 : σ 3 ≠ σ 2 := fun h => absurd (σ.injective h) (by simp)
    have hw : D6 w := Or.inr ⟨σ, hσ,
      by simp [w, abs_mul, hsgn_abs, abs_of_nonneg (show 0 ≤ phi / 2 by linarith [ph_p])]
         dsimp [phi]; ring,
      by simp [w, n01, abs_mul, hsgn_abs, abs_of_nonneg (show 0 ≤ iq / 2 by linarith [ip_p])]
         dsimp [iq]; ring,
      by simp [w, n02, n12, abs_mul, hsgn_abs],
      by simp [w, n03, n13, n23]⟩
    have hd := hle w hw
    have hexp : eD m w = ∑ i : Fin 4, m (σ i) * w (σ i) := by
      rw [Equiv.sum_comp σ (fun k => m k * w k), Fin.sum_univ_four]; rfl
    rw [hexp, Fin.sum_univ_four] at hd
    simp only [w, ↓reduceIte, n01, n02, n12, n03, n13, n23, mul_zero, add_zero, hsgn_mul] at hd
    rw [he 0, he 1, he 2] at hd; linarith
  obtain ⟨τ, s32, s21, s10⟩ : ∃ τ : Perm (Fin 4),
      |m (τ 3)| ≤ |m (τ 2)| ∧ |m (τ 2)| ≤ |m (τ 1)| ∧ |m (τ 1)| ≤ |m (τ 0)| := by
    obtain ⟨i0, _, m0⟩ := (univ : Finset (Fin 4)).exists_max_image (fun k => |m k|) ⟨0, mem_univ 0⟩
    let S1 := (univ : Finset (Fin 4)).erase i0
    obtain ⟨i1, h1m, m1⟩ := S1.exists_max_image (fun k => |m k|) (card_pos.mp (by simp [S1]))
    let S2 := S1.erase i1
    obtain ⟨i2, h2m, m2⟩ := S2.exists_max_image (fun k => |m k|)
      (card_pos.mp (by rw [card_erase_of_mem h1m]; simp [S1]))
    obtain ⟨i3, h3m⟩ := card_pos.mp
      (show 0 < (S2.erase i2).card by rw [card_erase_of_mem h2m, card_erase_of_mem h1m]; simp [S1])
    have f3 := mem_erase.mp h3m; have f2 := mem_erase.mp f3.2; have f1 := mem_erase.mp f2.2
    have g2 := mem_erase.mp h2m; have g1 := mem_erase.mp g2.2; have k1 := mem_erase.mp h1m
    let fn : Fin 4 → Fin 4 := fun | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3
    have hinj : Injective fn := fun a b e => by
      fin_cases a <;> fin_cases b <;> dsimp [fn] at e <;> first | rfl | exact absurd e (by tauto)
    exact ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩),
      m2 i3 f3.2, m1 i2 g2.2, m0 i1 (mem_univ i1)⟩
  set b0 := |m (τ 0)|; set b1 := |m (τ 1)|; set b2 := |m (τ 2)|; set b3 := |m (τ 3)|
  have hb3 : 0 ≤ b3 := abs_nonneg _; have h0 : b0 ≤ M := heB (τ 0)
  have h1 : b0 + b1 + b2 + b3 ≤ 2 * M := by
    have : ∑ i : Fin 4, |m (τ i)| = |m 0| + |m 1| + |m 2| + |m 3| := by
      rw [Equiv.sum_comp τ (fun k => |m k|), Fin.sum_univ_four]
    simp only [Fin.sum_univ_four] at this; linarith
  have hnorm : eD m m = b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by
    have : ∑ i : Fin 4, |m (τ i)| ^ 2 = eD m m := by
      rw [Equiv.sum_comp τ (fun k => |m k| ^ 2), Fin.sum_univ_four]
      simp only [sq_abs, euclidDot]; ring
    simp only [Fin.sum_univ_four] at this; linarith
  have hMpos : 0 < M := by
    by_contra hle0; have hM0 : M = 0 := le_antisymm (not_lt.mp hle0) hM
    exact hm_ne (funext fun k => abs_eq_zero.mp (le_antisymm ((heB k).trans hM0.le) (abs_nonneg _)))
  have hs22 : (11 / 5 : ℝ) < sqrt 5 := by nlinarith [sq_s5, hs5.1]
  have hp8 : (8 / 5 : ℝ) ≤ phi := by dsimp only [phi]; linarith
  have hi3 : (3 / 5 : ℝ) ≤ iq := by dsimp only [iq]; linarith
  have hi1 : iq ≤ 1 := by dsimp only [iq]; linarith
  have h2 : (8 / 5 : ℝ) * b0 + b1 ≤ 2 * M := by
    let σ' := if Perm.sign τ = 1 then τ * Equiv.swap 1 2 * Equiv.swap 1 3
              else τ * Equiv.swap 1 2
    have hs' : Perm.sign σ' = 1 := by
      dsimp only [σ']; by_cases h : Perm.sign τ = 1
      · simp [h, Perm.sign_mul]
      · have hm1 := (Int.units_eq_one_or (Perm.sign τ)).resolve_left h
        simp [hm1, Perm.sign_mul]
    obtain ⟨r, hr⟩ := ep12_c σ' hs'; have hsr := hsn_le r; rw [← hr 0, ← hr 1, ← hr 2] at hsr
    have e0 : σ' 0 = τ 0 := by
      dsimp only [σ']; by_cases h : Perm.sign τ = 1 <;> [rw [if_pos h]; rw [if_neg h]] <;> rfl
    have e2 : σ' 2 = τ 1 := by
      dsimp only [σ']; by_cases h : Perm.sign τ = 1 <;> [rw [if_pos h]; rw [if_neg h]] <;> rfl
    rw [e0, e2] at hsr; nlinarith [mul_nonneg ip_p.le (abs_nonneg (m (σ' 1)))]
  have h3 : (8 / 5 : ℝ) * b0 + (3 / 5 : ℝ) * b1 + b2 ≤ 2 * M := by
    by_cases h : Perm.sign τ = 1
    · obtain ⟨r, hr⟩ := ep12_c τ h
      have hsr := hsn_le r; rw [← hr 0, ← hr 1, ← hr 2] at hsr; nlinarith
    · have hs' : Perm.sign (τ * Equiv.swap 1 2) = 1 := by
        have hm1 := (Int.units_eq_one_or (Perm.sign τ)).resolve_left h; simp [hm1, Perm.sign_mul]
      obtain ⟨r, hr⟩ := ep12_c _ hs'; have hsr := hsn_le r; rw [← hr 0, ← hr 1, ← hr 2] at hsr
      have e0 : (τ * Equiv.swap 1 2 : Perm (Fin 4)) 0 = τ 0 := rfl
      have e1 : (τ * Equiv.swap 1 2 : Perm (Fin 4)) 1 = τ 2 := rfl
      have e2 : (τ * Equiv.swap 1 2 : Perm (Fin 4)) 2 = τ 1 := rfl
      rw [e0, e1, e2] at hsr; nlinarith
  rw [hnorm]; exact cv_tb hMpos h0 (abs_nonneg _) hb3 s10 s21 s32 h2 h3 h1
private lemma g1tes (k : Fin 5) :
    qM (qM (g5P 1) (fun r => iq * (qU r + p52 k r + p52 (k + 1) r) - g10 r))
      (g5P 1) =
    cRef 0 (fun r => iq * (g10 r + p52 k r + p52 (k + 1) r) - qU r) := by
  have h1 : qM (qM (g5P 1) qU) (g5P 1) = g5P 2 := by rw [qM_1r, g5P_a]; rfl
  have hg : qM (qM (g5P 1) g10) (g5P 1) = fun r => -qU r := by
    rw [g1eqn, show ∀ x y : R4, qM x (fun r => -y r) = fun r => -qM x y r
      from fun x y => by funext r; fin_cases r <;> (dsimp [qM]; ring), qM_nl,
      g5P_a, g5P_a]; rfl
  have hp5 : ∀ m : Fin 5, qM (qM (g5P 1) (p52 m)) (g5P 1) = cRef 0 (p52 m) := fun m => by
    fin_cases m <;> (funext r; fin_cases r <;>
      (dsimp [qM, g5P, g5, p52, iC, cRef]
       simp only [ip_eq, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
         add_mul, sub_mul, mul_sub, neg_mul, mul_neg, div_mul_div_comm, one_mul, mul_one, ph_2]
       ring1))
  have hlin : ∀ a b c : R4,
      qM (qM (g5P 1) (fun r => iq * (qU r + a r + b r) - c r)) (g5P 1) =
      fun r => iq * (qM (qM (g5P 1) qU) (g5P 1) r +
        qM (qM (g5P 1) a) (g5P 1) r + qM (qM (g5P 1) b) (g5P 1) r) -
        qM (qM (g5P 1) c) (g5P 1) r := fun a b c => by
    funext r; fin_cases r <;> (dsimp [qM]; ring)
  rw [hlin, h1, hp5 k, hp5 (k + 1), hg]
  funext r; fin_cases r <;> (dsimp [cRef, g5P, g10, qU]; ring)
private lemma trcyp :
    ∃ u3 v3 : R4,
      Is (fun x => qM (qM u3 x) v3) (fun x => qM (qM (qK u3) x) (qK v3)) ∧
      qM (qM u3 qU) v3 = g10 ∧ qM (qM u3 g10) v3 = p52 0 ∧
      (fun x => qM (qM u3 x) v3) '' c24 0 0 = c24 4 4 ∧
      (fun x => qM (qM u3 x) v3) '' c24 4 4 = c24 2 2 := by
  have hp := ph_sq; have hi := ip_eq
  let u3 : R4 := fun | 0 => -1 / 2 | 1 => -iq / 2 | 2 => 0 | 3 => -phi / 2
  let v3 : R4 := fun | 0 => -1 / 2 | 1 => -iq / 2 | 2 => 0 | 3 => phi / 2
  let e1B : R4 := fun | 0 => 0 | 1 => -1 | 2 => 0 | 3 => 0
  have he1B : D24 e1B := Or.inl ⟨1, by norm_num [e1B],
    fun k hk => by fin_cases k <;> simp_all [e1B]⟩
  have hu3 : u3 = qM (g5P 4) e1B := by
    funext r; fin_cases r <;> (dsimp [u3, e1B, g5P, g5, qM]; rw [hi]; nlinarith [hp])
  have hv3 : v3 = qM e1B (g5P 4) := by
    funext r; fin_cases r <;> (dsimp [v3, e1B, g5P, g5, qM]; rw [hi]; nlinarith [hp])
  let tu2 : R4 := fun | 0 => 1 / 2 | 1 => 1 / 2 | 2 => -1 / 2 | 3 => -1 / 2
  let tv2 : R4 := fun | 0 => 1 / 2 | 1 => 1 / 2 | 2 => -1 / 2 | 3 => 1 / 2
  have htu2 : D24 tu2 := Or.inr fun k => by fin_cases k <;> norm_num [tu2]
  have htv2 : D24 tv2 := Or.inr fun k => by fin_cases k <;> norm_num [tv2]
  have hu3g : qM u3 (g5P 4) = qM (g5P 2) tu2 := by
    funext r; fin_cases r <;> (dsimp [u3, tu2, g5P, g5, qM]; rw [hi]; nlinarith [hp])
  have hv3g : qM (g5P 4) v3 = qM tv2 (g5P 2) := by
    funext r; fin_cases r <;> (dsimp [v3, tv2, g5P, g5, qM]; rw [hi]; nlinarith [hp])
  have hrot := auqM (hu3 ▸ d6_m (g5P_6 4) (Or.inl he1B)) (hv3 ▸ d6_m (Or.inl he1B) (g5P_6 4))
  have e24 : ∀ a b : Fin 5, (c24 a b).Finite ∧ (c24 a b).ncard = 24 := fun a b => by
    classical
    have hsub : c24 a b ⊆ (f2I : Set _) := fun u hu => (m_f2I u).mpr ((c24_in a b).1 hu)
    refine ⟨f2I.finite_toSet.subset hsub, ?_⟩
    have heq : c24 a b = (fun t => qM (qM (g5P a) t) (g5P b)) '' (fi : Set _) := by
      ext u; simp [c24, mefii, eq_comm]
    have hinj : Injective (fun t => qM (qM (g5P a) t) (g5P b)) := fun x y h => by
      have m := auqM (g5P_6 a) (g5P_6 b)
      have k := congrArg (fun z => qM (qM (qK (g5P a)) z) (qK (g5P b))) h
      simpa [m.1 x, m.1 y] using k
    rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, cafi]
  have hinj : Injective (fun x => qM (qM u3 x) v3) := fun x y h => by
    have k := congrArg (fun z => qM (qM (qK u3) z) (qK v3)) h
    exact (hrot.1 x).symm.trans (k.trans (hrot.1 y))
  refine ⟨u3, v3, hrot,
    by funext r; fin_cases r <;> (dsimp [u3, v3, qU, g10, qM]; rw [hi]; nlinarith [hp]),
    by funext r; fin_cases r <;>
         (dsimp [u3, v3, g10, p52, iC, qM]; rw [hi]; nlinarith [hp]),
    ?_, ?_⟩
  · refine Set.eq_of_subset_of_ncard_le ?_
      (by rw [(e24 4 4).2, Set.ncard_image_of_injective _ hinj, (e24 0 0).2]) (e24 4 4).1
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [show g5P 0 = qU from rfl, qM_1l, qM_1r]
    refine ⟨qM (qM e1B t) e1B, d24_m (d24_m he1B ht) he1B, ?_⟩
    rw [hu3, hv3]; simp only [qM_a]
  · refine Set.eq_of_subset_of_ncard_le ?_
      (by rw [(e24 2 2).2, Set.ncard_image_of_injective _ hinj, (e24 4 4).2]) (e24 2 2).1
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨qM (qM tu2 t) tv2, d24_m (d24_m htu2 ht) htv2, ?_⟩
    symm
    calc qM (qM (g5P 2) (qM (qM tu2 t) tv2)) (g5P 2)
        = qM (qM (qM (g5P 2) tu2) t) (qM tv2 (g5P 2)) := by simp only [qM_a]
      _ = qM (qM u3 (qM (qM (g5P 4) t) (g5P 4))) v3 := by
          rw [← hu3g, ← hv3g]; simp only [qM_a]
private lemma g1tez (k : Fin 5) :
    D24 (fun r => iq * (g10 r + p52 k r + p52 (k + 1) r) - qU r) ↔ k = 1 ∨ k = 3 := by
  have hp := ph_sq; have hi := ip_eq; have hs5 := s5_bd
  have nb : ∀ {u : R4} (r : Fin 4), u 0 = 1 / 2 → u r = phi / 2 → ¬ D24 u := fun r h0 hr h => by
    rcases h with ⟨i, hi', hj⟩ | hall
    · by_cases e : (0 : Fin 4) = i <;> [rw [← e, h0] at hi'; linarith [hj 0 e]]; norm_num at hi'
    · have := hall r; rw [hr, abs_of_pos (half_pos ph_p)] at this; dsimp [phi] at this; linarith
  refine ⟨fun h => ?_, fun hk => ?_⟩
  · fin_cases k <;> first
      | exact Or.inl rfl | exact Or.inr rfl
      | (exfalso; refine nb 1 ?_ ?_ h <;> (dsimp [g10, p52, iC, qU]; nlinarith))
      | (exfalso; refine nb 2 ?_ ?_ h <;> (dsimp [g10, p52, iC, qU]; nlinarith))
  · rcases hk with rfl | rfl <;> refine Or.inr fun r => by
      have pm : ∀ x : ℝ, x = 1 / 2 ∨ x = -1 / 2 → |x| = 1 / 2 := fun x h => by
        rcases h with rfl | rfl <;> norm_num
      fin_cases r <;> refine pm _ ?_ <;> dsimp [g10, p52, iC, qU] <;> first
        | (left; nlinarith)
        | (right; nlinarith)
private lemma coces {a : Fin 5}
    (h : cRef 1 '' c24 (3 * a) (-(3 * a)) = c24 (3 * a) (-(3 * a))) : a = 0 := by
  by_contra ha
  let e2B : R4 := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0
  have he2 : D24 e2B := Or.inl ⟨2, by norm_num [e2B], fun k hk => by fin_cases k <;> simp_all [e2B]⟩
  let w := qM (qM (g5P (3 * a)) e2B) (g5P (-(3 * a)))
  have hw : w ∈ c24 (3 * a) (-(3 * a)) := ⟨e2B, he2, rfl⟩
  have hτw : cRef 1 w ∈ c24 (3 * a) (-(3 * a)) := h ▸ ⟨w, hw, rfl⟩
  have hno := i24_nd (c24_in (3 * a) (-(3 * a))) hw hτw
  have hwdot : eD w (cRef 1 w) = 1 - 2 * w 1 ^ 2 := by
    have hwu : eD w w = 1 := d6_u ((c24_in (3 * a) (-(3 * a))).1 hw)
    have hid : eD w (cRef 1 w) = eD w w - 2 * w 1 ^ 2 := by
      have c0 : cRef 1 w 0 = w 0 := rfl; have c1 : cRef 1 w 1 = -w 1 := rfl
      have c2 : cRef 1 w 2 = w 2 := rfl; have c3 : cRef 1 w 3 = w 3 := rfl
      dsimp only [eD, euclidDot]; rw [c0, c1, c2, c3]; ring
    rw [hid, hwu]
  rw [hwdot] at hno
  fin_cases a
  · exact ha rfl
  · have hw1 : w 1 = iq / 2 := by
      change qM (qM (g5P 3) e2B) (g5P 2) 1 = iq / 2
      dsimp only [g5P, g5, e2B, qM]; rw [ip_eq]; nlinarith [ph_sq]
    exact hno.1 (by rw [hw1, ip_eq]; nlinarith [ph_sq])
  · have hw1 : w 1 = phi / 2 := by
      change qM (qM (g5P 1) e2B) (g5P 4) 1 = phi / 2
      dsimp only [g5P, g5, e2B, qM]; rw [ip_eq]; nlinarith [ph_sq]
    exact hno.2.2.1 (by rw [hw1, ip_eq]; nlinarith [ph_sq])
  · have hw1 : w 1 = phi / 2 := by
      change qM (qM (g5P 4) e2B) (g5P 1) 1 = phi / 2
      dsimp only [g5P, g5, e2B, qM]; rw [ip_eq]; nlinarith [ph_sq]
    exact hno.2.2.1 (by rw [hw1, ip_eq]; nlinarith [ph_sq])
  · have hw1 : w 1 = iq / 2 := by
      change qM (qM (g5P 2) e2B) (g5P 3) 1 = iq / 2
      dsimp only [g5P, g5, e2B, qM]; rw [ip_eq]; nlinarith [ph_sq]
    exact hno.1 (by rw [hw1, ip_eq]; nlinarith [ph_sq])

theorem sixHundredCell_corona_threshold :
    (∀ v, IsSixHundredCellDir v →
      Set.ncard {C : Set (Fin 4 → ℝ) | IsInscribed24Cell C ∧ v ∈ C} = 5) ∧
    (∀ v₀ v₁, IsSixHundredCellDir v₀ → IsSixHundredCellDir v₁ →
      euclidDot v₀ v₁ = (1 + Real.sqrt 5) / 4 →
      Set.ncard {p : Set (Fin 4 → ℝ) × Set (Fin 4 → ℝ) |
        IsInscribed24Cell p.1 ∧ v₀ ∈ p.1 ∧ IsInscribed24Cell p.2 ∧ v₁ ∈ p.2 ∧
        ∀ K : Finset (Fin 4 → ℝ), IsTet600 K → v₀ ∈ K → v₁ ∈ K →
          (tetDual v₀ K ∈ p.1 ↔ tetDual v₁ K ∈ p.2)} = 5) ∧
    (∀ K₀ : Finset (Fin 4 → ℝ), IsTet600 K₀ → ∀ v₃ ∈ K₀,
      Set.ncard {f : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) |
        (∀ v, v ∉ K₀.erase v₃ → f v = ∅) ∧
        (∀ v ∈ K₀.erase v₃, IsInscribed24Cell (f v) ∧ v ∈ f v) ∧
        ∀ u ∈ K₀.erase v₃, ∀ v ∈ K₀.erase v₃, ∀ K : Finset (Fin 4 → ℝ),
          IsTet600 K → u ∈ K → v ∈ K → (tetDual u K ∈ f u ↔ tetDual v K ∈ f v)} = 1) ∧
    ∀ (K₀ : Finset (Fin 4 → ℝ)), IsTet600 K₀ →
      ¬ ∃ (X : Finset (Fin 4 → ℝ) → Prop) (C : (Fin 4 → ℝ) → Set (Fin 4 → ℝ)),
        (∀ v ∈ K₀, IsInscribed24Cell (C v) ∧ v ∈ C v) ∧
        ∀ v ∈ K₀, ∀ K : Finset (Fin 4 → ℝ), IsTet600 K → v ∈ K → (X K ↔ tetDual v K ∈ C v) := by
  classical
  have hpe : (1 + sqrt 5) / 4 = phi / 2 := by dsimp [phi]; ring
  have hp := ph_sq; have hi := ip_eq; have hs5 := s5_bd
  let edgeOk (u v : R4) (C₀ C₁ : Set R4) : Prop := I24 C₀ ∧ u ∈ C₀ ∧ I24 C₁ ∧ v ∈ C₁ ∧
    ∀ K : Finset R4, IsTet600 K → u ∈ K → v ∈ K → (tetDual u K ∈ C₀ ↔ tetDual v K ∈ C₁)
  have hedge_map : ∀ {Φ Ψ u v C₀ C₁}, Is Φ Ψ →
      edgeOk u v C₀ C₁ → edgeOk (Φ u) (Φ v) (Φ '' C₀) (Φ '' C₁) := by
    intro Φ Ψ u v C₀ C₁ ha ⟨h0, hu, h1, hv, hK⟩; have hinj := Function.LeftInverse.injective ha.1
    refine ⟨auin ha h0, ⟨u, hu, rfl⟩, auin ha h1, ⟨v, hv, rfl⟩, fun K hKt huK hvK => ?_⟩
    have hpre : (K.image Ψ).image Φ = K := by
      ext x; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [ha.2.1], fun hx => ⟨Ψ x, ⟨x, hx, rfl⟩,
        ha.2.1 x⟩⟩
    have hsp := hK (K.image Ψ) (aute (ausy ha) hKt)
      (mem_image.mpr ⟨Φ u, huK, ha.1 u⟩) (mem_image.mpr ⟨Φ v, hvK, ha.1 v⟩)
    have h0' := aute1 ha u (K.image Ψ); have h1' := aute1 ha v (K.image Ψ)
    rw [hpre] at h0' h1'; rw [h0', h1', hinj.mem_set_image, hinj.mem_set_image]; exact hsp
  have h1_6 : D6 qU := Or.inl d24_1; have hg5_6 : D6 g10 := g10_6
  have h1g5 : eD qU g10 = phi / 2 := by dsimp [eD, euclidDot, qU, g10]; ring
  have hnr : ∀ x y : R4, qM x (fun r => -y r) = fun r => -qM x y r :=
    fun x y => by funext r; fin_cases r <;> (dsimp [qM]; ring)
  have hg5_mem : ∀ a b : Fin 5, g10 ∈ c24 a b ↔ b = 3 - a := fun a b => by
    refine ⟨fun ⟨t, ht, he⟩ => ?_, fun h => ?_⟩
    · have hb' : b = -(a - 3) :=
        (qOmec (a - 3) b).mp ⟨fun r => -t r, d24_n ht, by
          have he' : qM (qM (g5P a) t) (g5P b) = fun r => -g5P 3 r := by
            rw [← g1eqn]; exact he.symm
          have k : qM (g5P 2) (fun r => -qM (qM (g5P a) t) (g5P b) r) = qU := by
            rw [he', show (fun r : Fin 4 => - -g5P 3 r) = g5P 3 by funext r; ring, g5P_a]; rfl
          have kl : qM (g5P 2) (fun r => -qM (qM (g5P a) t) (g5P b) r) =
              qM (qM (g5P (a - 3)) (fun r => -t r)) (g5P b) := by
            rw [hnr, ← qM_a, ← qM_a, g5P_a,
              show (2 : Fin 5) + a = a - 3 by fin_cases a <;> rfl, hnr, qM_nl]
          rw [← k, kl]⟩
      rw [hb']; fin_cases a <;> rfl
    · subst h; refine ⟨fun r => -qU r, d24_n d24_1, ?_⟩
      symm; rw [hnr, qM_1r, qM_nl, g5P_a, add_sub_cancel, g1eqn]
  let Tk (k : Fin 5) : Finset R4 := {qU, g10, p52 k, p52 (k + 1)}
  have hne_phi : ∀ {x y : R4}, eD x x = 1 → eD x y = phi / 2 → x ≠ y := by
    intro x y hx hxy h; subst h; rw [hx] at hxy; dsimp [phi] at hxy; linarith
  have hTk_tet : ∀ k : Fin 5, IsTet600 (Tk k) := fun k => by
    have pk6 := ((mep5i _).mpr ⟨k, rfl⟩); have pk16 := ((mep5i _).mpr ⟨k + 1, rfl⟩)
    have hkk : eD (p52 k) (p52 (k + 1)) = phi / 2 := (p5adi k (k + 1)).mpr (Or.inl rfl)
    have n01 := hne_phi (d6_u h1_6) h1g5; have n02 := hne_phi (d6_u h1_6) pk6.2.1
    have n03 := hne_phi (d6_u h1_6) pk16.2.1; have n12 := hne_phi (d6_u hg5_6) pk6.2.2
    have n13 := hne_phi (d6_u hg5_6) pk16.2.2; have n23 := hne_phi (d6_u pk6.1) hkk
    refine ⟨by dsimp [Tk]; rw [card_insert_of_notMem (by simp [n01, n02, n03]),
        card_insert_of_notMem (by simp [n12, n13]),
        card_insert_of_notMem (by simp [n23]), card_singleton],
      fun u hu => by
        simp only [Tk, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl
        · exact h1_6
        · exact hg5_6
        · exact pk6.1
        · exact pk16.1,
      fun u hu v hv huv => ?_⟩
    rw [hpe]; simp only [Tk, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
        | exact (huv rfl).elim | exact h1g5 | exact (eD_c _ _).trans h1g5
        | exact pk6.2.1 | exact (eD_c _ _).trans pk6.2.1
        | exact pk16.2.1 | exact (eD_c _ _).trans pk16.2.1
        | exact pk6.2.2 | exact (eD_c _ _).trans pk6.2.2
        | exact pk16.2.2 | exact (eD_c _ _).trans pk16.2.2
        | exact hkk | exact (eD_c _ _).trans hkk
  have hTet_on_1g5 : ∀ K : Finset R4, IsTet600 K → qU ∈ K → g10 ∈ K →
      ∃ k : Fin 5, K = Tk k := fun K hKt h0K h1K => by
    have n01 := hne_phi (d6_u h1_6) h1g5
    have hcr : ((K.erase qU).erase g10).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨n01.symm, h1K⟩), card_erase_of_mem h0K, hKt.1]
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hcr
    have hu : u ∈ (K.erase qU).erase g10 := heq.symm ▸ mem_insert_self u {v}
    have hv : v ∈ (K.erase qU).erase g10 :=
      heq.symm ▸ mem_insert_of_mem (Finset.mem_singleton_self v)
    have mem_of : ∀ {z}, z ∈ (K.erase qU).erase g10 → z ∈ K ∧ z ≠ qU ∧ z ≠ g10 := fun hz =>
      ⟨mem_of_mem_erase (mem_of_mem_erase hz),
        (mem_erase.mp (mem_of_mem_erase hz)).1, (mem_erase.mp hz).1⟩
    obtain ⟨huK, hu0, hu1⟩ := mem_of hu; obtain ⟨hvK, hv0, hv1⟩ := mem_of hv
    obtain ⟨a, rfl⟩ := (mep5i u).mp ⟨hKt.2.1 u huK,
      (hKt.2.2 _ h0K _ huK hu0.symm).trans hpe, (hKt.2.2 _ h1K _ huK hu1.symm).trans hpe⟩
    obtain ⟨b, rfl⟩ := (mep5i v).mp ⟨hKt.2.1 v hvK,
      (hKt.2.2 _ h0K _ hvK hv0.symm).trans hpe, (hKt.2.2 _ h1K _ hvK hv1.symm).trans hpe⟩
    have hKeq : K = {qU, g10, p52 a, p52 b} := by
      ext x; simp only [mem_insert, mem_singleton]
      refine ⟨fun hx => ?_, fun hx => by
        rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
      by_cases e0 : x = qU; · exact Or.inl e0
      by_cases e1 : x = g10; · exact Or.inr (Or.inl e1)
      have : x ∈ ({p52 a, p52 b} : Finset R4) := heq ▸ mem_erase.mpr ⟨e1, mem_erase.mpr ⟨e0, hx⟩⟩
      simp only [mem_insert, mem_singleton] at this; exact Or.inr (Or.inr this)
    rcases (p5adi a b).mp ((hKt.2.2 _ huK _ hvK huv).trans hpe) with rfl | rfl
    · exact ⟨a, hKeq⟩
    · refine ⟨a + 4, hKeq.trans ?_⟩
      dsimp only [Tk]; rw [show a + 4 + 1 = a from by fin_cases a <;> rfl]
      ext x; simp only [mem_insert, mem_singleton]
      exact ⟨by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inl h),
          Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))],
        by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inl h),
          Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]⟩
  let ρ (a : Fin 5) (x : R4) : R4 := qM (qM (g5P (3 * a)) x) (g5P (-(3 * a)))
  have hρ_aut : ∀ a : Fin 5, Is (ρ a) (ρ (-a)) := fun a => by
    have h := auqM (g5P_6 (3 * a)) (g5P_6 (-(3 * a)))
    have e1 : qK (g5P (3 * a)) = g5P (3 * -a) := by
      rw [qCg5]; congr 1; fin_cases a <;> rfl
    have e2 : qK (g5P (-(3 * a))) = g5P (-(3 * -a)) := by
      rw [qCg5]; congr 1; fin_cases a <;> rfl
    dsimp only [ρ]; rwa [e1, e2] at h
  have hρ_cell : ∀ a c d : Fin 5, ρ a '' c24 c d = c24 (3 * a + c) (d - 3 * a) :=
    fun a c d => by
    have : ρ a '' c24 c d =
        (fun x => qM x (g5P (-(3 * a)))) '' ((fun x => qM (g5P (3 * a)) x) '' c24 c d) := by
      rw [Set.image_image]
    rw [this, qMleg, qMrig, ← sub_eq_add_neg]
  have hρ_g10 : ∀ a : Fin 5, ρ a g10 = g10 := fun a => by
    dsimp [ρ]; rw [g1eqn, hnr, qM_nl, g5P_a, g5P_a]
    have he : 3 * a + 3 + -(3 * a) = (3 : Fin 5) := by abel
    rw [he]
  have hρ_Tk : ∀ a k : Fin 5, (Tk k).image (ρ a) = Tk (k + a) := fun a k => by
    have f0 : ρ a qU = qU := by dsimp [ρ]; rw [qM_1r, g5P_a, add_neg_cancel]; rfl
    have f1 : ρ a g10 = g10 := hρ_g10 _; have fp : ∀ m, ρ a (p52 m) = p52 (m + a) := p5co a
    simp only [Tk, Finset.image_insert, Finset.image_singleton, f0, f1, fp]
    rw [show k + 1 + a = k + a + 1 by abel]
  have hd0_2T : ∀ k : Fin 5, tetDual qU (Tk k) ∈ c24 0 0 ↔ k = 1 ∨ k = 3 := fun k => by
    have pk6 := (mep5i _).mpr ⟨k, rfl⟩; have pk16 := (mep5i _).mpr ⟨k + 1, rfl⟩
    rw [show ∀ u, u ∈ c24 0 0 ↔ IsTwentyFourCellDir u from fun u =>
      ⟨by rintro ⟨t, ht, rfl⟩; simpa [show g5P 0 = qU from rfl, qM_1l, qM_1r] using ht,
       fun hu => ⟨u, hu, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩⟩,
      tefo (hne_phi (d6_u h1_6) h1g5) (hne_phi (d6_u h1_6) pk6.2.1)
        (hne_phi (d6_u h1_6) pk16.2.1) (hne_phi (d6_u hg5_6) pk6.2.2)
        (hne_phi (d6_u hg5_6) pk16.2.2)
        (hne_phi (d6_u pk6.1) ((p5adi k (k + 1)).mpr (Or.inl rfl)))]
    exact g1tez k
  have hd1_33 : ∀ k : Fin 5, tetDual g10 (Tk k) ∈ c24 4 4 ↔ k = 1 ∨ k = 3 := fun k => by
    have pk6 := (mep5i _).mpr ⟨k, rfl⟩; have pk16 := (mep5i _).mpr ⟨k + 1, rfl⟩
    have her : Tk k = {g10, qU, p52 k, p52 (k + 1)} := by ext x; simp [Tk, or_left_comm]
    have htd : tetDual g10 (Tk k) = fun r => iq * (qU r + p52 k r + p52 (k + 1) r) -
      g10 r := by
      rw [her]
      exact tefo (hne_phi (d6_u h1_6) h1g5).symm
        (hne_phi (d6_u hg5_6) pk6.2.2) (hne_phi (d6_u hg5_6) pk16.2.2)
        (hne_phi (d6_u h1_6) pk6.2.1) (hne_phi (d6_u h1_6) pk16.2.1)
        (hne_phi (d6_u pk6.1) ((p5adi k (k + 1)).mpr (Or.inl rfl)))
    have hkey : qM (qM (g5P 1) (tetDual g10 (Tk k))) (g5P 1) =
        cRef 0 (tetDual qU (Tk k)) := by
      have htd0 : tetDual qU (Tk k) =
          fun r => iq * (g10 r + p52 k r + p52 (k + 1) r) - qU r :=
        tefo (hne_phi (d6_u h1_6) h1g5) (hne_phi (d6_u h1_6) pk6.2.1)
          (hne_phi (d6_u h1_6) pk16.2.1) (hne_phi (d6_u hg5_6) pk6.2.2)
          (hne_phi (d6_u hg5_6) pk16.2.2)
          (hne_phi (d6_u pk6.1) ((p5adi k (k + 1)).mpr (Or.inl rfl)))
      rw [htd, htd0]; exact g1tes k
    have hsh : tetDual g10 (Tk k) ∈ c24 4 4 ↔ tetDual qU (Tk k) ∈ c24 0 0 := by
      refine ⟨fun ⟨t, ht, he⟩ => ?_, fun ⟨t, ht, he⟩ => ?_⟩
      · have h2 : qM (qM (g5P 1) (tetDual g10 (Tk k))) (g5P 1) = t := by
          rw [he, ← qM_a (g5P 1), ← qM_a (g5P 1) (g5P 4), g5P_a,
            show (1 + 4 : Fin 5) = 0 from rfl, show g5P 0 = qU from rfl, qM_1l,
            qM_a, g5P_a, show (4 + 1 : Fin 5) = 0 from rfl,
            show g5P 0 = qU from rfl, qM_1r]
        rw [hkey] at h2; refine ⟨cRef 0 t, co24 0 ht, ?_⟩
        simp [show g5P 0 = qU from rfl, qM_1l, qM_1r, ← h2, cRef_i]
      · have ht0 : D24 (tetDual qU (Tk k)) := by
          rw [he, show g5P 0 = qU from rfl, qM_1l, qM_1r]; exact ht
        refine ⟨cRef 0 (tetDual qU (Tk k)), co24 0 ht0, ?_⟩
        symm; rw [← hkey, ← qM_a (g5P 4), ← qM_a (g5P 4) (g5P 1), g5P_a,
          show (4 + 1 : Fin 5) = 0 from rfl, show g5P 0 = qU from rfl, qM_1l,
          qM_a, g5P_a, show (1 + 4 : Fin 5) = 0 from rfl,
          show g5P 0 = qU from rfl, qM_1r]
    exact hsh.trans (hd0_2T k)
  have hedge_g5 : ∀ C₀ C₁, edgeOk qU g10 C₀ C₁ ↔
      ∃ a : Fin 5, C₀ = c24 (3 * a) (-(3 * a)) ∧ C₁ = c24 (3 * a + 4) (-(3 * a) - 1) :=
        fun C₀ C₁ => by
    have h00 : edgeOk qU g10 (c24 0 0) (c24 4 4) := ⟨c24_in 0 0, (qOmec 0 0).mpr rfl,
        c24_in 4 4, (hg5_mem 4 4).mpr rfl, fun K hKt h0 h1 => by
          obtain ⟨k, rfl⟩ := hTet_on_1g5 K hKt h0 h1; exact (hd0_2T k).trans (hd1_33 k).symm⟩
    have hmem_a : ∀ a k : Fin 5, tetDual qU (Tk k) ∈ c24 (3 * a) (-(3 * a)) ↔ k - a = 1 ∨ k -
      a = 3 := by
      intro a k; have hinj := Function.LeftInverse.injective (hρ_aut (-a)).1
      have h0 : ρ (-a) qU = qU := by dsimp [ρ]; rw [qM_1r, g5P_a, add_neg_cancel]; rfl
      rw [← hinj.mem_set_image, hρ_cell (-a) (3 * a) (-(3 * a)), show 3 * -a + 3 * a =
        (0 : Fin 5) from by fin_cases a <;> rfl,
        show -(3 * a) - 3 * -a = (0 : Fin 5) from by fin_cases a <;> rfl, ← aute1
          (hρ_aut (-a)), h0, hρ_Tk (-a) k]
      rw [← sub_eq_add_neg]; exact hd0_2T (k - a)
    have hmem_b : ∀ b k : Fin 5, tetDual g10 (Tk k) ∈ c24 (3 * b + 4) (-(3 * b) - 1) ↔
        k - b = 1 ∨ k - b = 3 := fun b k => by
      have hinj := Function.LeftInverse.injective (hρ_aut (-b)).1
      have h1 : ρ (-b) g10 = g10 := hρ_g10 _
      rw [← hinj.mem_set_image, hρ_cell (-b) (3 * b + 4) (-(3 * b) - 1),
        show 3 * -b + (3 * b + 4) = (4 : Fin 5) from by fin_cases b <;> rfl,
        show -(3 * b) - 1 - 3 * -b = (4 : Fin 5) from by fin_cases b <;> rfl,
        ← aute1 (hρ_aut (-b)), h1, hρ_Tk (-b) k]
      rw [← sub_eq_add_neg]; exact hd1_33 (k - b)
    refine ⟨fun ⟨hC0, h0, hC1, h1, hK⟩ => ?_, by
      rintro ⟨a, rfl, rfl⟩
      have hm := hedge_map (hρ_aut a) h00
      have f0 : ρ a qU = qU := by dsimp [ρ]; rw [qM_1r, g5P_a, add_neg_cancel]; rfl
      have f1 : ρ a g10 = g10 := hρ_g10 _; rw [f0, f1, hρ_cell, hρ_cell] at hm
      simpa [show 3 * a + 0 = 3 * a by abel, show (0 : Fin 5) - 3 * a = -(3 * a) by abel,
        show (4 : Fin 5) - 3 * a = -(3 * a) - 1 from by fin_cases a <;> rfl] using hm⟩
    obtain ⟨a0, a', rfl⟩ := (i24_e C₀).mp hC0; obtain ⟨rfl⟩ := (qOmec a0 a').mp h0
    let a : Fin 5 := 2 * a0
    have hc0 : c24 a0 (-a0) = c24 (3 * a) (-(3 * a)) := by
      congr 1 <;> (dsimp [a]; fin_cases a0 <;> rfl)
    rw [hc0] at hK ⊢; obtain ⟨c, c', rfl⟩ := (i24_e C₁).mp hC1; obtain ⟨rfl⟩ := (hg5_mem c c').mp h1
    let b : Fin 5 := 2 * (c - 4)
    have hc1 : c24 c (3 - c) = c24 (3 * b + 4) (-(3 * b) - 1) := by
      congr 1 <;> (dsimp [b]; fin_cases c <;> rfl)
    rw [hc1] at hK ⊢
    have hab : ∀ k : Fin 5, (k - a = 1 ∨ k - a = 3) ↔ (k - b = 1 ∨ k - b = 3) := fun k =>
      (hmem_a a k).symm.trans ((hK (Tk k) (hTk_tet k) (by simp [Tk]) (by simp [Tk])).trans
        (hmem_b b k))
    have eq_ab : a = b := by
      have h1 := (hab (a + 1)).mp (Or.inl (by abel))
      have h3 := (hab (a + 3)).mp (Or.inr (by abel))
      rcases h1 with e1 | e1 <;> rcases h3 with e3 | e3
      · exfalso; have : (2 : Fin 5) = 0 := by
          calc (2 : Fin 5) = (a + 3 - b) - (a + 1 - b) := by abel
            _ = 0 := by rw [e3, e1]; rfl
        exact absurd this (by simp)
      · exact sub_eq_zero.mp (by calc a - b = (a + 1 - b) - 1 := by abel
          _ = 0 := by rw [e1]; rfl)
      · exfalso; have : (2 : Fin 5) = 3 := by
          calc (2 : Fin 5) = (a + 3 - b) - (a + 1 - b) := by abel
            _ = 3 := by rw [e3, e1]; rfl
        exact absurd this (by simp)
      · exfalso; have : (2 : Fin 5) = 0 := by
          calc (2 : Fin 5) = (a + 3 - b) - (a + 1 - b) := by abel
            _ = 0 := by rw [e3, e1]; rfl
        exact absurd this (by simp)
    rw [← eq_ab]; exact ⟨a, rfl, rfl⟩
  have hedge_uniq : ∀ {u v C₀ C₁ C₁'}, D6 u → D6 v →
      eD u v = phi / 2 → edgeOk u v C₀ C₁ → edgeOk u v C₀ C₁' → C₁ = C₁' := by
    intro u v C₀ C₁ C₁' hu hv huv h1 h2; obtain ⟨Φ, Ψ, ha, rfl, rfl⟩ := edau hu hv huv
    have has := ausy ha; have m1 := hedge_map has h1; have m2 := hedge_map has h2
    rw [ha.1, ha.1] at m1 m2; obtain ⟨a, ea0, ea1⟩ := (hedge_g5 _ _).mp m1
    obtain ⟨b, eb0, eb1⟩ := (hedge_g5 _ _).mp m2
    have e3ab : 3 * a = 3 * b := (cein (ea0.symm.trans eb0)).1
    have eab : a = b := by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e3ab (by simp)
    subst eab; have hpre : Ψ '' C₁ = Ψ '' C₁' := ea1.trans eb1.symm
    have : Φ '' (Ψ '' C₁) = Φ '' (Ψ '' C₁') := by rw [hpre]
    simpa [Set.image_image, ha.2.1] using this
  have htri_std : ∀ C₀ C₁ C₂,
      (edgeOk qU g10 C₀ C₁ ∧ edgeOk qU (p52 0) C₀ C₂ ∧ edgeOk g10 (p52 0) C₁ C₂) ↔
      (C₀ = c24 0 0 ∧ C₁ = c24 4 4 ∧ C₂ = c24 2 2) := fun C₀ C₁ C₂ => by
    let τ := cRef 1; have hτ := auco 1
    have τ0 : τ qU = qU := by funext r; fin_cases r <;> simp [τ, cRef, qU]
    have τ1 : τ g10 = p52 0 := by funext r; fin_cases r <;> simp [τ, cRef, g10, p52, iC]
    have τ2 : τ (p52 0) = g10 := by rw [← τ1]; exact cRef_i 1 g10
    have hgn : eD g10 (p52 0) = phi / 2 := ((mep5i _).mpr ⟨0, rfl⟩).2.2
    have h1n : eD qU (p52 0) = phi / 2 := ((mep5i _).mpr ⟨0, rfl⟩).2.1
    have hn6 : D6 (p52 0) := ((mep5i _).mpr ⟨0, rfl⟩).1
    have hedge_gn_τ : ∀ D, I24 D → g10 ∈ D → edgeOk g10 (p52 0) D (τ '' D) := by
      intro D hD hgD; have hinj := Function.LeftInverse.injective hτ.1
      refine ⟨hD, hgD, auin hτ hD, ⟨g10, hgD, τ1⟩, fun K hKt hgK hnK => ?_⟩
      have hτ_mem : ∀ y ∈ K, τ y ∈ K := fun y hy => by
        by_cases ey1 : y = g10; · rwa [ey1, τ1]
        by_cases ey2 : y = p52 0; · rwa [ey2, τ2]
        have d1 := (hKt.2.2 _ hgK _ hy (Ne.symm ey1)).trans hpe
        have d2 := (hKt.2.2 _ hnK _ hy (Ne.symm ey2)).trans hpe
        have hz : y 1 = 0 := by
          dsimp [eD, euclidDot, g10, p52, iC] at d1 d2; nlinarith [ip_p]
        have hfix : τ y = y := by funext r; fin_cases r <;> simp [τ, cRef, hz]
        rwa [hfix]
      have hKτ : K.image τ = K := by
        ext x; simp only [mem_image]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hτ_mem y hy, fun hx => ⟨τ x, hτ_mem x hx, cRef_i 1 x⟩⟩
      have htd : τ (tetDual g10 K) = tetDual (τ g10) (K.image τ) := (aute1 hτ g10 K).symm
      rw [τ1, hKτ] at htd; rw [← htd, hinj.mem_set_image]
    have hτ00 : τ '' c24 0 0 = c24 0 0 := by
      ext x; refine ⟨?_, fun ⟨t, ht, hx⟩ => ?_⟩
      · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨τ t, co24 1 ht, by simp only [show g5P 0 = qU from rfl, qM_1l, qM_1r]⟩
      · refine ⟨τ x, ⟨τ t, co24 1 ht, ?_⟩, cRef_i 1 x⟩
        rw [hx]; simp [show g5P 0 = qU from rfl, qM_1l, qM_1r]
    have hτ33 : τ '' c24 4 4 = c24 2 2 := by
      obtain ⟨u3, v3, hrot, hr0, hr1, hrc0, hrc3⟩ := trcyp
      have hok34 : edgeOk g10 (p52 0) (c24 4 4) (c24 2 2) := by
        have hm := hedge_map hrot ((hedge_g5 (c24 0 0) (c24 4 4)).mpr ⟨0, rfl, rfl⟩)
        change edgeOk (qM (qM u3 qU) v3) (qM (qM u3 g10) v3)
          ((fun x => qM (qM u3 x) v3) '' c24 0 0)
          ((fun x => qM (qM u3 x) v3) '' c24 4 4) at hm
        rwa [hr0, hr1, hrc0, hrc3] at hm
      exact hedge_uniq hg5_6 hn6 hgn
        (hedge_gn_τ (c24 4 4) (c24_in 4 4) ((hg5_mem 4 4).mpr rfl)) hok34
    refine ⟨fun ⟨h01, h02, h12⟩ => ?_, by
      rintro ⟨rfl, rfl, rfl⟩
      have h01 := (hedge_g5 (c24 0 0) (c24 4 4)).mpr ⟨0, rfl, rfl⟩; have h02 := hedge_map hτ h01
      change edgeOk (τ qU) (τ g10) (τ '' c24 0 0) (τ '' c24 4 4) at h02
      rw [τ0, τ1, hτ00, hτ33] at h02
      have h12 := hedge_gn_τ (c24 4 4) (c24_in 4 4) ((hg5_mem 4 4).mpr rfl)
      rw [hτ33] at h12; exact ⟨h01, h02, h12⟩⟩
    obtain ⟨a, rfl, rfl⟩ := (hedge_g5 C₀ C₁).mp h01
    have hC2 : C₂ = τ '' c24 (3 * a + 4) (-(3 * a) - 1) :=
      hedge_uniq hg5_6 hn6 hgn h12 (hedge_gn_τ _ h01.2.2.1 h01.2.2.2.1)
    subst hC2; have h02' := hedge_map hτ h02
    change edgeOk (τ qU) (τ (p52 0)) (τ '' _) (τ '' _) at h02'; rw [τ0, τ2, Set.image_image] at h02'
    have hinv_im : (fun x => τ (τ x)) '' c24 (3 * a + 4) (-(3 * a) - 1) = c24 (3 * a + 4)
      (-(3 * a) - 1) := by
      simp [τ, cRef_i]
    rw [hinv_im] at h02'; obtain ⟨b, eb0, eb1⟩ := (hedge_g5 _ _).mp h02'
    obtain ⟨hab, _⟩ := cein eb1
    have hb : b = a := by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by simp)
    subst hb; have ha0 : _ = (0 : Fin 5) := coces eb0; subst ha0; exact ⟨rfl, rfl, hτ33⟩
  have htet_enum : ∀ {K₀ : Finset R4}, IsTet600 K₀ → ∀ v₃ ∈ K₀,
      ∃ Φ Ψ, Is Φ Ψ ∧ K₀ = {Φ qU, Φ g10, Φ (p52 0), Φ (p52 1)} ∧ Φ (p52 1) = v₃ := by
    intro K₀ hK₀ v₃ hv₃; have hc3 : (K₀.erase v₃).card = 3 := by rw [card_erase_of_mem hv₃, hK₀.1]
    obtain ⟨v₀, v₁, v₂, h01, h02, h12, he⟩ := card_eq_three.mp hc3
    have mem_of : ∀ {z}, z ∈ K₀.erase v₃ → z ∈ K₀ ∧ z ≠ v₃ := fun hz =>
      ⟨mem_of_mem_erase hz, (mem_erase.mp hz).1⟩
    obtain ⟨m0, n03⟩ := mem_of (he ▸ by simp : v₀ ∈ K₀.erase v₃)
    obtain ⟨m1, n13⟩ := mem_of (he ▸ by simp : v₁ ∈ K₀.erase v₃)
    obtain ⟨m2, n23⟩ := mem_of (he ▸ by simp : v₂ ∈ K₀.erase v₃)
    obtain ⟨Φ, Ψ, ha, e0, e1, e2, e3⟩ := teau (hK₀.2.1 _ m0) (hK₀.2.1 _ m1)
      (hK₀.2.1 _ m2) (hK₀.2.1 _ hv₃)
      ((hK₀.2.2 _ m0 _ m1 h01).trans hpe) ((hK₀.2.2 _ m0 _ m2 h02).trans hpe)
      ((hK₀.2.2 _ m0 _ hv₃ n03).trans hpe) ((hK₀.2.2 _ m1 _ m2 h12).trans hpe)
      ((hK₀.2.2 _ m1 _ hv₃ n13).trans hpe) ((hK₀.2.2 _ m2 _ hv₃ n23).trans hpe)
    refine ⟨Φ, Ψ, ha, ?_, e3⟩
    rw [e0, e1, e2, e3]; ext x
    refine ⟨fun hx => ?_, fun hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
    by_cases ex : x = v₃
    · simp [ex]
    · have : x ∈ ({v₀, v₁, v₂} : Finset R4) := he ▸ mem_erase.mpr ⟨ex, hx⟩
      simp only [mem_insert, mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    let S : Finset (Set R4) :=
      univ.image fun a : Fin 5 => (fun x => qM v x) '' c24 (3 * a) (-(3 * a))
    have hset : {C : Set R4 | I24 C ∧ v ∈ C} = (S : Set _) := by
      have ha := auqM hv h1_6; have hsimp : ∀ x, qM (qM v x) qU = qM v x := fun x => qM_1r _
      ext C; simp only [Set.mem_ofPred, S, coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range]
      refine ⟨fun ⟨hC, hvC⟩ => ?_, by
        rintro ⟨a, rfl⟩
        have hC' := auin ha (c24_in (3 * a) (-(3 * a))); simp only [hsimp] at hC'
        exact ⟨hC', qU, (qOmec (3 * a) (-(3 * a))).mpr rfl, qM_1r v⟩⟩
      have hC' := auin (ausy ha) hC; obtain ⟨a, b, hab⟩ := (i24_e _).mp hC'
      have hc1 : qK qU = qU := by funext r; fin_cases r <;> simp [qK, qU]
      have h1m : qU ∈ c24 a b := hab ▸ ⟨v, hvC, by dsimp only; rw [hc1, qM_1r, qCqM (d6_u hv)]⟩
      obtain ⟨rfl⟩ := (qOmec a b).mp h1m; refine ⟨2 * a, ?_⟩
      have ha3 : c24 (3 * (2 * a)) (-(3 * (2 * a))) = c24 a (-a) := by
        congr 1 <;> (fin_cases a <;> rfl)
      rw [ha3]
      have hcan : ∀ x, qM v (qM (qM (qK v) x) (qK qU)) = x := fun x => by
        rw [hc1, qM_1r, ← qM_a, qMqC (d6_u hv), qM_1l]
      simpa [Set.image_image, hcan] using congrArg ((fun x => qM v x) '' ·) hab.symm
    rw [hset, Set.ncard_coe_finset, card_image_of_injective]
    · simp
    · intro a b hab
      have uv := d6_u hv
      have : c24 (3 * a) (-(3 * a)) = c24 (3 * b) (-(3 * b)) := by
        have := congrArg ((fun x => qM (qK v) x) '' ·) hab
        simpa [Set.image_image, ← qM_a, qCqM uv, qM_1l] using this
      have h3 := (cein this).1
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h3 (by simp)
  · intro v₀ v₁ h0 h1 hd
    obtain ⟨Φ, Ψ, ha, rfl, rfl⟩ := edau h0 h1 (hd.trans hpe)
    let S : Finset (Set R4 × Set R4) :=
      univ.image fun a : Fin 5 => (Φ '' c24 (3 * a) (-(3 * a)), Φ '' c24 (3 * a + 4) (-(3 * a) - 1))
    have hset : {p : Set R4 × Set R4 | edgeOk (Φ qU) (Φ g10) p.1 p.2} =
        (S : Set _) := by
      ext ⟨C₀, C₁⟩; simp only [Set.mem_ofPred, S, coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range, Prod.mk.injEq]
      refine ⟨fun h => ?_, by
        rintro ⟨a, rfl, rfl⟩; exact hedge_map ha ((hedge_g5 _ _).mpr ⟨a, rfl, rfl⟩)⟩
      have hm := hedge_map (ausy ha) h; rw [ha.1, ha.1] at hm
      obtain ⟨a, e0, e1⟩ := (hedge_g5 _ _).mp hm
      exact ⟨a, by simpa [Set.image_image, ha.2.1] using congrArg (Φ '' ·) e0.symm,
        by simpa [Set.image_image, ha.2.1] using congrArg (Φ '' ·) e1.symm⟩
    change Set.ncard {p : Set R4 × Set R4 |
      edgeOk (Φ qU) (Φ g10) p.1 p.2} = 5
    rw [hset, Set.ncard_coe_finset, card_image_of_injective]
    · simp
    · intro a b hab
      have h0eq : c24 (3 * a) (-(3 * a)) = c24 (3 * b) (-(3 * b)) := by
        simpa [Set.image_image, ha.1] using congrArg (Ψ '' ·) (Prod.mk.inj hab).1
      have h3 := (cein h0eq).1; fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd h3 (by simp)
  · intro K₀ hK₀ v₃ hv₃
    obtain ⟨Φ, Ψ, ha, hKeq, rfl⟩ := htet_enum hK₀ v₃ hv₃
    have hinj := Function.LeftInverse.injective ha.1
    have hne : ∀ {x y}, x ≠ y → Φ x ≠ Φ y := fun h e => h (hinj e)
    have n03 : qU ≠ p52 1 := hne_phi (d6_u h1_6) ((mep5i _).mpr ⟨1, rfl⟩).2.1
    have n13 : g10 ≠ p52 1 := hne_phi (d6_u hg5_6) ((mep5i _).mpr ⟨1, rfl⟩).2.2
    have n23 : p52 0 ≠ p52 1 := fun h => absurd (p5in h) (by simp)
    have n01 : qU ≠ g10 := hne_phi (d6_u h1_6) h1g5
    have n02 : qU ≠ p52 0 := hne_phi (d6_u h1_6) ((mep5i _).mpr ⟨0, rfl⟩).2.1
    have n12 : g10 ≠ p52 0 := hne_phi (d6_u hg5_6) ((mep5i _).mpr ⟨0, rfl⟩).2.2
    have her : K₀.erase (Φ (p52 1)) = {Φ qU, Φ g10, Φ (p52 0)} := by
      rw [hKeq]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
      exact ⟨fun ⟨hx, h⟩ => by rcases h with rfl | rfl | rfl | rfl <;> simp [hx] at *,
        fun h => by
          rcases h with rfl | rfl | rfl
          · exact ⟨hne n03, by simp⟩
          · exact ⟨hne n13, by simp⟩
          · exact ⟨hne n23, by simp⟩⟩
    let f₀ : R4 → Set R4 := fun v =>
      if v = Φ qU then Φ '' c24 0 0
      else if v = Φ g10 then Φ '' c24 4 4
      else if v = Φ (p52 0) then Φ '' c24 2 2 else ∅
    suffices hset : {f : R4 → Set R4 |
        (∀ v, v ∉ K₀.erase (Φ (p52 1)) → f v = ∅) ∧
        (∀ v ∈ K₀.erase (Φ (p52 1)), I24 (f v) ∧ v ∈ f v) ∧
        ∀ u ∈ K₀.erase (Φ (p52 1)), ∀ v ∈ K₀.erase (Φ (p52 1)),
          ∀ K : Finset R4, IsTet600 K → u ∈ K → v ∈ K →
            (tetDual u K ∈ f u ↔ tetDual v K ∈ f v)} = {f₀} by
      rw [hset, Set.ncard_singleton]
    obtain ⟨t01, t02, t12⟩ := (htri_std _ _ _).mpr ⟨rfl, rfl, rfl⟩
    have m01 := hedge_map ha t01; have m02 := hedge_map ha t02; have m12 := hedge_map ha t12
    have f₀0 : f₀ (Φ qU) = Φ '' c24 0 0 := by simp [f₀]
    have f₀1 : f₀ (Φ g10) = Φ '' c24 4 4 := by simp [f₀, hne n01.symm]
    have f₀2 : f₀ (Φ (p52 0)) = Φ '' c24 2 2 := by simp [f₀, hne n02.symm, hne n12.symm]
    ext f; simp only [Set.mem_ofPred, Set.mem_singleton_iff, her]
    refine ⟨fun ⟨hout, hin, hpair⟩ => ?_, by
      rintro rfl
      refine ⟨fun v hv => by
          simp only [mem_insert, mem_singleton, not_or] at hv; simp [f₀, hv.1, hv.2.1, hv.2.2],
        fun v hv => by
          simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl
          · rw [f₀0]; exact ⟨m01.1, m01.2.1⟩
          · rw [f₀1]; exact ⟨m01.2.2.1, m01.2.2.2.1⟩
          · rw [f₀2]; exact ⟨m02.2.2.1, m02.2.2.2.1⟩,
        fun u hu v hv K hKt huK hvK => by
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · rfl
          · rw [f₀0, f₀1]; exact m01.2.2.2.2 K hKt huK hvK
          · rw [f₀0, f₀2]; exact m02.2.2.2.2 K hKt huK hvK
          · rw [f₀1, f₀0]; exact (m01.2.2.2.2 K hKt hvK huK).symm
          · rfl
          · rw [f₀1, f₀2]; exact m12.2.2.2.2 K hKt huK hvK
          · rw [f₀2, f₀0]; exact (m02.2.2.2.2 K hKt hvK huK).symm
          · rw [f₀2, f₀1]; exact (m12.2.2.2.2 K hKt hvK huK).symm
          · rfl⟩⟩
    have has := ausy ha
    have mk_ok : ∀ {x y}, Φ x ∈ ({Φ qU, Φ g10, Φ (p52 0)} : Finset _) →
        Φ y ∈ ({Φ qU, Φ g10, Φ (p52 0)} : Finset _) →
        edgeOk x y (Ψ '' f (Φ x)) (Ψ '' f (Φ y)) := fun hx hy => by
      have hm := hedge_map has ⟨(hin _ hx).1, (hin _ hx).2, (hin _ hy).1, (hin _ hy).2,
        hpair _ hx _ hy⟩
      rwa [ha.1, ha.1] at hm
    obtain ⟨e0, e1, e2⟩ := (htri_std _ _ _).mp
      ⟨mk_ok (by simp) (by simp), mk_ok (by simp) (by simp), mk_ok (by simp) (by simp)⟩
    have im_eq : ∀ {S D}, Ψ '' S = D → S = Φ '' D := fun h => by
      simpa [Set.image_image, ha.2.1] using congrArg (Φ '' ·) h
    funext v
    by_cases hv : v ∈ ({Φ qU, Φ g10, Φ (p52 0)} : Finset _)
    · simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [f₀0]; exact im_eq e0
      · rw [f₀1]; exact im_eq e1
      · rw [f₀2]; exact im_eq e2
    · rw [hout v hv]
      simp only [mem_insert, mem_singleton, not_or] at hv; simp [f₀, hv.1, hv.2.1, hv.2.2]
  · rintro K₀ hK₀ ⟨X, C, hC, hX⟩
    obtain ⟨v₃, hv₃⟩ := card_pos.mp (by rw [hK₀.1]; norm_num)
    obtain ⟨Φ, Ψ, ha, hKeq, _⟩ := htet_enum hK₀ v₃ hv₃; have has := ausy ha
    have mk_ok : ∀ {x y}, Φ x ∈ K₀ → Φ y ∈ K₀ →
        edgeOk x y (Ψ '' C (Φ x)) (Ψ '' C (Φ y)) := fun hx hy => by
      have hm := hedge_map has ⟨(hC _ hx).1, (hC _ hx).2, (hC _ hy).1, (hC _ hy).2,
        fun K hKt hxK hyK => (hX _ hx K hKt hxK).symm.trans (hX _ hy K hKt hyK)⟩
      rwa [ha.1, ha.1] at hm
    have m0 : Φ qU ∈ K₀ := by rw [hKeq]; simp
    have m1 : Φ g10 ∈ K₀ := by rw [hKeq]; simp
    have m2 : Φ (p52 0) ∈ K₀ := by rw [hKeq]; simp
    have m3 : Φ (p52 1) ∈ K₀ := by rw [hKeq]; simp
    have hC0_zero : Ψ '' C (Φ qU) = c24 0 0 :=
      ((htri_std _ _ _).mp ⟨mk_ok m0 m1, mk_ok m0 m2, mk_ok m1 m2⟩).1
    have f0 : ρ (-1) qU = qU := by dsimp [ρ]; rw [qM_1r, g5P_a, add_neg_cancel]; rfl
    have f1 : ρ (-1) g10 = g10 := hρ_g10 _; have f3 : ρ (-1) (p52 1) = p52 0 := p5co (-1) 1
    have r01 := hedge_map (hρ_aut (-1)) (mk_ok m0 m1); rw [f0, f1] at r01
    have r03 := hedge_map (hρ_aut (-1)) (mk_ok m0 m3); rw [f0, f3] at r03
    have r13 := hedge_map (hρ_aut (-1)) (mk_ok m1 m3); rw [f1, f3] at r13
    have hC0_one : ρ (-1) '' (Ψ '' C (Φ qU)) = c24 0 0 := ((htri_std _ _ _).mp ⟨r01, r03, r13⟩).1
    rw [hC0_zero, hρ_cell] at hC0_one; exact absurd (cein hC0_one).1 (by simp)
private lemma spbai {o : R5} {e : Fin 4 → R5}
    (hf : OTF o e) (R : ℝ) (u : R4) :
    mI o (sL o e R u) = -cosh R := by
  have h := sL_in hf 0 R 0 u; have h0 : sL o e 0 0 = o := by funext k; simp [sphereLift]
  rw [h0, cosh_zero, sinh_zero] at h; linarith
private lemma sc_ei {s : ℝ} {P : Finset R5}
    {o : R5} {e : Fin 4 → R5} {R : ℝ}
    (hs : 0 < s) (hR : 0 < R) (hf : OTF o e)
    (hPset : (↑P : Set R5) = sL o e R '' {u | D6 u})
    (hmin : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → s ≤ hD x y)
    (hatt : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ hD x y = s) :
    cosh s = 1 + sinh R ^ 2 * (1 - phi / 2) ∧
    (s = sS → R = sS) ∧
    ∀ u v, D6 u → D6 v → (pE P (sL o e R u) (sL o e R v) ↔ eD u v = phi / 2) := by
  have hsh : 0 < sinh R := sinh_pos_iff.mpr hR; have hch : 0 < cosh R := cosh_pos R
  have hinj := sL_inj hf hR
  have hmemP : ∀ u, D6 u → sL o e R u ∈ P := fun u hu => mem_coe.mp (hPset ▸ ⟨u, hu, rfl⟩)
  have hH4 : ∀ u, D6 u → sL o e R u ∈ H4 := fun u hu => sL_H4 hf R (d6_u hu)
  have hcd : ∀ u v, -mI (sL o e R u) (sL o e R v) =
      1 + sinh R ^ 2 * (1 - eD u v) := fun u v => by
    rw [sL_in hf R R u v]; nlinarith [cosh_sq_sub_sinh_sq R]
  have hcs_eq : cosh s = 1 + sinh R ^ 2 * (1 - phi / 2) := by
    have h1 : D6 qU := Or.inl d24_1; have hg := g10_6
    have hle : cosh s ≤ 1 + sinh R ^ 2 * (1 - phi / 2) := by
      have hne : sL o e R qU ≠ sL o e R g10 := fun h => by
        have := congrFun (hinj h) 2; norm_num [qU, g10] at this
      have hm := cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hs.le)
        (Set.mem_Ici.mpr (hd_nn (hH4 _ h1) (hH4 _ hg)))
        (hmin _ (hmemP _ h1) _ (hmemP _ hg) hne)
      rw [ch_d (hH4 _ h1) (hH4 _ hg), hcd,
        show eD qU g10 = phi / 2 by dsimp [eD, euclidDot, qU, g10]; ring] at hm
      exact hm
    rcases hatt with ⟨x, hxP, y, hyP, hxy, hdxy⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u, D6 u ∧ sL o e R u = x :=
      (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr hxP
    obtain ⟨v, hv, rfl⟩ : ∃ v, D6 v ∧ sL o e R v = y :=
      (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr hyP
    have heq := (hyeqi (hH4 u hu) (hH4 v hv) hs.le).mp hdxy; rw [hcd] at heq
    nlinarith [d6_le hu hv fun h => hxy (h ▸ rfl), sq_nonneg (sinh R)]
  have hRs : s = sS → R = sS := fun hss => by
    subst hss; have h1 := cosh_sq_sub_sinh_sq sS; have h2 := cosh_sq_sub_sinh_sq R
    rw [ch_sS] at hcs_eq h1; dsimp only [phi] at hcs_eq
    have hsh2 : sinh R ^ 2 = sinh sS ^ 2 := by
      have e1 : sinh R ^ 2 * (3 - sqrt 5) = 4 * (1 + sqrt 5) := by linarith
      have : sinh R ^ 2 * 4 = 4 * (1 + sqrt 5) * (3 + sqrt 5) := by
        calc sinh R ^ 2 * 4
            = sinh R ^ 2 * (3 - sqrt 5) * (3 + sqrt 5) := by nlinarith [sq_s5]
          _ = 4 * (1 + sqrt 5) * (3 + sqrt 5) := by rw [e1]
      nlinarith [sq_s5]
    exact cosh_strictMonoOn.injOn (Set.mem_Ici.mpr hR.le) (Set.mem_Ici.mpr sS_p.le)
      (by have : cosh R ^ 2 = cosh sS ^ 2 :=
        by linarith [cosh_sq_sub_sinh_sq sS]
          nlinarith [cosh_pos R, cosh_pos sS])
  refine ⟨hcs_eq, hRs, fun u v hu hv => ⟨fun ⟨_, _, hne_uv, n, hnn, hpos, hzero⟩ => ?_, fun hd =>
    ?_⟩⟩
  · have huv : u ≠ v := fun h => hne_uv (h ▸ rfl)
    let M : ℝ := cosh R * mI n o; let m : R4 := fun i => -sinh R * mI n (e i)
    have heval : ∀ w, mI n (sL o e R w) = M - eD m w := fun w => by
      dsimp [M, m, sL, sphereLift, mI, minkowskiInner, eD, euclidDot]; ring
    have hle : ∀ w, D6 w → eD m w ≤ M := fun w hw => by linarith [hpos _ (hmemP w hw), heval w]
    have hmu : eD m u = M := by
      have := (hzero _ (hmemP u hu)).mp (Or.inl rfl); linarith [heval u]
    have hmv : eD m v = M := by
      have := (hzero _ (hmemP v hv)).mp (Or.inr rfl); linarith [heval v]
    have hM : 0 ≤ M := by
      have := hle (fun k => -u k) (hu.elim (fun h => Or.inl (d24_n h)) (fun h => Or.inr (snne h)))
      have he : eD m (fun k => -u k) = -eD m u := by dsimp [eD, euclidDot]; ring
      linarith
    have hm_ne : m ≠ 0 := fun hm0 => by
      have hM0 : M = 0 := by rw [← hmu, hm0]; simp [euclidDot]
      obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({u, v} : Finset _)) (t := f2I)
        (lt_of_le_of_lt Finset.card_le_two (by rw [cafi2]; norm_num))
      simp only [m_f2I, mem_insert, mem_singleton, not_or] at hw
      have hz : mI n (sL o e R w) = 0 := by
        rw [heval w, hM0, hm0]; simp [euclidDot]
      rcases (hzero _ (hmemP w hw.1)).mpr hz with e | e
      · exact hw.2.1 (hinj e)
      · exact hw.2.2 (hinj e)
    by_contra hnp
    have huv_le : eD u v ≤ 1 / 2 := by
      have hs5 := s5_bd; rcases d6_sp hu hv with d | d | d | d | d | d | d | d | d
      · exact (huv ((undoe (d6_u hu) (d6_u hv)).mp d)).elim
      · exact (hnp d).elim
      all_goals linarith [show phi = (1 + sqrt 5) / 2 from rfl, show iq = (sqrt 5 - 1) / 2 from rfl]
    have hcs : 4 * M ^ 2 ≤ 3 * eD m m := by
      let s : R4 := fun k => u k + v k
      have hms : eD m s = 2 * M := by
        have : eD m s = eD m u + eD m v := by dsimp [s, eD, euclidDot]; ring
        linarith
      have hss : eD s s ≤ 3 := by
        have uu := d6_u hu; have vv := d6_u hv
        have : eD s s = eD u u + eD v v + 2 * eD u v := by
          dsimp [s, eD, euclidDot]; ring
        linarith
      have hlag : eD m m * eD s s - eD m s ^ 2 =
          (m 0 * s 1 - m 1 * s 0) ^ 2 + (m 0 * s 2 - m 2 * s 0) ^ 2 +
          (m 0 * s 3 - m 3 * s 0) ^ 2 + (m 1 * s 2 - m 2 * s 1) ^ 2 +
          (m 1 * s 3 - m 3 * s 1) ^ 2 + (m 2 * s 3 - m 3 * s 2) ^ 2 := by
        dsimp [eD, euclidDot]; ring
      have h1 : eD m s ^ 2 ≤ eD m m * eD s s := by
        have : 0 ≤ eD m m * eD s s - eD m s ^ 2 := by rw [hlag]; positivity
        linarith
      have hmm : 0 ≤ eD m m := by
        dsimp only [eD, euclidDot]
        linarith [sq_nonneg (m 0), sq_nonneg (m 1), sq_nonneg (m 2), sq_nonneg (m 3)]
      rw [hms] at h1; nlinarith
    linarith [sc_cb hM hm_ne hle]
  · have huv : u ≠ v := fun h => by
      subst h; rw [d6_u hu] at hd; dsimp [phi] at hd; linarith [s5_bd.2]
    let a : R4 := u + v
    let n₀ : R5 := (-(1 + phi / 2) * sinh R) • o +
      (-cosh R) • (fun k => a 0 * e 0 k + a 1 * e 1 k + a 2 * e 2 k + a 3 * e 3 k)
    have haa : eD a a = 2 + phi := by
      have uu := d6_u hu; have vv := d6_u hv; dsimp [a, eD, euclidDot] at uu vv hd ⊢; linarith
    have hn0_pos : 0 < mI n₀ n₀ := by
      have htt : mI (fun k => a 0 * e 0 k + a 1 * e 1 k + a 2 * e 2 k + a 3 * e 3 k)
          (fun k => a 0 * e 0 k + a 1 * e 1 k + a 2 * e 2 k + a 3 * e 3 k) = 2 + phi :=
        (fr_ti hf a a).trans haa
      have hot := fr_ot hf a; have h0 := hf.1.1
      have hval : mI n₀ n₀ =
          (2 + phi) * cosh R ^ 2 - (1 + phi / 2) ^ 2 * sinh R ^ 2 := by
        dsimp only [n₀]; rw [mI_al, mI_sl, mI_sl, mI_c o, mI_al, mI_sl, mI_sl,
          mI_c _ (_ + _), mI_al, mI_sl, mI_sl, mE h0, hot, mI_c _ o, hot, htt]; ring
      rw [hval]; have : cosh R ^ 2 = 1 + sinh R ^ 2 := by linarith [cosh_sq_sub_sinh_sq R]
      have hp3 : phi < 2 := by dsimp [phi]; linarith [s5_bd.2]
      rw [this]; nlinarith [ph_sq, ph_p, sq_nonneg (sinh R)]
    have heval : ∀ w, mI n₀ (sL o e R w) =
        cosh R * sinh R * (1 + phi / 2 - eD u w - eD v w) := fun w => by
      let ta : R5 := fun k => a 0 * e 0 k + a 1 * e 1 k + a 2 * e 2 k + a 3 * e 3 k
      let tw : R5 := fun k => w 0 * e 0 k + w 1 * e 1 k + w 2 * e 2 k + w 3 * e 3 k
      have hsLw : sL o e R w = cosh R • o + sinh R • tw := by
        funext k; dsimp [sL, sphereLift, tw]
      have hn0e : n₀ = (-(1 + phi / 2) * sinh R) • o + (-cosh R) • ta := rfl
      have h0 : mI o o = -1 := hf.1.1
      have hot : mI o ta = 0 := fr_ot hf a
      have how : mI o tw = 0 := fr_ot hf w
      have htw : mI ta tw = eD u w + eD v w :=
        (fr_ti hf a w).trans (by dsimp [a, eD, euclidDot]; ring)
      rw [hn0e, hsLw, mI_al, mI_sl, mI_sl, mI_c o, mI_al, mI_sl, mI_sl,
        mI_c ta, mI_al, mI_sl, mI_sl, h0, mI_c tw, how, hot, mI_c tw, htw]; ring
    let c : ℝ := 1 / sqrt (mI n₀ n₀); have hc : 0 < c := one_div_pos.mpr (sqrt_pos.mpr hn0_pos)
    refine ⟨hmemP u hu, hmemP v hv, fun h => huv (hinj h), c • n₀, ?_, fun z hz => ?_,
      fun z hz => ?_⟩
    · simp only [mI_]; rw [mI_sl, mI_c, mI_sl]
      dsimp only [c]; have hsq := sq_sqrt hn0_pos.le
      field_simp [(sqrt_pos.mpr hn0_pos).ne']; linarith
    · obtain ⟨w, hw, rfl⟩ : ∃ w, D6 w ∧ sL o e R w = z :=
        (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr hz
      simp only [mI_]; rw [mI_sl, heval w]
      by_cases wu : w = u
      · subst wu; rw [d6_u hu, eD_c v w, hd]
        exact mul_nonneg hc.le (mul_nonneg (mul_pos hch hsh).le (by linarith))
      · by_cases wv : w = v
        · subst wv; rw [d6_u hv, hd]
          exact mul_nonneg hc.le (mul_nonneg (mul_pos hch hsh).le (by linarith))
        · have l1 := d6_le hu hw (Ne.symm wu)
          have l2 := d6_le hv hw (Ne.symm wv)
          have hp2 : phi < 2 := by dsimp [phi]; linarith [s5_bd.2]
          exact mul_nonneg hc.le (mul_nonneg (mul_pos hch hsh).le (by linarith))
    · obtain ⟨w, hw, rfl⟩ : ∃ w, D6 w ∧ sL o e R w = z :=
        (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr hz
      simp only [mI_]; rw [mI_sl, heval w]; refine ⟨fun h => ?_, fun h0 => ?_⟩
      · rcases h with h | h
        · rw [hinj h, d6_u hu, eD_c v u, hd]; ring
        · rw [hinj h, d6_u hv, hd]; ring
      · by_contra hnor
        have wu : w ≠ u := fun e => hnor (by subst e; exact Or.inl rfl)
        have wv : w ≠ v := fun e => hnor (by subst e; exact Or.inr rfl)
        have l1 := d6_le hu hw wu.symm; have l2 := d6_le hv hw wv.symm
        have hp2 : phi < 2 := by dsimp [phi]; linarith [s5_bd.2]
        linarith [mul_pos hc (mul_pos (mul_pos hch hsh)
          (show 0 < 1 + phi / 2 - euclidDot u w - euclidDot v w by linarith))]
private lemma hc_ri {T : Set (Finset R5)}
    (hT : CH T) {v : R5} {P₀ : Finset R5}
    (hP₀ : P₀ ∈ T) (hvP₀ : v ∈ P₀) {e : Fin 4 → R5}
    (hfe : OTF v e) {c : R4} (hcu : eD c c = 1) :
    ∃ t > 0, ∃ P ∈ T, v ∈ P ∧ sL v e t c ∈ hH P := by
  classical
  rcases hT with ⟨_, hTcell, hTcov, _, hTloc, hTface⟩; obtain ⟨r₀, hr₀, hfin⟩ := hTloc v hfe.1
  have havoid : ∀ Q ∈ T, v ∉ Q →
      ∃ δ > 0, ∀ x ∈ hH Q, 1 + δ ≤ -mI v x := by
    intro Q hQT hvQ; have hQH : (↑Q : Set R5) ⊆ H4 := (hTcell Q hQT).1
    have hv_not : v ∉ hH Q := fun hv_in => by
      have hne_PQ : P₀ ≠ Q := fun e => hvQ (e ▸ hvP₀)
      obtain ⟨F, hFmem, hFint, hFsup⟩ := hTface P₀ hP₀ Q hQT hne_PQ
      have hvP_hull : v ∈ hH P₀ := ⟨hfe.1, fun w => if w = v then 1 else 0,
        fun w _ => by dsimp only; split_ifs <;> norm_num, by simp [hvP₀]⟩
      rcases (show v ∈ hH F by dsimp only [hH]; rw [← hFint]; exact ⟨hvP_hull, hv_in⟩) with ⟨_, w,
        _, hvw⟩
      by_cases hFne : F.Nonempty
      · obtain ⟨_, n, _, hn_nn, hn_z⟩ := (hFsup hFne).1
        have hnv_pos : 0 < mI n v := lt_of_le_of_ne (hn_nn v hvP₀) fun eq0 =>
          hvQ ((hFmem v).mp ((hn_z v hvP₀).mpr eq0.symm)).2
        have hnv0 : mI n v = 0 := by
          rw [hvw, mI_sr]
          exact sum_eq_zero fun u hu => by
            rw [mI_c, mI_sl, mI_c]; dsimp only [mI]
            rw [(hn_z u ((hFmem u).mp hu).1).mp hu, mul_zero]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, sum_empty] at hvw
        have := hfe.1.2; rw [hvw] at this; simp at this
    let S : Set (Q → ℝ) := {w | (∀ y : Q, 0 ≤ w y) ∧ ∑ y : Q, w y ≤ 1}
    have hbox : IsCompact (Set.pi Set.univ fun _ : Q => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hS_cl : IsClosed S := by
      have h1 : IsClosed {w : Q → ℝ | ∀ y : Q, 0 ≤ w y} := by
        rw [show {w : Q → ℝ | ∀ y : Q, 0 ≤ w y} = ⋂ y : Q, {w | 0 ≤ w y} by ext; simp]
        exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
      exact h1.inter (isClosed_le
        (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const)
    have hS_cp : IsCompact S := hbox.of_isClosed_subset hS_cl fun w ⟨h0, h1⟩ y _ =>
      ⟨h0 y, (Finset.single_le_sum (fun z _ => h0 z) (mem_univ y)).trans h1⟩
    let Φs : (Q → ℝ) → R5 := fun w => ∑ y : Q, w y • (y : R5)
    have hΦs_c : Continuous Φs :=
      continuous_finsetSum _ fun y _ => (continuous_apply y).smul continuous_const
    let K : Set R5 := (Φs '' S) ∩ {x | mI x x = -1 ∧ 0 ≤ x 0}
    have hK_cp : IsCompact K := (hS_cp.image hΦs_c).inter_right
      ((isClosed_eq (by unfold mI minkowskiInner; fun_prop) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 0)))
    have hhull_sub : hH Q ⊆ K := by
      rintro x ⟨hxH, w, hw, hxw⟩
      refine ⟨⟨fun y => w y.1, ⟨fun y => hw y.1 y.2, ?_⟩, ?_⟩, hxH.1, le_of_lt hxH.2⟩
      · have hxx : -1 = ∑ y ∈ Q, ∑ z ∈ Q, w y * w z * mI y z := by
          rw [← mE hxH.1]; (conv_lhs => rw [hxw]); rw [mI_sr]
          refine sum_congr rfl fun y _ => ?_
          rw [mI_c, mI_sl, mI_sr, mul_sum]
          exact sum_congr rfl fun z _ => by
            rw [mI_c, mI_sl, mI_c]; ring
        have hle : ∑ y ∈ Q, ∑ z ∈ Q, w y * w z * mI y z ≤ -(∑ y ∈ Q, w y) ^ 2 := by
          have hsq : -(∑ y ∈ Q, w y) ^ 2 = ∑ y ∈ Q, ∑ z ∈ Q, -(w y * w z) := by
            rw [sq, sum_mul, ← Finset.sum_neg_distrib]
            exact sum_congr rfl fun y _ => by rw [mul_sum, Finset.sum_neg_distrib]
          rw [hsq]; exact sum_le_sum fun y hy => sum_le_sum fun z hz => by
            nlinarith [mul_nonneg (hw y hy) (hw z hz), h4inl (hQH hy) (hQH hz)]
        have hsum : ∑ y : Q, w y.1 = ∑ y ∈ Q, w y := Finset.sum_coe_sort Q w
        rw [hsum]; nlinarith [sum_nonneg hw]
      · change ∑ y : Q, w y.1 • (y : R5) = x
        rw [hxw]; exact Finset.sum_coe_sort Q fun y => w y • y
    have hK_sub : K ⊆ hH Q := by
      rintro x ⟨⟨w, ⟨hw0, _⟩, rfl⟩, hnn, hx0⟩
      refine ⟨⟨hnn, lt_of_le_of_ne hx0 fun eq0 => by
          dsimp [mI, minkowskiInner] at hnn; rw [← eq0] at hnn
          nlinarith [sq_nonneg (Φs w 1), sq_nonneg (Φs w 2),
            sq_nonneg (Φs w 3), sq_nonneg (Φs w 4)]⟩,
        fun y => if hy : y ∈ Q then w ⟨y, hy⟩ else 0,
        fun y hy => by dsimp only; rw [dif_pos hy]; exact hw0 ⟨y, hy⟩, ?_⟩
      change Φs w = ∑ y ∈ Q, (if hy : y ∈ Q then w ⟨y, hy⟩ else 0) • y; dsimp only [Φs]
      rw [← Finset.sum_coe_sort Q (fun y => (if hy : y ∈ Q then w ⟨y, hy⟩ else 0) • y)]
      exact sum_congr rfl fun y _ => by rw [dif_pos y.2]
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun x hx => (Set.notMem_empty x (hKe ▸ hhull_sub hx)).elim⟩
    · have hfc : Continuous (fun x : R5 => -mI v x) := by
        unfold mI minkowskiInner; fun_prop
      obtain ⟨x₀, hx₀K, hmin⟩ := hK_cp.exists_isMinOn hKne hfc.continuousOn
      have hx₀H : x₀ ∈ H4 := (hK_sub hx₀K).1
      have hgt1 : 1 < -mI v x₀ :=
        lt_of_le_of_ne (by linarith [h4inl hfe.1 hx₀H]) fun eq1 =>
          hv_not ((h4ine hfe.1 hx₀H).mp (by linarith) ▸ hK_sub hx₀K)
      exact ⟨-mI v x₀ - 1, by linarith, fun x hx => by
        have hm : -mI v x₀ ≤ -mI v x := hmin (hhull_sub hx); linarith⟩
  let bad := hfin.toFinset.filter fun Q => v ∉ Q
  have hbad : ∀ Q ∈ bad, ∃ δ > 0, ∀ x ∈ hH Q, 1 + δ ≤ -mI v x := fun Q hQ => by
    rcases mem_filter.mp hQ with ⟨h1, h2⟩; exact havoid Q (hfin.mem_toFinset.mp h1).1 h2
  choose fδ hfδ using hbad
  have hδ_ex : ∃ δ₁ > 0, ∀ Q ∈ bad, ∀ x ∈ hH Q, 1 + δ₁ ≤ -mI v x := by
    by_cases hne : bad.Nonempty
    · refine ⟨bad.attach.inf' hne.attach fun Q => fδ Q.1 Q.2,
        (Finset.lt_inf'_iff _).mpr fun Q _ => (hfδ Q.1 Q.2).1, fun Q hQ x hx => ?_⟩
      have hle : bad.attach.inf' hne.attach (fun R => fδ R.1 R.2) ≤ fδ Q hQ :=
        Finset.inf'_le _ (Finset.mem_attach bad ⟨Q, hQ⟩)
      linarith [(hfδ Q hQ).2 x hx]
    · exact ⟨1, one_pos, fun Q hQ => (hne ⟨Q, hQ⟩).elim⟩
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := hδ_ex
  have hcc : ContinuousAt cosh 0 := Real.continuous_cosh.continuousAt
  rw [Metric.continuousAt_iff] at hcc
  obtain ⟨η, hη, hη_lt⟩ := hcc (min (cosh r₀ - 1) δ₁)
    (lt_min (by linarith [one_lt_cosh.mpr hr₀.ne']) hδ₁)
  let t : ℝ := min (η / 2) (r₀ / 2); have ht : 0 < t := lt_min (half_pos hη) (half_pos hr₀)
  have hγH : sL v e t c ∈ H4 := sL_H4 hfe t hcu
  have hct_lt : cosh t - 1 < min (cosh r₀ - 1) δ₁ := by
    have hd := hη_lt (show dist t 0 < η by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith [min_le_left (η / 2) (r₀ / 2)])
    rw [cosh_zero, Real.dist_eq, abs_of_pos (by linarith [one_lt_cosh.mpr ht.ne'])] at hd
    exact hd
  obtain ⟨P, hPT, hγP⟩ := hTcov (sL v e t c) hγH
  have hvγ : -mI v (sL v e t c) = cosh t := by
    rw [spbai hfe t c]; ring
  have hdγ : hD v (sL v e t c) < r₀ := by
    have : hD v (sL v e t c) = t := (hyeqi hfe.1 hγH ht.le).mpr hvγ
    linarith [min_le_right (η / 2) (r₀ / 2)]
  have hPf : P ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hPT, sL v e t c, hγP, hdγ⟩
  have hvP : v ∈ P := by
    by_contra hnv
    have := hδ₁_le P (mem_filter.mpr ⟨hPf, hnv⟩) _ hγP
    linarith [lt_of_lt_of_le hct_lt (min_le_right _ _)]
  exact ⟨t, ht, P, hPT, hvP, hγP⟩
private lemma no_f24 {v : R5} {e : Fin 4 → R5}
    (hfe : OTF v e) {c : R4} (hc : D24 c)
    {t : ℝ} (ht : 0 < t) {P : Finset R5} (hvP : v ∈ P)
    (hγP : sL v e t c ∈ hH P) (h5 : F5 sS P)
    (hmap : ∀ y ∈ P.erase v, ∃ u, D96 u ∧ sL v e sS u = y) : False := by
  classical
  have hss := sS_p; have hsh : 0 < sinh sS := sinh_pos_iff.mpr hss
  have hsh_t : 0 < sinh t := sinh_pos_iff.mpr ht; rcases hγP with ⟨_, w, hw, hγw⟩
  have h4c : (P.erase v).card = 4 := by rw [card_erase_of_mem hvP, h5.2.1]
  choose gu hgu using hmap
  let S : ℝ := ∑ y ∈ P.erase v, w y
  let U : R4 := fun i => ∑ y ∈ P.erase v, w y * (if hy : y ∈ P.erase v then gu y hy i else 0)
  have hcU : ∀ i : Fin 4, sinh t * c i = sinh sS * U i := fun i => by
    have eval_e : ∀ y ∈ P, mI (e i) y =
        if hy : y ∈ P.erase v then sinh sS * gu y hy i else 0 := by
      intro y hyP; by_cases hyv : y = v
      · rw [dif_neg (by simp [hyv]), hyv, mI_c]; dsimp only [mI]; rw [hfe.2.1 i]
      · have hye : y ∈ P.erase v := mem_erase.mpr ⟨hyv, hyP⟩
        rw [dif_pos hye]; have hsf := spfri hfe sS (gu y hye) i
        rwa [(hgu y hye).2] at hsf
    rw [← spfri hfe t c i, hγw, mI_sr]
    have hst : ∀ y ∈ P, mI (e i) (w y • y) = w y * mI (e i) y :=
      fun y _ => by rw [mI_c, mI_sl, mI_c]
    rw [sum_congr rfl hst, ← Finset.add_sum_erase _ _ hvP, eval_e v hvP,
      dif_neg (by simp), mul_zero, zero_add]
    dsimp only [U]; rw [mul_sum]; refine sum_congr rfl fun y hy => ?_
    rw [eval_e y (mem_of_mem_erase hy)]; simp only [dif_pos hy]; ring
  have hcu := ditwu hc
  have hcU_dot : sinh t = sinh sS * eD c U := by
    have : sinh t * eD c c = sinh sS * eD c U := by
      have e0 := hcU 0; have e1 := hcU 1; have e2 := hcU 2; have e3 := hcU 3
      dsimp only [eD, euclidDot]
      calc sinh t * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3)
          = c 0 * (sinh t * c 0) + c 1 * (sinh t * c 1) +
            c 2 * (sinh t * c 2) + c 3 * (sinh t * c 3) := by ring
        _ = c 0 * (sinh sS * U 0) + c 1 * (sinh sS * U 1) +
            c 2 * (sinh sS * U 2) + c 3 * (sinh sS * U 3) := by rw [e0, e1, e2, e3]
        _ = sinh sS * (c 0 * U 0 + c 1 * U 1 + c 2 * U 2 + c 3 * U 3) := by ring
    rwa [hcu, mul_one] at this
  have hcU_le : eD c U ≤ (phi / 2) * S := by
    have h1 : eD c U = ∑ y ∈ P.erase v,
        w y * (if hy : y ∈ P.erase v then eD c (gu y hy) else 0) := by
      dsimp only [eD, euclidDot, U]
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y hy => by simp only [dif_pos hy]; ring
    rw [h1]; dsimp only [S]; rw [mul_sum]; refine sum_le_sum fun y hy => ?_
    rw [dif_pos hy, mul_comm (phi / 2)]
    exact mul_le_mul_of_nonneg_left (d6_le (Or.inl hc)
      (Or.inr (hgu y hy).1) fun h => twdis hc (h ▸ (hgu y hy).1))
      (hw y (mem_of_mem_erase hy))
  have hUU_ge : (1 + 3 * (phi / 2)) / 4 * S ^ 2 ≤ eD U U := by
    let f4 : Fin 4 ≃ {y // y ∈ P.erase v} := (Fintype.equivFinOfCardEq (by simp [h4c])).symm
    let v4 : Fin 4 → R4 := fun a => gu (f4 a).1 (f4 a).2; let y4 : R4 := fun a => w (f4 a).1
    have hd4 : ∀ a b : Fin 4, eD (v4 a) (v4 b) = if a = b then 1 else phi / 2 := by
      intro a b; by_cases hab : a = b
      · subst hab; rw [if_pos rfl]; exact disnu (hgu _ _).1
      · rw [if_neg hab]
        have hne : (f4 a).1 ≠ (f4 b).1 := fun h => hab (f4.injective (Subtype.ext h))
        have hd := (hyeqi (h5.2.2.1 (mem_of_mem_erase (f4 a).2))
          (h5.2.2.1 (mem_of_mem_erase (f4 b).2)) hss.le).mp
          (h5.2.2.2 _ (mem_of_mem_erase (f4 a).2) _ (mem_of_mem_erase (f4 b).2) hne)
        rw [← (hgu _ (f4 a).2).2, ← (hgu _ (f4 b).2).2, sL_in hfe sS sS] at hd
        have hcs : cosh sS ^ 2 - cosh sS = (phi / 2) * sinh sS ^ 2 := by
          rw [show sinh sS ^ 2 = cosh sS ^ 2 - 1 by
            linarith [cosh_sq_sub_sinh_sq sS], ch_sS]
          dsimp [phi]; nlinarith [sq_s5]
        have hz : sinh sS ^ 2 * (eD (v4 a) (v4 b) - phi / 2) = 0 := by
          dsimp only [v4]; linarith [hd, hcs]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hsh.ne'))
    have hS4 : S = y4 0 + y4 1 + y4 2 + y4 3 := by
      rw [← Fin.sum_univ_four]; dsimp only [S, y4]; rw [← Finset.sum_attach (P.erase v)]
      exact (Equiv.sum_comp f4 fun z => w z.1).symm
    have hU4 : ∀ i, U i = ∑ a : Fin 4, y4 a * v4 a i := fun i => by
      dsimp only [U, y4, v4]; rw [← Finset.sum_attach (P.erase v)]
      refine (Equiv.sum_comp f4 fun z =>
        w z.1 * (if hy : z.1 ∈ P.erase v then gu z.1 hy i else 0)).symm.trans ?_
      exact sum_congr rfl fun a _ => by rw [dif_pos (f4 a).2]
    have hUU_val : eD U U = (1 - phi / 2) * (y4 0 ^ 2 + y4 1 ^ 2 + y4 2 ^ 2 + y4 3 ^ 2) +
        (phi / 2) * (y4 0 + y4 1 + y4 2 + y4 3) ^ 2 := by
      have hexp : eD U U =
          ∑ a : Fin 4, ∑ b : Fin 4, y4 a * y4 b * eD (v4 a) (v4 b) := by
        simp only [euclidDot, hU4, Fin.sum_univ_four]; ring
      rw [hexp]; simp [Fin.sum_univ_four, hd4]; ring
    rw [hUU_val, hS4]; have h1p : 0 ≤ 1 - phi / 2 := by dsimp [phi]; linarith [s5_bd.2]
    have hqm : 0 ≤ 4 * (y4 0 ^ 2 + y4 1 ^ 2 + y4 2 ^ 2 + y4 3 ^ 2) -
        (y4 0 + y4 1 + y4 2 + y4 3) ^ 2 := by
      have hid : 4 * (y4 0 ^ 2 + y4 1 ^ 2 + y4 2 ^ 2 + y4 3 ^ 2) -
          (y4 0 + y4 1 + y4 2 + y4 3) ^ 2 = (y4 0 - y4 1) ^ 2 + (y4 0 - y4 2) ^ 2 +
          (y4 0 - y4 3) ^ 2 + (y4 1 - y4 2) ^ 2 + (y4 1 - y4 3) ^ 2 + (y4 2 - y4 3) ^ 2 := by ring
      rw [hid]; positivity
    have := mul_nonneg h1p hqm; linarith
  have hUU_eq : sinh t ^ 2 = sinh sS ^ 2 * eD U U := by
    have : sinh t ^ 2 * eD c c = sinh sS ^ 2 * eD U U := by
      have e0 := hcU 0; have e1 := hcU 1; have e2 := hcU 2; have e3 := hcU 3
      dsimp only [eD, euclidDot]
      calc sinh t ^ 2 * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3)
          = (sinh t * c 0) ^ 2 + (sinh t * c 1) ^ 2 +
            (sinh t * c 2) ^ 2 + (sinh t * c 3) ^ 2 := by ring
        _ = (sinh sS * U 0) ^ 2 + (sinh sS * U 1) ^ 2 +
            (sinh sS * U 2) ^ 2 + (sinh sS * U 3) ^ 2 := by rw [e0, e1, e2, e3]
        _ = sinh sS ^ 2 * (U 0 * U 0 + U 1 * U 1 + U 2 * U 2 + U 3 * U 3) := by ring
    rwa [hcu, mul_one] at this
  have hcU_pos : 0 < eD c U :=
    pos_of_mul_pos_right (by linarith [hcU_dot, hsh_t] : 0 < sinh sS * eD c U) hsh.le
  have hS_pos : 0 < S := pos_of_mul_pos_right (lt_of_lt_of_le hcU_pos hcU_le) (by linarith [ph_p])
  have h1 : sinh t ≤ (sinh sS * S) * (phi / 2) := by
    have := mul_le_mul_of_nonneg_left hcU_le hsh.le; linarith [hcU_dot]
  have h1sq : sinh t ^ 2 ≤ (sinh sS * S) ^ 2 * (phi / 2) ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr h1) (by linarith [hsh_t, mul_pos hsh hS_pos, ph_p] :
      0 ≤ (sinh sS * S) * (phi / 2) + sinh t); linarith
  have h2sq : (sinh sS * S) ^ 2 * ((1 + 3 * (phi / 2)) / 4) ≤ sinh t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hUU_ge (sq_nonneg (sinh sS)); linarith [hUU_eq]
  have hgap : 0 < (1 + 3 * (phi / 2)) / 4 - (phi / 2) ^ 2 := by
    have : (1 + 3 * (phi / 2)) / 4 - (phi / 2) ^ 2 = phi / 8 := by linarith [ph_sq]
    linarith [ph_p]
  linarith [mul_pos (sq_pos_of_pos (mul_pos hsh hS_pos)) hgap]
private lemma o4_l {f : R4 → R4}
    (hf : ∀ a b, eD (f a) (f b) = eD a b)
    (α β : ℝ) (a b : R4) :
    f (fun k => α * a k + β * b k) = fun k => α * f a k + β * f b k := by
  let w : R4 := fun k => α * a k + β * b k; have h1 := hf w w; have h2 := hf w a; have h3 := hf w b
  have h4 := hf a a; have h5 := hf a b; have h6 := hf b b
  have h0 : eD (fun k => f w k - (α * f a k + β * f b k))
      (fun k => f w k - (α * f a k + β * f b k)) = 0 := by
    have e1 : eD (fun k => f w k - (α * f a k + β * f b k))
        (fun k => f w k - (α * f a k + β * f b k)) =
        eD (f w) (f w) - 2 * α * eD (f w) (f a) - 2 * β * eD (f w) (f b) +
        α ^ 2 * eD (f a) (f a) + 2 * α * β * eD (f a) (f b) +
        β ^ 2 * eD (f b) (f b) := by dsimp only [eD, euclidDot]; ring
    rw [e1, h1, h2, h3, h4, h5, h6]; dsimp only [eD, euclidDot, w]; ring
  exact eusus h0
private lemma sc_rc {v : R5} {e eP : Fin 4 → R5}
    {c c' : R4} {t : ℝ} {P : Finset R5}
    (hfe : OTF v e) (hfeP : OTF (sL v e sS c') eP)
    (hc : D24 c) (hc'24 : D24 c')
    (ht : 0 < t) (hγP : sL v e t c ∈ hH P)
    (hPH : (↑P : Set R5) ⊆ H4)
    (hPset : (↑P : Set R5) = sL (sL v e sS c') eP sS '' {u | D6 u})
    (hmin : ∀ y ∈ P, y ≠ v → sS ≤ hD v y) : c' = c := by
  have hss := sS_p; have hcs := ch_sS; have hsh : 0 < sinh sS := sinh_pos_iff.mpr hss
  have hsh_t : 0 < sinh t := sinh_pos_iff.mpr ht
  have hratio : cosh sS = (phi / 2) * (cosh sS + 1) := by
    rw [hcs]; dsimp only [phi]; nlinarith [sq_s5]
  rcases hγP with ⟨_, w, hw, hγw⟩
  let ec' : R5 := fun k => c' 0 * e 0 k + c' 1 * e 1 k + c' 2 * e 2 k + c' 3 * e 3 k
  have hy_bd : ∀ y ∈ P,
      (phi / 2) * sqrt (eD (fun i => mI (e i) y) (fun i => mI (e i) y)) ≤ mI ec' y := by
    intro y hyP; set zy : R4 := fun i => mI (e i) y; have hyH : y ∈ H4 := hPH hyP
    set ay : ℝ := -mI v y
    have hoy : -mI (sL v e sS c') y = cosh sS := by
      obtain ⟨x, _, rfl⟩ : ∃ x, D6 x ∧ sL (sL v e sS c') eP sS x = y :=
        (Set.ext_iff.mp hPset _).mp (mem_coe.mpr hyP)
      rw [spbai hfeP sS x]; ring
    have hecy : sinh sS * mI ec' y = cosh sS * (ay - 1) := by
      have : mI (sL v e sS c') y =
          cosh sS * mI v y + sinh sS * mI ec' y := by
        dsimp [sL, sphereLift, ec', mI, minkowskiInner]; ring
      linarith
    have hzy_le : eD zy zy ≤ ay ^ 2 - 1 := by
      have hye : y = ay • v + ∑ i : Fin 4, zy i • e i := by
        have h1 := frex hfe y; dsimp only [ay, zy]; simpa [mI_c (e _) y] using h1
      have hvv : mI y v = -ay := by dsimp only [ay]; rw [mI_c]; ring
      have hyy : mI y y = -ay ^ 2 + eD zy zy := by
        have : mI (ay • v + ∑ i : Fin 4, zy i • e i) y =
            -ay ^ 2 + eD zy zy := by
          rw [mI_al, mI_sl, mI_c v y, hvv, mI_c _ y, mI_sr]
          have h1 : ∀ i ∈ univ, mI y (zy i • e i) = zy i * zy i := fun i _ => by rw [mI_c, mI_sl]
          rw [sum_congr rfl h1, Fin.sum_univ_four]; dsimp [eD, euclidDot]; ring
        rwa [← hye] at this
      linarith [hyH.1]
    by_cases hyv : y = v
    · subst hyv
      have hay1 : ay = 1 := by dsimp [ay]; dsimp only [mI]; rw [hfe.1.1]; ring
      have hzy0 : eD zy zy = 0 := le_antisymm (by rw [hay1] at hzy_le; linarith)
        (by dsimp [eD, euclidDot]; nlinarith [sq_nonneg (zy 0), sq_nonneg (zy 1),
          sq_nonneg (zy 2), sq_nonneg (zy 3)])
      rw [hzy0, sqrt_zero, mul_zero]
      linarith [mul_left_cancel₀ hsh.ne' (by rw [hecy, hay1]; ring :
        sinh sS * minkowskiInner ec' y = sinh sS * 0)]
    · have hay_ge : cosh sS ≤ ay := ((cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hss.le)
          (Set.mem_Ici.mpr (hd_nn hfe.1 hyH))).mpr (hmin y hyP hyv)).trans_eq
          (ch_d hfe.1 hyH)
      have hc1 : 1 < cosh sS := by rw [hcs]; linarith [s5_bd.1]
      have hnn : 0 ≤ mI ec' y :=
        nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ sinh sS * mI ec' y) hsh
      have hzy0 : 0 ≤ eD zy zy := by
        dsimp [eD, euclidDot]; nlinarith [sq_nonneg (zy 0), sq_nonneg (zy 1),
          sq_nonneg (zy 2), sq_nonneg (zy 3)]
      have hsq_in : ((phi / 2) * sinh sS * sqrt (eD zy zy)) ^ 2 ≤
          (sinh sS * mI ec' y) ^ 2 := by
        rw [mul_pow, sq_sqrt hzy0, hecy]; have hcr := cosh_sq_sub_sinh_sq sS
        have h1 : (phi / 2) ^ 2 * (cosh sS ^ 2 - 1) * (cosh sS + 1) =
            cosh sS ^ 2 * (cosh sS - 1) := by
          calc (phi / 2) ^ 2 * (cosh sS ^ 2 - 1) * (cosh sS + 1)
              = ((phi / 2) * (cosh sS + 1)) ^ 2 * (cosh sS - 1) := by ring
            _ = cosh sS ^ 2 * (cosh sS - 1) := by rw [← hratio]
        have h3 : ((phi / 2) * sinh sS) ^ 2 * (ay ^ 2 - 1) * (cosh sS + 1) ≤
            (cosh sS * (ay - 1)) ^ 2 * (cosh sS + 1) := by
          have hsh2 : sinh sS ^ 2 = cosh sS ^ 2 - 1 := by linarith
          calc ((phi / 2) * sinh sS) ^ 2 * (ay ^ 2 - 1) * (cosh sS + 1)
              = ((phi / 2) ^ 2 * (cosh sS ^ 2 - 1) * (cosh sS + 1)) *
                  ((ay + 1) * (ay - 1)) := by rw [mul_pow, hsh2]; ring
            _ = cosh sS ^ 2 * (ay - 1) * ((cosh sS - 1) * (ay + 1)) := by
                rw [h1]; ring
            _ ≤ cosh sS ^ 2 * (ay - 1) * ((cosh sS + 1) * (ay - 1)) :=
                mul_le_mul_of_nonneg_left (by linarith)
                  (mul_nonneg (sq_nonneg _) (by linarith))
            _ = (cosh sS * (ay - 1)) ^ 2 * (cosh sS + 1) := by ring
        exact le_trans (mul_le_mul_of_nonneg_left hzy_le (sq_nonneg _))
          (le_of_mul_le_mul_right h3 (by linarith))
      have hle_m := le_of_sq_le_sq hsq_in (mul_nonneg hsh.le hnn)
      exact le_of_mul_le_mul_left (by linarith : sinh sS *
        ((phi / 2) * sqrt (eD zy zy)) ≤ sinh sS * mI ec' y) hsh
  have hsum_ec : sinh t * eD c' c = ∑ y ∈ P, w y * mI ec' y := by
    have hfl := spfri hfe t c
    have hlhs : mI ec' (sL v e t c) = sinh t * eD c' c := by
      have : ec' = ∑ i : Fin 4, c' i • e i := by funext k; simp [ec', Fin.sum_univ_four]
      rw [this, mI_c, mI_sr]
      have h1 : ∀ i ∈ univ, mI (sL v e t c) (c' i • e i) =
          c' i * (sinh t * c i) := fun i _ => by
        rw [mI_c, mI_sl, hfl i]
      rw [sum_congr rfl h1, Fin.sum_univ_four]; dsimp [eD, euclidDot]; ring
    rw [← hlhs, hγw, mI_sr]; exact sum_congr rfl fun y _ => by rw [mI_c ec', mI_sl, mI_c y]
  have hsum_tri : sinh t ≤ ∑ y ∈ P, w y * sqrt
      (eD (fun i => mI (e i) y) (fun i => mI (e i) y)) := by
    have hcu := ditwu hc
    have hci : ∀ i : Fin 4, sinh t * c i = ∑ y ∈ P, w y * mI (e i) y := by
      intro i; rw [← spfri hfe t c i, hγw, mI_sr]
      exact sum_congr rfl fun y _ => by rw [mI_c (e i), mI_sl, mI_c y]
    have hproj : sinh t =
        ∑ y ∈ P, w y * eD c (fun i => mI (e i) y) := by
      have : sinh t = c 0 * (sinh t * c 0) + c 1 * (sinh t * c 1) +
          c 2 * (sinh t * c 2) + c 3 * (sinh t * c 3) := by
        dsimp [eD, euclidDot] at hcu; nlinarith
      conv_lhs => rw [this, hci 0, hci 1, hci 2, hci 3]
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by dsimp [eD, euclidDot]; ring
    rw [hproj]; refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hw y hy)
    have hcs' := eucas c (fun i => mI (e i) y)
    rw [hcu, one_mul] at hcs'; exact le_sqrt_of_sq_le hcs'
  have h1 : (phi / 2) * sinh t ≤ sinh t * eD c' c := by
    rw [hsum_ec]
    calc (phi / 2) * sinh t
        ≤ (phi / 2) * ∑ y ∈ P, w y * sqrt (eD (fun i => mI (e i) y)
            (fun i => mI (e i) y)) :=
          mul_le_mul_of_nonneg_left hsum_tri (by linarith [ph_p])
      _ = ∑ y ∈ P, w y * ((phi / 2) * sqrt (eD (fun i => mI (e i) y)
            (fun i => mI (e i) y))) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ y ∈ P, w y * mI ec' y :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hy_bd y hy) (hw y hy)
  have hge_phi : phi / 2 ≤ eD c' c := le_of_mul_le_mul_left (by rwa [mul_comm] at h1) hsh_t
  by_contra hne_cc
  have hgt : 1 / 2 < eD c' c := lt_of_lt_of_le (by dsimp only [phi]; linarith [s5_bd.1]) hge_phi
  exact (i24_nd (c24_in 0 0)
    ⟨c', hc'24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩
    ⟨c, hc, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩).1
    (sidog (Or.inl hc'24) (Or.inl hc) hne_cc hgt)
private lemma sc_cl {o v : R5}
    {e₁ e₂ : Fin 4 → R5} {Q₁ Q₂ : Finset R5}
    (hf1 : OTF o e₁) (hf2 : OTF o e₂)
    (set1 : (↑Q₁ : Set R5) = sL o e₁ sS '' {u | D6 u})
    (set2 : (↑Q₂ : Set R5) = sL o e₂ sS '' {u | D6 u})
    (hv1 : v ∈ Q₁) (hv2 : v ∈ Q₂)
    (hlink : ∀ w, D6 w → ∀ z₁, D6 z₁ → sL o e₁ sS z₁ = v →
        eD z₁ w = phi / 2 → sL o e₁ sS w ∈ Q₂) : Q₁ = Q₂ := by
  let M : R4 → R4 := fun u i =>
    mI (e₂ i) (fun k => u 0 * e₁ 0 k + u 1 * e₁ 1 k + u 2 * e₁ 2 k + u 3 * e₁ 3 k)
  have hliftM : ∀ u, sL o e₁ sS u = sL o e₂ sS (M u) := fun u => by
    have hexp := frex hf2 (fun k => u 0 * e₁ 0 k + u 1 * e₁ 1 k + u 2 * e₁ 2 k + u 3 * e₁ 3 k)
    rw [fr_ot hf1 u] at hexp; funext k; have hk := congrFun hexp k
    simp only [neg_zero, zero_smul, Fin.sum_univ_four, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add] at hk
    dsimp only [sL, sphereLift, M]; rw [hk]
  have hMd : ∀ u w, eD (M u) (M w) = eD u w := fun u w => by
    have := sL_in hf1 sS sS u w; rw [hliftM u, hliftM w, sL_in hf2 sS sS] at this
    have hsh2 : sinh sS ^ 2 ≠ 0 := pow_ne_zero 2 (sinh_pos_iff.mpr sS_p).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show sinh sS ^ 2 *
      (eD (M u) (M w) - eD u w) = 0 by linarith)).resolve_left hsh2)
  obtain ⟨z₁, hz1, ez1⟩ : ∃ z₁, D6 z₁ ∧ sL o e₁ sS z₁ = v :=
    (Set.ext_iff.mp set1 _).mp (mem_coe.mpr hv1)
  obtain ⟨z₂, hz2, ez2⟩ : ∃ z₂, D6 z₂ ∧ sL o e₂ sS z₂ = v :=
    (Set.ext_iff.mp set2 _).mp (mem_coe.mpr hv2)
  have hMz1 : M z₁ = z₂ := sL_inj hf2 sS_p ((hliftM z₁).symm.trans (ez1.trans ez2.symm))
  have hM600 := o4st6 hMd hz1 hz2 hMz1 fun w hw hdw => by
    have hq2 : sL o e₁ sS w ∈ (↑Q₂ : Set _) := mem_coe.mpr (hlink w hw z₁ hz1 ez1 hdw)
    rw [set2, hliftM w] at hq2; rcases hq2 with ⟨w', hw', ew'⟩
    rwa [sL_inj hf2 sS_p ew'.symm]
  have hsub : Q₁ ⊆ Q₂ := Finset.coe_subset.mp (by
    rw [set1, set2]; rintro _ ⟨u, hu, rfl⟩; exact ⟨M u, hM600 u hu, (hliftM u).symm⟩)
  have hcard : ∀ (Q' : Finset R5) (e' : Fin 4 → R5), OTF o e' →
      (↑Q' : Set R5) = sL o e' sS '' {u | D6 u} →
      Q'.card = 120 := fun Q' e' hf' s' => by
    have hQe : Q' = f2I.image (sL o e' sS) := by
      ext y; rw [← mem_coe, s']; simp [m_f2I]
    rw [hQe, card_image_of_injective _ (sL_inj hf' sS_p), cafi2]
  exact eq_of_subset_of_card_le hsub (by rw [hcard Q₁ e₁ hf1 set1, hcard Q₂ e₂ hf2 set2])
private lemma no_gc (X : Finset R4 → Prop)
    (hcorona : ∀ x, D6 x → ∃ Cx : Set R4, I24 Cx ∧ x ∈ Cx ∧
        ∀ K : Finset R4, IsTet600 K → x ∈ K → (X K ↔ tetDual x K ∈ Cx)) : False := by
  classical
  have p0 := (mep5i _).mpr ⟨0, rfl⟩; have p1 := (mep5i _).mpr ⟨1, rfl⟩
  have hK0 : IsTet600 {qU, g10, p52 0, p52 1} := by
    have ne (a b : R4) (i : Fin 4) (h : a i ≠ b i) : a ≠ b := fun e => h (congrFun e i)
    have hp := ph_p; have hi := ip_p
    refine ⟨by
      rw [card_insert_of_notMem (by simp [ne qU g10 2 (by norm_num [qU, g10]),
            ne qU (p52 0) 2 (by norm_num [qU, p52, iC]),
            ne qU (p52 1) 3 (by norm_num [qU, p52, iC])]),
          card_insert_of_notMem (by simp [ne g10 (p52 0) 1 (by dsimp [g10, p52, iC]; linarith),
            ne g10 (p52 1) 3 (by norm_num [g10, p52, iC])]),
          card_pair (ne (p52 0) (p52 1) 3 (by norm_num [p52, iC]))],
      by simp only [mem_insert, mem_singleton]; rintro u (rfl | rfl | rfl | rfl)
         exacts [Or.inl d24_1, g10_6, p0.1, p1.1], ?_⟩
    have tr {x y : R4} (h : eD x y = phi / 2) :
        euclidDot x y = (1 + sqrt 5) / 4 ∧ euclidDot y x = (1 + sqrt 5) / 4 := by
      have ep : phi / 2 = (1 + sqrt 5) / 4 := by dsimp [phi]; ring
      exact ⟨ep ▸ h, ep ▸ (eD_c y x).trans h⟩
    have a1 := tr (show eD qU g10 = phi / 2 by simp [eD, euclidDot, qU, g10])
    have a2 := tr p0.2.1; have a3 := tr p1.2.1; have a4 := tr p0.2.2; have a5 := tr p1.2.2
    have a6 := tr ((p5adi 0 1).mpr (Or.inl rfl))
    simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) hn <;> first
      | exact (hn rfl).elim | exact a1.1 | exact a1.2 | exact a2.1 | exact a2.2
      | exact a3.1 | exact a3.2 | exact a4.1 | exact a4.2 | exact a5.1 | exact a5.2
      | exact a6.1 | exact a6.2
  let K₀ : Finset R4 := {qU, g10, p52 0, p52 1}
  choose C hC using fun x (hx : x ∈ K₀) => hcorona x (hK0.2.1 x hx)
  exact sixHundredCell_corona_threshold.2.2.2 K₀ hK0
    ⟨X, fun x => if hx : x ∈ K₀ then C x hx else ∅,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact ⟨(hC x hx).1, (hC x hx).2.1⟩,
      fun x hx K hK h => by dsimp only; rw [dif_pos hx]; exact (hC x hx).2.2 K hK h⟩
private lemma tr_a6 {x cF : R4}
    (hx : D6 x) (hcF : D6 cF)
    {rel : R4 → R4 → Prop}
    (hpair : ∀ y₁ y₂ u₁ u₂, rel y₁ u₁ → rel y₂ u₂ → eD u₁ u₂ = eD y₁ y₂)
    (hmap : ∀ y, D6 y → eD x y = phi / 2 → ∃ u, D6 u ∧ eD cF u = phi / 2 ∧ rel y u) :
    ∃ Ψ Ψinv : R4 → R4, (∀ z₁ z₂, eD (Ψ z₁) (Ψ z₂) = eD z₁ z₂) ∧
      (∀ w₁ w₂, eD (Ψinv w₁) (Ψinv w₂) = eD w₁ w₂) ∧
      (∀ z, Ψinv (Ψ z) = z) ∧ (∀ w, Ψ (Ψinv w) = w) ∧
      (∀ z, D6 z → D6 (Ψ z)) ∧
      (∀ w, D6 w → D6 (Ψinv w)) ∧
      Ψ x = cF ∧
      (∀ y u, D6 y → eD x y = phi / 2 → eD cF u = phi / 2 → rel y u → Ψ y = u) := by
  let v1 : R4 := fun | 0 => phi / 2 | 1 => iq / 2 | 2 => 1 / 2 | 3 => 0
  let v2 : R4 := fun | 0 => phi / 2 | 1 => 0 | 2 => iq / 2 | 3 => 1 / 2
  let v3 : R4 := fun | 0 => phi / 2 | 1 => 1 / 2 | 2 => 0 | 3 => iq / 2
  let b : Fin 4 → R4 := fun | 0 => x | 1 => qM x v1 | 2 => qM x v2 | 3 => qM x v3
  have hap : |phi / 2| = phi / 2 := abs_of_pos (half_pos ph_p)
  have hai : |iq / 2| = iq / 2 := abs_of_pos (half_pos ip_p); have hux := d6_u hx
  have hv_mem : ∀ j : Fin 3, D6 (b j.succ) ∧ eD x (b j.succ) = phi / 2 := by
    intro j; fin_cases j
    · refine ⟨d6_m hx (Or.inr (sn_mk 0
        (by dsimp [v1, ep12]; exact hap) (by dsimp [v1, ep12]; exact hai)
        (by dsimp [v1, ep12]; norm_num) (by dsimp [v1, ep12]))), ?_⟩
      · simpa [b, v1, qM_1r, euclidDot, qU] using eD_ql hux qU v1
    · refine ⟨d6_m hx (Or.inr (sn_mk 1
        (by dsimp [v2, ep12]; exact hap) (by dsimp [v2, ep12]; exact hai)
        (by dsimp [v2, ep12]; norm_num) (by dsimp [v2, ep12]))), ?_⟩
      · simpa [b, v2, qM_1r, euclidDot, qU] using eD_ql hux qU v2
    · refine ⟨d6_m hx (Or.inr (sn_mk 2
        (by dsimp [v3, ep12]; exact hap) (by dsimp [v3, ep12]; exact hai)
        (by dsimp [v3, ep12]; norm_num) (by dsimp [v3, ep12]))), ?_⟩
      · simpa [b, v3, qM_1r, euclidDot, qU] using eD_ql hux qU v3
  obtain ⟨u1, _, hcu1, hr1⟩ := hmap (b 1) (hv_mem 0).1 (hv_mem 0).2
  obtain ⟨u2, _, hcu2, hr2⟩ := hmap (b 2) (hv_mem 1).1 (hv_mem 1).2
  obtain ⟨u3, _, hcu3, hr3⟩ := hmap (b 3) (hv_mem 2).1 (hv_mem 2).2
  let ub : Fin 4 → R4 := fun | 0 => cF | 1 => u1 | 2 => u2 | 3 => u3
  have hgram : ∀ i j : Fin 4, eD (ub i) (ub j) = eD (b i) (b j) := by
    have h00 : eD cF cF = eD x x := (d6_u hcF).trans hux.symm
    have h01 : eD cF u1 = eD x (b 1) := hcu1.trans (hv_mem 0).2.symm
    have h02 : eD cF u2 = eD x (b 2) := hcu2.trans (hv_mem 1).2.symm
    have h03 : eD cF u3 = eD x (b 3) := hcu3.trans (hv_mem 2).2.symm
    intro i j; fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, ub, b]
    · exact h00
    · exact h01
    · exact h02
    · exact h03
    · rw [eD_c u1, eD_c (b 1)]; exact h01
    · exact hpair _ _ _ _ hr1 hr1
    · exact hpair _ _ _ _ hr1 hr2
    · exact hpair _ _ _ _ hr1 hr3
    · rw [eD_c u2, eD_c (b 2)]; exact h02
    · exact hpair _ _ _ _ hr2 hr1
    · exact hpair _ _ _ _ hr2 hr2
    · exact hpair _ _ _ _ hr2 hr3
    · rw [eD_c u3, eD_c (b 3)]; exact h03
    · exact hpair _ _ _ _ hr3 hr1
    · exact hpair _ _ _ _ hr3 hr2
    · exact hpair _ _ _ _ hr3 hr3
  let crd : R4 → R4 := fun z =>
    let z' := qM (qK x) z; let c1 := (iq ^ 2 * z' 1 + z' 2 - iq * z' 3) * phi
    let c2 := (-iq * z' 1 + iq ^ 2 * z' 2 + z' 3) * phi
    let c3 := (z' 1 - iq * z' 2 + iq ^ 2 * z' 3) * phi
    fun | 0 => z' 0 - (phi / 2) * (c1 + c2 + c3) | 1 => c1 | 2 => c2 | 3 => c3
  have hcrd : ∀ z k, z k = ∑ i : Fin 4, crd z i * b i k := by
    intro z
    have h1 : qM (qK x) z = fun k => crd z 0 * qU k +
        crd z 1 * v1 k + crd z 2 * v2 k + crd z 3 * v3 k := by
      have hc : (iq ^ 3 + 1) * phi = 2 := by
        have p2 : phi ^ 2 = phi + 1 := by linarith [ph_sq]
        have p3 : phi ^ 3 = 2 * phi + 1 := by nlinarith [p2]
        have p4 : phi ^ 4 = 3 * phi + 2 := by nlinarith [p2, p3]
        erw [ip_eq]; linarith [p2, p3, p4]
      set w := qM (qK x) z; funext k; fin_cases k
      · simp only [Fin.zero_eta, crd, qU, v1, v2, v3]; ring
      · simp only [Fin.mk_one, crd, qU, v1, v2, v3]
        calc w 1 = w 1 * ((iq ^ 3 + 1) * phi) / 2 := by erw [hc]; ring
          _ = _ := by ring
      · simp only [Fin.reduceFinMk, crd, qU, v1, v2, v3]
        calc w 2 = w 2 * ((iq ^ 3 + 1) * phi) / 2 := by erw [hc]; ring
          _ = _ := by ring
      · simp only [Fin.reduceFinMk, crd, qU, v1, v2, v3]
        calc w 3 = w 3 * ((iq ^ 3 + 1) * phi) / 2 := by erw [hc]; ring
          _ = _ := by ring
    have h2 : z = qM x (qM (qK x) z) := by erw [← qM_a, qMqC hux, qM_1l]
    intro k; (conv_lhs => rw [h2, h1]); simp only [Fin.sum_univ_four, Fin.isValue, b]
    fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, qM, qU]; ring)
  let Ψ : R4 → R4 := fun z k => ∑ i : Fin 4, crd z i * ub i k
  have hΨ_dot : ∀ z₁ z₂, eD (Ψ z₁) (Ψ z₂) = eD z₁ z₂ := by
    have hbil : ∀ (f : Fin 4 → R4) (a c : R4),
        eD (fun k => ∑ i : Fin 4, a i * f i k) (fun k => ∑ j : Fin 4, c j * f j k) =
        ∑ i : Fin 4, ∑ j : Fin 4, a i * c j * eD (f i) (f j) := fun f a c => by
      simp only [euclidDot, Fin.sum_univ_four]; ring
    intro z₁ z₂; have ez1 : z₁ = fun k => ∑ i : Fin 4, crd z₁ i * b i k := funext (hcrd z₁)
    have ez2 : z₂ = fun k => ∑ j : Fin 4, crd z₂ j * b j k := funext (hcrd z₂)
    conv_rhs => rw [ez1, ez2]
    dsimp only [Ψ]; rw [hbil ub, hbil b]; simp only [hgram]
  have hΨ_on : ∀ z u, (∀ i : Fin 4, eD (ub i) u = eD (b i) z) →
      eD u u = eD z z → Ψ z = u := fun z u hd du => by
    apply eusus
    have hzu : eD (Ψ z) u = eD z z := by
      have hexp : eD (Ψ z) u = ∑ i : Fin 4, crd z i * eD (ub i) u := by
        simp only [Ψ, euclidDot, Fin.sum_univ_four]; ring
      have hexp2 : eD z z = ∑ i : Fin 4, crd z i * eD (b i) z := by
        have hlin : ∀ w : R4,
            eD (fun k => ∑ i : Fin 4, crd z i * b i k) w =
              ∑ i : Fin 4, crd z i * eD (b i) w := fun w => by
          simp only [euclidDot, Fin.sum_univ_four]; ring
        have ez : z = fun k => ∑ i : Fin 4, crd z i * b i k := funext (hcrd z)
        simpa only [← ez] using hlin z
      rw [hexp, hexp2]; simp only [hd]
    have hid : eD (fun k => Ψ z k - u k) (fun k => Ψ z k - u k) =
        eD (Ψ z) (Ψ z) - 2 * eD (Ψ z) u + eD u u := by
      dsimp only [eD, euclidDot]; ring
    rw [hid, hΨ_dot, hzu, du]; ring
  have hΨ_x : Ψ x = cF := hΨ_on x cF (fun i => hgram i 0) ((d6_u hcF).trans hux.symm)
  have hΨ_rel : ∀ y u, D6 y → eD x y = phi / 2 →
      eD cF u = phi / 2 → rel y u → Ψ y = u := fun y u _ hxy hcu hru =>
    hΨ_on y u (fun i => by
      fin_cases i
      · exact hcu.trans hxy.symm
      · exact hpair _ _ _ _ hr1 hru
      · exact hpair _ _ _ _ hr2 hru
      · exact hpair _ _ _ _ hr3 hru) (hpair _ _ _ _ hru hru)
  let E : Fin 4 → R4 := fun i => Ψ (fun k => if k = i then 1 else 0)
  let Ψinv : R4 → R4 := fun w i => eD (E i) w
  have hli : ∀ z, Ψinv (Ψ z) = z := fun z => by
    funext i; dsimp only [Ψinv, E]; rw [hΨ_dot]; fin_cases i <;> (dsimp [eD, euclidDot]; ring)
  have hri : ∀ w, Ψ (Ψinv w) = w := fun w => by
    have hE : ∀ i j : Fin 4, eD (E i) (E j) = if i = j then 1 else 0 := fun i j => by
      dsimp only [E]; rw [hΨ_dot]; fin_cases i <;> fin_cases j <;> simp [euclidDot]
    have hdE : ∀ i : Fin 4, eD (E i) (fun k => Ψ (Ψinv w) k - w k) = 0 := fun i => by
      have h1 : eD (E i) (Ψ (Ψinv w)) = Ψinv w i := by
        dsimp only [E]; rw [hΨ_dot]; fin_cases i <;> (dsimp [eD, euclidDot]; ring)
      have hid : eD (E i) (fun k => Ψ (Ψinv w) k - w k) =
          eD (E i) (Ψ (Ψinv w)) - Ψinv w i := by dsimp only [eD, euclidDot, Ψinv]; ring
      rw [hid, h1, sub_self]
    have h0 := oreqz hE hdE; funext k; have hk : Ψ (Ψinv w) k - w k = 0 := congrFun h0 k; linarith
  have hΨi_dot : ∀ w₁ w₂, eD (Ψinv w₁) (Ψinv w₂) = eD w₁ w₂ := fun w₁ w₂ => by
    rw [← hΨ_dot (Ψinv w₁) (Ψinv w₂), hri, hri]
  have hΨ_600 : ∀ z, D6 z → D6 (Ψ z) :=
    o4st6 hΨ_dot hx hcF hΨ_x fun y hy hxy => by
      obtain ⟨u, hu, hcu, hru⟩ := hmap y hy hxy; exact (hΨ_rel y u hy hxy hcu hru).symm ▸ hu
  have hΨi_600 : ∀ w, D6 w → D6 (Ψinv w) :=
    o4st6 hΨi_dot hcF hx (by rw [← hΨ_x, hli]) fun w hw hcw => by
      let Ix := f2I.filter fun y => eD x y = phi / 2
      have heq : Ix.image Ψ = f2I.filter fun z => eD cF z = phi / 2 :=
        eq_of_subset_of_card_le (fun z hz => by
            rcases mem_image.mp hz with ⟨y, hy, rfl⟩; rcases mem_filter.mp hy with ⟨hy2, hxy⟩
            exact mem_filter.mpr ⟨(m_f2I _).mpr
              (hΨ_600 y ((m_f2I y).mp hy2)), by rw [← hΨ_x, hΨ_dot, hxy]⟩)
          (by rw [(ico_f hcF).1, card_image_of_injective _ (Function.LeftInverse.injective hli),
                (ico_f hx).1])
      rcases mem_image.mp (heq.symm ▸ mem_filter.mpr ⟨(m_f2I w).mpr hw, hcw⟩) with ⟨y, hy, rfl⟩
      rw [hli]; exact (m_f2I y).mp (mem_filter.mp hy).1
  exact ⟨Ψ, Ψinv, hΨ_dot, hΨi_dot, hli, hri, hΨ_600, hΨi_600, hΨ_x, hΨ_rel⟩
private lemma sn_hl {T : Set (Finset R5)}
    (hThon : CH T)
    (hTfac : ∀ P ∈ T, (∃ s, F5 s P) ∨ (∃ s, S6 s P))
    (hTvf : ∀ v ∈ hV T, VF {u | D96 u} T v) :
    ∀ v ∈ hV T,
    ∃ (e : Fin 4 → R5), OTF v e ∧
    {y | ∃ P ∈ T, pE P v y} =
    sL v e sS '' {u | D96 u} ∧
    (∀ c, D24 c → ∃ P ∈ T, (∃ s, S6 s P) ∧ v ∈ P ∧
    ∃ eP, OTF (sL v e sS c) eP ∧
    (↑P : Set _) = sL (sL v e sS c) eP sS ''
    {u | D6 u}) ∧
    ∀ P ∈ T, (∃ s, S6 s P) → v ∈ P →
    ∃ (c : R4) (eP : Fin 4 → R5), D24 c ∧
    OTF (sL v e sS c) eP ∧
    (↑P : Set _) = sL (sL v e sS c) eP sS ''
    {u | D6 u} ∧
    (∀ x y, D6 x → D6 y →
    (pE P (sL (sL v e sS c) eP sS x)
    (sL (sL v e sS c) eP sS y) ↔ eD x y = phi / 2)) ∧
    ∀ u, D96 u →
    (sL v e sS u ∈ P ↔ eD c u = phi / 2) := by
  classical
  have hTcell := hThon.2.1; intro v hv; obtain ⟨e, Rv, hRv, hfe, hlink⟩ := hTvf v hv
  have hlift_edge : ∀ P ∈ T, ∀ y, pE P v y →
      ∃ u, D96 u ∧ sL v e Rv u = y ∧ hD v y = Rv := by
    intro P hP y he; have : y ∈ sL v e Rv '' {u | D96 u} := hlink ▸ ⟨P, hP, he⟩
    rcases this with ⟨u, hu, rfl⟩
    refine ⟨u, hu, rfl, (hyeqi hfe.1 (sL_H4 hfe Rv (disnu hu)) (le_of_lt hRv)).mpr ?_⟩
    have hi := sL_in hfe 0 Rv 0 u; have h0 : sL v e 0 0 = v := by funext k; simp [sphereLift]
    rw [h0, cosh_zero, sinh_zero] at hi; linarith
  have hcell_sStar : ∀ P ∈ T, v ∈ P → (F5 sS P ∧ Rv = sS) ∨
      (S6 sS P ∧ Rv = sS) := by
    intro P hP hvP
    have hRv_of_tri : ∀ y₁ y₂, pE P v y₁ → pE P v y₂ →
        y₁ ≠ y₂ → hD y₁ y₂ = Rv → Rv = sS := by
      intro y₁ y₂ e1 e2 hne hd12; obtain ⟨u₁, hu₁, rfl, _⟩ := hlift_edge P hP y₁ e1
      obtain ⟨u₂, hu₂, rfl, _⟩ := hlift_edge P hP y₂ e2
      have hne_u : u₁ ≠ u₂ := fun h => hne (h ▸ rfl)
      have heq := (hyeqi (sL_H4 hfe Rv (disnu hu₁))
        (sL_H4 hfe Rv (disnu hu₂)) (le_of_lt hRv)).mp hd12
      rw [sL_in hfe Rv Rv u₁ u₂] at heq; have hc1 : 1 < cosh Rv := one_lt_cosh.mpr (ne_of_gt hRv)
      have hcr := cosh_sq_sub_sinh_sq Rv
      have hdot : eD u₁ u₂ = cosh Rv / (cosh Rv + 1) := by
        have hsh2 : sinh Rv ^ 2 = (cosh Rv - 1) * (cosh Rv + 1) := by linarith
        have hd : cosh Rv + 1 ≠ 0 := by linarith
        rw [eq_div_iff hd]
        have : (cosh Rv - 1) * (eD u₁ u₂ * (cosh Rv + 1) - cosh Rv) = 0 :=
          by
          have h1 : sinh Rv ^ 2 * eD u₁ u₂ = cosh Rv ^ 2 - cosh Rv := by linarith [heq]
          rw [hsh2] at h1; linarith [h1]
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by linarith))
      have hgt : 1 / 2 < eD u₁ u₂ := by
        rw [hdot, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hphi := sidog (Or.inr hu₁) (Or.inr hu₂) hne_u hgt; rw [hphi] at hdot
      have hcs : cosh Rv = cosh sS := by
        rw [ch_sS]; have hd : cosh Rv + 1 ≠ 0 := by linarith
        rw [eq_div_iff hd] at hdot; dsimp [phi] at hdot
        have : (3 - sqrt 5) * (cosh Rv - (2 + sqrt 5)) = 0 := by nlinarith [sq_s5]
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by linarith [s5_bd.2]))
      exact cosh_strictMonoOn.injOn (le_of_lt hRv) (le_of_lt sS_p) hcs
    rcases hTfac P hP with ⟨s, h5⟩ | ⟨s, h6⟩
    · have h2 : 2 ≤ (P.erase v).card := by rw [card_erase_of_mem hvP, h5.2.1]; norm_num
      obtain ⟨y₁, m1, y₂, m2, hne⟩ := one_lt_card.mp (by omega : 1 < (P.erase v).card)
      rcases mem_erase.mp m1 with ⟨ny1, y1P⟩; rcases mem_erase.mp m2 with ⟨ny2, y2P⟩
      have e1 := (fc_ei h5 hvP y1P).mpr ny1.symm; have e2 := (fc_ei h5 hvP y2P).mpr ny2.symm
      have hsR : s = Rv := (h5.2.2.2 v hvP y₁ y1P ny1.symm).symm.trans
        (hlift_edge P hP y₁ e1).choose_spec.2.2
      have hRvs := hRv_of_tri y₁ y₂ e1 e2 hne (hsR ▸ h5.2.2.2 y₁ y1P y₂ y2P hne)
      exact Or.inl ⟨(hsR.trans hRvs) ▸ h5, hRvs⟩
    · rcases h6 with ⟨hs, o, eP, RP, hRP, hfeP, hPset, hmin, hatt⟩
      obtain ⟨hcs_eq, hRs, hedge_iff⟩ := sc_ei hs hRP hfeP hPset hmin hatt
      obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀, D6 u₀ ∧ sL o eP RP u₀ = v :=
        (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr hvP
      let y₁u := qM u₀ (fun | 0 => phi/2 | 1 => iq/2 | 2 => 1/2 | 3 => 0)
      let y₂u := qM u₀ (fun | 0 => phi/2 | 1 => -iq/2 | 2 => 1/2 | 3 => 0)
      have h16 : D6 y₁u := d6_m hu₀ g10_6
      have h26 : D6 y₂u := by
        have he : y₂u = qM u₀ (iC 1) := by
          dsimp only [y₂u]; congr 1; funext r
          fin_cases r <;> (dsimp [iC]; first | done | ring1)
        rw [he]; exact d6_m hu₀ (icme 1).1
      have d01 : eD u₀ y₁u = phi / 2 := by
        simpa [y₁u, qM_1r, euclidDot, qU] using eD_ql (d6_u hu₀) qU
            (fun | 0 => phi/2 | 1 => iq/2 | 2 => 1/2 | 3 => 0)
      have d02 : eD u₀ y₂u = phi / 2 := by
        simpa [y₂u, qM_1r, euclidDot, qU] using eD_ql (d6_u hu₀) qU
            (fun | 0 => phi/2 | 1 => -iq/2 | 2 => 1/2 | 3 => 0)
      have d12 : eD y₁u y₂u = phi / 2 := by
        rw [eD_ql (d6_u hu₀)]; dsimp [eD, euclidDot]; nlinarith [ph_sq, ipsq, ip_eq]
      have hdist_edge : ∀ a b, D6 a → D6 b → eD a b = phi / 2 →
          hD (sL o eP RP a) (sL o eP RP b) = s := fun a b ha hb hab =>
        (hyeqi (sL_H4 hfeP RP (d6_u ha)) (sL_H4 hfeP RP (d6_u hb)) (le_of_lt hs)).mpr
          (by rw [sL_in hfeP RP RP a b, hab, hcs_eq]
              nlinarith [cosh_sq_sub_sinh_sq RP])
      have e1 := (hedge_iff u₀ y₁u hu₀ h16).mpr d01; have e2 := (hedge_iff u₀ y₂u hu₀ h26).mpr d02
      have hsR : s = Rv := (hdist_edge u₀ y₁u hu₀ h16 d01).symm.trans
        (hlift_edge P hP _ e1).choose_spec.2.2
      have hne12 : sL o eP RP y₁u ≠ sL o eP RP y₂u := fun h => by
        have := d12; rw [sL_inj hfeP hRP h, d6_u h26] at this
        linarith [s5_bd.2, show phi = (1 + sqrt 5) / 2 from rfl]
      have hRvs := hRv_of_tri _ _ e1 e2 hne12 (hsR ▸ hdist_edge y₁u y₂u h16 h26 d12)
      exact Or.inr ⟨(hsR.trans hRvs) ▸ ⟨hs, o, eP, RP, hRP, hfeP, hPset, hmin, hatt⟩, hRvs⟩
  obtain ⟨P₀, hP₀, hvP₀⟩ := hv
  have hRvs : Rv = sS := (hcell_sStar P₀ hP₀ hvP₀).elim And.right And.right; subst hRvs
  have hss := sS_p; have hsh : 0 < sinh sS := sinh_pos_iff.mpr hss; have hcs := ch_sS
  have hratio : cosh sS = (phi / 2) * (cosh sS + 1) := by
    rw [hcs]; dsimp [phi]; nlinarith [sq_s5]
  have h600_center : ∀ P ∈ T, (∃ s, S6 s P) → v ∈ P → ∃ (c : R4) (eP : Fin 4 → R5), D24 c ∧
        OTF (sL v e sS c) eP ∧
        (↑P : Set _) = sL (sL v e sS c) eP sS ''
          {u | D6 u} ∧
        ∀ u, D96 u → (sL v e sS u ∈ P ↔ eD c u = phi / 2) := by
    intro P hP ⟨_, h6'⟩ hvP
    have h6 : S6 sS P :=
      ((hcell_sStar P hP hvP).resolve_left fun h5 => by
        rcases h6' with ⟨_, o, eP, RP, hRP, hfeP, hPset, _, _⟩
        have hc120 : P.card = 120 := by
          rw [← cafi2]
          have : P = f2I.image (sL o eP RP) := by
            ext x; rw [← mem_coe, hPset]; simp [m_f2I]
          rw [this, card_image_of_injective _ (sL_inj hfeP hRP)]
        linarith [h5.1.2.1]).1
    rcases h6 with ⟨_, o, eP, RP, hRP, hfeP, hPset, hmin, hatt⟩
    obtain ⟨hcs_eq, hRs, hedge_iff⟩ := sc_ei hss hRP hfeP hPset hmin hatt
    have hRPs := hRs rfl; subst hRPs
    obtain ⟨x₀, hx₀, hxv⟩ : ∃ x₀, D6 x₀ ∧ sL o eP sS x₀ = v :=
      (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr hvP
    have hvo : -mI v o = cosh sS := by
      rw [← hxv]; rw [mI_c, spbai hfeP sS x₀]; ring
    let c : R4 := fun i => mI o (e i) / sinh sS
    have ho_eq : o = sL v e sS c := by
      conv_lhs => rw [frex hfe o]
      funext k; simp only [Fin.sum_univ_four, sphereLift, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hvo, c, mI_c o (e _)]
      field_simp [hsh.ne']
    have hcu : eD c c = 1 := by
      have hoo := hfeP.1.1; simp only [mI_] at hoo
      rw [(ho_eq : _ = sL _ _ _ _), sL_in hfe sS sS c c] at hoo
      have hcr := cosh_sq_sub_sinh_sq sS; have : sinh sS ^ 2 * (eD c c - 1) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hsh.ne'))
    have h12_sub : ∃ S12 : Finset R4, S12.card = 12 ∧ (∀ u ∈ S12, D96 u ∧ eD c u = phi / 2) ∧
        ∃ u₁ ∈ S12, ∃ u₂ ∈ S12, eD u₁ u₂ = iq / 2 := by
      let Ix0 := f2I.filter fun x => eD x₀ x = phi / 2; have hIx0c : Ix0.card = 12 := (ico_f hx₀).1
      have hmap : ∀ x ∈ Ix0, ∃ u, D96 u ∧
          sL v e sS u = sL o eP sS x := by
        intro x hx; rcases mem_filter.mp hx with ⟨hx2, hdx⟩
        have hedge := (hedge_iff x₀ x hx₀ ((m_f2I x).mp hx2)).mpr hdx; rw [hxv] at hedge
        obtain ⟨u, hu, heq, _⟩ := hlift_edge P hP _ hedge; exact ⟨u, hu, heq⟩
      choose fu hfu using hmap
      have hfu_dot : ∀ x₁ (m1 : x₁ ∈ Ix0) x₂ (m2 : x₂ ∈ Ix0),
          eD (fu x₁ m1) (fu x₂ m2) = eD x₁ x₂ := by
        intro x₁ m1 x₂ m2
        have : mI (sL v e sS (fu x₁ m1)) (sL v e sS (fu x₂ m2)) =
            mI (sL o eP sS x₁) (sL o eP sS x₂) := by
          rw [(hfu x₁ m1).2, (hfu x₂ m2).2]
        rw [sL_in hfe sS sS, sL_in hfeP sS sS] at this
        have hsh2 : sinh sS ^ 2 ≠ 0 := pow_ne_zero 2 hsh.ne'
        exact mul_left_cancel₀ hsh2 (by linarith)
      have hfu_c : ∀ x (mx : x ∈ Ix0), eD c (fu x mx) = phi / 2 := by
        intro x mx
        have hox : -mI o (sL o eP sS x) = cosh sS := by
          rw [spbai hfeP sS x]; ring
        rw [← (hfu x mx).2, ho_eq, sL_in hfe sS sS] at hox; have hcr := cosh_sq_sub_sinh_sq sS
        have : sinh sS ^ 2 * (eD c (fu x mx) - phi / 2) = 0 := by nlinarith [hratio]
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hsh.ne'))
      let S12 : Finset R4 := Ix0.attach.image fun x => fu x.1 x.2
      have hS12c : S12.card = 12 := by
        rw [card_image_of_injective, Finset.card_attach, hIx0c]
        rintro ⟨x₁, m1⟩ ⟨x₂, m2⟩ he
        dsimp only at he
        exact Subtype.ext (sL_inj hfeP hss
          ((hfu x₁ m1).2.symm.trans ((congrArg (sL v e sS) he).trans (hfu x₂ m2).2)))
      obtain ⟨x₁, mx1⟩ := card_pos.mp (show 0 < Ix0.card by omega)
      rcases mem_filter.mp mx1 with ⟨hx12, hdx1⟩; have hx16 := (m_f2I x₁).mp hx12
      let x₂ := pSt x₁ x₀; have pd := pSt_d (d6_u hx16) (d6_u hx₀) (by rwa [eD_c])
      have mx2 : x₂ ∈ Ix0 := mem_filter.mpr ⟨(m_f2I x₂).mpr (pSt_6 hx16 hx₀ (by rwa [eD_c])), pd.1⟩
      refine ⟨S12, hS12c, fun u hu => ?_, fu x₁ mx1,
        mem_image_of_mem _ (Finset.mem_attach _ ⟨x₁, mx1⟩), fu x₂ mx2,
        mem_image_of_mem _ (Finset.mem_attach _ ⟨x₂, mx2⟩),
        (hfu_dot x₁ mx1 x₂ mx2).trans pd.2.1⟩
      rcases mem_image.mp hu with ⟨⟨x, mx⟩, _, rfl⟩; exact ⟨(hfu x mx).1, hfu_c x mx⟩
    obtain ⟨S12, hS12c, hS12m, u₁, m1, u₂, m2, du12⟩ := h12_sub
    have hc24 : D24 c := ceofs hcu hS12c hS12m m1 m2 du12
    refine ⟨c, eP, hc24, ho_eq ▸ hfeP, ho_eq ▸ hPset, fun u hu => ?_⟩
    refine ⟨fun huP => ?_, fun hcu_d => ?_⟩
    · have hox : -mI o (sL v e sS u) = cosh sS := by
        obtain ⟨x, _, hxu⟩ : ∃ x, D6 x ∧ sL o eP sS x = sL v e sS u :=
          (Set.ext_iff.mp hPset _).mp <| mem_coe.mpr huP
        rw [← hxu]; rw [spbai hfeP sS x]; ring
      rw [ho_eq, sL_in hfe sS sS] at hox; have hcr := cosh_sq_sub_sinh_sq sS
      have : sinh sS ^ 2 * (eD c u - phi / 2) = 0 := by nlinarith [hratio]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hsh.ne'))
    · have heq_Ic : S12 = f2I.filter fun w => eD c w = phi / 2 := eq_of_subset_of_card_le
          (fun w hw => mem_filter.mpr ⟨(m_f2I w).mpr (Or.inr (hS12m w hw).1), (hS12m w hw).2⟩)
          (by rw [(ico_f (Or.inl hc24)).1, hS12c])
      have hS12_P : ∀ w ∈ S12, sL v e sS w ∈ P := by
        intro w hw; let Ix0 := f2I.filter fun x => eD x₀ x = phi / 2
        let L12 : Finset R4 := fi1.filter fun z => sL v e sS z ∈ P ∧ eD c z = phi / 2
        have hLsub : L12 ⊆ f2I.filter fun z => eD c z = phi / 2 := fun z hz =>
          mem_filter.mpr ⟨Finset.mem_union_right _ (mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
        have hL12 : 12 ≤ L12.card := by
          have hinj_map : ∀ x ∈ Ix0, ∃ z ∈ L12,
              sL v e sS z = sL o eP sS x := by
            intro x hx; rcases mem_filter.mp hx with ⟨hx2, hdx⟩
            have hedge := (hedge_iff x₀ x hx₀ ((m_f2I x).mp hx2)).mpr hdx; rw [hxv] at hedge
            obtain ⟨z, hz, heq, _⟩ := hlift_edge P hP _ hedge
            have hzP : sL v e sS z ∈ P := by
              rw [heq, ← mem_coe, hPset]; exact ⟨x, (m_f2I x).mp hx2, rfl⟩
            have hzc : eD c z = phi / 2 := by
              have hox : -mI o (sL o eP sS x) = cosh sS := by
                rw [spbai hfeP sS x]; ring
              rw [← heq, ho_eq, sL_in hfe sS sS] at hox; have hcr := cosh_sq_sub_sinh_sq sS
              have : sinh sS ^ 2 * (eD c z - phi / 2) = 0 := by nlinarith [hratio]
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hsh.ne'))
            exact ⟨z, mem_filter.mpr ⟨(mefi1 z).mpr hz, hzP, hzc⟩, heq⟩
          choose gz hgz using hinj_map
          rw [← (ico_f hx₀).1, ← Finset.card_attach (s := Ix0)]
          refine (card_image_of_injective Ix0.attach (f := fun x => gz x.1 x.2)
            fun a b h => Subtype.ext (sL_inj hfeP hss
              (((hgz a.1 a.2).2.symm.trans (congrArg (sL v e sS) h)).trans
                (hgz b.1 b.2).2))).symm.trans_le
            (card_le_card fun z hz => by
              rcases mem_image.mp hz with ⟨a, _, rfl⟩; exact (hgz a.1 a.2).1)
        have hLeq : L12 = f2I.filter fun z => eD c z = phi / 2 := eq_of_subset_of_card_le hLsub
            (by rw [(ico_f (Or.inl hc24)).1]; exact hL12)
        exact (mem_filter.mp (hLeq.symm ▸ heq_Ic ▸ hw)).2.1
      exact hS12_P u (heq_Ic.symm ▸ mem_filter.mpr ⟨(m_f2I u).mpr (Or.inr hu), hcu_d⟩)
  refine ⟨e, hfe, hlink, fun c hc => ?_, fun P hP h6 hvP => by
    obtain ⟨c, eP, hc24, hfeP, hPset, hiff⟩ := h600_center P hP h6 hvP
    have h6s : S6 sS P :=
      ((hcell_sStar P hP hvP).resolve_left fun h5 => by
        have hPe : P = f2I.image (sL (sL v e sS c) eP sS) := by
          ext y; rw [← mem_coe, hPset]; simp [m_f2I]
        have : P.card = 120 := by rw [hPe, card_image_of_injective _ (sL_inj hfeP hss), cafi2]
        linarith [h5.1.2.1]).1
    rcases h6s with ⟨_, _, _, _, _, _, _, hminP, hattP⟩
    exact ⟨c, eP, hc24, hfeP, hPset, (sc_ei hss hss hfeP hPset hminP hattP).2.2, hiff⟩⟩
  obtain ⟨t, ht, P, hPT, hvP, hγP⟩ := hc_ri hThon hP₀ hvP₀ hfe (ditwu hc)
  have hP6 : ∃ s, S6 s P := by
    rcases hcell_sStar P hPT hvP with ⟨h5, _⟩ | ⟨h6, _⟩
    · refine (no_f24 hfe hc ht hvP hγP h5 fun y hy => ?_).elim
      rcases mem_erase.mp hy with ⟨hyv, hyP⟩
      obtain ⟨u, hu, he, _⟩ := hlift_edge P hPT y ((fc_ei h5 hvP hyP).mpr hyv.symm)
      exact ⟨u, hu, he⟩
    · exact ⟨sS, h6⟩
  obtain ⟨c', eP, hc'24, hfeP, hPset, _⟩ := h600_center P hPT hP6 hvP
  suffices hcc : c' = c by
    subst hcc; exact ⟨P, hPT, hP6, hvP, eP, hfeP, hPset⟩
  refine sc_rc hfe hfeP hc hc'24 ht hγP (hTcell P hPT).1 hPset fun y hyP hyv => ?_
  have h6s : S6 sS P :=
    ((hcell_sStar P hPT hvP).resolve_left fun h5 => by
      have hPe : P = f2I.image (sL (sL v e sS c') eP sS) := by
        ext x; rw [← mem_coe, hPset]; simp [m_f2I]
      have hc120 : P.card = 120 := by rw [← cafi2, hPe, card_image_of_injective _ (sL_inj hfeP hss)]
      linarith [h5.1.2.1]).1
  exact h6s.2.choose_spec.choose_spec.choose_spec.2.2.2.1 v hvP y hyP hyv.symm

/-- There is no convex honeycomb of hyperbolic 4-space `H4` whose facets are regular
hyperbolic 5-cells and regular hyperbolic 600-cells and whose vertex figure is the uniform
snub 24-cell (without assuming global uniformity or vertex-transitivity). -/
theorem not_exists_fiveCell_sixHundredCell_honeycomb :
    ¬ ∃ T : Set (Finset (Fin 5 → ℝ)), IsConvexHoneycomb T ∧
      (∀ P ∈ T, (∃ s, IsRegularFiveCell s P) ∨ (∃ s, IsRegularSixHundredCell s P)) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSnub24CellDir u} T v := by
  classical
  rintro ⟨T, hThon, hTfac, hTvf⟩
  have hlocal := sn_hl hThon hTfac hTvf; rcases hThon with ⟨hTne, hTcell, _, _, _, _⟩
  obtain ⟨P_init, hPinit⟩ := hTne
  obtain ⟨v₀, hv₀P⟩ : P_init.Nonempty := by
    rcases (hTcell P_init hPinit).2.1 with ⟨z, hz, r, hr, hball⟩
    rcases hball z hz (by simp only [hD_]; rwa [hyse hz]) with ⟨hzH, w, _, hzw⟩
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hzw
    have h0 := hzH.2; rw [hzw] at h0; simp at h0
  obtain ⟨e₀, _, _, hex600, _⟩ := hlocal v₀ ⟨P_init, hPinit, hv₀P⟩
  obtain ⟨F, hFT, hF6, _, eF, hfeF, hFset⟩ := hex600 qU d24_1; set oF := sL v₀ e₀ sS qU
  let liftF : R4 → R5 := sL oF eF sS; have hliftF_inj := sL_inj hfeF sS_p
  have hliftF_mem : ∀ x, D6 x → liftF x ∈ F := fun x hx => mem_coe.mp (hFset ▸ ⟨x, hx, rfl⟩)
  let X : Finset R4 → Prop := fun K => ∃ Q ∈ T, Q ≠ F ∧ (∃ s, S6 s Q) ∧ ∀ x ∈ K, liftF x ∈ Q
  have hcorona : ∀ x, D6 x → ∃ Cx : Set R4, I24 Cx ∧ x ∈ Cx ∧
        ∀ K : Finset R4, IsTet600 K → x ∈ K → (X K ↔ tetDual x K ∈ Cx) := by
    intro x hx; set v := liftF x; have hvF : v ∈ F := hliftF_mem x hx
    obtain ⟨ev, hfev, hv_link, hex_v, hall_v⟩ := hlocal v ⟨F, hFT, hvF⟩
    obtain ⟨cF, eF', hcF24, hfeF', hFset', _, hF_iff⟩ := hall_v F hFT hF6 hvF
    have hmap_Ix : ∀ y, D6 y → eD x y = phi / 2 → ∃ u, D96 u ∧ eD cF u = phi / 2 ∧
          sL v ev sS u = liftF y := by
      intro y hy hxy
      have heq_s : ∀ u, D96 u → eD cF u = phi / 2 →
          sL v ev sS u ∈ F := fun u hu h => (hF_iff u hu).mpr h
      let IcF := fi1.filter fun u => eD cF u = phi / 2
      have hIcFc : IcF.card = 12 := by
        rw [show IcF = f2I.filter fun u => euclidDot cF u = phi / 2 by
          ext u; simp only [IcF, mem_filter, mefi1, m_f2I]
          exact ⟨fun ⟨h, d⟩ => ⟨Or.inr h, d⟩, fun ⟨h, d⟩ => ⟨h.resolve_left fun h24 =>
            (i24_nd (c24_in 0 0)
              ⟨cF, hcF24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩
              ⟨u, h24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩).1 d, d⟩⟩]
        exact (ico_f (Or.inl hcF24)).1
      have hsub : IcF.image (sL v ev sS) =
          (f2I.filter fun z => eD x z = phi / 2).image liftF := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · rcases mem_image.mp hz with ⟨u, hu, rfl⟩
          rcases mem_filter.mp hu with ⟨huS, hcu⟩; have huP := heq_s u ((mefi1 u).mp huS) hcu
          obtain ⟨z', hz'6, hzeq⟩ : ∃ z', D6 z' ∧ liftF z' = sL v ev sS u :=
            (Set.ext_iff.mp hFset _).mp (mem_coe.mpr huP)
          refine mem_image.mpr ⟨z', mem_filter.mpr ⟨(m_f2I z').mpr hz'6, ?_⟩, hzeq⟩
          have hvz : -mI v (liftF z') = cosh sS := by
            rw [hzeq]; rw [spbai hfev sS u]; ring
          dsimp [v, liftF] at hvz; rw [sL_in hfeF sS sS] at hvz; have hcr := cosh_sq_sub_sinh_sq sS
          have hcs : cosh sS ^ 2 - cosh sS =
              (phi / 2) * sinh sS ^ 2 := by
            have hs5 := sq_s5; have hsh2 : sinh sS ^ 2 = cosh sS ^ 2 - 1 := by linarith [hcr]
            rw [hsh2, ch_sS]; dsimp only [phi]
            have r1 : (2 + sqrt 5) ^ 2 - (2 + sqrt 5) = 2 + 3 * sqrt 5 + sqrt 5 ^ 2 := by ring
            have r2 : (1 + sqrt 5) / 2 / 2 * ((2 + sqrt 5) ^ 2 - 1) =
              (3 + 7 * sqrt 5 + 5 * sqrt 5 ^ 2 + sqrt 5 ^ 2 * sqrt 5) / 4 :=
              by ring
            rw [r1, r2, hs5]; ring
          have hsh : sinh sS ≠ 0 := (sinh_pos_iff.mpr sS_p).ne'
          have : sinh sS ^ 2 * (eD x z' - phi / 2) = 0 := by linarith [hvz, hcs]
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hsh))
        · rw [card_image_of_injective _ hliftF_inj, (ico_f hx).1,
            card_image_of_injective _ (sL_inj hfev sS_p), hIcFc]
      have hym : liftF y ∈ IcF.image (sL v ev sS) := hsub.symm ▸ mem_image_of_mem liftF
          (mem_filter.mpr ⟨(m_f2I y).mpr hy, hxy⟩)
      rcases mem_image.mp hym with ⟨u, hu, he⟩
      exact ⟨u, (mefi1 u).mp (mem_filter.mp hu).1, (mem_filter.mp hu).2, he⟩
    obtain ⟨Ψ, Ψinv, hΨ_dot, hΨinv_dot, hΨ_left_inv, hΨ_right_inv, _, hΨinv_600, hΨ_x, hΨ_rel⟩ :=
      tr_a6 hx (Or.inl hcF24)
        (rel := fun y u => sL v ev sS u = liftF y)
        (fun y₁ y₂ u₁ u₂ e1 e2 => by
          have i1 := sL_in hfeF sS sS y₁ y₂; have i2 := sL_in hfev sS sS u₁ u₂
          dsimp only [liftF] at e1 e2; rw [e1, e2] at i2
          have hsh2 : sinh sS ^ 2 ≠ 0 := pow_ne_zero 2 (sinh_pos_iff.mpr sS_p).ne'
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show sinh sS ^ 2 *
            (eD u₁ u₂ - eD y₁ y₂) = 0 by linarith)).resolve_left hsh2))
        (fun y hy hxy => by
          obtain ⟨u, huS, hcu, he⟩ := hmap_Ix y hy hxy
          exact ⟨u, Or.inr huS, hcu, he⟩)
    have hΨ_Ix : ∀ y, D6 y → eD x y = phi / 2 →
        D96 (Ψ y) ∧ sL v ev sS (Ψ y) = liftF y := fun y hy hxy => by
      obtain ⟨u, huS, hcu, he⟩ := hmap_Ix y hy hxy; have eq := hΨ_rel y u hy hxy hcu he
      exact ⟨eq.symm ▸ huS, eq.symm ▸ he⟩
    let Cx : Set R4 := Ψinv '' {c | D24 c}
    have hCx_ins : I24 Cx :=
      ⟨by rintro _ ⟨c, hc, rfl⟩; exact hΨinv_600 c (Or.inl hc), Ψinv, hΨinv_dot, rfl⟩
    have hxCx : x ∈ Cx := ⟨cF, hcF24, by rw [← hΨ_x, hΨ_left_inv]⟩
    refine ⟨Cx, hCx_ins, hxCx, fun K hK hxK => ?_⟩
    obtain ⟨y₁, y₂, y₃, n12, n13, n23, hKer⟩ := card_eq_three.mp
      (show (K.erase x).card = 3 by rw [card_erase_of_mem hxK, hK.1])
    have hy_info : ∀ y ∈ K.erase x, D6 y ∧ eD x y = phi / 2 ∧
        D96 (Ψ y) ∧ sL v ev sS (Ψ y) = liftF y := fun y hy => by
      rcases mem_erase.mp hy with ⟨yx, yK⟩; have hy6 := hK.2.1 y yK
      have hxy : eD x y = phi / 2 := (hK.2.2 x hxK y yK yx.symm).trans (by dsimp [phi]; ring)
      exact ⟨hy6, hxy, (hΨ_Ix y hy6 hxy).1, (hΨ_Ix y hy6 hxy).2⟩
    have eK1 : y₁ ∈ K.erase x := by rw [hKer]; simp
    have eK2 : y₂ ∈ K.erase x := by rw [hKer]; simp
    have eK3 : y₃ ∈ K.erase x := by rw [hKer]; simp
    have i1 := hy_info y₁ eK1; have i2 := hy_info y₂ eK2; have i3 := hy_info y₃ eK3
    have mK1 := mem_of_mem_erase eK1; have mK2 := mem_of_mem_erase eK2
    have mK3 := mem_of_mem_erase eK3
    have hphi_e : (1 + sqrt 5) / 4 = phi / 2 := by dsimp [phi]; ring
    have d12 := (hK.2.2 y₁ mK1 y₂ mK2 n12).trans hphi_e
    have d13 := (hK.2.2 y₁ mK1 y₃ mK3 n13).trans hphi_e
    have d23 := (hK.2.2 y₂ mK2 y₃ mK3 n23).trans hphi_e; set d := Ψ (tetDual x K)
    have hd_eq : d = fun k => iq * (Ψ y₁ k + Ψ y₂ k + Ψ y₃ k) - cF k := by
      have htd : tetDual x K = fun k => iq * (y₁ k + y₂ k + y₃ k) - x k := by
        funext k; dsimp [tetDual, iq]; rw [hKer, sum_insert (by simp [n12, n13]),
          sum_pair n23, add_assoc]
      have l1 := o4_l hΨ_dot iq (-1) (fun k => y₁ k + y₂ k + y₃ k) x
      have l2 := o4_l hΨ_dot 1 1 (fun k => y₁ k + y₂ k) y₃; have l3 := o4_l hΨ_dot 1 1 y₁ y₂
      dsimp only [d]; rw [show tetDual x K = fun k =>
        iq * (y₁ k + y₂ k + y₃ k) + (-1) * x k by rw [htd]; funext k; ring, l1, hΨ_x]
      funext k; have e2 := congrFun l2 k; have e3 := congrFun l3 k
      simp only [one_mul] at e2 e3; rw [e2, e3]; ring
    have htd_d := teoft (Or.inl hcF24) (Or.inr i1.2.2.1) (Or.inr i2.2.2.1)
      (Or.inr i3.2.2.1) (by rw [← hΨ_x, hΨ_dot, i1.2.1]) (by rw [← hΨ_x, hΨ_dot, i2.2.1])
      (by rw [← hΨ_x, hΨ_dot, eE i3.2.1])
      (by rw [hΨ_dot, eE d12]) (by rw [hΨ_dot, eE d13]) (by rw [hΨ_dot, eE d23])
    rw [← hd_eq] at htd_d
    have hmem_Cx : tetDual x K ∈ Cx ↔ D24 d :=
      ⟨fun ⟨c, hc, he⟩ => by
        have hcd : c = d := by dsimp only [d]; rw [← he, hΨ_right_inv]
        exact hcd ▸ hc,
       fun hd24 => ⟨d, hd24, hΨ_left_inv _⟩⟩
    rw [hmem_Cx]; refine ⟨fun ⟨Q, hQT, hQF, hQ6, hKQ⟩ => ?_, fun hd24 => ?_⟩
    · obtain ⟨cQ, eQ', hcQ24, hfeQ', hQset', hedQ', hQ_iff⟩ := hall_v Q hQT hQ6 (hKQ x hxK)
      have q1 := (hQ_iff (Ψ y₁) i1.2.2.1).mp (i1.2.2.2.symm ▸ hKQ y₁ mK1)
      have q2 := (hQ_iff (Ψ y₂) i2.2.2.1).mp (i2.2.2.2.symm ▸ hKQ y₂ mK2)
      have q3 := (hQ_iff (Ψ y₃) i3.2.2.1).mp (i3.2.2.2.symm ▸ hKQ y₃ mK3)
      have hcQ_or : cQ = cF ∨ cQ = d := by
        have hsum_cd : eD cQ cF + eD cQ d = 3 / 2 := by
          have : eD cQ cF + eD cQ d =
              iq * (eD cQ (Ψ y₁) + eD cQ (Ψ y₂) + eD cQ (Ψ y₃)) := by
            rw [hd_eq]; dsimp [eD, euclidDot]; ring
          rw [this, q1, q2, q3]; nlinarith [ph_ip]
        have hge_half : 1 / 2 ≤ eD cQ cF := by
          have hle1 : eD cQ d ≤ 1 := by
            have uQ := ditwu hcQ24; have ud := d6_u htd_d.1; dsimp [eD, euclidDot] at uQ ud ⊢
            nlinarith [sq_nonneg (cQ 0 - d 0), sq_nonneg (cQ 1 - d 1),
              sq_nonneg (cQ 2 - d 2), sq_nonneg (cQ 3 - d 3)]
          linarith
        have h00 : ∀ z, D24 z → z ∈ c24 0 0 := fun z hz =>
          ⟨z, hz, by change z = qM (qM qU z) qU; rw [qM_1l, qM_1r]⟩
        rcases indor (c24_in 0 0) (h00 cQ hcQ24) (h00 cF hcF24) with
          e | e | e | e | e
        · exact Or.inl ((undoe (ditwu hcQ24) (ditwu hcF24)).mp e)
        · exact Or.inr ((undoe (ditwu hcQ24) (d6_u htd_d.1)).mp (by linarith))
        all_goals exfalso; linarith
      rcases hcQ_or with rfl | rfl
      · exfalso; apply hQF
        refine sc_cl hfeQ' hfeF' hQset' hFset' (hKQ x hxK) hvF fun w hw z₁ hz1 ez1 hdw => ?_
        have hed : pE Q v (sL (sL v ev sS cQ) eQ' sS w) := by
          have h1 := (hedQ' z₁ w hz1 hw).mpr hdw
          have ez1' : sL (sL v ev sS cQ) eQ' sS z₁ = v := ez1
          rwa [ez1'] at h1
        have hmem : sL (sL v ev sS cQ) eQ' sS w ∈
            sL v ev sS '' {u | D96 u} := by
          rw [← hv_link]; exact ⟨Q, hQT, hed⟩
        rcases hmem with ⟨u, hu, eu⟩
        exact eu ▸ (hF_iff u hu).mpr ((hQ_iff u hu).mp (eu.symm ▸ hed.2.1))
      · exact hcQ24
    · obtain ⟨Q, hQT, hQ6, hvQ, eQ, hfeQ, hQset⟩ := hex_v d hd24
      have hQ_in : ∀ u, D96 u → eD d u = phi / 2 →
          sL v ev sS u ∈ Q := by
        obtain ⟨cQ, _, hcQ24, _, _, _, hQ_iff⟩ := hall_v Q hQT hQ6 hvQ
        have hcQd : cQ = d := by
          obtain ⟨u', hu'⟩ := card_pos.mp
            (show 0 < (f2I.filter fun z => eD cQ z = phi / 2).card by
              rw [(ico_f (Or.inl hcQ24)).1]; norm_num)
          rcases mem_filter.mp hu' with ⟨hu'2, dcu'⟩; have hu'6 := (m_f2I u').mp hu'2
          let u'' := pSt u' cQ; have hu''6 := pSt_6 hu'6 (Or.inl hcQ24) (by rwa [eD_c])
          have du'' := (pSt_d (d6_u hu'6) (ditwu hcQ24) (by rwa [eD_c])).1
          have sn1 : D96 u' := hu'6.resolve_left fun h24 =>
            (i24_nd (c24_in 0 0)
              ⟨cQ, hcQ24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩
              ⟨u', h24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩).1 dcu'
          have sn2 : D96 u'' := hu''6.resolve_left fun h24 =>
            (i24_nd (c24_in 0 0)
              ⟨cQ, hcQ24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩
              ⟨u'', h24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩).1 du''
          have hrat : cosh sS ^ 2 - cosh sS =
              (phi / 2) * sinh sS ^ 2 := by
            have hsh2 : sinh sS ^ 2 = cosh sS ^ 2 - 1 := by linarith [cosh_sq_sub_sinh_sq sS]
            rw [hsh2, ch_sS]; dsimp only [phi]; have hs5 := sq_s5
            have a : (2 + sqrt 5) ^ 2 - (2 + sqrt 5) = 2 + 3 * sqrt 5 + sqrt 5 ^ 2 := by ring
            have b : (1 + sqrt 5) / 2 / 2 * ((2 + sqrt 5) ^ 2 - 1) =
              (3 + 7 * sqrt 5 + 5 * sqrt 5 ^ 2 + sqrt 5 ^ 2 * sqrt 5) / 4 :=
              by ring
            rw [a, b, hs5]; ring
          have hsh2_ne : sinh sS ^ 2 ≠ 0 := pow_ne_zero 2 (sinh_pos_iff.mpr sS_p).ne'
          have hdu : ∀ z, D96 z → sL v ev sS z ∈ Q →
              eD d z = phi / 2 := fun z _ hzQ => by
            obtain ⟨y, _, hye⟩ : ∃ y, D6 y ∧ sL (sL v ev sS d) eQ sS y = sL v ev sS z :=
              (Set.ext_iff.mp hQset _).mp (mem_coe.mpr hzQ)
            have h1 := sL_in hfev sS sS d z; rw [← hye, spbai hfeQ sS y] at h1
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show sinh sS ^ 2 *
              (eD d z - phi / 2) = 0 by linarith [h1, hrat])).resolve_left hsh2_ne)
          have e1' := hdu u' sn1 ((hQ_iff u' sn1).mpr dcu')
          have e2' := hdu u'' sn2 ((hQ_iff u'' sn2).mpr du'')
          have hsum : eD d cQ = 1 := by
            have : phi * eD d cQ = eD d u' + eD d u'' := by
              dsimp [u'', pSt, eD, euclidDot]; ring
            rw [e1', e2'] at this; exact mul_left_cancel₀ (ne_of_gt ph_p) (by linarith)
          exact ((undoe (ditwu hd24) (ditwu hcQ24)).mp hsum).symm
        subst hcQd; exact fun u hu h => (hQ_iff u hu).mpr h
      have hQF : Q ≠ F := fun he => by
        subst he; have hd1 : eD (Ψ y₁) d = phi / 2 := htd_d.2.2.1
        have hdp : eD d (pSt (Ψ y₁) d) = phi / 2 := (pSt_d (disnu i1.2.2.1) (ditwu hd24) hd1).1
        have hpsn : D96 (pSt (Ψ y₁) d) :=
          (pSt_6 (Or.inr i1.2.2.1) (Or.inl hd24) hd1).resolve_left fun h24 =>
            (i24_nd (c24_in 0 0)
              ⟨d, hd24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩
              ⟨_, h24, by change _ = qM (qM qU _) qU; rw [qM_1l, qM_1r]⟩).1 hdp
        have hbad := (hF_iff _ hpsn).mp (hQ_in _ hpsn hdp)
        have h0 : eD cF (pSt (Ψ y₁) d) = 0 := by
          have e : eD cF (pSt (Ψ y₁) d) =
              phi * eD cF d - eD cF (Ψ y₁) := by
            dsimp only [pSt, eD, euclidDot]; ring
          rw [e, htd_d.2.1, ← hΨ_x, hΨ_dot, i1.2.1]; ring
        linarith [hbad, h0, ph_p]
      refine ⟨Q, hQT, hQF, hQ6, fun y hyK => ?_⟩
      by_cases hyx : y = x
      · exact hyx ▸ hvQ
      · have hye : y ∈ ({y₁, y₂, y₃} : Finset _) := hKer ▸ mem_erase.mpr ⟨hyx, hyK⟩
        simp only [mem_insert, mem_singleton] at hye; rcases hye with rfl | rfl | rfl
        · rw [← i1.2.2.2]; exact hQ_in _ i1.2.2.1 (by rw [eD_c]; exact htd_d.2.2.1)
        · rw [← i2.2.2.2]; exact hQ_in _ i2.2.2.1 (by rw [eD_c]; exact htd_d.2.2.2.1)
        · rw [← i3.2.2.2]; exact hQ_in _ i3.2.2.1 (by rw [eD_c]; exact htd_d.2.2.2.2)
  exact no_gc X hcorona

/-- **Resolution of MathOverflow 437153 (Daniel Sebald, 2022)**: there is no convex uniform
honeycomb of hyperbolic 4-space `H4` whose facets are regular hyperbolic 5-cells and regular
hyperbolic 600-cells and whose vertex figure is the uniform snub 24-cell. -/
theorem not_mathoverflow_437153 :
    ¬ ∃ T : Set (Finset (Fin 5 → ℝ)), IsConvexUniformHoneycomb T ∧
      (∀ P ∈ T, (∃ s, IsRegularFiveCell s P) ∨ (∃ s, IsRegularSixHundredCell s P)) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSnub24CellDir u} T v :=
  fun ⟨T, hU, hF, hV⟩ => not_exists_fiveCell_sixHundredCell_honeycomb ⟨T, hU.1, hF, hV⟩
/-! ### Part 4: Explicit arithmetic `[3,3,3,5]` Coxeter honeycomb in `H4`, nonexistence of
`k`-fold 24-cell partial diminishings `k-pd{3,3,3,5}` (`1 <= k <= 5`) and 6-colorings, and
geometric dihedral angle realization -/
private noncomputable def cRt (i : Fin 5) : R5 :=
  match i with
  | 0 => fun | 0 => -sqrt phi | 1 => phi | _ => 0
  | 1 => fun | 1 => -iq / 2 | 3 => 1 / 2 | 4 => -phi / 2 | _ => 0
  | 2 => fun | 3 => -1 | _ => 0
  | 3 => fun | 2 => -phi / 2 | 3 => 1 / 2 | 4 => iq / 2 | _ => 0
  | 4 => fun | 2 => 1 | _ => 0
private def cG2 (i j : Fin 5) : ZP := if i = j then (2, 0)
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (-1, 0)
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then (0, -1)
  else (0, 0)
private def cIZ (i j : Fin 5) : ZP :=
  match i, j with
  | 0, 0 => (1, -1)  | 0, 1 => (0, -2)  | 0, 2 => (-1, -3)  | 0, 3 => (-2, -4)  | 0, 4 => (-2, -3)
  | 1, 0 => (0, -2)  | 1, 1 => (0, -4)  | 1, 2 => (-2, -6)  | 1, 3 => (-4, -8)  | 1, 4 => (-4, -6)
  | 2, 0 => (-1, -3) | 2, 1 => (-2, -6) | 2, 2 => (-3, -9)  | 2, 3 => (-6, -12) | 2, 4 => (-6, -9)
  | 3, 0 => (-2, -4) | 3, 1 => (-4, -8) | 3, 2 => (-6, -12) | 3, 3 => (-8, -16) | 3, 4 => (-8, -12)
  | 4, 0 => (-2, -3) | 4, 1 => (-4, -6) | 4, 2 => (-6, -9)  | 4, 3 => (-8, -12) | 4, 4 => (-5, -10)
private lemma cRt_g (i j : Fin 5) :
    2 * mI (cRt i) (cRt j) = zR (cG2 i j) := by
  have hs : sqrt phi ^ 2 = phi := sq_sqrt (le_of_lt ph_p)
  have hp := ph_sq; have hi := ip_eq; have hpi := ph_ip
  have hss : sqrt phi * sqrt phi = phi := by rw [← sq, hs]
  have hii : iq * iq = 2 - phi := by rw [hi]; linarith [hp]
  have hpp : phi * phi = phi + 1 := by linarith [hp]
  have hns : -sqrt phi * sqrt phi = -phi := by rw [neg_mul, hss]
  have hn2 : -iq / 2 * (-iq / 2) = (2 - phi) / 4 := by linarith [hii]
  have hn3 : -phi / 2 * (-phi / 2) = (phi + 1) / 4 := by linarith [hpp]
  have hn4 : -phi / 2 * (iq / 2) = -1 / 4 := by linarith [hpi]
  have hn5 : phi * (-iq / 2) = -1 / 2 := by linarith [hpi]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt, cG2,
       minkowskiInner, zR, ↓reduceIte, Fin.isValue, Fin.reduceEq, or_self]
     norm_num; (first | done | linarith [hns, hss, hpp, hii, hi, hpi, hn2, hn3, hn4, hn5]))
private lemma cG_mi (i j : Fin 5) :
    ∑ k : Fin 5, (zR (cG2 i k) / 2) * zR (cIZ k j) = if i = j then 1 else 0 := by
  have hp := ph_sq
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, Fin.isValue]; dsimp [cG2, cIZ, zR];
     push_cast; linarith [hp])
private lemma cG_ci (i j : Fin 5) :
    ∑ k : Fin 5, (zC (cG2 i k) / 2) * zC (cIZ k j) = if i = j then 1 else 0 := by
  have hp := ph_sq
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, Fin.isValue]; dsimp [cG2, cIZ, zC];
     push_cast; linarith [hp])
private lemma cocop (u : R5) :
    (u 0 - u 1 / 2) ^ 2 + 3 / 4 * (u 1 - 2 / 3 * u 2) ^ 2 +
      2 / 3 * (u 2 - 3 / 4 * u 3) ^ 2 + 5 / 8 * (u 3 + 4 / 5 * iq * u 4) ^ 2 +
      (1 - 2 / 5 * iq ^ 2) * u 4 ^ 2 =
    ∑ i : Fin 5, ∑ j : Fin 5, u i * u j * (zC (cG2 i j) / 2) := by
  simp only [Fin.sum_univ_five, Fin.isValue]
  dsimp [cG2, zC]; push_cast; rw [ip_eq]; nlinarith [ph_sq]
private lemma cocos (c : Fin 5 → ZP) (m : Fin 5) :
    zC (c m) ^ 2 ≤ ∑ i : Fin 5, ∑ j : Fin 5, zC (c i) * zC (c j) * zC (cIZ i j) := by
  let Qs : R5 → R5 → ℝ := fun u v => ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * (zC (cG2 i j) / 2)
  have hQpos : ∀ u, 0 ≤ Qs u u := fun u => by
    dsimp only [Qs]; rw [← cocop]; have : 0 < 1 - 2 / 5 * iq ^ 2 := by nlinarith [ipsq, ip_p]
    positivity
  let y : R5 := fun k => ∑ i : Fin 5, zC (c i) * zC (cIZ k i)
  have hsym : ∀ k i, cIZ k i = cIZ i k := by
    intro k i; fin_cases k <;> fin_cases i <;> rfl
  have hgsym : ∀ k i, cG2 k i = cG2 i k := by
    intro k i; fin_cases k <;> fin_cases i <;> rfl
  have hQy : ∀ k, ∑ j : Fin 5, (zC (cG2 k j) / 2) * y j = zC (c k) := by
    intro k; dsimp only [y]
    simp_rw [mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (_ / 2) (zC (c _)), mul_assoc, ← mul_sum, cG_ci]
    simp
  have hQyy : Qs y y =
      ∑ i : Fin 5, ∑ j : Fin 5, zC (c i) * zC (c j) * zC (cIZ i j) := by
    dsimp only [Qs]
    have hstep : ∀ i, ∑ j : Fin 5, y i * y j * (zC (cG2 i j) / 2) =
        y i * zC (c i) := fun i => by
      rw [← hQy i, mul_sum]; refine sum_congr rfl fun j _ => by ring
    simp_rw [hstep, y, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hsym i j]; ring
  let em : R5 := fun k => if k = m then 1 else 0
  have hQem : Qs em em = 1 := by
    dsimp only [Qs, em]; simp [cG2, zC]
  have hQey : Qs em y = zC (c m) := by
    dsimp only [Qs]
    have hstep : ∀ i, ∑ j : Fin 5, em i * y j * (zC (cG2 i j) / 2) =
        em i * zC (c i) := fun i => by
      rw [← hQy i, mul_sum]; refine sum_congr rfl fun j _ => by ring
    simp_rw [hstep, em]; simp
  have hexp : ∀ t : ℝ, 0 ≤ Qs y y - 2 * t * Qs em y + t ^ 2 * Qs em em := fun t => by
    have := hQpos (fun k => y k - t * em k)
    convert this using 1
    dsimp only [Qs]; simp_rw [Fin.sum_univ_five]
    simp only [hgsym 1 0, hgsym 2 0, hgsym 2 1, hgsym 3 0, hgsym 3 1, hgsym 3 2,
      hgsym 4 0, hgsym 4 1, hgsym 4 2, hgsym 4 3]; ring
  have := hexp (zC (c m)); rw [hQyy, hQey, hQem] at this; nlinarith
private noncomputable def cWt (j : Fin 5) : R5 := fun m => ∑ k : Fin 5, zR (cIZ k j) * cRt k m
private lemma cWt_r (j i : Fin 5) :
    mI (cWt j) (cRt i) = if i = j then 1 else 0 := by
  have : mI (cWt j) (cRt i) =
      ∑ k : Fin 5, (zR (cG2 i k) / 2) * zR (cIZ k j) := by
    rw [mI_c]; change mI (cRt i) (∑ k : Fin 5, zR (cIZ k j) • cRt k) = _; rw [mI_sr]
    refine sum_congr rfl fun k _ => ?_
    rw [mI_c, mI_sl, mI_c,
      show mI (cRt i) (cRt k) = zR (cG2 i k) / 2 by
        linarith [cRt_g i k]]; ring
  rw [this, cG_mi]
private lemma cWt_i (i j : Fin 5) :
    mI (cWt i) (cWt j) = zR (cIZ i j) := by
  change mI (cWt i) (∑ k : Fin 5, zR (cIZ k j) • cRt k) = _; rw [mI_sr]
  have : ∀ k ∈ univ, mI (cWt i) (zR (cIZ k j) • cRt k) =
      zR (cIZ k j) * (if k = i then 1 else 0) := fun k _ => by
    rw [mI_c, mI_sl, mI_c, cWt_r]
  rw [sum_congr rfl this]; simp
private lemma code (x : R5) :
    x = fun m => ∑ j : Fin 5, mI x (cRt j) * cWt j m := by
  suffices hzero : ∀ d : R5, (∀ i, mI d (cRt i) = 0) → d = 0 by
    let sw : R5 := ∑ j : Fin 5, mI x (cRt j) • cWt j
    have hd := hzero (x + (-1 : ℝ) • sw) fun i => by
      rw [mI_al, mI_sl, mI_c sw, mI_sr]
      have hs : ∑ j : Fin 5, mI (cRt i)
          (mI x (cRt j) • cWt j) = mI x (cRt i) := by
        have : ∀ j ∈ univ, mI (cRt i) (mI x (cRt j) • cWt j) =
            mI x (cRt j) * (if i = j then 1 else 0) := fun j _ => by
          rw [mI_c, mI_sl, cWt_r]
        rw [sum_congr rfl this]; simp
      rw [hs]; ring
    funext m; have hm := congrFun hd m
    simp only [sw, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at hm
    linarith
  intro d hd; have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3; have h4 := hd 4
  simp only [minkowskiInner, cRt, Fin.isValue] at h0 h1 h2 h3 h4
  have d2 : d 2 = 0 := by linarith [h4]
  have d3 : d 3 = 0 := by linarith [h2]
  have d4 : d 4 = 0 := by
    have : d 4 * (iq / 2) = 0 := by rw [d2, d3] at h3; linarith [h3]
    exact (mul_eq_zero.mp this).resolve_right (by linarith [ip_p])
  have d1 : d 1 = 0 := by
    have : d 1 * (-iq / 2) = 0 := by rw [d3, d4] at h1; linarith [h1]
    exact (mul_eq_zero.mp this).resolve_right (by linarith [ip_p])
  have d0 : d 0 = 0 := by
    have : d 0 * sqrt phi = 0 := by rw [d1] at h0; linarith [h0]
    exact (mul_eq_zero.mp this).resolve_right (sqrt_pos.mpr ph_p).ne'
  funext m; fin_cases m <;> assumption
private lemma cofov :
    cWt 4 0 = sqrt phi * (3 * phi + 2) ∧
    mI (cWt 4) (cWt 4) = -(10 * phi + 5) := by
  refine ⟨?_, ?_⟩
  · simp [cWt, Fin.sum_univ_five, cIZ, cRt, zR]; ring
  · rw [cWt_i]; dsimp [cIZ, zR]; push_cast; ring
private lemma cone (i j : Fin 5) : zR (cIZ i j) < 0 := by
  have hs5 := s5_bd
  fin_cases i <;> fin_cases j <;> (dsimp [cIZ, zR, phi]; push_cast; linarith)
private noncomputable def cRf (i : Fin 5) (x : R5) : R5 := fun m => x m - 2 * mI (cRt i) x * cRt i m
private lemma cRf_v (i : Fin 5) (x : R5) :
    cRf i (cRf i x) = x := by
  have hrr : mI (cRt i) (cRt i) = 1 := by
    have := cRt_g i i; simp [cG2, zR] at this; linarith
  have he : cRf i x = x + (-2 * mI (cRt i) x) • cRt i := by
    funext m; dsimp [cRf]; ring
  have hrx : mI (cRt i) (cRf i x) = -mI (cRt i) x := by
    rw [he, mI_c, mI_al, mI_sl, mI_c x, hrr]; ring
  funext m; dsimp only [cRf]; rw [hrx]; ring
private lemma cRf_i (i : Fin 5) (x y : R5) :
    mI (cRf i x) (cRf i y) = mI x y := by
  have hrr : mI (cRt i) (cRt i) = 1 := by
    have := cRt_g i i; simp [cG2, zR] at this; linarith
  have he : ∀ w, cRf i w = w + (-2 * mI (cRt i) w) • cRt i :=
    fun w => by funext m; dsimp [cRf]; ring
  rw [he x, he y]
  have hr : ∀ z, mI z (y + (-2 * mI (cRt i) y) • cRt i) =
      mI z y + (-2 * mI (cRt i) y) * mI z (cRt i) :=
    fun z => by
      rw [mI_c, mI_al, mI_sl, mI_c y z, mI_c (cRt i) z]
  rw [mI_al, mI_sl, hr x, hr (cRt i), mI_c x (cRt i), hrr]; ring
private lemma comeH (i : Fin 5) {x : R5} (hx : x ∈ H4) :
    cRf i x ∈ H4 := by
  have hnn : mI (cRf i x) (cRf i x) = -1 := by
    rw [cRf_i]; exact hx.1
  refine ⟨hnn, ?_⟩
  have hprod : mI x (cRf i x) ≤ -1 := by
    rw [show mI x (cRf i x) =
        minkowskiInner x x - 2 * minkowskiInner (cRt i) x ^ 2 from by
      rw [show cRf i x = x + (-2 * minkowskiInner (cRt i) x) • cRt i from by
        funext m; dsimp [cRf]; ring]
      simp only [mI_]; rw [mI_c, mI_al, mI_sl, mI_c (cRt i)]
      ring, hx.1]
    nlinarith [sq_nonneg (minkowskiInner (cRt i) x)]
  by_contra hle
  have hneg : (-1 : ℝ) • cRf i x ∈ H4 := by
    refine ⟨by simp only [mI_]; rw [mI_sl, mI_c, mI_sl, hnn]; ring, ?_⟩
    have h0 : cRf i x 0 ≤ 0 := not_lt.mp hle; rcases lt_or_eq_of_le h0 with hlt | heq
    · simp; linarith
    · exfalso; dsimp [mI, minkowskiInner] at hnn; rw [heq] at hnn
      nlinarith [sq_nonneg (cRf i x 1), sq_nonneg (cRf i x 2),
        sq_nonneg (cRf i x 3), sq_nonneg (cRf i x 4)]
  have := h4inl hx hneg; rw [mI_c, mI_sl, mI_c] at this; linarith
private noncomputable def cAc : List (Fin 5) → R5 → R5
  | [], x => x
  | i :: w, x => cRf i (cAc w x)
private lemma cAc_a (w₁ w₂ : List (Fin 5)) (x : R5) :
    cAc (w₁ ++ w₂) x = cAc w₁ (cAc w₂ x) := by
  induction w₁ with
  | nil => rfl
  | cons i w ih => simp [cAc, ih]
private lemma cAc_r (w : List (Fin 5)) (x : R5) :
    cAc w.reverse (cAc w x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [cAc, cAc_a, cRf_v, ih]
private lemma cAc_i (w : List (Fin 5)) (x y : R5) :
    mI (cAc w x) (cAc w y) = mI x y := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [cAc, cRf_i, ih]
private lemma cAc_l (w : List (Fin 5)) (a b : ℝ) (x y : R5) :
    cAc w (a • x + b • y) = a • cAc w x + b • cAc w y := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cAc, ih]
    funext m; simp only [cRf, minkowskiInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma cAc_s {ι : Type*} (w : List (Fin 5)) (s : Finset ι)
    (a : ι → ℝ) (f : ι → R5) :
    cAc w (∑ k ∈ s, a k • f k) = ∑ k ∈ s, a k • cAc w (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => have := cAc_l w 0 0 0 0; simpa using this
  | @insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]; have := cAc_l w (a k) 1 (f k) (∑ j ∈ s, a j • f j)
    simpa [ih] using this
private lemma cAc_h (w : List (Fin 5)) : HI (cAc w) := by
  have hmem : ∀ v : List (Fin 5), ∀ x ∈ H4, cAc v x ∈ H4 := fun v => by
    induction v with
    | nil => intro x hx; exact hx
    | cons i v ih => intro x hx; exact comeH i (ih x hx)
  refine ⟨hmem w, fun y hy => ⟨cAc w.reverse y, hmem w.reverse y hy, ?_⟩,
    fun x y _ _ => by dsimp only [hD, hypDist]; simp only [mI_]; rw [cAc_i]⟩
  have := cAc_r w.reverse y; simpa using this
private def cW4 : List (Fin 5) → Fin 5 → ZP
  | [], j => if j = 4 then (1, 0) else (0, 0)
  | i :: w, j => zS (cW4 w j) (zM (cG2 j i) (cW4 w i))
private lemma cW4_sp (w : List (Fin 5)) (j : Fin 5) :
    mI (cAc w (cWt 4)) (cRt j) = zR (cW4 w j) := by
  induction w generalizing j with
  | nil =>
    rw [cAc, cWt_r, cW4]; split_ifs <;> simp [zR]
  | cons i w ih =>
    rw [cAc, cW4, zR_s, zR_m, ← ih j, ← ih i, ← cRt_g j i,
      show cRf i (cAc w (cWt 4)) = cAc w (cWt 4) +
        (-2 * mI (cRt i) (cAc w (cWt 4))) • cRt i from by
        funext m; dsimp [cRf]; ring,
      mI_al, mI_sl,
      mI_c (cRt i) (cAc w (cWt 4)),
      mI_c (cRt i) (cRt j)]; ring
private lemma como (w : List (Fin 5)) :
    ∃ j : Fin 5, ¬ ((5 : ℤ) ∣ (cW4 w j).1 + 3 * (cW4 w j).2) := by
  let f : ZP → ℤ := fun z => (z.1 + 3 * z.2) % 5
  have hf_sub : ∀ x y, f (zS x y) = (f x - f y) % 5 := fun x y => by
    dsimp [f, zS]; omega
  have hf_mul : ∀ x y, f (zM x y) = f x * f y % 5 := fun x y => by
    dsimp [f, zM]
    have : x.1 * y.1 + x.2 * y.2 + 3 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) =
        (x.1 + 3 * x.2) * (y.1 + 3 * y.2) + 5 * (-x.2 * y.2) := by ring
    rw [this, Int.add_mul_emod_self_left, Int.mul_emod]
  by_contra hall
  have hz : ∀ j, f (cW4 w j) = 0 := fun j => by
    have : (5 : ℤ) ∣ (cW4 w j).1 + 3 * (cW4 w j).2 := not_not.mp fun h => hall ⟨j, h⟩
    dsimp [f]; omega
  have hback : ∀ v : List (Fin 5), (∀ j, f (cW4 v j) = 0) → False := by
    intro v; induction v with
    | nil => intro h; have := h 4; simp [cW4, f] at this
    | cons i v ih =>
      intro h; apply ih; intro j; have hi := h i; have hj := h j
      have hgi : f (cG2 i i) = 2 := by fin_cases i <;> simp [cG2, f]
      rw [cW4, hf_sub, hf_mul, hgi] at hi
      have hvib : 0 ≤ f (cW4 v i) ∧ f (cW4 v i) < 5 :=
        ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      have hvi : f (cW4 v i) = 0 := by
        have r : f (cW4 v i) = 0 ∨ f (cW4 v i) = 1 ∨ f (cW4 v i) = 2 ∨
            f (cW4 v i) = 3 ∨ f (cW4 v i) = 4 := by omega
        rcases r with e | e | e | e | e <;> (rw [e] at hi; omega)
      rw [cW4, hf_sub, hf_mul, hvi, mul_zero, Int.zero_emod, sub_zero] at hj
      have : 0 ≤ f (cW4 v j) ∧ f (cW4 v j) < 5 :=
        ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      omega
  exact hback w hz
private lemma cW4_qd (w : List (Fin 5)) :
    (∑ a : Fin 5, ∑ b : Fin 5, zR (cW4 w a) * zR (cW4 w b) * zR (cIZ a b) = -(10 * phi + 5)) ∧
    (∑ a : Fin 5, ∑ b : Fin 5, zC (cW4 w a) * zC (cW4 w b) * zC (cIZ a b) = 10 * phi - 15) := by
  let c := cW4 w
  let zsum : (Fin 5 → ZP) → ZP := fun g => zA (zA (zA (zA (g 0) (g 1)) (g 2)) (g 3)) (g 4)
  have hzR : ∀ g, zR (zsum g) = ∑ k : Fin 5, zR (g k) := fun g => by
    simp [zsum, Fin.sum_univ_five, zR_a]
  have hzC : ∀ g, zC (zsum g) = ∑ k : Fin 5, zC (g k) := fun g => by
    simp [zsum, Fin.sum_univ_five, zC_a]
  let qZ : ZP := zsum fun a => zsum fun b => zM (zM (c a) (c b)) (cIZ a b)
  have hqR : zR qZ =
      ∑ a : Fin 5, ∑ b : Fin 5, zR (c a) * zR (c b) * zR (cIZ a b) := by
    simp [qZ, hzR, zR_m]
  have hqC : zC qZ =
      ∑ a : Fin 5, ∑ b : Fin 5, zC (c a) * zC (c b) * zC (cIZ a b) := by
    simp [qZ, hzC, zC_m]
  have hval : zR qZ = zR (-5, -10) := by
    rw [hqR]; have hy := code (cAc w (cWt 4))
    have hnorm : mI (cAc w (cWt 4)) (cAc w (cWt 4)) = -(10 * phi + 5) := by rw [cAc_i, cofov.2]
    have hexp : mI (cAc w (cWt 4)) (cAc w (cWt 4)) =
        ∑ a : Fin 5, ∑ b : Fin 5, zR (c a) * zR (c b) * zR (cIZ a b) := by
      conv_lhs => rw [hy]
      change mI (∑ a : Fin 5, mI (cAc w (cWt 4)) (cRt a) •
        cWt a) (∑ b : Fin 5, mI (cAc w (cWt 4)) (cRt b) •
        cWt b) = _
      rw [mI_sr]
      simp_rw [cW4_sp, mI_c _ (_ • cWt _), mI_sl, mI_sr]
      rw [Finset.sum_comm]; refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
      rw [mI_c, mI_sl, cWt_i]; ring
    rw [← hexp, hnorm]; dsimp [zR]; push_cast; ring
  have hqZ : qZ = (-5, -10) := zpin hval
  refine ⟨by rw [← hqR, hval]; dsimp [zR]; push_cast; ring, ?_⟩
  rw [← hqC, hqZ]; dsimp [zC]; push_cast; ring
private lemma cW4_of (M : ℝ) :
    {y : R5 | ∃ w : List (Fin 5), y = cAc w (cWt 4) ∧ y 0 ≤ M}.Finite := by
  have hs5 := s5_bd; let B : ℕ := Nat.ceil (4 * (|M| + 2) + 4)
  let box : Finset (Fin 5 → ZP) :=
    Fintype.piFinset fun _ : Fin 5 =>
      (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))
  let f : (Fin 5 → ZP) → R5 := fun c m => ∑ j : Fin 5, zR (c j) * cWt j m
  refine ((box.image f).finite_toSet).subset ?_
  rintro _ ⟨w, rfl, hy0⟩
  have hq := cW4_qd w; have hy_nn := cAc_i w (cWt 4) (cWt 4); rw [cofov.2] at hy_nn
  set y := cAc w (cWt 4)
  have hy_pos : 0 < y 0 := by
    have : 0 < (1 / sqrt (10 * phi + 5)) :=
      one_div_pos.mpr (sqrt_pos.mpr (by dsimp [phi]; linarith))
    have hw40 : 0 < cWt 4 0 := by
      rw [cofov.1]; exact mul_pos (sqrt_pos.mpr ph_p) (by dsimp [phi]; linarith)
    have hH : (1 / sqrt (10 * phi + 5)) • cWt 4 ∈ H4 := by
      refine ⟨?_, mul_pos this hw40⟩
      simp only [mI_]; rw [mI_sl, mI_c, mI_sl, cofov.2]
      have hsq : sqrt (10 * phi + 5) ^ 2 = 10 * phi + 5 := sq_sqrt (by dsimp [phi]; linarith)
      have hne : sqrt (10 * phi + 5) ≠ 0 := (sqrt_pos.mpr (by dsimp [phi]; linarith)).ne'
      field_simp [hne]; nlinarith
    have hHy := (cAc_h w).1 _ hH
    have hlin := congrFun (cAc_l w (1 / sqrt (10 * phi + 5)) 0 (cWt 4) 0) 0
    simp only [zero_smul, add_zero, Pi.smul_apply, smul_eq_mul] at hlin
    have hpos := hHy.2; rw [hlin] at hpos; exact (mul_pos_iff_of_pos_left this).mp hpos
  have hM_pos : 0 < M := lt_of_lt_of_le hy_pos hy0
  have hsp : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 ≤ M ^ 2 := by
    dsimp [mI, minkowskiInner] at hy_nn; nlinarith [ph_p]
  have hcoord : ∀ k : Fin 5, |y k| ≤ |M| := fun k => by
    rw [abs_of_pos hM_pos]
    have hbd : ∀ t : ℝ, t ^ 2 ≤ M ^ 2 → |t| ≤ M := fun t ht =>
      abs_le.mpr ⟨by nlinarith [sq_nonneg (t + M)], by nlinarith [sq_nonneg (M - t)]⟩
    have s1 := sq_nonneg (y 1); have s2 := sq_nonneg (y 2)
    have s3 := sq_nonneg (y 3); have s4 := sq_nonneg (y 4)
    have c0 : |y 0| ≤ M := abs_le.mpr ⟨by linarith, hy0⟩
    have c1 : |y 1| ≤ M := hbd _ (by linarith)
    have c2 : |y 2| ≤ M := hbd _ (by linarith)
    have c3 : |y 3| ≤ M := hbd _ (by linarith)
    have c4 : |y 4| ≤ M := hbd _ (by linarith)
    fin_cases k <;> assumption
  refine mem_coe.mpr (mem_image.mpr ⟨cW4 w, ?_, ?_⟩)
  · refine Fintype.mem_piFinset.mpr fun j => ?_
    have hcs : |zC (cW4 w j)| ≤ 2 := by
      have := (cocos (cW4 w) j).trans_eq hq.2
      exact abs_le.mpr ⟨by dsimp [phi] at this; nlinarith, by dsimp [phi] at this; nlinarith⟩
    have hcr : |zR (cW4 w j)| ≤ 4 * |M| := by
      rw [← cW4_sp]
      have hsp_b : 0 < sqrt phi ∧ sqrt phi < 2 :=
        ⟨sqrt_pos.mpr ph_p, by
          have h1 : sqrt phi ^ 2 < 4 := by
            rw [sq_sqrt ph_p.le]; dsimp [phi]; linarith
          nlinarith [sqrt_nonneg phi]⟩
      have c0 := abs_le.mp (hcoord 0); have c1 := abs_le.mp (hcoord 1)
      have c2 := abs_le.mp (hcoord 2); have c3 := abs_le.mp (hcoord 3)
      have c4 := abs_le.mp (hcoord 4)
      have hp_b : 0 < phi ∧ phi < 2 := ⟨ph_p, by dsimp [phi]; linarith⟩
      have hi_b : 0 < iq ∧ iq < 1 := ⟨ip_p, by dsimp [iq]; linarith⟩
      have m0 := abs_nonneg M; have a0 := hcoord 0; have a1 := hcoord 1; have a2 := hcoord 2
      have a3 := hcoord 3; have a4 := hcoord 4
      have mb : ∀ u c d : ℝ, |u| ≤ |M| → 0 ≤ c → c ≤ d → |u * c| ≤ d * |M| :=
        fun u c d hu hc hcd => by
          rw [abs_mul, abs_of_nonneg hc]
          exact (mul_le_mul_of_nonneg_right hu hc).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcd m0)
      rcases abs_le.mp (mb (y 0) _ 2 a0 hsp_b.1.le hsp_b.2.le) with ⟨l0, u0⟩
      rcases abs_le.mp (mb (y 1) _ 2 a1 hp_b.1.le hp_b.2.le) with ⟨l1, u1⟩
      rcases abs_le.mp (mb (y 1) (iq / 2) 1 a1 (by linarith) (by linarith)) with ⟨l1i, u1i⟩
      rcases abs_le.mp (mb (y 2) (phi / 2) 1 a2 (by linarith) (by linarith)) with ⟨l2p, u2p⟩
      rcases abs_le.mp (mb (y 4) (phi / 2) 1 a4 (by linarith) (by linarith)) with ⟨l4p, u4p⟩
      rcases abs_le.mp (mb (y 4) (iq / 2) 1 a4 (by linarith) (by linarith)) with ⟨l4i, u4i⟩
      fin_cases j
      · change |mI y (cRt 0)| ≤ _
        rw [show mI y (cRt 0) = y 0 * sqrt phi + y 1 * phi by
          simp [minkowskiInner, cRt]]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |mI y (cRt 1)| ≤ _
        rw [show mI y (cRt 1) =
          -(y 1 * (iq / 2)) + y 3 / 2 - y 4 * (phi / 2) by simp [minkowskiInner, cRt]; ring]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |mI y (cRt 2)| ≤ _
        rw [show mI y (cRt 2) = -y 3 by simp [minkowskiInner, cRt]]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |mI y (cRt 3)| ≤ _
        rw [show mI y (cRt 3) =
          -(y 2 * (phi / 2)) + y 3 / 2 + y 4 * (iq / 2) by simp [minkowskiInner, cRt]; ring]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |mI y (cRt 4)| ≤ _
        rw [show mI y (cRt 4) = y 2 by simp [minkowskiInner, cRt]]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    set a := (cW4 w j).1; set b := (cW4 w j).2
    have hdiff : |(b : ℝ)| * sqrt 5 ≤ 4 * |M| + 2 := by
      have : zR (cW4 w j) - zC (cW4 w j) = (b : ℝ) * sqrt 5 := by
        dsimp [zR, zC, phi]; ring
      rw [← abs_of_pos (by linarith : (0 : ℝ) < sqrt 5), ← abs_mul, ← this]
      linarith [abs_sub (zR (cW4 w j)) (zC (cW4 w j))]
    have hbB : |(b : ℝ)| ≤ (B : ℝ) := by
      have h1 : |(b : ℝ)| ≤ 2 * |M| + 1 := by nlinarith [abs_nonneg (b : ℝ)]
      have h2 : (4 * (|M| + 2) + 4 : ℝ) ≤ B := Nat.le_ceil _; linarith [abs_nonneg M]
    have haB : |(a : ℝ)| ≤ (B : ℝ) := by
      have h1 : |(b : ℝ)| ≤ 2 * |M| + 1 := by nlinarith [abs_nonneg (b : ℝ)]
      have : zC (cW4 w j) = (a : ℝ) - (b : ℝ) * iq := by
        dsimp [zC, iq, phi]; ring
      have hip1 : 0 < iq ∧ iq < 1 := ⟨ip_p, by dsimp [iq]; linarith⟩
      have hbm : |(b : ℝ) * iq| ≤ 2 * |M| + 1 := by
        rw [abs_mul, abs_of_pos hip1.1]; nlinarith [abs_nonneg (b : ℝ)]
      have h2 : (4 * (|M| + 2) + 4 : ℝ) ≤ B := Nat.le_ceil _
      have := abs_le.mp hcs; have := abs_le.mp hbm; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases abs_le.mp haB with ⟨al, au⟩; rcases abs_le.mp hbB with ⟨bl, bu⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast al, by exact_mod_cast au⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast bl, by exact_mod_cast bu⟩⟩
  · dsimp only [f]; simp_rw [← cW4_sp]; exact (code y).symm
private lemma cW4_ch (w : List (Fin 5))
    (hch : ∀ i : Fin 5, 0 ≤ mI (cAc w (cWt 4)) (cRt i)) :
    cAc w (cWt 4) = cWt 4 := by
  have hs5 : (11 / 5 : ℝ) < sqrt 5 ∧ sqrt 5 < 56 / 25 :=
    ⟨by nlinarith [sq_s5, s5_bd.1], by nlinarith [sq_s5, s5_bd.1]⟩
  obtain ⟨hq, hqs⟩ := cW4_qd w; set c := cW4 w
  have hc_nn : ∀ i, 0 ≤ zR (c i) := fun i => by rw [← cW4_sp]; exact hch i
  have hcs : ∀ i, |zC (c i)| < 11 / 10 := fun i => by
    have := (cocos c i).trans_eq hqs
    have hlt : zC (c i) ^ 2 < (11 / 10) ^ 2 := by dsimp [phi] at this; nlinarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hterm_le : ∀ a b, zR (c a) * zR (c b) * zR (cIZ a b) ≤ 0 := fun a b =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hc_nn a) (hc_nn b)) (le_of_lt (cone a b))
  have hdiag_bd : ∀ i, zR (c i) ^ 2 * (-zR (cIZ i i)) ≤ 10 * phi + 5 := fun i => by
    have hsub : zR (c i) * zR (c i) * zR (cIZ i i) ≥
        ∑ a : Fin 5, ∑ b : Fin 5, zR (c a) * zR (c b) * zR (cIZ a b) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
      have s1 : ∑ x ∈ univ.erase i, zR (c i) * zR (c x) * zR (cIZ i x) ≤ 0 :=
        Finset.sum_nonpos fun x _ => hterm_le i x
      have s2 : ∑ a ∈ univ.erase i, ∑ b : Fin 5, zR (c a) * zR (c b) * zR (cIZ a b) ≤ 0 :=
        Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => hterm_le a b
      linarith
    linarith
  have hz_small : ∀ z : ZP, 0 ≤ zR z → |zC z| < 11 / 10 → (zR z < 9 / 10 → z = (0, 0)) ∧
      (zR z ≤ 11 / 10 → z = (0, 0) ∨ z = (1, 0)) ∧
      (zR z ≤ 19 / 10 → z = (0, 0) ∨ z = (1, 0) ∨ z = (0, 1)) := by
    rintro ⟨a, b⟩ h0 hsc
    have hdiff : (b : ℝ) * sqrt 5 = zR (a, b) - zC (a, b) := by
      dsimp [zR, zC, phi]; ring
    have hnorm : ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℝ) = zR (a, b) * zC (a, b) := by
      dsimp [zR, zC, phi]; push_cast; nlinarith [sq_s5]
    rcases abs_lt.mp hsc with ⟨cl, cu⟩
    have hb0_of : zR (a, b) ≤ 11 / 10 → b = 0 := fun hu => by
      have : (-1 : ℝ) < (b : ℝ) ∧ (b : ℝ) < 1 := by
        constructor <;> nlinarith
      have h1 : (-1 : ℤ) < b := by exact_mod_cast this.1
      have h2 : b < 1 := by exact_mod_cast this.2
      omega
    refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
    · have hb0 := hb0_of (by linarith); subst hb0
      dsimp [zR] at h0 hu; push_cast at h0 hu
      have h1 : (0 : ℤ) ≤ a := by exact_mod_cast (show (0 : ℝ) ≤ a by linarith)
      have h2 : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
      exact Prod.ext (by omega) rfl
    · have hb0 := hb0_of hu; subst hb0
      dsimp [zR] at h0 hu; push_cast at h0 hu
      have h1 : (0 : ℤ) ≤ a := by exact_mod_cast (show (0 : ℝ) ≤ a by linarith)
      have h2 : a < 2 := by exact_mod_cast (show (a : ℝ) < 2 by linarith)
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
    · have : (-2 : ℝ) < (b : ℝ) ∧ (b : ℝ) < 2 := ⟨by nlinarith, by nlinarith⟩
      have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
        have l1 : (-2 : ℤ) < b := by exact_mod_cast this.1
        have l2 : b < 2 := by exact_mod_cast this.2
        omega
      dsimp [zR, zC, phi] at h0 hu cl cu; rcases hb with rfl | rfl | rfl
      · exfalso
        have l1 : (1 : ℤ) < a := by exact_mod_cast (show (1 : ℝ) < a by push_cast at h0; linarith)
        have l2 : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by push_cast at cu; linarith)
        omega
      · have l1 : (0 : ℤ) ≤ a := by exact_mod_cast (show (0 : ℝ) ≤ a by push_cast at h0; linarith)
        have l2 : a < 2 := by exact_mod_cast (show (a : ℝ) < 2 by push_cast at cu; linarith)
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
      · have l1 : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by push_cast at cl; linarith)
        have l2 : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by push_cast at hu; linarith)
        have ha : a = 0 := by omega
        subst ha; simp
  have hdb : ∀ (i : Fin 5) (u : ℝ), 0 ≤ u →
      10 * phi + 5 < u ^ 2 * (-zR (cIZ i i)) → zR (c i) < u := fun i u hu hlt => by
    have h1 := hdiag_bd i; have h2 := hc_nn i
    have hpos : 0 < -zR (cIZ i i) := neg_pos.mpr (cone i i)
    by_contra hge
    have hsq : u ^ 2 ≤ zR (c i) ^ 2 := by nlinarith [not_lt.mp hge]
    nlinarith [mul_le_mul_of_nonneg_right hsq hpos.le]
  have hc3 : c 3 = (0, 0) := (hz_small (c 3) (hc_nn 3) (hcs 3)).1
    (hdb 3 (9 / 10) (by norm_num) (by dsimp [cIZ, zR, phi]; push_cast; linarith))
  have hc4_or : c 4 = (0, 0) ∨ c 4 = (1, 0) := (hz_small (c 4) (hc_nn 4) (hcs 4)).2.1
    (le_of_lt (hdb 4 (11 / 10) (by norm_num)
      (by dsimp [cIZ, zR, phi]; push_cast; linarith)))
  rcases hc4_or with hc4 | hc4
  · exfalso
    have hc2_or : c 2 = (0, 0) ∨ c 2 = (1, 0) := (hz_small (c 2) (hc_nn 2) (hcs 2)).2.1
      (le_of_lt (hdb 2 (11 / 10) (by norm_num)
        (by dsimp [cIZ, zR, phi]; push_cast; linarith)))
    have hc2 : c 2 = (0, 0) := hc2_or.resolve_right fun e2 => by
      simp only [Fin.sum_univ_five, Fin.isValue, hc3, hc4, e2] at hq
      have z0 : zR (0, 0) = 0 := by simp [zR]
      have z1 : zR (1, 0) = 1 := by simp [zR]
      simp only [z0, z1, mul_zero, zero_mul, add_zero] at hq
      have h01 : zR (c 0) < 9 / 10 ∧ zR (c 1) < 9 / 10 := by
        have n0 := hc_nn 0; have n1 := hc_nn 1; have t00 := hterm_le 0 0; have t01 := hterm_le 0 1
        have t10 := hterm_le 1 0; have t11 := hterm_le 1 1
        have e02 : zR (cIZ 0 2) = -1 - 3 * phi := by dsimp [cIZ, zR]; norm_num; ring
        have e20 : zR (cIZ 2 0) = -1 - 3 * phi := by dsimp [cIZ, zR]; norm_num; ring
        have e12 : zR (cIZ 1 2) = -2 - 6 * phi := by dsimp [cIZ, zR]; norm_num; ring
        have e21 : zR (cIZ 2 1) = -2 - 6 * phi := by dsimp [cIZ, zR]; norm_num; ring
        have e22 : zR (cIZ 2 2) = -3 - 9 * phi := by dsimp [cIZ, zR]; norm_num; ring
        have hq' : zR (c 0) * (-2 - 6 * phi) + zR (c 1) * (-4 - 12 * phi) +
            (-3 - 9 * phi) ≥ -(10 * phi + 5) := by
          rw [e02, e20, e12, e21, e22] at hq; simp only [one_mul, mul_one] at hq
          nlinarith [t00, t01, t10, t11]
        have hp_bd : (8 / 5 : ℝ) < phi ∧ phi < 81 / 50 := by
          dsimp [phi]; constructor <;> linarith
        have m0 : 0 ≤ zR (c 0) * (phi - 8 / 5) := mul_nonneg n0 (by linarith)
        have m1 : 0 ≤ zR (c 1) * (phi - 8 / 5) := mul_nonneg n1 (by linarith)
        exact ⟨by linarith, by linarith⟩
      have h0 := h01.1; have h1 := h01.2
      rw [(hz_small _ (hc_nn 0) (hcs 0)).1 h0, (hz_small _ (hc_nn 1) (hcs 1)).1 h1, z0] at hq
      dsimp [cIZ, zR, phi] at hq; push_cast at hq; linarith
    have hZ : zA (zA (zM (zM (c 0) (c 0)) (1, -1)) (zM (zM (c 0) (c 1)) (0, -4)))
        (zM (zM (c 1) (c 1)) (0, -4)) = (-5, -10) := zpin (by
      simp only [zR_a, zR_m]
      simp only [Fin.sum_univ_five, Fin.isValue, hc2, hc3, hc4] at hq
      have z00 : zR (0, 0) = 0 := by simp [zR]
      have r1 : zR (1, -1) = 1 - phi := by dsimp [zR]; ring
      have r4 : zR (0, -4) = -4 * phi := by dsimp [zR]; ring
      have r5 : zR (-5, -10) = -(10 * phi + 5) := by dsimp [zR]; ring
      simp only [z00, zero_mul, mul_zero, add_zero] at hq
      dsimp only [cIZ] at hq; rw [r1, r4, r5]
      have r2 : zR (0, -2) = -2 * phi := by dsimp [zR]; ring
      rw [r1, r2, r4] at hq; linarith)
    let f (z : ZP) : ℤ := (z.1 + 3 * z.2) % 5
    have fm : ∀ x y, f (zM x y) = f x * f y % 5 := fun x y => by
      dsimp only [f]; rw [show (zM x y).1 + 3 * (zM x y).2 =
        (x.1 + 3 * x.2) * (y.1 + 3 * y.2) + (-x.2 * y.2) * 5 by dsimp [zM]; ring,
        Int.add_mul_emod_self_right, Int.mul_emod]
    have fa : ∀ x y, f (zA x y) = (f x + f y) % 5 := fun x y => by
      dsimp [f, zA]; rw [show x.1 + y.1 + 3 * (x.2 + y.2) = (x.1 + 3 * x.2) + (y.1 + 3 * y.2) by
        ring, Int.add_emod]
    have h0 := congrArg f hZ
    rw [fa, fa, fm, fm, fm, fm, fm, fm, show f (1, -1) = 3 from rfl,
      show f (0, -4) = 3 from rfl, show f (-5, -10) = 0 from rfl] at h0
    have b0 : 0 ≤ f (c 0) ∧ f (c 0) < 5 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by
        omega)⟩
    have b1 : 0 ≤ f (c 1) ∧ f (c 1) < 5 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by
        omega)⟩
    have z01 : f (c 0) = 0 ∧ f (c 1) = 0 := by
      rcases (by omega : f (c 0) = 0 ∨ f (c 0) = 1 ∨ f (c 0) = 2 ∨ f (c 0) = 3 ∨ f (c 0) = 4) with
        e0 | e0 | e0 | e0 | e0 <;>
      rcases (by omega : f (c 1) = 0 ∨ f (c 1) = 1 ∨ f (c 1) = 2 ∨ f (c 1) = 3 ∨ f (c 1) = 4) with
        e1 | e1 | e1 | e1 | e1 <;> (rw [e0, e1] at h0; omega)
    obtain ⟨j, hj⟩ := como w; apply hj; apply Int.dvd_of_emod_eq_zero
    change f (c j) = 0; fin_cases j
    exacts [z01.1, z01.2, by change f (c 2) = 0; simp [f, hc2],
      by change f (c 3) = 0; simp [f, hc3], by change f (c 4) = 0; simp [f, hc4]]
  · have hrest : ∀ i : Fin 5, i ≠ 4 → c i = (0, 0) := fun i hi => by
      have hz1 : zR (c 4) = 1 := by rw [hc4]; simp [zR]
      have : zR (c i) * 1 * zR (cIZ i 4) = 0 := by
        simp only [Fin.sum_univ_five, Fin.isValue] at hq; have t := hterm_le
        have h44 : zR (c 4) * zR (c 4) * zR (cIZ 4 4) = -(10 * phi + 5) := by
          rw [hz1]; dsimp [cIZ, zR]; push_cast; ring
        let g : Fin 5 × Fin 5 → ℝ := fun p => zR (c p.1) * zR (c p.2) * zR (cIZ p.1 p.2)
        have hsum : ∑ p ∈ univ.erase ((4, 4) : Fin 5 × Fin 5), g p = 0 := by
          have h1 := Finset.add_sum_erase (univ : Finset (Fin 5 × Fin 5)) g (mem_univ (4, 4))
          have h2 : ∑ p : Fin 5 × Fin 5, g p = -(10 * phi + 5) := by
            rw [Fintype.sum_prod_type]; dsimp only [g]
            simp only [Fin.sum_univ_five, Fin.isValue]; exact hq
          change g (4, 4) = -(10 * phi + 5) at h44; linarith
        have hi4 : g (i, 4) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos fun p _ => t p.1 p.2).mp hsum (i, 4)
            (mem_erase.mpr ⟨fun e => hi (congrArg Prod.fst e), mem_univ _⟩)
        dsimp only [g] at hi4; exact hz1 ▸ hi4
      have h0 : zR (c i) = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h (cone i 4).ne
      exact zpin (by rw [h0]; simp [zR])
    conv_lhs => rw [code (cAc w (cWt 4))]
    conv_rhs => rw [code (cWt 4)]
    funext m; refine sum_congr rfl fun j _ => ?_
    rw [cW4_sp, cWt_r]
    by_cases hj : j = 4
    · subst hj; rw [if_pos rfl]; change zR (c 4) * _ = _; rw [hc4]; simp [zR]
    · rw [if_neg hj]; change zR (c j) * _ = _; rw [hrest j hj]; simp [zR]
private lemma cW4_ob (w : List (Fin 5)) :
    mI st (cAc w (cWt 4)) ≤ mI st (cWt 4) ∧
    (mI st (cAc w (cWt 4)) = mI st (cWt 4) → ∃ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) ∧
        cAc w (cWt 4) = cAc h (cWt 4)) := by
  classical
  let wSum : R5 := fun m => ∑ j : Fin 5, cWt j m
  have hwSum_root : ∀ i : Fin 5, mI wSum (cRt i) = 1 := fun i => by
    rw [mI_c, show wSum = ∑ j : Fin 5, (1 : ℝ) • cWt j from by
      funext m; simp [wSum, Finset.sum_apply]]
    rw [mI_sr]; simp [mI_c (cRt i), cWt_r]
  have hwSum_step : ∀ (i : Fin 5) (y : R5), mI wSum (cRf i y) =
        mI wSum y - 2 * mI y (cRt i) := fun i y => by
    rw [show cRf i y = y + (-2 * minkowskiInner (cRt i) y) • cRt i from by
      funext m; dsimp [cRf]; ring]
    simp only [mI_]
    rw [mI_c, mI_al, mI_sl, mI_c y, mI_c (cRt i) wSum, hwSum_root, mI_c (cRt i) y]; ring
  have hv0_step : ∀ (i : Fin 5) (y : R5), mI st (cRf i y) = mI st y -
        (if i = 0 then 2 * sqrt phi else 0) * mI y (cRt i) := fun i y => by
    have h0r : mI st (cRt i) = if i = 0 then sqrt phi else 0 := by
      fin_cases i <;> simp [minkowskiInner, st, cRt]
    rw [show cRf i y = y + (-2 * minkowskiInner (cRt i) y) • cRt i from by
      funext m; dsimp [cRf]; ring]
    simp only [mI_]; rw [mI_c, mI_al, mI_sl, mI_c y, mI_c (cRt i) st, h0r, mI_c (cRt i) y]
    split_ifs <;> ring
  have hsp : 0 < sqrt phi := sqrt_pos.mpr ph_p
  have hv0_eq : ∀ y : R5, mI st y = -y 0 := fun y => by simp [minkowskiInner, st]
  have hle_all : ∀ v : List (Fin 5), mI st (cAc v (cWt 4)) ≤
        mI st (cWt 4) := by
    let M : ℝ := (cAc [] (cWt 4)) 0; have hfin := cW4_of M
    have hne : hfin.toFinset.Nonempty := ⟨cWt 4, hfin.mem_toFinset.mpr ⟨[], rfl, le_rfl⟩⟩
    obtain ⟨y₁, hy₁m, hy₁max⟩ := hfin.toFinset.exists_max_image (mI st) hne
    let Smax := hfin.toFinset.filter
      fun y => mI st y = mI st y₁
    obtain ⟨y₂, hy₂m, hy₂max⟩ := Smax.exists_max_image (mI wSum) ⟨y₁, mem_filter.mpr ⟨hy₁m, rfl⟩⟩
    rcases mem_filter.mp hy₂m with ⟨hy₂F, hy₂_v0⟩
    obtain ⟨w₂, rfl, hw₂M⟩ := hfin.mem_toFinset.mp hy₂F
    have hch : ∀ i : Fin 5, 0 ≤ mI (cAc w₂ (cWt 4)) (cRt i) := by
      intro i; by_contra hlt; replace hlt := not_le.mp hlt; let z := cAc (i :: w₂) (cWt 4)
      have hzv : mI st z = mI st (cAc w₂ (cWt 4)) - (if i = 0 then 2 * sqrt phi else 0) *
            mI (cAc w₂ (cWt 4)) (cRt i) := hv0_step i _
      by_cases hi : i = 0
      · rw [if_pos hi] at hzv
        have hgt : mI st y₁ < mI st z := by nlinarith [mul_neg_of_pos_of_neg hsp hlt]
        have hzM : z 0 ≤ M := by
          have := hy₁max _ (hfin.mem_toFinset.mpr ⟨[], rfl, le_rfl⟩)
          simp only [hv0_eq] at hgt this; dsimp only [M, cAc] at this ⊢; linarith
        linarith [hy₁max z (hfin.mem_toFinset.mpr ⟨i :: w₂, rfl, hzM⟩)]
      · rw [if_neg hi, zero_mul, sub_zero] at hzv
        have hzM : z 0 ≤ M := by simp only [hv0_eq] at hzv; linarith
        have hzS : z ∈ Smax := mem_filter.mpr
          ⟨hfin.mem_toFinset.mpr ⟨i :: w₂, rfl, hzM⟩, hzv.trans hy₂_v0⟩
        have := hy₂max z hzS; change mI wSum (cRf i (cAc w₂ (cWt 4))) ≤ _ at this
        rw [hwSum_step] at this; linarith
    have hy₂_eq : cAc w₂ (cWt 4) = cWt 4 := cW4_ch w₂ hch
    have hmax_val : mI st y₁ = mI st (cWt 4) := by rw [← hy₂_v0, hy₂_eq]
    intro v
    by_cases hv : (cAc v (cWt 4)) 0 ≤ M
    · rw [← hmax_val]; exact hy₁max _ (hfin.mem_toFinset.mpr ⟨v, rfl, hv⟩)
    · simp only [hv0_eq, M, cAc] at hv ⊢; linarith
  refine ⟨hle_all w, fun heq => ?_⟩
  let M : ℝ := (cWt 4) 0; have hfin := cW4_of M
  let Sstab := hfin.toFinset.filter fun y =>
    ∃ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) ∧ y = cAc h (cAc w (cWt 4))
  have hSne : Sstab.Nonempty := ⟨cAc w (cWt 4), mem_filter.mpr
    ⟨hfin.mem_toFinset.mpr ⟨w, rfl, by simp only [hv0_eq] at heq; linarith⟩, [], by simp, rfl⟩⟩
  obtain ⟨y, hym, hymax⟩ := Sstab.exists_max_image (mI wSum) hSne
  rcases (mem_filter.mp hym).2 with ⟨h, hh0, rfl⟩
  have hy_v0 : mI st (cAc (h ++ w) (cWt 4)) =
      mI st (cWt 4) := by
    rw [cAc_a]
    have : ∀ u : List (Fin 5), (∀ i ∈ u, i ≠ 0) → ∀ z,
        mI st (cAc u z) = mI st z := by
      intro u; induction u with
      | nil => simp [cAc]
      | cons i u ih =>
        intro hu z; rw [cAc, hv0_step, if_neg (hu i List.mem_cons_self), zero_mul, sub_zero]
        exact ih (fun j hj => hu j (List.mem_cons_of_mem i hj)) z
    rw [this h hh0, heq]
  have hch : ∀ i : Fin 5, 0 ≤ mI (cAc (h ++ w) (cWt 4)) (cRt i) := by
    intro i; by_contra hlt; replace hlt := not_le.mp hlt
    by_cases hi : i = 0
    · have := hle_all (0 :: (h ++ w))
      rw [cAc, hv0_step, if_pos rfl, hy_v0] at this
      nlinarith [mul_neg_of_pos_of_neg hsp (hi ▸ hlt)]
    · have hz_v0 : mI st (cAc (i :: (h ++ w)) (cWt 4)) =
          mI st (cWt 4) := by
        rw [cAc, hv0_step, if_neg hi, zero_mul, sub_zero, hy_v0]
      have hzS : cAc (i :: (h ++ w)) (cWt 4) ∈ Sstab := mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr ⟨i :: (h ++ w), rfl, by simp only [hv0_eq] at hz_v0; linarith⟩,
         i :: h, fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hi) (hh0 j),
         by simp [cAc_a, cAc]⟩
      have := hymax _ hzS; rw [cAc, hwSum_step, ← cAc_a] at this; linarith
  have heq4 := cW4_ch (h ++ w) hch
  refine ⟨h.reverse, fun i hi => hh0 i (List.mem_reverse.mp hi), ?_⟩
  have h1 := congrArg (cAc h.reverse) heq4; rw [cAc_a, cAc_r] at h1; exact h1
private def p0W : Fin 5 → List (Fin 5)
  | 0 => []
  | 1 => [0]
  | 2 => [1, 0]
  | 3 => [2, 1, 0]
  | 4 => [3, 2, 1, 0]
private noncomputable def p0V (a : Fin 5) : R5 := cAc (p0W a) st
private def co : Fin 5 → List (Fin 5)
  | 4 => []
  | 3 => [3]
  | 2 => [2, 3]
  | 1 => [1, 2, 3]
  | 0 => [0, 1, 2, 3]
private noncomputable def p0N (a : Fin 5) : R5 := cAc (co a) (cRt 4)
private noncomputable def p0VE (b : Fin 5) : R5 :=
  match b with
  | 0 => st
  | 1 => fun | 0 => 1 + 2 * phi | 1 => -2 * phi * sqrt phi | _ => 0
  | 2 => fun | 0 => 1 + 2 * phi | 1 => -phi ^ 2 * sqrt phi
             | 2 => 0 | 3 => -sqrt phi | _ => phi * sqrt phi
  | 3 => fun | 0 => 1 + 2 * phi | 1 => -phi ^ 2 * sqrt phi
             | 2 => 0 | 3 => sqrt phi | _ => phi * sqrt phi
  | 4 => fun | 0 => 1 + 2 * phi | 1 => -phi ^ 2 * sqrt phi
             | 2 => phi * sqrt phi | 3 => 0 | _ => sqrt phi
private noncomputable def p0NE (a : Fin 5) : R5 :=
  match a with
  | 0 => fun | 0 => -phi * sqrt phi | 1 => phi + 1 / 2
             | 2 => -iq / 2 | 3 => 0 | _ => -phi / 2
  | 1 => fun | 0 => 0 | 1 => -1 / 2 | 2 => -iq / 2 | 3 => 0 | _ => -phi / 2
  | 2 => fun | 0 => 0 | 1 => 0 | 2 => -iq / 2 | 3 => -phi / 2 | _ => 1 / 2
  | 3 => fun | 0 => 0 | 1 => 0 | 2 => -iq / 2 | 3 => phi / 2 | _ => 1 / 2
  | 4 => cRt 4
private lemma p0V_e (b : Fin 5) : p0V b = p0VE b := by
  have hsqp : sqrt phi ^ 2 = phi := sq_sqrt ph_p.le
  have hp := ph_sq; have hi := ip_eq; have hpi := ph_ip
  have hpis : iq * (phi * sqrt phi) = sqrt phi := by rw [← mul_assoc, mul_comm iq, hpi, one_mul]
  have hp2s : phi ^ 2 * sqrt phi = (phi + 1) * sqrt phi := by rw [hp]
  have his : iq * sqrt phi = (phi - 1) * sqrt phi := by rw [hi]
  have hv1 : p0V 1 = p0VE 1 := by
    have hr : mI (cRt 0) st = sqrt phi := by simp [cRt, st, minkowskiInner]
    funext k; change cRf 0 st k = _; dsimp only [cRf]; rw [hr]
    fin_cases k
    · dsimp only [Fin.zero_eta, cRt, st, p0VE, Fin.isValue]
      norm_num; rw [mul_assoc, ← sq, hsqp]
    all_goals simp only [Fin.mk_one, Fin.reduceFinMk, cRt, st,
      p0VE, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hv2 : p0V 2 = p0VE 2 := by
    change cRf 1 (p0V 1) = _; rw [hv1]
    have hr : mI (cRt 1) (p0VE 1) = sqrt phi := by
      simp only [cRt, p0VE, minkowskiInner, Fin.isValue]; linarith [hpis]
    funext k; dsimp only [cRf]; rw [hr]; dsimp only [p0VE]
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]
       first | done | linarith [hp2s, his])
  have hv3 : p0V 3 = p0VE 3 := by
    change cRf 2 (p0V 2) = _; rw [hv2]
    have hr : mI (cRt 2) (p0VE 2) = sqrt phi := by
      simp only [cRt, p0VE, minkowskiInner, Fin.isValue]; ring
    funext k; dsimp only [cRf]; rw [hr]; dsimp only [p0VE]
    fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]; ring)
  have hv4 : p0V 4 = p0VE 4 := by
    change cRf 3 (p0V 3) = _; rw [hv3]
    have hr : mI (cRt 3) (p0VE 3) = sqrt phi := by
      simp only [cRt, p0VE, minkowskiInner, Fin.isValue]; linarith [hpis]
    funext k; dsimp only [cRf]; rw [hr]; dsimp only [p0VE]
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]
       first | done | linarith [hp2s, hpis, his])
  fin_cases b
  · rfl
  · exact hv1
  · exact hv2
  · exact hv3
  · exact hv4
private lemma p0N_e (a : Fin 5) : p0N a = p0NE a := by
  have hp := ph_sq; have hi := ip_eq; have hpi := ph_ip
  have hps : phi * (phi * sqrt phi) = (phi + 1) * sqrt phi := by rw [← mul_assoc, ← sq, hp]
  have hn3 : p0N 3 = p0NE 3 := by
    have hr : mI (cRt 3) (cRt 4) = -phi / 2 := by simp [cRt, minkowskiInner]
    funext k; change cRf 3 (cRt 4) k = _; dsimp only [cRf, p0NE]; rw [hr]
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]
       first | done | linarith [hp, hi, hpi])
  have hn2 : p0N 2 = p0NE 2 := by
    change cRf 2 (p0N 3) = _; rw [hn3]
    have hr : mI (cRt 2) (p0NE 3) = -phi / 2 := by
      simp only [cRt, p0NE, minkowskiInner, Fin.isValue]; ring
    funext k; dsimp only [cRf]; rw [hr]; dsimp only [p0NE]
    fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]; ring)
  have hn1 : p0N 1 = p0NE 1 := by
    change cRf 1 (p0N 2) = _; rw [hn2]
    have hr : mI (cRt 1) (p0NE 2) = -phi / 2 := by
      simp only [cRt, p0NE, minkowskiInner, Fin.isValue]; ring
    funext k; dsimp only [cRf]; rw [hr]; dsimp only [p0NE]
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]
       first | done | linarith [hp, hi, hpi])
  have hn0 : p0N 0 = p0NE 0 := by
    change cRf 0 (p0N 1) = _; rw [hn1]
    have hr : mI (cRt 0) (p0NE 1) = -phi / 2 := by
      simp only [cRt, p0NE, minkowskiInner, Fin.isValue]; ring
    funext k; dsimp only [cRf]; rw [hr]; dsimp only [p0NE]
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cRt]
       first | done | linarith [hp, hps])
  fin_cases a
  · exact hn0
  · exact hn1
  · exact hn2
  · exact hn3
  · rfl
private lemma p0_bi (a b : Fin 5) :
    mI (p0N a) (p0V b) = if a = b then phi * sqrt phi else 0 := by
  rw [p0N_e, p0V_e]; have hp : phi ^ 2 = phi + 1 := ph_sq
  have p : ∀ {x y : ℝ} (c : ℝ), x - y = c * (phi ^ 2 - phi - 1) → x = y :=
    fun c h => sub_eq_zero.mp (by rw [h, hp]; ring)
  fin_cases a <;> fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p0NE,
       p0VE, minkowskiInner, st, cRt, Fin.isValue,
       ↓reduceIte, Fin.reduceEq, ip_eq, hp]
     first
       | ring1
       | (refine p (sqrt phi / 2) ?_; ring1)
       | (refine p (-sqrt phi / 2) ?_; ring1))
private lemma p0_bb :
    (∀ a b : Fin 5, mI (p0N a) (p0V b) = if a = b then phi * sqrt phi else 0) ∧
    (∀ x : R5, x = ∑ a : Fin 5, (mI (p0N a) x / (phi * sqrt phi)) • p0V a) := by
  have hsp : 0 < sqrt phi := sqrt_pos.mpr ph_p
  have hkappa : (phi * sqrt phi) ≠ 0 := (mul_pos ph_p hsp).ne'; refine ⟨p0_bi, fun x => ?_⟩
  let d : R5 := x - ∑ a : Fin 5, (mI (p0N a) x / (phi * sqrt phi)) • p0V a
  have hd : ∀ a : Fin 5, mI (p0NE a) d = 0 := fun a => by
    rw [← p0N_e]
    have hs : mI (p0N a) (∑ b : Fin 5, (mI (p0N b) x / (phi * sqrt phi)) • p0V b) =
        mI (p0N a) x := by
      rw [mI_sr]
      have h1 : ∀ b ∈ univ, mI (p0N a) ((mI (p0N b) x / (phi * sqrt phi)) • p0V b) =
          if a = b then mI (p0N a) x else 0 := fun b _ => by
        rw [mI_c (p0N a), mI_sl, mI_c (p0V b), p0_bi a b]
        split_ifs with h
        · subst h; exact div_mul_cancel₀ _ hkappa
        · simp
      rw [sum_congr rfl h1]; simp
    have hsub : mI (p0N a) d = mI (p0N a) x - mI (p0N a)
          (∑ b : Fin 5, (mI (p0N b) x / (phi * sqrt phi)) • p0V b) :=
      by dsimp only [d, mI, minkowskiInner, Pi.sub_apply]; ring
    rw [hsub, hs, sub_self]
  have d2 : d 2 = 0 := by
    have e4 := hd 4; simp only [p0NE, cRt, minkowskiInner, Fin.isValue] at e4; linarith
  have e3 := hd 3; have e2 := hd 2; simp only [p0NE, minkowskiInner, Fin.isValue, d2] at e3 e2
  have d4 : d 4 = 0 := by linarith
  have d3 : d 3 = 0 := mul_left_cancel₀ ph_p.ne' (by linarith)
  have d1 : d 1 = 0 := by
    have e1 := hd 1; simp only [p0NE, minkowskiInner, Fin.isValue, d2, d3, d4] at e1; linarith
  have e0 := hd 0
  have e0' : phi * sqrt phi * d 0 = 0 := by
    have h1 : mI (p0NE 0) d = phi * sqrt phi * d 0 + (phi + 1 / 2) * d 1 + (-iq / 2) * d 2 +
          0 * d 3 + (-phi / 2) * d 4 := by
      simp only [p0NE, minkowskiInner, Fin.isValue]; ring
    rw [h1, d1, d2, d3, d4] at e0; linarith
  have d0 : d 0 = 0 := (mul_eq_zero.mp e0').resolve_left hkappa
  exact sub_eq_zero.mp (funext fun k => by fin_cases k <;> assumption)
private lemma sl_ort {n a : R5} (ha : a ∈ H4)
    (haz : mI n a = 0) (hne : n ≠ 0) : 0 < mI n n := by
  have ha1 := ha.1; have ha0 := ha.2; dsimp only [mI, minkowskiInner] at ha1 haz ⊢
  have hcs : (n 1 * a 1 + n 2 * a 2 + n 3 * a 3 + n 4 * a 4) ^ 2 ≤
      (n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2) * (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2) := by
    nlinarith [sq_nonneg (n 1 * a 2 - n 2 * a 1), sq_nonneg (n 1 * a 3 - n 3 * a 1),
      sq_nonneg (n 1 * a 4 - n 4 * a 1), sq_nonneg (n 2 * a 3 - n 3 * a 2),
      sq_nonneg (n 2 * a 4 - n 4 * a 2), sq_nonneg (n 3 * a 4 - n 4 * a 3)]
  by_cases hz0 : n 0 = 0
  · rw [hz0]; by_contra hle
    refine hne (funext fun k => ?_)
    fin_cases k
    · exact hz0
    all_goals
      simp only [Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
      nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3), sq_nonneg (n 4)]
  · have he : n 1 * a 1 + n 2 * a 2 + n 3 * a 3 + n 4 * a 4 = n 0 * a 0 := by linarith
    have ha2 : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 = a 0 ^ 2 - 1 := by linarith
    rw [he, ha2, mul_pow] at hcs; set S := n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2
    have hS0 : 0 < S := by
      have : 0 < n 0 ^ 2 * a 0 ^ 2 := mul_pos (sq_pos_of_ne_zero hz0) (sq_pos_of_pos ha0)
      have ha2p : 0 ≤ a 0 ^ 2 - 1 := by rw [← ha2]; positivity
      by_contra hle; have hS : S ≤ 0 := not_lt.mp hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hS ha2p]
    have hlt : n 0 ^ 2 * a 0 ^ 2 < S * a 0 ^ 2 := by linarith
    have : n 0 ^ 2 < S := lt_of_mul_lt_mul_right hlt (sq_nonneg _); dsimp only [S] at this; linarith
private lemma p0_pr :
    let P₀ : Finset R5 := univ.image p0V
    F5 sS P₀ ∧
    Injective p0V ∧
    (∀ a : Fin 5, cAc (p0W a) (cWt 4) = cWt 4) ∧
    (∀ a : Fin 5, mI (p0N a) (p0N a) = 1 ∧ mI (p0N a) (cWt 4) = 1) ∧
    (∀ a b : Fin 5, mI (p0N a) (p0V b) = if a = b then phi * sqrt phi else 0) ∧
    (∑ a : Fin 5, p0V a = (phi * sqrt phi) • cWt 4) ∧
    (∀ x : R5, x ∈ hH P₀ ↔ x ∈ H4 ∧ ∀ w : List (Fin 5), mI x (cAc w (cWt 4)) ≤ mI x (cWt 4)) ∧
    (∀ x : R5, x ∈ hypInterior (hH P₀) ↔ x ∈ H4 ∧ ∀ a : Fin 5, 0 < mI (p0N a) x) := by
  have hsp : 0 < sqrt phi := sqrt_pos.mpr ph_p
  have hsqp : sqrt phi ^ 2 = phi := sq_sqrt (le_of_lt ph_p)
  have hp := ph_sq; have hi := ip_eq; have hpi := ph_ip
  have hfix4 : ∀ i : Fin 5, i ≠ 4 → cRf i (cWt 4) = cWt 4 := fun i hi => by
    funext m; dsimp [cRf]; rw [mI_c, cWt_r, if_neg hi]; ring
  have hw4_inv : ∀ a : Fin 5, cAc (p0W a) (cWt 4) = cWt 4 := fun a => by
    fin_cases a <;> simp [p0W, cAc, hfix4]
  have hw4_f : ∀ a : Fin 5, cAc (co a) (cWt 4) = cWt 4 := fun a => by
    fin_cases a <;> simp [co, cAc, hfix4]
  have hn_props : ∀ a : Fin 5, mI (p0N a) (p0N a) = 1 ∧
      mI (p0N a) (cWt 4) = 1 := fun a => by
    refine ⟨?_, ?_⟩
    · dsimp [p0N]; rw [cAc_i]
      have := cRt_g 4 4; simp [cG2, zR] at this; linarith
    · dsimp [p0N]; rw [← hw4_f a, cAc_i, mI_c, cWt_r, if_pos rfl]
  have hv1 : p0V 1 = fun | 0 => 1 + 2 * phi | 1 => -2 * phi * sqrt phi | _ => 0 := by
    have hr0 : mI (cRt 0) st = sqrt phi := by simp [cRt, st, minkowskiInner]
    funext k; change cRf 0 st k = _; dsimp only [cRf]; rw [hr0]
    fin_cases k
    · simp [cRt, st]; linarith [show sqrt phi * sqrt phi = phi by
        rw [← sq, hsqp]]
    · simp [cRt, st]; ring
    · simp [cRt, st]
    · simp [cRt, st]
    · simp [cRt, st]
  have hv_pair : ∀ a b : Fin 5, a ≠ b →
      -mI (p0V a) (p0V b) = 2 + sqrt 5 := by
    have hfix0 : ∀ i : Fin 5, i ≠ 0 → cRf i st = st := fun i hi => by
      funext k; fin_cases i <;> first | exact (hi rfl).elim | fin_cases k <;>
        simp [cRf, cRt, st, minkowskiInner]
    have h01 : -mI st (p0V 1) = 2 + sqrt 5 := by
      rw [hv1]; simp [mI, minkowskiInner, st, phi]; ring1
    have h0a : ∀ a : Fin 5, a ≠ 0 → -mI st (p0V a) = 2 + sqrt 5 := by
      intro a ha; fin_cases a
      · exact (ha rfl).elim
      · exact h01
      · change -mI st (cRf 1 (p0V 1)) = _
        rw [← hfix0 1 (by simp), cRf_i]; exact h01
      · change -mI st (cRf 2 (cRf 1 (p0V 1))) = _
        rw [← hfix0 2 (by simp), cRf_i, ← hfix0 1 (by simp), cRf_i]; exact h01
      · change -mI st (cRf 3 (cRf 2 (cRf 1 (p0V 1)))) = _
        rw [← hfix0 3 (by simp), cRf_i, ← hfix0 2 (by simp), cRf_i,
          ← hfix0 1 (by simp), cRf_i]; exact h01
    have hsym : ∀ a b : Fin 5, a < b →
        -mI (p0V a) (p0V b) = 2 + sqrt 5 := by
      intro a b hab
      have hstep : ∀ i j : Fin 5, ∀ y, mI (cRt i) (cRf j y) = mI (cRt i) y -
            2 * mI (cRt j) y * mI (cRt i) (cRt j) :=
        fun i j y => by
          have hr : cRf j y = y + (-2 * mI (cRt j) y) • cRt j := by
            funext m; dsimp [cRf]; ring
          rw [hr, mI_c (cRt i), mI_al, mI_sl, mI_c y (cRt i), mI_c (cRt j) (cRt i)]; ring
      have hbr : ∀ i j : Fin 5, mI (cRt i) (cRt j) = -1 / 2 →
          ∀ x, cRf i (cRf j (cRf i x)) = cRf j (cRf i (cRf j x)) := by
        intro i j hij x
        have hii : mI (cRt i) (cRt i) = 1 := by
          have := cRt_g i i; simp [cG2, zR] at this; linarith
        have hjj : mI (cRt j) (cRt j) = 1 := by
          have := cRt_g j j; simp [cG2, zR] at this; linarith
        have hji : mI (cRt j) (cRt i) = -1 / 2 := mI_c _ _ ▸ hij
        funext k; dsimp only [cRf]; simp only [hstep, hii, hjj, hij, hji]; ring
      have hf21 : cRf 2 (p0V 1) = p0V 1 := by
        rw [hv1]; funext k; fin_cases k <;> simp [cRf, cRt, minkowskiInner]
      have hf31 : cRf 3 (p0V 1) = p0V 1 := by
        rw [hv1]; funext k; fin_cases k <;> simp [cRf, cRt, minkowskiInner]
      have hf32 : cRf 3 (p0V 2) = p0V 2 := by
        have h0 : mI (cRt 1) (cRt 3) = 0 := by
          have := cRt_g 1 3; simp [cG2, zR] at this; linarith
        have h0' : mI (cRt 3) (cRt 1) = 0 := mI_c _ _ ▸ h0
        have hc : cRf 3 (cRf 1 (p0V 1)) = cRf 1 (cRf 3 (p0V 1)) := by
          funext k; dsimp only [cRf]; simp only [hstep, h0, h0']; ring
        change cRf 3 (cRf 1 (p0V 1)) = _; rw [hc, hf31]; rfl
      have h12 : -mI (p0V 1) (p0V 2) = 2 + sqrt 5 := by
        change -mI (cRf 0 st) (cRf 1 (cRf 0 st)) = _
        rw [← cRf_i 0, cRf_v, hbr 0 1
          (by have := cRt_g 0 1; simp [cG2, zR] at this; linarith),
          hfix0 1 (by simp)]; exact h0a 2 (by simp)
      have h13 : -mI (p0V 1) (p0V 3) = 2 + sqrt 5 := by
        change -mI (p0V 1) (cRf 2 (p0V 2)) = _; nth_rw 1 [← hf21]; rw [cRf_i]; exact h12
      have h14 : -mI (p0V 1) (p0V 4) = 2 + sqrt 5 := by
        change -mI (p0V 1) (cRf 3 (p0V 3)) = _; nth_rw 1 [← hf31]; rw [cRf_i]; exact h13
      have h23 : -mI (p0V 2) (p0V 3) = 2 + sqrt 5 := by
        change -mI (cRf 1 (p0V 1)) (cRf 2 (cRf 1 (p0V 1))) = _
        rw [← cRf_i 1, cRf_v, hbr 1 2
          (by have := cRt_g 1 2; simp [cG2, zR] at this; linarith), hf21]
        nth_rw 1 [← hf21]; rw [cRf_i]; exact h12
      have h24 : -mI (p0V 2) (p0V 4) = 2 + sqrt 5 := by
        change -mI (p0V 2) (cRf 3 (p0V 3)) = _; nth_rw 1 [← hf32]; rw [cRf_i]; exact h23
      have h34 : -mI (p0V 3) (p0V 4) = 2 + sqrt 5 := by
        change -mI (cRf 2 (p0V 2)) (cRf 3 (cRf 2 (p0V 2))) = _
        rw [← cRf_i 2, cRf_v, hbr 2 3
          (by have := cRt_g 2 3; simp [cG2, zR] at this; linarith), hf32]
        nth_rw 1 [← hf32]; rw [cRf_i]; exact h23
      have hval : a.1 < b.1 := hab
      fin_cases a
      · exact h0a b fun e => by subst e; exact lt_irrefl 0 hval
      · fin_cases b
        · exact absurd hval (by simp)
        · exact absurd hval (by simp)
        · exact h12
        · exact h13
        · exact h14
      · fin_cases b
        · exact absurd hval (by simp)
        · exact absurd hval (by simp)
        · exact absurd hval (by simp)
        · exact h23
        · exact h24
      · have hb4 : b = 4 := Fin.ext (by have : 3 < b.1 := hval; have := b.2; omega)
        subst hb4; exact h34
      · exact absurd b.2 (by have : 4 < b.1 := hval; omega)
    intro a b hab; rcases lt_or_gt_of_ne hab with h | h
    · exact hsym a b h
    · rw [mI_c]; exact hsym b a h
  have hv_H4 : ∀ a : Fin 5, p0V a ∈ H4 := fun a => (cAc_h (p0W a)).1 st sF_on.1
  have hinj : Injective p0V := fun a b h => by
    by_contra hab
    have := hv_pair a b hab; dsimp only [mI] at this; rw [h, (hv_H4 b).1] at this
    linarith [s5_bd.1]
  have h5cell : F5 sS (univ.image p0V) := by
    refine ⟨sS_p, by rw [card_image_of_injective _ hinj, Finset.card_fin],
      fun x hx => by
        rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact hv_H4 a,
      fun x hx y hy hxy => ?_⟩
    rcases mem_image.mp hx with ⟨a, _, rfl⟩; rcases mem_image.mp hy with ⟨b, _, rfl⟩
    exact (hyeqi (hv_H4 a) (hv_H4 b) (le_of_lt sS_p)).mpr
      ((hv_pair a b fun e => hxy (e ▸ rfl)).trans ch_sS.symm)
  obtain ⟨hbiorth, hbary⟩ := p0_bb; have hkappa : 0 < phi * sqrt phi := mul_pos ph_p hsp
  have hsumP0 : ∑ a : Fin 5, p0V a = (phi * sqrt phi) • cWt 4 := by
    have := hbary ((phi * sqrt phi) • cWt 4); rw [this]; refine sum_congr rfl fun a _ => ?_
    rw [mI_c, mI_sl, mI_c, (hn_props a).2, mul_one, div_self hkappa.ne', one_smul]
  have hhull_n : ∀ x : R5, x ∈ hH (univ.image p0V) ↔
      x ∈ H4 ∧ ∀ a : Fin 5, 0 ≤ mI (p0N a) x := by
    intro x; refine ⟨fun ⟨hx, w, hw, hxe⟩ => ⟨hx, fun a => ?_⟩, fun ⟨hx, hnn⟩ => ⟨hx, ?_⟩⟩
    · rw [hxe, Finset.sum_image fun b _ c _ h => hinj h, mI_sr]
      refine sum_nonneg fun b _ => ?_
      rw [mI_c, mI_sl, mI_c, hbiorth]; have hwb := hw _ (mem_image_of_mem p0V (mem_univ b))
      split_ifs <;> nlinarith
    · refine ⟨fun v => ∑ a ∈ univ.filter (fun a => p0V a = v), mI (p0N a) x / (phi * sqrt phi),
        fun v _ => sum_nonneg fun a _ => div_nonneg (hnn a) (le_of_lt hkappa), ?_⟩
      rw [Finset.sum_image fun b _ c _ h => hinj h]
      conv_lhs => rw [hbary x]
      refine sum_congr rfl fun a _ => ?_
      have he : univ.filter (fun b => p0V b = p0V a) = {a} := by
        ext b; simp [hinj.eq_iff]
      dsimp only; rw [he, sum_singleton]
  have hhull_vor : ∀ x : R5, x ∈ hH (univ.image p0V) ↔ x ∈ H4 ∧ ∀ w : List (Fin 5),
        mI x (cAc w (cWt 4)) ≤ mI x (cWt 4) := by
    intro x; rw [hhull_n]
    refine ⟨fun ⟨hx, hnn⟩ => ⟨hx, fun w => ?_⟩, fun ⟨hx, hvor⟩ => ⟨hx, fun a => ?_⟩⟩
    · conv_lhs => rw [hbary x]
      conv_rhs => rw [hbary x]
      rw [mI_c _ (cAc w _), mI_sr, mI_c _ (cWt 4), mI_sr]; refine sum_le_sum fun a _ => ?_
      rw [mI_c _ (_ • _), mI_sl, mI_c (cWt 4), mI_sl]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hnn a) (le_of_lt hkappa))
      have h1 := cAc_i (p0W a).reverse (p0V a) (cAc w (cWt 4))
      have h2 : cAc (p0W a).reverse (p0V a) = st := cAc_r (p0W a) st; rw [← h1, h2, ← cAc_a]
      have := (cW4_ob ((p0W a).reverse ++ w)).1
      have h3 : mI (p0V a) (cWt 4) =
          mI st (cWt 4) := by
        dsimp only [p0V]; conv_lhs => rw [← hw4_inv a]; exact cAc_i _ _ _
      rwa [h3]
    · let wa := co a ++ [4] ++ (co a).reverse
      have hrefl_a : cAc wa (cWt 4) = cWt 4 + (-2 : ℝ) • p0N a := by
        have h1 : cAc (co a).reverse (cWt 4) = cWt 4 := by
          conv_lhs => rw [← hw4_f a]
          exact cAc_r _ _
        have h2 : cAc [4] (cWt 4) = cWt 4 + (-2 : ℝ) • cRt 4 := by
          funext k; dsimp [cAc, cRf]; rw [mI_c, cWt_r, if_pos rfl]; simp; ring
        simp only [wa, List.append_assoc, cAc_a, h1, h2]
        have := cAc_l (co a) 1 (-2) (cWt 4) (cRt 4)
        simpa [hw4_f a, p0N] using this
      have := hvor wa; rw [hrefl_a, mI_c, mI_al, mI_sl, mI_c (cWt 4)] at this; linarith
  have hint : ∀ x : R5, x ∈ hypInterior (hH (univ.image p0V)) ↔
      x ∈ H4 ∧ ∀ a : Fin 5, 0 < mI (p0N a) x := by
    intro x; refine ⟨fun ⟨hx, r, hr, hball⟩ => ⟨hx, fun a => ?_⟩, fun ⟨hx, hpos⟩ => ⟨hx, ?_⟩⟩
    · have hge := ((hhull_n x).mp (hball x hx (by simp only [hD_]; rw [hyse hx]; exact hr))).2 a
      refine lt_of_le_of_ne hge fun h0 => ?_
      let t := r / 2; have ht : 0 < t := half_pos hr; let y : R5 := cosh t • x + (-sinh t) • p0N a
      have hyx : mI x y = -cosh t := by
        dsimp only [y]; rw [mI_c, mI_al, mI_sl, mI_sl, mE hx.1, ← h0]; ring
      have hyH : y ∈ H4 := by
        have hnn : mI y y = -1 := by
          dsimp only [y]; have e1 : mI x (cosh t • x + -sinh t • p0N a) = -cosh t := hyx
          have e2 : mI (p0N a)
              (cosh t • x + -sinh t • p0N a) = -sinh t := by
            rw [mI_c, mI_al, mI_sl, mI_sl, mI_c x, ← h0, (hn_props a).1]; ring
          rw [mI_al, mI_sl, mI_sl, e1, e2]; nlinarith [cosh_sq_sub_sinh_sq t]
        refine ⟨hnn, ?_⟩
        have := sl_0lt hx (t := (-1 : ℝ) • p0N a)
          (by rw [mI_c, mI_sl, ← h0, mul_zero])
          (by rw [mI_sl, mI_c, mI_sl, (hn_props a).1]; ring)
        change 0 < cosh t * x 0 + -sinh t * p0N a 0
        have hct := cosh_pos t; have hst := sinh_pos_iff.mpr ht
        have hlt : sinh t < cosh t := by nlinarith [cosh_sq_sub_sinh_sq t, hct, hst]
        have htx : -p0N a 0 < x 0 := by
          simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using (abs_lt.mp this).2
        have htx' : -x 0 < -p0N a 0 := by
          simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using (abs_lt.mp this).1
        nlinarith [hx.2, mul_lt_mul_of_pos_left htx' hst]
      have hdy : hD x y = t := (hyeqi hx hyH (le_of_lt ht)).mpr (by linarith)
      have hna_y := ((hhull_n y).mp (hball y hyH (by
        simp only [hD_]; rw [hdy]; dsimp only [t]; linarith))).2 a
      have : mI (p0N a) y = -sinh t := by
        dsimp only [y]; rw [mI_c, mI_al, mI_sl, mI_sl, mI_c x, ← h0, (hn_props a).1]; ring
      rw [this] at hna_y; linarith [sinh_pos_iff.mpr ht]
    · obtain ⟨a₀, _, ha₀⟩ := univ.exists_min_image
        (fun a => mI (p0N a) x) Finset.univ_nonempty
      set ε := mI (p0N a₀) x; have hε : 0 < ε := hpos a₀
      obtain ⟨a₁, _, ha₁⟩ := univ.exists_max_image (fun a => mI (p0N a) x) Finset.univ_nonempty
      set M := mI (p0N a₁) x; have hM : 0 < M := lt_of_lt_of_le hε (ha₁ a₀ (mem_univ _))
      let δ := ε / (2 * (1 + M)); have hδ : 0 < δ := div_pos hε (by positivity)
      let r := arcosh (1 + δ ^ 2 / 2)
      have hr : 0 < r := arcosh_pos (by linarith [sq_pos_of_pos hδ])
      refine ⟨r, hr, fun y hy hdy => (hhull_n y).mpr ⟨hy, fun a => ?_⟩⟩
      set s := mI (p0N a) x; have hs_b : ε ≤ s ∧ s ≤ M := ⟨ha₀ a (mem_univ _), ha₁ a (mem_univ _)⟩
      have hcy : -mI x y < 1 + δ ^ 2 / 2 := by
        have := (hylti hx hy (le_of_lt hr)).mp hdy
        rwa [cosh_arcosh (by linarith [sq_nonneg δ])] at this
      set c := -mI x y; have hc1 : 1 ≤ c := by linarith [h4inl hx hy]
      let ta := p0N a + s • x; let u := y + (-c) • x
      have hta_x : mI x ta = 0 := by
        dsimp only [ta]; rw [mI_c, mI_al, mI_sl, mE hx.1]; dsimp only [s]; ring
      have hu_x : mI x u = 0 := by
        dsimp only [u, c]; rw [mI_c, mI_al, mI_sl, mE hx.1, mI_c y x]; ring
      have hpos_perp : ∀ z : R5, mI x z = 0 → 0 ≤ mI z z := by
        intro z hz
        by_contra hneg; replace hneg := not_le.mp hneg
        have hz0 : z 0 ≠ 0 := fun e => by
          dsimp [mI, minkowskiInner] at hneg; rw [e] at hneg
          nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4)]
        let α := (if 0 < z 0 then (1 : ℝ) else -1) / sqrt (-mI z z)
        have hsq : sqrt (-mI z z) > 0 := sqrt_pos.mpr (by linarith)
        have hzH : α • z ∈ H4 := by
          refine ⟨?_, ?_⟩
          · simp only [mI_]; rw [mI_sl, mI_c, mI_sl]
            dsimp [α]; split_ifs <;> (field_simp [hsq.ne']; rw [sq_sqrt (by linarith)]; ring)
          · dsimp [α]; split_ifs with h
            · exact mul_pos (div_pos one_pos hsq) h
            · have : z 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hz0
              have : (-1 / sqrt (-mI z z)) * z 0 = (-z 0) / sqrt (-mI z z) := by ring
              simp only [this]; exact div_pos (by linarith) hsq
        have := h4inl hx hzH; rw [mI_c, mI_sl, mI_c, hz, mul_zero] at this; linarith
      have hta_n : mI ta ta = 1 + s ^ 2 := by
        change mI (p0N a + s • x) ta = _; rw [mI_al, mI_sl, hta_x]; dsimp only [ta]
        rw [mI_c, mI_al, mI_sl, (hn_props a).1, mI_c x]; dsimp only [s]; ring
      have hu_n : mI u u = c ^ 2 - 1 := by
        change mI (y + -c • x) u = _; rw [mI_al, mI_sl, hu_x]; dsimp only [u]
        rw [mI_c, mI_al, mI_sl, mE hy.1]; dsimp only [c]; ring
      have hcs : mI ta u ^ 2 ≤ (1 + s ^ 2) * (c ^ 2 - 1) := by
        have hq : ∀ lam : ℝ,
            0 ≤ (1 + s ^ 2) * lam ^ 2 + 2 * mI ta u * lam + (c ^ 2 - 1) := fun lam => by
          have hz : mI x (u + lam • ta) = 0 := by
            rw [mI_c, mI_al, mI_sl, mI_c u, hu_x, mI_c ta, hta_x]; ring
          have hp := hpos_perp (u + lam • ta) hz
          have hex : mI (u + lam • ta) (u + lam • ta) = mI u u + 2 * mI ta u * lam +
                mI ta ta * lam ^ 2 := by
            have r1 : ∀ z, mI z (u + lam • ta) =
                mI z u + lam * mI z ta := fun z => by
              rw [mI_c, mI_al, mI_sl, mI_c u, mI_c ta]
            rw [mI_al, mI_sl, r1 u, r1 ta, mI_c u ta]; ring
          rw [hex, hu_n, hta_n] at hp; linarith
        have := hq (-mI ta u / (1 + s ^ 2)); have hd : 0 < 1 + s ^ 2 := by positivity
        have hcl : ((1 + s ^ 2) * (-mI ta u / (1 + s ^ 2)) ^ 2 +
            2 * mI ta u * (-mI ta u / (1 + s ^ 2)) + (c ^ 2 - 1)) *
            (1 + s ^ 2) = (1 + s ^ 2) * (c ^ 2 - 1) - mI ta u ^ 2 := by
          field_simp [hd.ne']; ring
        nlinarith [mul_nonneg this hd.le]
      have htau : mI ta u = mI (p0N a) y - c * s := by
        dsimp [ta]; rw [mI_al, mI_sl, hu_x, mul_zero, add_zero]
        dsimp [u]; rw [mI_c, mI_al, mI_sl, mI_c y, mI_c x]; dsimp [s]; ring
      have hδ_lt : δ < 1 / 2 := by
        dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
      have hδ1 : δ ≤ 1 / 2 := by
        dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hs_b.1, hs_b.2]
      have hc2 : c ^ 2 - 1 ≤ 2 * δ ^ 2 := by
        have d2 : δ ^ 2 ≤ 1 := by
          rw [sq]; exact le_trans (mul_le_mul hδ1 hδ1 hδ.le (by norm_num)) (by norm_num)
        have cm1 : c - 1 ≤ δ ^ 2 / 2 := by linarith
        have cp1 : c + 1 ≤ 4 := by linarith
        calc c ^ 2 - 1 = (c + 1) * (c - 1) := by ring
          _ ≤ 4 * (δ ^ 2 / 2) := mul_le_mul cp1 cm1 (sub_nonneg.mpr hc1) (by norm_num)
          _ = 2 * δ ^ 2 := by ring
      have hM_nn : 0 ≤ M := by linarith [hs_b.1, hs_b.2]
      have h1s : 1 + s ^ 2 ≤ (1 + M) ^ 2 := by
        have hs2 : s ^ 2 ≤ M ^ 2 := by
          rw [sq, sq]; exact mul_le_mul hs_b.2 hs_b.2 (le_trans hε.le hs_b.1) hM_nn
        linarith
      have hbd : |mI ta u| ≤ (1 + M) * (3 / 2 * δ) := by
        have hrhs : 0 ≤ (1 + M) * (3 / 2 * δ) := mul_nonneg (by linarith) (by linarith [hδ.le])
        refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hrhs)
        calc mI ta u ^ 2 ≤ (1 + s ^ 2) * (c ^ 2 - 1) := hcs
          _ ≤ (1 + M) ^ 2 * (2 * δ ^ 2) := by
              have hc2_nn : 0 ≤ c ^ 2 - 1 := by
                have hcp : 0 ≤ c + 1 := by linarith
                have := mul_nonneg hcp (sub_nonneg.mpr hc1); linarith
              exact mul_le_mul h1s hc2 hc2_nn (sq_nonneg _)
          _ ≤ ((1 + M) * (3 / 2 * δ)) ^ 2 := by
              have : ((1 + M) * (3 / 2 * δ)) ^ 2 - (1 + M) ^ 2 * (2 * δ ^ 2) =
                (1 / 4) * ((1 + M) * δ) ^ 2 := by ring
              linarith [sq_nonneg ((1 + M) * δ)]
      have heq_p : (1 + M) * (3 / 2 * δ) = 3 / 4 * ε := by
        dsimp [δ]; field_simp [show (1 + M) ≠ 0 by linarith]; ring
      rw [heq_p, htau] at hbd; have := (abs_le.mp hbd).1
      have hcs_ge : s ≤ c * s := le_mul_of_one_le_left (by linarith) hc1
      linarith
  exact ⟨h5cell, hinj, hw4_inv, hn_props, hbiorth, hsumP0, hhull_vor, hint⟩
private lemma c35_z {z : R4} (hz6 : D6 z)
    (c1 : 0 ≤ -iq / 2 * z 0 + 0 * z 1 + 1 / 2 * z 2 + -phi / 2 * z 3)
    (c2 : 0 ≤ 0 * z 0 + 0 * z 1 + -1 * z 2 + 0 * z 3)
    (c3 : 0 ≤ 0 * z 0 + -phi / 2 * z 1 + 1 / 2 * z 2 + iq / 2 * z 3)
    (c4 : 0 ≤ 0 * z 0 + 1 * z 1 + 0 * z 2 + 0 * z 3) : (fun k => -qU k) = z := by
  have hs22 : (11 / 5 : ℝ) < sqrt 5 := by nlinarith [sq_s5, s5_bd.1]
  have hs24 : sqrt 5 < 9 / 4 := by nlinarith [sq_s5, s5_bd.2]
  have hp : (8 / 5 : ℝ) < phi ∧ phi < 13 / 8 := by dsimp [phi]; constructor <;> linarith
  have hi : (3 / 5 : ℝ) < iq ∧ iq < 5 / 8 := by dsimp [iq]; constructor <;> linarith
  have z1 : 0 ≤ z 1 := by linarith
  have z2 : z 2 ≤ 0 := by linarith
  have z3 : 0 ≤ z 3 := nonneg_of_mul_nonneg_right
    (by linarith [mul_nonneg (half_pos ph_p).le z1] : 0 ≤ iq / 2 * z 3) (half_pos ip_p)
  have eph : (1 + sqrt 5) / 4 = phi / 2 := by dsimp [phi]; ring
  have eip : (sqrt 5 - 1) / 4 = iq / 2 := by dsimp [iq]; ring
  rcases hz6 with (⟨i, hi1, hij⟩ | hall) | ⟨σ, hss, s0, s1, s2, s3⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi1 hij
    · rcases ab_pm zero_le_one hi1 with e0 | e0
      · exfalso; simp [e0, hij 2 (by simp), hij 3 (by simp)] at c1; linarith
      · funext k; fin_cases k <;> simp [qU, e0, hij]
    · exfalso; rw [abs_of_nonneg z1] at hi1; rw [hi1, hij 2 (by simp), hij 3 (by simp)] at c3
      linarith
    · exfalso; rw [abs_of_nonpos z2] at hi1
      have : z 2 = -1 := by linarith
      rw [hij 0 (by simp), this, hij 3 (by simp)] at c1; linarith
    · exfalso; rw [abs_of_nonneg z3] at hi1
      rw [hij 0 (by simp), hij 2 (by simp), hi1] at c1; linarith
  · exfalso; have a1 := hall 1; have a2 := hall 2; have a3 := hall 3
    rw [abs_of_nonneg z1] at a1; rw [abs_of_nonpos z2] at a2; rw [abs_of_nonneg z3] at a3
    have : -(iq / 2 * z 0) ≤ iq / 4 := by
      have := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (z 0), hall 0] : -z 0 ≤ 1 / 2)
        ip_p.le
      linarith
    rw [show z 2 = -1 / 2 by linarith, a3] at c1; linarith [hp.1, hi.2]
  · exfalso; obtain ⟨m, hm⟩ := ep12_c σ hss
    rw [hm 0, eph] at s0; rw [hm 1, eip] at s1; rw [hm 2] at s2; rw [hm 3] at s3
    have b0 : -phi / 2 ≤ z 0 := by
      have := neg_abs_le (z 0); have : |z 0| ≤ phi / 2 := by
        fin_cases m <;>
          (dsimp [ep12] at s0 s1 s2 s3; simp only [s0, s1, s2, s3, abs_zero]; linarith)
      linarith
    have p3 : phi * z 3 ≤ iq * phi / 2 + z 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : -z 0 ≤ phi / 2) ip_p.le; linarith
    rw [show iq * phi = 1 by rw [mul_comm]; exact ph_ip] at p3
    have u3 : z 3 ≤ iq / 2 := by nlinarith [ph_ip, ph_p]
    have b3 : iq * z 3 ≤ 5 / 8 * (iq / 2) :=
      mul_le_mul hi.2.le u3 z3 (by linarith)
    have u1 : z 1 < iq / 2 := by
      have : phi * z 1 ≤ iq * z 3 := by linarith
      nlinarith [hp.1, hi.1]
    have u2 : -z 2 < iq / 2 := by
      have : -z 2 ≤ iq * z 3 := by linarith [mul_nonneg ph_p.le z1]
      linarith [hi.1]
    have az1 := abs_of_nonneg z1; have az2 := abs_of_nonpos z2; have az3 := abs_of_nonneg z3
    fin_cases m <;>
      (dsimp [ep12] at s0 s1 s2 s3; simp only [az1, az2, az3] at s0 s1 s2 s3; linarith)
private lemma c35_l0 :
    (∀ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) → cAc h st = st) ∧
    (p0V 1 = sL st st1 sS (fun k => -qU k)) ∧
    (∀ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) → ∀ u, D6 u → ∃ u', D6 u' ∧ cAc h (sL st st1 sS u) =
          sL st st1 sS u') ∧
    (∀ u, D6 u → ∃ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) ∧ sL st st1 sS u = cAc h (p0V 1)) := by
  classical
  have hsh_val : sinh sS = 2 * phi * sqrt phi := by
    have hcr := cosh_sq_sub_sinh_sq sS; rw [ch_sS] at hcr
    have hsh : 0 < sinh sS := sinh_pos_iff.mpr sS_p
    have h2 : sinh sS ^ 2 = (2 * phi * sqrt phi) ^ 2 := by
      rw [mul_pow, sq_sqrt ph_p.le]; dsimp only [phi]; nlinarith [hcr, sq_s5]
    nlinarith [mul_pos ph_p (sqrt_pos.mpr ph_p)]
  let ur : Fin 5 → R4 := fun i k => cRt i k.succ
  have hfix0_1 : ∀ i : Fin 5, i ≠ 0 → cRf i st = st := fun i hi => by
    fin_cases i
    · exact (hi rfl).elim
    all_goals funext k; fin_cases k <;> simp [cRf, cRt, st, minkowskiInner]
  have hur_6 : ∀ i : Fin 5, i ≠ 0 → D6 (ur i) := fun i hi => by
    have ap : |phi / 2| = phi / 2 := abs_of_pos (half_pos ph_p)
    have ai : |iq / 2| = iq / 2 := abs_of_pos (half_pos ip_p)
    have anp : |-phi / 2| = phi / 2 := by rw [show -phi / 2 = -(phi / 2) by ring, abs_neg, ap]
    have ani : |-iq / 2| = iq / 2 := by rw [show -iq / 2 = -(iq / 2) by ring, abs_neg, ai]
    fin_cases i
    · exact (hi rfl).elim
    · exact Or.inr (sn_mk 9
        (by change |-phi / 2| = _; exact anp)
        (by change |-iq / 2| = _; exact ani)
        (by change |(1 / 2 : ℝ)| = _; norm_num) rfl)
    · exact Or.inl (Or.inl ⟨2, by change |(-1 : ℝ)| = 1; norm_num,
        fun j hj => by fin_cases j <;> simp_all [ur, cRt]⟩)
    · exact Or.inr (sn_mk 5
        (by change |-phi / 2| = _; exact anp)
        (by change |iq / 2| = _; exact ai)
        (by change |(1 / 2 : ℝ)| = _; norm_num) rfl)
    · exact Or.inl (Or.inl ⟨1, by norm_num [ur, cRt],
        fun j hj => by fin_cases j <;> simp_all [ur, cRt]⟩)
  let sref : Fin 5 → R4 → R4 := fun i u k => u k - 2 * eD (ur i) u * ur i k
  have hsref_lift : ∀ i : Fin 5, i ≠ 0 → ∀ u, cRf i (sL st st1 sS u) =
        sL st st1 sS (sref i u) := fun i hi u => by
    have hr0 : cRt i 0 = 0 := by
      fin_cases i <;> (first | exact (hi rfl).elim | rfl)
    have hsf : ∀ r : R4, sL st st1 sS r = fun k =>
        if k = 0 then cosh sS
        else if k = 1 then sinh sS * r 0
        else if k = 2 then sinh sS * r 1
        else if k = 3 then sinh sS * r 2
        else sinh sS * r 3 := fun r => by
      funext k; fin_cases k <;> simp [sphereLift, st, st1]
    have hur_v : ur i 0 = cRt i 1 ∧ ur i 1 = cRt i 2 ∧
        ur i 2 = cRt i 3 ∧ ur i 3 = cRt i 4 := ⟨rfl, rfl, rfl, rfl⟩
    have hbi : mI (cRt i) (sL st st1 sS u) =
        sinh sS * eD (ur i) u := by
      rw [hsf u]; dsimp only [mI, minkowskiInner, eD, euclidDot, Fin.isValue]
      simp only [hr0, hur_v.1, hur_v.2.1, hur_v.2.2.1, hur_v.2.2.2,
        ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
    rw [hsf (sref i u)]; funext k; dsimp only [cRf]; rw [hbi, hsf u]
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, sref,
         hur_v.1, hur_v.2.1, hur_v.2.2.1, hur_v.2.2.2,
         ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring)
  have hsref_6 : ∀ i : Fin 5, i ≠ 0 → ∀ u, D6 u →
      D6 (sref i u) := fun i hi u hu => by
    have hq : sref i u = fun k => -qM (ur i) (qM (qK u) (ur i)) k := by
      have hunit := d6_u (hur_6 i hi); set r := ur i
      have hr2 : r 0 * r 0 = 1 - r 1 * r 1 - r 2 * r 2 - r 3 * r 3 := by
        dsimp only [eD, euclidDot] at hunit; linarith
      have hid : ∀ j : Fin 4, sref i u j - (-qM r (qM (qK u) r) j) =
          u j * (1 - (r 0 * r 0 + r 1 * r 1 + r 2 * r 2 + r 3 * r 3)) := fun j => by
        fin_cases j <;> (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          sref, qM, qK, eD, euclidDot, Fin.isValue]; ring)
      funext k; have hk := hid k
      rw [show r 0 * r 0 + r 1 * r 1 + r 2 * r 2 + r 3 * r 3 = 1 by linarith [hr2],
        sub_self, mul_zero] at hk
      exact sub_eq_zero.mp hk
    rw [hq]
    exact (d6_m (hur_6 i hi) (d6_m (d6_cj hu)
      (hur_6 i hi))).elim (fun h => Or.inl (d24_n h)) (fun h => Or.inr (snne h))
  have hact_lift : ∀ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) → ∀ u, D6 u →
      ∃ u', D6 u' ∧ cAc h (sL st st1 sS u) = sL st st1 sS u' := fun h => by
    induction h with
    | nil => exact fun _ u hu => ⟨u, hu, rfl⟩
    | cons i h ih =>
      intro hh u hu; obtain ⟨u', hu', he⟩ := ih (fun j hj => hh j (List.mem_cons_of_mem i hj)) u hu
      have hi := hh i List.mem_cons_self
      exact ⟨sref i u', hsref_6 i hi u' hu', by rw [cAc, he, hsref_lift i hi]⟩
  have hfix0 : ∀ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) → cAc h st = st := fun h =>
    by
    induction h with
    | nil => exact fun _ => rfl
    | cons i h ih =>
      intro hh; rw [cAc, ih fun j hj => hh j (List.mem_cons_of_mem i hj)]
      have hi := hh i List.mem_cons_self
      funext k; fin_cases i <;> first | exact (hi rfl).elim | fin_cases k <;>
        simp [cRf, cRt, st, minkowskiInner]
  have hp1_lift : p0V 1 = sL st st1 sS (fun k => -qU k) := by
    rw [p0V_e 1]; funext k; have hcs := ch_sS
    fin_cases k
    · dsimp only [Fin.zero_eta, p0VE, sL, sphereLift, st, st1, qU,
        Fin.isValue]; norm_num; rw [hcs]; dsimp only [phi]; ring
    · dsimp only [Fin.mk_one, p0VE, sL, sphereLift, st, st1, qU,
        Fin.isValue]; norm_num; rw [hsh_val]
    all_goals simp [p0VE, sphereLift, st, st1, qU]
  have htrans_2I : ∀ u, D6 u → ∃ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) ∧
        sL st st1 sS u = cAc h (p0V 1) := by
    intro u hu
    let orb := f2I.filter fun z => ∃ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) ∧
      sL st st1 sS z = cAc h (sL st st1 sS u)
    let dc : R4 := fun | 0 => -20 | 1 => 1 | 2 => -1 | 3 => 5
    have hs22 : (11 / 5 : ℝ) < sqrt 5 := by nlinarith [sq_s5, s5_bd.1]
    have hs224 : sqrt 5 < 9 / 4 := by nlinarith [sq_s5, s5_bd.2]
    have hdc : ∀ i : Fin 5, i ≠ 0 → 0 < eD dc (ur i) := fun i hi => by
      fin_cases i
      · exact (hi rfl).elim
      all_goals
        simp only [Fin.mk_one, Fin.reduceFinMk, euclidDot, dc, ur,
          show (0 : Fin 4).succ = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
          show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl,
          cRt, phi, iq, Fin.isValue]
        linarith [hs22, hs224]
    obtain ⟨z, hzm, hzmax⟩ := orb.exists_max_image (eD dc)
      ⟨u, mem_filter.mpr ⟨(m_f2I u).mpr hu, [], by simp, rfl⟩⟩
    rcases mem_filter.mp hzm with ⟨hz2I, h, hh0, hze⟩; have hz6 := (m_f2I z).mp hz2I
    have hch : ∀ i : Fin 5, i ≠ 0 → 0 ≤ eD (ur i) z := fun i hi => by
      by_contra hlt; replace hlt := not_le.mp hlt
      have := hzmax (sref i z) (mem_filter.mpr ⟨(m_f2I _).mpr (hsref_6 i hi z hz6), i :: h,
         fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hi) (hh0 j),
         by rw [cAc, ← hze, hsref_lift i hi]⟩)
      rw [show eD dc (sref i z) = euclidDot dc z -
        2 * euclidDot (ur i) z * euclidDot dc (ur i) by dsimp [eD, euclidDot, sref]; ring] at this
      nlinarith [mul_neg_of_neg_of_pos hlt (hdc i hi)]
    have c1 := hch 1 (by simp); have c2 := hch 2 (by simp)
    have c3 := hch 3 (by simp); have c4 := hch 4 (by simp)
    simp only [euclidDot, ur,
      show (0 : Fin 4).succ = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
      show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl,
      cRt, Fin.isValue] at c1 c2 c3 c4
    refine ⟨h.reverse, fun i hi => hh0 i (List.mem_reverse.mp hi), ?_⟩
    rw [hp1_lift, c35_z hz6 c1 c2 c3 c4, hze, cAc_r]
  have hfix0 : ∀ h : List (Fin 5), (∀ i ∈ h, i ≠ 0) → cAc h st = st := by
    intro h; induction h with
    | nil => intro _; rfl
    | cons i t ih =>
        intro hh; simp only [cAc]
        rw [ih fun j hj => hh j (List.mem_cons_of_mem _ hj), hfix0_1 i (hh i List.mem_cons_self)]
  exact ⟨hfix0, hp1_lift, hact_lift, htrans_2I⟩

/-- Existence of the compact regular order-5 5-cell honeycomb `{3,3,3,5}` in hyperbolic
4-space `H4`, constructed explicitly as the arithmetic Coxeter orbit of the regular 5-cell
of edge length `arcosh (2 + sqrt 5)` with regular 600-cell vertex figures. -/
theorem exists_order_five_five_cell_honeycomb :
    ∃ T : Set (Finset (Fin 5 → ℝ)), IsConvexUniformHoneycomb T ∧
      (∀ P ∈ T, IsRegularFiveCell (Real.arcosh (2 + Real.sqrt 5)) P) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSixHundredCellDir u} T v := by
  classical
  obtain ⟨hP0_5, hP0_inj, hw4_inv, hn_props, hbiorth, hsumP0, hhull_vor, hint_P0⟩ := p0_pr
  let P₀ : Finset R5 := univ.image p0V
  let cellOf : List (Fin 5) → Finset R5 := fun w => P₀.image (cAc w)
  let T : Set (Finset R5) := {P | ∃ w : List (Fin 5), P = cellOf w}
  have hkappa : 0 < phi * sqrt phi := mul_pos ph_p (sqrt_pos.mpr ph_p)
  have hact_inj : ∀ w : List (Fin 5), Injective (cAc w) := fun w x y h => by
    have := congrArg (cAc w.reverse) h
    simpa [cAc_r] using this
  have hcell_eq_iff : ∀ w₁ w₂ : List (Fin 5),
      cellOf w₁ = cellOf w₂ ↔ cAc w₁ (cWt 4) = cAc w₂ (cWt 4) := by
    intro w₁ w₂; refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ∑ v ∈ cellOf w₁, v = ∑ v ∈ cellOf w₂, v := by rw [h]
      have hcalc : ∀ w, ∑ v ∈ cellOf w, v = (phi * sqrt phi) • cAc w (cWt 4) := by
        intro w; dsimp [cellOf, P₀]
        rw [Finset.sum_image fun x _ y _ e => hact_inj w e,
          Finset.sum_image fun a _ b _ e => hP0_inj e]
        have := cAc_s w univ (fun _ => (1 : ℝ)) p0V
        simp only [one_smul] at this; rw [← this, hsumP0]
        have hl := cAc_l w (phi * sqrt phi) 0 (cWt 4) 0
        simpa using hl
      rw [hcalc, hcalc] at hs
      funext k; have := congrFun hs k; simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hkappa.ne' this
    · have hhull_eq : ∀ w x, x ∈ hH (cellOf w) ↔ cAc w.reverse x ∈ hH P₀ := by
        intro w x; refine ⟨fun ⟨hx, f, hf, hxe⟩ => ?_, fun ⟨hx, f, hf, hxe⟩ => ?_⟩
        · refine ⟨(cAc_h w.reverse).1 x hx, fun v => f (cAc w v),
            fun v hv => hf _ (mem_image_of_mem _ hv), ?_⟩
          rw [hxe, Finset.sum_image fun a _ b _ e => hact_inj w e, cAc_s]
          simp_rw [cAc_r]
        · refine ⟨by
            have h1 := (cAc_h w).1 _ hx
            have hcan : cAc w (cAc w.reverse x) = x := by simpa using cAc_r w.reverse x
            rwa [hcan] at h1,
            fun v => f (cAc w.reverse v),
            fun v hv => by
              rcases mem_image.mp hv with ⟨u, hu, rfl⟩
              dsimp only; rw [cAc_r]; exact hf u hu, ?_⟩
          rw [Finset.sum_image fun a _ b _ e => hact_inj w e]
          simp_rw [cAc_r]
          have := congrArg (cAc w) hxe; rw [cAc_s] at this
          have hcan : cAc w (cAc w.reverse x) = x := by
            have := cAc_r w.reverse x; simpa using this
          rwa [hcan] at this
      have hhull12 : hH (cellOf w₁) = hH (cellOf w₂) := by
        ext x; rw [hhull_eq, hhull_eq, hhull_vor, hhull_vor]
        have hc : ∀ w u, mI (cAc w.reverse x) (cAc u (cWt 4)) =
            mI x (cAc (w ++ u) (cWt 4)) := fun w u => by
          have := cAc_i w (cAc w.reverse x) (cAc u (cWt 4))
          have hcan : cAc w (cAc w.reverse x) = x := by simpa using cAc_r w.reverse x
          rw [hcan, ← cAc_a] at this; exact this.symm
        have hc0 : ∀ w, mI (cAc w.reverse x) (cWt 4) =
            mI x (cAc w (cWt 4)) := fun w => by
          simpa [cAc] using hc w []
        simp_rw [hc0, h, hc]
        refine ⟨fun ⟨h1, hall⟩ => ⟨(cAc_h w₂.reverse).1 x
            (by have := (cAc_h w₁).1 _ h1;
                simpa using (show cAc w₁ (cAc w₁.reverse x) = x by
                  simpa using cAc_r w₁.reverse x) ▸ this),
          fun u => by
            have hu := hall (w₁.reverse ++ (w₂ ++ u))
            rwa [cAc_a, cAc_a, show cAc w₁ (cAc w₁.reverse (cAc (w₂ ++ u) (cWt 4))) =
                cAc (w₂ ++ u) (cWt 4) by
                simpa using cAc_r w₁.reverse _] at hu⟩,
          fun ⟨h2, hall⟩ => ⟨(cAc_h w₁.reverse).1 x
            (by have := (cAc_h w₂).1 _ h2;
                simpa using (show cAc w₂ (cAc w₂.reverse x) = x by
                  simpa using cAc_r w₂.reverse x) ▸ this),
          fun u => by
            have hu := hall (w₂.reverse ++ (w₁ ++ u))
            rwa [cAc_a, cAc_a, show cAc w₂ (cAc w₂.reverse (cAc (w₁ ++ u) (cWt 4))) =
                cAc (w₁ ++ u) (cWt 4) by
                simpa using cAc_r w₂.reverse _] at hu⟩⟩
      have hv_in_hull : ∀ (Q : Finset R5) v, (∀ u ∈ Q, u ∈ H4) → v ∈ Q → v ∈ hH Q :=
        fun Q v hQH hv => ⟨hQH v hv, fun u => if u = v then 1 else 0,
          fun u _ => by dsimp only; split_ifs <;> norm_num, by simp [hv]⟩
      have hcell_H4 : ∀ w u, u ∈ cellOf w → u ∈ H4 := fun w u hu => by
        rcases mem_image.mp hu with ⟨z, hz, rfl⟩; exact (cAc_h w).1 z (hP0_5.2.2.1 hz)
      have hsup_v : ∀ w v, v ∈ cellOf w → ∃ n : R5, (∀ p ∈ cellOf w, 0 ≤ mI n p) ∧
          (∀ p ∈ cellOf w, mI n p = 0 ↔ p = v) := fun w v hv => by
        rcases mem_image.mp hv with ⟨_, hp0, rfl⟩; rcases mem_image.mp hp0 with ⟨a, _, rfl⟩
        let n₀ : R5 := ∑ b ∈ univ.erase a, p0N b
        have hn0 : ∀ b : Fin 5, mI n₀ (p0V b) =
            if b = a then 0 else phi * sqrt phi := fun b => by
          dsimp only [n₀]; rw [mI_c, mI_sr]
          simp_rw [mI_c (p0V b), hbiorth]
          by_cases hba : b = a
          · subst hba; rw [if_pos rfl]
            exact sum_eq_zero fun c hc => if_neg (mem_erase.mp hc).1
          · rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hba, mem_univ b⟩),
              if_pos rfl, sum_eq_zero fun c hc => if_neg (mem_erase.mp hc).1,
              add_zero, if_neg hba]
        refine ⟨cAc w n₀, fun p hp => ?_, fun p hp => ?_⟩
        · rcases mem_image.mp hp with ⟨_, hq, rfl⟩
          rcases mem_image.mp hq with ⟨b, _, rfl⟩
          rw [cAc_i, hn0 b]; split_ifs <;> positivity
        · rcases mem_image.mp hp with ⟨_, hq, rfl⟩
          rcases mem_image.mp hq with ⟨b, _, rfl⟩
          rw [cAc_i, hn0 b, (hact_inj w).eq_iff, hP0_inj.eq_iff]
          split_ifs with h <;> simp [h, hkappa.ne']
      have hextr : ∀ w w' v, v ∈ cellOf w → hH (cellOf w) = hH (cellOf w') →
          v ∈ cellOf w' := fun w w' v hv h12 => by
        obtain ⟨n, hnn, hnz⟩ := hsup_v w v hv
        have hn_hull : ∀ z ∈ hH (cellOf w), 0 ≤ mI n z ∧
            (mI n z = 0 → z = v) := fun z ⟨hzH, g, hg, hze⟩ => by
          have hsum : mI n z = ∑ p ∈ cellOf w, g p * mI n p := by
            rw [hze, mI_sr]; exact sum_congr rfl fun p _ => by rw [mI_c, mI_sl, mI_c]
          refine ⟨hsum ▸ sum_nonneg fun p hp => mul_nonneg (hg p hp) (hnn p hp), fun h0 => ?_⟩
          have hall := (sum_eq_zero_iff_of_nonneg fun p hp =>
            mul_nonneg (hg p hp) (hnn p hp)).mp (hsum.symm.trans h0)
          have hzg : z = g v • v := by
            rw [hze, ← Finset.add_sum_erase _ _ hv, sum_eq_zero fun p hp => by
              rcases mem_erase.mp hp with ⟨hpv, hpm⟩
              rw [(mul_eq_zero.mp (hall p hpm)).resolve_right
                (fun e => hpv ((hnz p hpm).mp e)), zero_smul], add_zero]
          have hg1 : g v = 1 := by
            have h1 := hzH.1; simp only [mI_] at h1
            rw [hzg, mI_sl, mI_c v, mI_sl, mE ((hcell_H4 w v hv)).1] at h1
            nlinarith [hg v hv]
          rw [hzg, hg1, one_smul]
        rcases h12 ▸ hv_in_hull _ v (hcell_H4 w) hv with ⟨hvH, f, hf, hve⟩
        have hsum : 0 = ∑ u ∈ cellOf w', f u * mI n u := by
          rw [← (hnz v hv).mpr rfl]; conv_lhs => rw [hve]
          rw [mI_sr]; exact sum_congr rfl fun u _ => by rw [mI_c, mI_sl, mI_c]
        obtain ⟨u₀, hu₀, hfu₀⟩ : ∃ u₀ ∈ cellOf w', 0 < f u₀ := by
          by_contra hall
          have hz : ∀ u ∈ cellOf w', f u = 0 := fun u hu =>
            le_antisymm (not_lt.mp fun h => hall ⟨u, hu, h⟩) (hf u hu)
          rw [sum_eq_zero fun u hu => by rw [hz u hu, zero_smul]] at hve
          have := hvH.2; rw [hve] at this; simp at this
        have hu0_in : u₀ ∈ hH (cellOf w) := h12.symm ▸ hv_in_hull _ u₀ (hcell_H4 w') hu₀
        have hall := (sum_eq_zero_iff_of_nonneg fun u hu => mul_nonneg (hf u hu)
          (hn_hull u (h12.symm ▸ hv_in_hull _ u (hcell_H4 w') hu)).1).mp hsum.symm
        exact (hn_hull u₀ hu0_in).2 ((mul_eq_zero.mp (hall u₀ hu₀)).resolve_left hfu₀.ne') ▸ hu₀
      ext v; exact ⟨fun hv => hextr w₁ w₂ v hv hhull12, fun hv => hextr w₂ w₁ v hv hhull12.symm⟩
  have hcan : ∀ w x, cAc w (cAc w.reverse x) = x := fun w x => by simpa using cAc_r w.reverse x
  have hcell_5 : ∀ w, F5 sS (cellOf w) := fun w => by
    have iso := cAc_h w
    refine ⟨sS_p, by rw [card_image_of_injective _ (hact_inj w), hP0_5.2.1],
      fun x hx => by
        rcases mem_image.mp (mem_coe.mp hx) with ⟨u, hu, rfl⟩; exact iso.1 u (hP0_5.2.2.1 (hu)),
      fun x hx y hy hxy => by
        rcases mem_image.mp hx with ⟨u, hu, rfl⟩; rcases mem_image.mp hy with ⟨v, hv, rfl⟩
        rw [iso.2.2 u v (hP0_5.2.2.1 (hu)) (hP0_5.2.2.1 (hv))]
        exact hP0_5.2.2.2 u hu v hv fun e => hxy (e ▸ rfl)⟩
  have hhull_w : ∀ w x, x ∈ hH (cellOf w) ↔ x ∈ H4 ∧ ∀ u : List (Fin 5), mI x (cAc u (cWt 4)) ≤
          mI x (cAc w (cWt 4)) := by
    intro w x; have iso := cAc_h w; have isoR := cAc_h w.reverse
    have heq : x ∈ hH (cellOf w) ↔ cAc w.reverse x ∈ hH P₀ :=
      ⟨fun ⟨hx, f, hf, hxe⟩ => ⟨isoR.1 x hx, fun v => f (cAc w v),
        fun v hv => hf _ (mem_image_of_mem _ hv), by
          rw [hxe, Finset.sum_image fun _ _ _ _ e => hact_inj w e, cAc_s]
          simp_rw [cAc_r]⟩,
       fun ⟨hx, f, hf, hxe⟩ => ⟨hcan w x ▸ iso.1 _ hx, fun v => f (cAc w.reverse v),
        fun v hv => by rcases mem_image.mp hv with ⟨u, hu, rfl⟩
                       simpa [cAc_r] using hf u hu,
        by rw [Finset.sum_image fun _ _ _ _ e => hact_inj w e]; simp_rw [cAc_r]
           have := congrArg (cAc w) hxe; rwa [cAc_s, hcan] at this⟩⟩
    rw [heq, hhull_vor]
    exact ⟨fun ⟨hx, hall⟩ => ⟨hcan w x ▸ iso.1 _ hx, fun u => by
        have := hall (w.reverse ++ u)
        rwa [← cAc_i w, hcan, cAc_a, hcan, ← cAc_i w (cAc w.reverse x), hcan] at this⟩,
      fun ⟨hx, hall⟩ => ⟨isoR.1 x hx, fun u => by
        rw [← cAc_i w, hcan, ← cAc_a, ← cAc_i w (cAc w.reverse x), hcan]; exact hall (w ++ u)⟩⟩
  have hint_w : ∀ w x, x ∈ hypInterior (hH (cellOf w)) ↔
      cAc w.reverse x ∈ hypInterior (hH P₀) := by
    intro w x; have iso := cAc_h w; have isoR := cAc_h w.reverse
    have hh : ∀ y, y ∈ hH (cellOf w) ↔ cAc w.reverse y ∈ hH P₀ := fun y => by
      rw [hhull_w, hhull_vor]
      exact         ⟨fun ⟨hy, hall⟩ => ⟨isoR.1 y hy, fun u => by
          rw [← cAc_i w, hcan, ← cAc_a, ← cAc_i w (cAc w.reverse y), hcan]; exact hall (w ++ u)⟩,
         fun ⟨hy, hall⟩ => ⟨hcan w y ▸ iso.1 _ hy, fun u => by
          have := hall (w.reverse ++ u)
          rwa [← cAc_i w, hcan, cAc_a, hcan, ← cAc_i w (cAc w.reverse y), hcan] at this⟩⟩
    refine ⟨fun ⟨hx, r, hr, hb⟩ => ⟨isoR.1 x hx, r, hr, fun y hy hdy => ?_⟩,
      fun ⟨hx, r, hr, hb⟩ => ⟨hcan w x ▸ iso.1 _ hx, r, hr, fun y hy hdy =>
        (hh y).mpr (hb _ (isoR.1 y hy) (by rwa [isoR.2.2 x y (hcan w x ▸ iso.1 _ hx) hy]))⟩⟩
    have := (hh (cAc w y)).mp (hb _ (iso.1 y hy)
      (by have := iso.2.2 _ y (isoR.1 x hx) hy; rw [hcan] at this; linarith))
    rwa [cAc_r] at this
  have hw4_H4 : ∀ w, (1 / sqrt (10 * phi + 5)) • cAc w (cWt 4) ∈ H4 := fun w => by
    have hpos : 0 < 10 * phi + 5 := by linarith [ph_p]
    have hsq : 0 < sqrt (10 * phi + 5) := sqrt_pos.mpr hpos
    have h0 : (1 / sqrt (10 * phi + 5)) • cWt 4 ∈ H4 :=
      ⟨by simp only [mI_]; rw [mI_sl, mI_c, mI_sl, cofov.2]
          field_simp [hsq.ne']; rw [sq_sqrt hpos.le],
       mul_pos (one_div_pos.mpr hsq) (by
         rw [cofov.1]
         exact mul_pos (sqrt_pos.mpr ph_p) (by linarith [ph_p]))⟩
    have := (cAc_h w).1 _ h0; have hl := cAc_l w (1 / sqrt (10 * phi + 5)) 0 (cWt 4) 0
    simp only [zero_smul, add_zero] at hl; rwa [hl] at this
  have hh4_zero_le : ∀ {x z : R5}, x ∈ H4 → z ∈ H4 →
      z 0 ≤ 2 * x 0 * (-mI x z) := fun {x z} hx hz => by
    set c := -mI x z
    have hcs : (x 0 * z 0 - c) ^ 2 ≤ (x 0 ^ 2 - 1) * (z 0 ^ 2 - 1) := by
      have hx1 := hx.1; have hz1 := hz.1
      rw [show x 0 * z 0 - c = x 1 * z 1 + x 2 * z 2 + x 3 * z 3 + x 4 * z 4 by
        dsimp [c, mI, minkowskiInner]; ring]; dsimp [mI, minkowskiInner] at hx1 hz1
      nlinarith [sq_nonneg (x 1 * z 2 - x 2 * z 1), sq_nonneg (x 1 * z 3 - x 3 * z 1),
        sq_nonneg (x 1 * z 4 - x 4 * z 1), sq_nonneg (x 2 * z 3 - x 3 * z 2),
        sq_nonneg (x 2 * z 4 - x 4 * z 2), sq_nonneg (x 3 * z 4 - x 4 * z 3)]
    have hx1 : 1 ≤ x 0 := by
      have := hx.1; dsimp [mI, minkowskiInner] at this
      nlinarith [hx.2, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
    have hc1 : 1 ≤ c := by dsimp [c]; linarith [h4inl hx hz]
    have : z 0 ^ 2 ≤ 2 * x 0 * c * z 0 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (c - 1)]
    nlinarith [hz.2]
  have hw4_zero_le : ∀ {x : R5}, x ∈ H4 → ∀ w, (cAc w (cWt 4)) 0 ≤
        2 * x 0 * (-mI x (cAc w (cWt 4))) := fun {x} hx w => by
    have hsq : 0 < sqrt (10 * phi + 5) := sqrt_pos.mpr (by linarith [ph_p])
    have := hh4_zero_le hx (hw4_H4 w); rw [mI_c, mI_sl, mI_c] at this
    simp only [Pi.smul_apply, smul_eq_mul, one_div] at this
    have := mul_le_mul_of_nonneg_left this hsq.le
    field_simp [hsq.ne'] at this; linarith
  have hw4_diff_pos : ∀ w₁ w₂, cAc w₁ (cWt 4) ≠ cAc w₂ (cWt 4) →
      0 < mI (cAc w₁ (cWt 4) + (-1 : ℝ) • cAc w₂ (cWt 4))
        (cAc w₁ (cWt 4) + (-1 : ℝ) • cAc w₂ (cWt 4)) := fun w₁ w₂ hne => by
    have hpos : 0 < 10 * phi + 5 := by linarith [ph_p]
    have hsq : 0 < sqrt (10 * phi + 5) := sqrt_pos.mpr hpos
    have hlt : mI ((1 / sqrt (10 * phi + 5)) • cAc w₁ (cWt 4))
        ((1 / sqrt (10 * phi + 5)) • cAc w₂ (cWt 4)) < -1 :=
      lt_of_le_of_ne (h4inl (hw4_H4 w₁) (hw4_H4 w₂)) fun e => hne (by
        have := (h4ine (hw4_H4 w₁) (hw4_H4 w₂)).mp e
        funext k; have hk := congrFun this k; simp only [Pi.smul_apply, smul_eq_mul] at hk
        exact mul_left_cancel₀ (one_div_pos.mpr hsq).ne' hk)
    rw [mI_sl, mI_c, mI_sl, mI_c] at hlt
    have h12 : mI (cAc w₁ (cWt 4)) (cAc w₂ (cWt 4)) <
        -(10 * phi + 5) := by
      have := mul_lt_mul_of_pos_left hlt hpos
      field_simp [hsq.ne'] at this; rw [sq_sqrt hpos.le] at this; linarith
    have e : ∀ a b : R5, mI (a + (-1 : ℝ) • b) (a + (-1 : ℝ) • b) =
        mI a a + mI b b - 2 * mI a b := fun a b => by
      dsimp only [mI, minkowskiInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, cAc_i, cAc_i, cofov.2]; linarith
  have hvw_val : ∀ w v, v ∈ cellOf w → mI v (cAc w (cWt 4)) = -(sqrt phi * (3 * phi + 2)) :=
    fun w v hv => by
      rcases mem_image.mp hv with ⟨p, hp, rfl⟩; rcases mem_image.mp hp with ⟨a, _, rfl⟩
      rw [cAc_i]; dsimp [p0V]; rw [← hw4_inv a, cAc_i]; simp [minkowskiInner, st, cofov.1]
  have hmem_of_eq : ∀ w v, v ∈ hH (cellOf w) → mI v (cAc w (cWt 4)) = -(sqrt phi * (3 * phi + 2)) →
      v ∈ cellOf w := fun w v ⟨hvH, f, hf, hve⟩ heq => by
    have hsum1 : ∑ u ∈ cellOf w, f u = 1 := by
      rw [hve, mI_c, mI_sr, sum_congr rfl fun u hu => by
        rw [mI_c, mI_sl, hvw_val w u hu], ← sum_mul] at heq
      nlinarith [mul_pos (sqrt_pos.mpr ph_p) (show 0 < 3 * phi + 2 by linarith [ph_p])]
    by_contra hnot
    obtain ⟨u₀, hu₀, hfu₀⟩ : ∃ u₀ ∈ cellOf w, 0 < f u₀ := by
      by_contra hall
      have : ∑ u ∈ cellOf w, f u = 0 := sum_eq_zero fun u hu =>
        le_antisymm (not_lt.mp fun h => hall ⟨u, hu, h⟩) (hf u hu)
      linarith
    have hvv : -1 = ∑ u ∈ cellOf w, f u * mI v u := by
          have : mI v (∑ u ∈ cellOf w, f u • u) =
              ∑ u ∈ cellOf w, f u * mI v u := by
            rw [mI_sr]; exact sum_congr rfl fun u _ => by rw [mI_c, mI_sl, mI_c]
          dsimp only [mI] at this; rw [← hve, hvH.1] at this; exact this
    have hstr : ∑ u ∈ cellOf w, f u * mI v u < ∑ u ∈ cellOf w, (-f u) :=
      Finset.sum_lt_sum (fun u hu => by
          nlinarith [hf u hu, h4inl hvH ((hcell_5 w).2.2.1 (mem_coe.mpr hu))])
        ⟨u₀, hu₀, by
          have : mI v u₀ < -1 := lt_of_le_of_ne
            (h4inl hvH ((hcell_5 w).2.2.1 (mem_coe.mpr hu₀))) fun e =>
            hnot ((h4ine hvH ((hcell_5 w).2.2.1 (mem_coe.mpr hu₀))).mp e ▸ hu₀)
          nlinarith⟩
    rw [Finset.sum_neg_distrib, hsum1] at hstr; linarith
  have hconv : CH T := by
    refine ⟨⟨P₀, [], by ext; simp [cellOf, cAc]⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      refine ⟨(hcell_5 w).2.2.1, ⟨cAc w ((1 / sqrt (10 * phi + 5)) • cWt 4),
          (hint_w w _).mpr (by
            rw [cAc_r]; exact (hint_P0 _).mpr ⟨by simpa [cAc] using hw4_H4 [],
              fun a => by
                rw [mI_c, mI_sl, mI_c, (hn_props a).2]
                exact mul_pos (one_div_pos.mpr (sqrt_pos.mpr (by linarith [ph_p]))) one_pos⟩)⟩,
        fun v hv => ?_⟩
      rcases mem_image.mp hv with ⟨u, hu, rfl⟩; rcases mem_image.mp hu with ⟨a, _, rfl⟩
      let n₀ : R5 := ∑ b ∈ univ.erase a, p0N b
      have hn0_v : ∀ b : Fin 5, mI n₀ (p0V b) =
          if b = a then 0 else phi * sqrt phi := fun b => by
        dsimp [n₀]; rw [mI_c, mI_sr]
        simp_rw [mI_c (p0V b), hbiorth]
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl]
          exact sum_eq_zero fun c hc => if_neg (mem_erase.mp hc).1
        · rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hba, mem_univ b⟩),
            if_pos rfl, sum_eq_zero fun c hc => if_neg (mem_erase.mp hc).1, add_zero]
          exact (if_neg hba).symm
      have hn0_pos : 0 < mI n₀ n₀ := sl_ort (hP0_5.2.2.1 (mem_image_of_mem _ (mem_univ a)))
          (by rw [hn0_v a, if_pos rfl]) fun e => by
            have h1 : a + 1 ≠ a := by fin_cases a <;> simp
            have hv1a := hn0_v (a + 1); rw [if_neg h1] at hv1a
            have hv0a : mI n₀ (p0V (a + 1)) = 0 := by
              rw [e]; simp [minkowskiInner]
            linarith [hkappa, hv1a, hv0a]
      have hsq : 0 < sqrt (mI n₀ n₀) := sqrt_pos.mpr hn0_pos
      exact ⟨cAc w ((1 / sqrt (mI n₀ n₀)) • n₀),
        by simp only [mI_]; rw [cAc_i, mI_sl, mI_c n₀ (_ • n₀), mI_sl]
           field_simp [hsq.ne']; rw [sq_sqrt hn0_pos.le],
        fun z hz => by
          rcases mem_image.mp hz with ⟨p, hp, rfl⟩; rcases mem_image.mp hp with ⟨b, _, rfl⟩
          simp only [mI_]; rw [cAc_i, mI_sl, hn0_v b]; split_ifs <;> positivity,
        fun z hz => by
          rcases mem_image.mp hz with ⟨p, hp, rfl⟩; rcases mem_image.mp hp with ⟨b, _, rfl⟩
          simp only [mI_]; rw [cAc_i, mI_sl, (hact_inj w).eq_iff, hP0_inj.eq_iff, hn0_v b,
            mul_eq_zero, iff_false_intro (one_div_pos.mpr hsq).ne', false_or]
          split_ifs with h <;> simp [h, hkappa.ne']⟩
    · intro x hx
      let M : ℝ := 2 * x 0 * (-mI x (cWt 4)); have hfin := cW4_of M
      obtain ⟨y, hym, hymax⟩ := hfin.toFinset.exists_max_image (mI x)
        ⟨cWt 4, hfin.mem_toFinset.mpr ⟨[], rfl, hw4_zero_le hx []⟩⟩
      obtain ⟨w, rfl, _⟩ := hfin.mem_toFinset.mp hym
      refine ⟨cellOf w, ⟨w, rfl⟩, (hhull_w w x).mpr ⟨hx, fun u => ?_⟩⟩
      by_cases hu : (cAc u (cWt 4)) 0 ≤ M
      · exact hymax _ (hfin.mem_toFinset.mpr ⟨u, rfl, hu⟩)
      · have hbu := hw4_zero_le hx u
        have h0 := hymax _ (hfin.mem_toFinset.mpr ⟨[], rfl, hw4_zero_le hx []⟩)
        dsimp [M] at hu; simp only [cAc] at h0
        have : -mI x (cWt 4) < -mI x (cAc u (cWt 4)) := by nlinarith [hx.2]
        linarith
    · have hstrict : ∀ x ∈ hypInterior (hH P₀), ∀ u, cAc u (cWt 4) ≠ cWt 4 →
            mI x (cAc u (cWt 4)) < mI x (cWt 4) := by
        intro x ⟨hxH, r, hr, hball⟩ u hne
        refine lt_of_le_of_ne
          (((hhull_vor x).mp (hball x hxH (by simp only [hD_]; rwa [hyse hxH]))).2 u) fun heq => ?_
        let d := cWt 4 + (-1 : ℝ) • cAc u (cWt 4)
        have hdd : 0 < mI d d := hw4_diff_pos [] u hne.symm
        have hsq : 0 < sqrt (mI d d) := sqrt_pos.mpr hdd
        have hxd : mI x d = 0 := by
          dsimp [d]; rw [mI_c, mI_al, mI_sl, mI_c (cWt 4), mI_c (cAc u _)]; linarith
        let n := (-1 / sqrt (mI d d)) • d
        have hsm_sq : ∀ (a : ℝ) (v : R5),
            mI (a • v) (a • v) = a ^ 2 * mI v v := fun a v => by
          rw [mI_sl, mI_c v, mI_sl]; ring
        have hnn : mI n n = 1 := by
          rw [hsm_sq]; field_simp [hsq.ne']; rw [sq_sqrt hdd.le]
        have hxn : mI x n = 0 := by
          dsimp only [n]; rw [mI_c x, mI_sl, mI_c d x, hxd, mul_zero]
        let t := r / 2; have ht : 0 < t := half_pos hr; let y : R5 := cosh t • x + sinh t • n
        have hyH : y ∈ H4 := ⟨by
            have : mI y y = cosh t ^ 2 * mI x x + 2 * cosh t * sinh t * mI x n +
                sinh t ^ 2 * mI n n := by
              dsimp only [y, mI, minkowskiInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            simp only [mI_]; rw [this, mE hxH.1, hxn, hnn]
            linarith [cosh_sq_sub_sinh_sq t],
          by have hlt0 := (abs_lt.mp (sl_0lt hxH hxn hnn)).1
             have hsc : sinh t < cosh t := by
               nlinarith [cosh_sq_sub_sinh_sq t, cosh_pos t, sinh_pos_iff.mpr ht]
             change 0 < cosh t * x 0 + sinh t * n 0
             nlinarith [hxH.2, sinh_pos_iff.mpr ht]⟩
        have hvy := ((hhull_vor y).mp (hball y hyH (by
          simp only [hD_]; rw [(hyeqi hxH hyH ht.le).mpr (by
            dsimp only [y]; rw [mI_c, mI_al, mI_sl, mI_sl, mE hxH.1, mI_c n, hxn]
            ring)]
          dsimp only [t]; linarith))).2 u
        have hyd : 0 ≤ mI y d := by
          dsimp [d]; rw [mI_c, mI_al, mI_sl, mI_c (cWt 4), mI_c (cAc u _)]; linarith
        dsimp [y, n] at hyd
        rw [mI_al, mI_sl, mI_sl, hxd,
          mI_sl, show (-1 / sqrt (minkowskiInner d d)) * minkowskiInner d d =
            -sqrt (minkowskiInner d d) by field_simp [hsq.ne']; rw [sq_sqrt hdd.le]]
          at hyd
        nlinarith [mul_pos (sinh_pos_iff.mpr ht) hsq]
      rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
      refine Set.disjoint_left.mpr fun x h1 h2 => ?_
      have s1 := hstrict _ ((hint_w w₁ x).mp h1) (w₁.reverse ++ w₂) fun e =>
        hne ((hcell_eq_iff w₁ w₂).mpr (by
          have h' := congrArg (cAc w₁) e; rw [cAc_a, hcan] at h'; exact h'.symm))
      have s2 := hstrict _ ((hint_w w₂ x).mp h2) (w₂.reverse ++ w₁) fun e =>
        hne ((hcell_eq_iff w₁ w₂).mpr (by
          have := congrArg (cAc w₂) e; rwa [cAc_a, hcan] at this))
      rw [← cAc_i w₁, hcan, cAc_a, hcan, ← cAc_i w₁ (cAc w₁.reverse x), hcan] at s1
      rw [← cAc_i w₂, hcan, cAc_a, hcan, ← cAc_i w₂ (cAc w₂.reverse x), hcan] at s2; linarith
    · intro x hx; refine ⟨1, one_pos, ?_⟩
      let R4 := sqrt phi * (3 * phi + 2)
      have hR4 : 0 < R4 := mul_pos (sqrt_pos.mpr ph_p) (by linarith [ph_p])
      let M : ℝ := 4 * x 0 * cosh 1 * R4; have hfin := cW4_of M
      let fP : R5 → Finset R5 := fun z =>
        if h : ∃ w, z = cAc w (cWt 4) then cellOf (Classical.choose h) else ∅
      refine ((hfin.toFinset.image fP).finite_toSet).subset ?_
      rintro _ ⟨⟨w, rfl⟩, y, ⟨hyH, f, hf, hye⟩, hdy⟩
      have hxy := (hylti hx hyH zero_le_one).mp hdy
      have hy0 : y 0 ≤ 2 * x 0 * cosh 1 := by
        linarith [hh4_zero_le hx hyH, mul_lt_mul_of_pos_left hxy
          (show 0 < 2 * x 0 by linarith [hx.2])]
      have hsf : ∑ u ∈ cellOf w, f u ≤ 1 := by
        have hxx : -1 = ∑ a ∈ cellOf w, ∑ b ∈ cellOf w, f a * f b * mI a b := by
          rw [← mE hyH.1]; (conv_lhs => rw [hye]); rw [mI_sr]
          refine sum_congr rfl fun a _ => ?_
          rw [mI_c, mI_sl, mI_sr, mul_sum]
          exact sum_congr rfl fun b _ => by
            rw [mI_c, mI_sl, mI_c b]; ring
        have hle : ∑ a ∈ cellOf w, ∑ b ∈ cellOf w, f a * f b * mI a b ≤
            -(∑ a ∈ cellOf w, f a) ^ 2 := by
          rw [show -(∑ a ∈ cellOf w, f a) ^ 2 = ∑ a ∈ cellOf w, ∑ b ∈ cellOf w, -(f a * f b) by
            rw [sq, sum_mul, ← Finset.sum_neg_distrib]
            exact sum_congr rfl fun a _ => by rw [mul_sum, Finset.sum_neg_distrib]]
          exact sum_le_sum fun a ha => sum_le_sum fun b hb => by
            nlinarith [mul_nonneg (hf a ha) (hf b hb), h4inl ((hcell_5 w).2.2.1 (mem_coe.mpr ha))
                ((hcell_5 w).2.2.1 (mem_coe.mpr hb))]
        nlinarith [sum_nonneg hf]
      have hyw : -mI y (cAc w (cWt 4)) ≤ R4 := by
        rw [hye, mI_c, mI_sr, sum_congr rfl fun u hu => by
          rw [mI_c, mI_sl, hvw_val w u hu], ← sum_mul]
        dsimp [R4] at hR4 ⊢; nlinarith
      have hw0 : (cAc w (cWt 4)) 0 ≤ M := by
        dsimp [M]; nlinarith [hw4_zero_le hyH w, hyH.2, hR4]
      refine mem_coe.mpr (mem_image.mpr ⟨cAc w (cWt 4), hfin.mem_toFinset.mpr ⟨w, rfl, hw0⟩, ?_⟩)
      have hex : ∃ u, cAc w (cWt 4) = cAc u (cWt 4) := ⟨w, rfl⟩
      dsimp [fP]; rw [dif_pos hex]; exact (hcell_eq_iff _ _).mpr (Classical.choose_spec hex).symm
    · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
      let F := cellOf w₁ ∩ cellOf w₂; let d := cAc w₁ (cWt 4) + (-1 : ℝ) • cAc w₂ (cWt 4)
      have hdd := hw4_diff_pos w₁ w₂ fun e => hne ((hcell_eq_iff w₁ w₂).mpr e)
      have hsq : 0 < sqrt (mI d d) := sqrt_pos.mpr hdd
      have hvh : ∀ w v, v ∈ cellOf w → v ∈ hH (cellOf w) := fun w v hv =>
        ⟨(hcell_5 w).2.2.1 (mem_coe.mpr hv), fun u => if u = v then 1 else 0,
          fun u _ => by dsimp only; split_ifs <;> norm_num, by simp [hv]⟩
      have hdv : ∀ w w' v, v ∈ cellOf w → let dw := cAc w (cWt 4) + (-1 : ℝ) • cAc w' (cWt 4)
          0 ≤ mI dw v ∧ (v ∈ cellOf w ∩ cellOf w' ↔ mI dw v = 0) := by
        intro w w' v hv dw; have hle := ((hhull_w w v).mp (hvh w v hv)).2 w'
        have hex : mI dw v = mI v (cAc w (cWt 4)) -
            mI v (cAc w' (cWt 4)) := by
          dsimp [dw]; rw [mI_al, mI_sl, mI_c _ v, mI_c (cAc w' _) v]; ring
        refine ⟨by linarith, ⟨fun hm => by
            rw [hex, hvw_val w v hv, hvw_val w' v (mem_inter.mp hm).2, sub_self],
          fun h0 => mem_inter.mpr ⟨hv, ?_⟩⟩⟩
        have heq : mI v (cAc w' (cWt 4)) = mI v (cAc w (cWt 4)) := by linarith
        exact hmem_of_eq w' v ((hhull_w w' v).mpr ⟨(hcell_5 w).2.2.1 (mem_coe.mpr hv),
          fun u => heq ▸ ((hhull_w w v).mp (hvh w v hv)).2 u⟩) (heq.trans (hvw_val w v hv))
      have hnd : (-1 : ℝ) • d = cAc w₂ (cWt 4) + (-1 : ℝ) • cAc w₁ (cWt 4) := by
        funext k; simp [d]
      have hsm_d : ∀ (a : ℝ) (z : R5),
          mI (a • z) (a • z) = a ^ 2 * mI z z := fun a z => by
        rw [mI_sl, mI_c z, mI_sl]; ring
      have hnz_d : (1 / sqrt (mI d d)) ≠ 0 := (one_div_pos.mpr hsq).ne'
      refine ⟨F, fun _ => mem_inter, ?_, fun _ => ⟨⟨Finset.inter_subset_left,
          (1 / sqrt (mI d d)) • d,
          by simp only [mI_]; rw [hsm_d]; field_simp [hsq.ne']; rw [sq_sqrt hdd.le],
          fun v hv => by
            simp only [mI_]; rw [mI_sl]; exact mul_nonneg (by positivity) (hdv w₁ w₂ v hv).1,
          fun v hv => by
            simp only [mI_]; rw [mI_sl, mul_eq_zero, iff_false_intro hnz_d, false_or]
            exact (hdv w₁ w₂ v hv).2⟩,
        ⟨Finset.inter_subset_right, (1 / sqrt (mI d d)) • ((-1 : ℝ) • d),
          by
            simp only [mI_]; rw [hsm_d, hsm_d]; field_simp [hsq.ne']; rw [sq_sqrt hdd.le],
          fun v hv => by
            simp only [mI_]; rw [mI_sl, hnd]; exact mul_nonneg (by positivity) (hdv w₂ w₁ v hv).1,
          fun v hv => by
            dsimp only [F]
            simp only [mI_]
            rw [mI_sl, hnd, mul_eq_zero, iff_false_intro hnz_d, false_or, Finset.inter_comm]
            exact (hdv w₂ w₁ v hv).2⟩⟩⟩
      ext x; refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hxH, f, hf, hxe⟩ =>
        ⟨⟨hxH, fun v => if v ∈ F then f v else 0,
          fun v _ => by
            change 0 ≤ if v ∈ F then f v else 0
            by_cases h : v ∈ F
            · rw [if_pos h]; exact hf v h
            · rw [if_neg h],
          by rw [hxe, ← sum_subset (s₁ := F) Finset.inter_subset_left
               fun v _ hv => by simp only [if_neg hv, zero_smul]]
             exact sum_congr rfl fun v hv => by simp only [if_pos hv]⟩,
         ⟨hxH, fun v => if v ∈ F then f v else 0,
          fun v _ => by
            change 0 ≤ if v ∈ F then f v else 0
            by_cases h : v ∈ F
            · rw [if_pos h]; exact hf v h
            · rw [if_neg h],
          by rw [hxe, ← sum_subset (s₁ := F) Finset.inter_subset_right
               fun v _ hv => by simp only [if_neg hv, zero_smul]]
             exact sum_congr rfl fun v hv => by simp only [if_pos hv]⟩⟩⟩
      have hdx0 : mI d x = 0 := by
        have l1 := ((hhull_w w₁ x).mp h1).2 w₂; have l2 := ((hhull_w w₂ x).mp h2).2 w₁
        dsimp [d]; rw [mI_al, mI_sl, mI_c _ x, mI_c (cAc w₂ _) x]; linarith
      rcases h1 with ⟨hxH, f, hf, hxe⟩; rw [hxe, mI_sr] at hdx0
      refine ⟨hxH, f, fun v hv => hf v (Finset.inter_subset_left hv), ?_⟩
      rw [hxe]; symm; refine sum_subset Finset.inter_subset_left fun v hv hvF => ?_
      have h0 : f v * mI d v = 0 := le_antisymm
        (by have hle_s := Finset.single_le_sum (f := fun u => mI d (f u • u))
              (fun u hu => by
                rw [mI_c, mI_sl, mI_c]
                exact mul_nonneg (hf u hu) (hdv w₁ w₂ u hu).1) hv
            rw [mI_c, mI_sl, mI_c] at hle_s
            linarith [hdx0, hle_s])
        (mul_nonneg (hf v hv) (hdv w₁ w₂ v hv).1)
      rw [(mul_eq_zero.mp h0).resolve_right fun e => hvF ((hdv w₁ w₂ v hv).2.mpr e), zero_smul]
  have hvert_orb : ∀ v, v ∈ hV T ↔ ∃ w : List (Fin 5), v = cAc w st :=
    fun v => ⟨fun ⟨_, ⟨w, rfl⟩, hv⟩ => by
        rcases mem_image.mp hv with ⟨p, hp, rfl⟩; rcases mem_image.mp hp with ⟨a, _, rfl⟩
        exact ⟨w ++ p0W a, by simp [p0V, cAc_a]⟩,
      by rintro ⟨w, rfl⟩; exact ⟨cellOf w, ⟨w, rfl⟩, mem_image.mpr
          ⟨p0V 0, mem_image_of_mem _ (mem_univ 0), rfl⟩⟩⟩
  have hunif : UH T := ⟨hconv, fun u hu v hv => by
    obtain ⟨w₁, rfl⟩ := (hvert_orb u).mp hu; obtain ⟨w₂, rfl⟩ := (hvert_orb v).mp hv
    exact ⟨cAc (w₂ ++ w₁.reverse), cAc_h _,
      by simp [cAc_a, cAc_r],
      fun P => ⟨fun ⟨w, hPw⟩ => ⟨cellOf (w₁ ++ (w₂.reverse ++ w)), ⟨_, rfl⟩, by
          subst hPw; ext x; simp [cellOf, cAc_a, hcan, cAc_r]⟩,
        fun ⟨_, ⟨w, rfl⟩, hPe⟩ => ⟨(w₂ ++ w₁.reverse) ++ w, by
          ext x; rw [← mem_coe, ← hPe]; simp [cellOf, cAc_a]⟩⟩⟩⟩
  have hvf_0 : VF {u | D6 u} T st := by
    have hsh_val : sinh sS = 2 * phi * sqrt phi := by
      have hcr := cosh_sq_sub_sinh_sq sS; rw [ch_sS] at hcr
      have hsq : (2 * phi * sqrt phi) ^ 2 = sinh sS ^ 2 := by
        rw [mul_pow, sq_sqrt ph_p.le]; dsimp [phi]; nlinarith [sq_s5]
      nlinarith [sinh_pos_iff.mpr sS_p, mul_pos ph_p (sqrt_pos.mpr ph_p)]
    let ur : Fin 5 → R4 := fun i k => cRt i k.succ
    obtain ⟨hfix0, hp1_lift, hact_lift, htrans_2I⟩ := c35_l0; refine ⟨st1, sS, sS_p, sF_on, ?_⟩
    ext y; constructor
    · rintro ⟨_, ⟨w, rfl⟩, hedge⟩
      obtain ⟨h, hh0, hwh⟩ := (cW4_ob w).2 (by
        rcases mem_image.mp hedge.1 with ⟨p, hp, he⟩; rcases mem_image.mp hp with ⟨a, _, rfl⟩
        calc mI st (cAc w (cWt 4))
            = mI (cAc w (p0V a)) (cAc w (cWt 4)) := by rw [he]
          _ = mI (cAc (p0W a) st)
                (cAc (p0W a) (cWt 4)) := by
              rw [cAc_i, hw4_inv a]; rfl
          _ = mI st (cWt 4) := cAc_i _ _ _)
      rw [(hcell_eq_iff w h).mpr hwh] at hedge; rcases mem_image.mp hedge.2.1 with ⟨p, hp, rfl⟩
      rcases mem_image.mp hp with ⟨a, _, rfl⟩
      obtain ⟨ha, hha0, hpa⟩ : ∃ ha : List (Fin 5), (∀ i ∈ ha, i ≠ 0) ∧
          p0V a = cAc ha (p0V 1) := by
        fin_cases a
        · exact (hedge.2.2.1 (hfix0 h hh0).symm).elim
        · exact ⟨[], by simp, rfl⟩
        · exact ⟨[1], by simp, rfl⟩
        · exact ⟨[2, 1], by simp, rfl⟩
        · exact ⟨[3, 2, 1], by simp, rfl⟩
      rw [hpa, ← cAc_a, hp1_lift]
      obtain ⟨u', hu', he⟩ := hact_lift (h ++ ha)
        (fun i hi => (List.mem_append.mp hi).elim (hh0 i) (hha0 i))
        (fun k => -qU k) (Or.inl (d24_n d24_1))
      exact ⟨u', hu', he.symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h, hh0, he⟩ := htrans_2I u hu
      exact ⟨cellOf h, ⟨h, rfl⟩, (fc_ei (hcell_5 h)
        (mem_image.mpr ⟨p0V 0, mem_image_of_mem _ (mem_univ 0), hfix0 h hh0⟩)
        (by simp only [sL_]; rw [he]; exact mem_image.mpr ⟨p0V 1, mem_image_of_mem _ (mem_univ 1),
          rfl⟩)).mpr
        fun e => by have := congrFun e 0; simp [sphereLift, st, st1, ch_sS] at this
                    linarith [s5_bd.1]⟩
  refine ⟨T, hunif, by rintro _ ⟨w, rfl⟩; simpa only [sS] using hcell_5 w, fun v hv => ?_⟩
  obtain ⟨w, rfl⟩ := (hvert_orb v).mp hv; obtain ⟨e0, R, hR, hfe0, hlink0⟩ := hvf_0
  have hlw : ∀ u, cAc w (sL st e0 R u) =
      sL (cAc w st) (fun i => cAc w (e0 i)) R u := fun u => by
    have hsm : ∀ (a : ℝ) (z : R5), cAc w (a • z) = a • cAc w z := fun a z => by
      simpa using cAc_l w a 0 z 0
    have hsp : sL st e0 R u =
        cosh R • st + sinh R • ∑ i : Fin 4, u i • e0 i := by
      funext k; simp [Fin.sum_univ_four, sphereLift]; ring
    rw [hsp, cAc_l, cAc_s]; funext k
    simp only [Fin.sum_univ_four, sphereLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hew : ∀ (v' : List (Fin 5)) (Q : Finset R5) x y, pE Q x y →
      pE (Q.image (cAc v')) (cAc v' x) (cAc v' y) :=
    fun v' Q x y ⟨hx, hy, hxy, n, hnn, hpos, hz⟩ =>
      ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy,
       fun e => hxy (hact_inj v' e), cAc v' n, by simp only [mI_]; rwa [cAc_i],
       fun z hz' => by
         rcases mem_image.mp hz' with ⟨p, hp, rfl⟩; simp only [mI_]; rw [cAc_i]; exact hpos p hp,
       fun z hz' => by rcases mem_image.mp hz' with ⟨p, hp, rfl⟩
                       simp only [mI_]; rw [cAc_i, (hact_inj v').eq_iff, (hact_inj v').eq_iff]
                       exact hz p hp⟩
  refine ⟨fun i => cAc w (e0 i), R, hR,
    ⟨(cAc_h w).1 _ hfe0.1, fun i => by simp only [mI_]; rw [cAc_i]; exact hfe0.2.1 i,
     fun i => by simp only [mI_]; rw [cAc_i]; exact hfe0.2.2.1 i,
     fun i j hij => by simp only [mI_]; rw [cAc_i]; exact hfe0.2.2.2 i j hij⟩, ?_⟩
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w', rfl⟩, he⟩
    have he' := hew w.reverse _ _ _ he; rw [cAc_r] at he'
    obtain ⟨u, hu, heu⟩ : ∃ u, D6 u ∧ sL st e0 R u = cAc w.reverse y :=
      (Set.ext_iff.mp hlink0 _).mp ⟨cellOf (w.reverse ++ w'), ⟨_, rfl⟩, by
        convert he' using 1; ext z; simp [cellOf, cAc_a]⟩
    exact ⟨u, hu, by simp only [sL_]; rw [← hlw, heu, hcan]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨w', rfl⟩, he⟩ : ∃ P ∈ T, pE P st (sL st e0 R u) :=
      (Set.ext_iff.mp hlink0 _).mpr ⟨u, hu, rfl⟩
    exact ⟨cellOf (w ++ w'), ⟨_, rfl⟩, by
      simp only [sL_]; rw [← hlw]; convert hew w _ _ _ he using 1; ext z; simp [cellOf, cAc_a]⟩
private lemma fc_ha {T : Set (Finset R5)}
    (hT : CH T)
    (hcells : ∀ P ∈ T, ∃ s, F5 s P)
    (hvf : ∀ v ∈ hV T, VF {u | D6 u} T v) :
    (∀ v ∈ hV T, ∀ (e : Fin 4 → R5) (R : ℝ), 0 < R → OTF v e →
      {y | ∃ P ∈ T, pE P v y} = sL v e R '' {u | D6 u} →
      R = sS ∧ ∀ P ∈ T, v ∈ P → F5 sS P) ∧
    (∀ v ∈ hV T, ∀ (e : Fin 4 → R5), OTF v e → {y | ∃ P ∈ T, pE P v y} = sL v e sS '' {u | D6 u} →
      ∀ u₁ u₂, D6 u₁ → D6 u₂ → ((∃ P ∈ T, pE P (sL v e sS u₁) (sL v e sS u₂)) ↔
          eD u₁ u₂ = phi / 2)) := by
  classical
  let adj : R5 → R5 → Prop := fun x y => ∃ P ∈ T, pE P x y
  have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨P, hP, hx, hy, hxy, n, hnn, hpos, hz⟩ =>
    ⟨P, hP, hy, hx, hxy.symm, n, hnn, hpos, fun w hw => or_comm.trans (hz w hw)⟩
  have hadj_vert : ∀ x y, adj x y → y ∈ hV T := fun _ _ ⟨P, hP, _, hy, _⟩ => ⟨P, hP, hy⟩
  have hR_eq : ∀ v ∈ hV T, ∀ (e : Fin 4 → R5) (R : ℝ), 0 < R → OTF v e →
      {y | adj v y} = sL v e R '' {u | D6 u} →
      R = sS ∧ ∀ P ∈ T, v ∈ P → F5 sS P := by
    intro v hv e R hR hfe hlink
    have hP_eq : ∀ P ∈ T, v ∈ P → F5 R P ∧ R = sS := by
      intro P hPT hvP; obtain ⟨s, h5⟩ := hcells P hPT
      have hcard : (P.erase v).card = 4 := by rw [card_erase_of_mem hvP, h5.2.1]
      obtain ⟨y₁, hy₁e⟩ := card_pos.mp (by omega : 0 < (P.erase v).card)
      obtain ⟨y₂, hy₂e⟩ := card_pos.mp
        (by rw [card_erase_of_mem hy₁e, hcard]; omega : 0 < ((P.erase v).erase y₁).card)
      have m1 := mem_of_mem_erase hy₁e; have m2 := mem_of_mem_erase (mem_of_mem_erase hy₂e)
      have n1 : y₁ ≠ v := (mem_erase.mp hy₁e).1
      have n2 : y₂ ≠ v := (mem_erase.mp (mem_of_mem_erase hy₂e)).1
      have n12 : y₂ ≠ y₁ := (mem_erase.mp hy₂e).1
      obtain ⟨u₁, hu₁, rfl⟩ : ∃ u, D6 u ∧ sL v e R u = y₁ :=
        (Set.ext_iff.mp hlink _).mp ⟨P, hPT, (fc_ei h5 hvP m1).mpr n1.symm⟩
      obtain ⟨u₂, hu₂, rfl⟩ : ∃ u, D6 u ∧ sL v e R u = y₂ :=
        (Set.ext_iff.mp hlink _).mp ⟨P, hPT, (fc_ei h5 hvP m2).mpr n2.symm⟩
      have hsR : s = R := by
        have hi := spbai hfe R u₁
        have hcr := (hyeqi hfe.1 (h5.2.2.1 m1) h5.1.le).mp (h5.2.2.2 v hvP _ m1 n1.symm)
        exact cosh_strictMonoOn.injOn (Set.mem_Ici.mpr h5.1.le)
          (Set.mem_Ici.mpr hR.le) (by linarith)
      subst s
      have hd12 := (hyeqi (h5.2.2.1 m1) (h5.2.2.1 m2) hR.le).mp (h5.2.2.2 _ m1 _ m2 n12.symm)
      rw [sL_in hfe R R u₁ u₂] at hd12; have hcr := cosh_sq_sub_sinh_sq R
      have hc1 : 1 < cosh R := one_lt_cosh.mpr hR.ne'
      have hdu : eD u₁ u₂ = cosh R / (cosh R + 1) := by
        have : (cosh R - 1) * ((cosh R + 1) * (1 - eD u₁ u₂) - 1) = 0 := by
          have hsh2 : sinh R * sinh R = cosh R * cosh R - 1 := by
            simp only [← sq]; linarith [hcr]
          have h1 : (cosh R - 1) * ((cosh R + 1) * (1 - eD u₁ u₂) - 1) =
              (cosh R * cosh R - (cosh R * cosh R - 1) * eD u₁ u₂) -
              cosh R := by ring
          rw [h1, ← hsh2]; linarith [hd12]
        have h1 := (mul_eq_zero.mp this).resolve_left (by linarith)
        field_simp [show cosh R + 1 ≠ 0 by linarith]; linarith
      have heq_phi := sidog hu₁ hu₂ (fun e => n12 (e ▸ rfl))
        (by rw [hdu, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith)
      rw [heq_phi] at hdu
      have hRs : R = sS := cosh_strictMonoOn.injOn hR.le sS_p.le (by
        rw [ch_sS]; have := (div_eq_iff (show cosh R + 1 ≠ 0 by linarith)).mp hdu.symm
        dsimp [phi] at this; nlinarith [sq_s5])
      exact ⟨h5, hRs⟩
    rcases hv with ⟨P₀, hP₀, hv₀⟩
    exact ⟨(hP_eq P₀ hP₀ hv₀).2, fun P hP hv' => (hP_eq P hP hv').2 ▸ (hP_eq P hP hv').1⟩
  have hadj_link : ∀ v ∈ hV T, ∀ (e : Fin 4 → R5), OTF v e →
      {y | adj v y} = sL v e sS '' {u | D6 u} →
      ∀ u₁ u₂, D6 u₁ → D6 u₂ → (adj (sL v e sS u₁) (sL v e sS u₂) ↔ eD u₁ u₂ = phi / 2) := by
    intro v hv e hfe hlink u₁ u₂ hu₁ hu₂; have hsh : 0 < sinh sS := sinh_pos_iff.mpr sS_p
    have hrat : cosh sS ^ 2 - sinh sS ^ 2 * (phi / 2) = cosh sS := by
      have := cosh_sq_sub_sinh_sq sS; rw [ch_sS] at this ⊢; dsimp [phi]; nlinarith [sq_s5]
    refine ⟨fun ⟨P, hPT, he⟩ => ?_, fun hd => ?_⟩
    · have hy1 : sL v e sS u₁ ∈ hV T := ⟨P, hPT, he.1⟩
      obtain ⟨e1, R1, hR1, hfe1, hl1⟩ := hvf _ hy1
      have h5 := (hR_eq _ hy1 e1 R1 hR1 hfe1 hl1).2 P hPT he.1
      have hd12 := (hyeqi (h5.2.2.1 he.1) (h5.2.2.1 he.2.1) sS_p.le).mp
        (h5.2.2.2 _ he.1 _ he.2.1 he.2.2.1)
      rw [sL_in hfe sS sS u₁ u₂] at hd12
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show sinh sS ^ 2 *
        (eD u₁ u₂ - phi / 2) = 0 by linarith)).resolve_left (pow_ne_zero 2 hsh.ne'))
    · set x := sL v e sS u₁
      have hx_adj : adj v x := by change x ∈ {y | adj v y}; rw [hlink]; exact ⟨u₁, hu₁, rfl⟩
      have hxV : x ∈ hV T := hadj_vert v x hx_adj; obtain ⟨ex, Rx, hRx, hfex, hlx⟩ := hvf x hxV
      obtain ⟨rfl, hPx⟩ := hR_eq x hxV ex Rx hRx hfex hlx
      obtain ⟨w₀, hw₀, hw₀v⟩ : ∃ w₀, D6 w₀ ∧ sL x ex sS w₀ = v :=
        (Set.ext_iff.mp hlx _).mp (hadj_symm v x hx_adj)
      let Iw0 := f2I.filter fun w => eD w₀ w = phi / 2
      let Iu1 := f2I.filter fun u => eD u₁ u = phi / 2
      have hall_w0 : ∀ w ∈ Iw0, adj v (sL x ex sS w) := by
        intro w hw; rcases mem_filter.mp hw with ⟨hw2, hdw⟩; have hw6 := (m_f2I w).mp hw2
        let nm := sqrt (2 + phi); have hnm : 0 < nm := sqrt_pos.mpr (by linarith [ph_p])
        let m : R4 := fun k => (w₀ k + w k) / nm
        have hmu : eD m m = 1 := by
          rw [show eD m m = (eD w₀ w₀ + 2 * eD w₀ w + eD w w) / nm ^ 2 by
            dsimp [m, eD, euclidDot]; rw [sq, ← div_div]; ring1, d6_u hw₀, d6_u hw6, hdw,
            sq_sqrt (by linarith [ph_p])]
          field_simp [show (2 + phi) ≠ 0 by linarith [ph_p]]; ring
        rcases hx_adj with ⟨Px, hPxT, hPx_e⟩
        obtain ⟨t, ht, Q, hQT, hxQ, hγQ⟩ := hc_ri hT hPxT hPx_e.2.1 hfex hmu
        have hQ5 := hPx Q hQT hxQ; rcases hγQ with ⟨_, f, hf, hγf⟩
        choose ay hay using fun y (hy : y ∈ Q.erase x) =>
          ((Set.ext_iff.mp hlx _).mp ⟨Q, hQT, (fc_ei hQ5 hxQ
            (mem_of_mem_erase hy)).mpr (mem_erase.mp hy).1.symm⟩ :
            ∃ a, D6 a ∧ sL x ex sS a = y)
        set c := sinh t / nm; have hc_pos : 0 < c := div_pos (sinh_pos_iff.mpr ht) hnm
        let g : {y // y ∈ Q.erase x} → ℝ := fun y => f y.1 * sinh sS
        have hg0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (hf y.1 (mem_of_mem_erase y.2)) hsh.le
        have hex_l : ∀ (k : Fin 4) (r : ℝ) (a : R4), mI (ex k) (sL x ex r a) = sinh r * a k :=
          fun k r a => spfri hfex r a k
        have hb' : ∀ k : Fin 4, ∑ y : {y // y ∈ Q.erase x}, g y * ay y.1 y.2 k =
            c * (w₀ k + w k) := fun k => by
          have : c * (w₀ k + w k) = sinh t * m k := by dsimp [c, m]; ring
          rw [this, ← hex_l k t m, hγf, ← Finset.add_sum_erase _ _ hxQ, mI_c,
            mI_al, mI_sl, mE (hfex.2.1 k), mul_zero,
            zero_add, mI_c, mI_sr, ← Finset.sum_attach (Q.erase x)]
          exact sum_congr rfl fun y _ => by
            have hmy : mI (ex k) y.1 = sinh sS * ay y.1 y.2 k := by
              conv_lhs => rw [← (hay y.1 y.2).2]
              exact hex_l k sS (ay y.1 y.2)
            rw [mI_c, mI_sl, mI_c, hmy]; dsimp [g]; ring
        have hbb : (phi / 2) * (∑ y, g y) ^ 2 ≤ c ^ 2 * (2 + phi) := by
          have hpair : ∀ y₁ y₂ : {y // y ∈ Q.erase x},
              phi / 2 ≤ eD (ay y₁.1 y₁.2) (ay y₂.1 y₂.2) := fun y₁ y₂ => by
            by_cases he : y₁ = y₂
            · subst he; rw [d6_u (hay y₁.1 y₁.2).1]; dsimp [phi]; linarith [s5_bd.2]
            · have hd' := (hyeqi (hQ5.2.2.1 (mem_of_mem_erase y₁.2))
                (hQ5.2.2.1 (mem_of_mem_erase y₂.2)) sS_p.le).mp
                (hQ5.2.2.2 _ (mem_of_mem_erase y₁.2) _ (mem_of_mem_erase y₂.2)
                  fun e => he (Subtype.ext e))
              rw [← (hay y₁.1 y₁.2).2, ← (hay y₂.1 y₂.2).2, sL_in hfex sS sS] at hd'
              linarith [(mul_eq_zero.mp (show sinh sS ^ 2 *
                (euclidDot (ay y₁.1 y₁.2) (ay y₂.1 y₂.2) - phi / 2) = 0 by linarith)).resolve_left
                (pow_ne_zero 2 hsh.ne')]
          have heq_b : ∑ y₁, ∑ y₂, g y₁ * g y₂ * eD (ay y₁.1 y₁.2) (ay y₂.1 y₂.2) =
              c ^ 2 * (2 + phi) := by
            trans ∑ k : Fin 4, (∑ y, g y * ay y.1 y.2 k) ^ 2
            · simp only [Fin.sum_univ_four, sq, sum_mul, mul_sum, ← sum_add_distrib]
              refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
              dsimp [eD, euclidDot]; ring
            · simp_rw [hb']
              rw [show ∑ k : Fin 4, (c * (w₀ k + w k)) ^ 2 =
                c ^ 2 * (eD w₀ w₀ + 2 * eD w₀ w + eD w w) by
                simp [Fin.sum_univ_four, euclidDot]; ring,
                d6_u hw₀, d6_u hw6, hdw]; ring
          rw [← heq_b, sq, sum_mul, mul_sum]; refine sum_le_sum fun y₁ _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_le_sum fun y₂ _ => by nlinarith [mul_nonneg (hg0 y₁) (hg0 y₂), hpair y₁ y₂]
        have hmem_of : ∀ z, D6 z →
            eD z (fun k => w₀ k + w k) = 1 + phi / 2 → sL x ex sS z ∈ Q := by
          intro z hz hdz; by_contra hzQ
          have hdz_le : c * (1 + phi / 2) ≤ (phi / 2) * ∑ y, g y := by
            rw [show c * (1 + phi / 2) = ∑ y : {y // y ∈ Q.erase x}, g y * euclidDot z
              (ay y.1 y.2) by
              rw [← hdz]; dsimp only [eD, euclidDot]
              rw [show c * (z 0 * (w₀ 0 + w 0) + z 1 * (w₀ 1 + w 1) +
                  z 2 * (w₀ 2 + w 2) + z 3 * (w₀ 3 + w 3)) =
                z 0 * (c * (w₀ 0 + w 0)) + z 1 * (c * (w₀ 1 + w 1)) +
                z 2 * (c * (w₀ 2 + w 2)) + z 3 * (c * (w₀ 3 + w 3)) by ring,
                ← hb' 0, ← hb' 1, ← hb' 2, ← hb' 3]
              simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring,
              mul_sum]
            refine sum_le_sum fun y _ => ?_
            have hle_d : eD z (ay y.1 y.2) ≤ phi / 2 :=
              d6_le hz (hay y.1 y.2).1 fun e =>
                hzQ (by dsimp only [sL]; rw [e, (hay y.1 y.2).2]; exact mem_of_mem_erase y.2)
            nlinarith [hg0 y, hle_d]
          have h1 : (c * (1 + phi / 2)) ^ 2 ≤ c ^ 2 * ((phi / 2) * (2 + phi)) := by
            nlinarith [ph_p, mul_pos hc_pos (show 0 < 1 + phi / 2 by linarith [ph_p])]
          have : (1 + phi / 2) ^ 2 > (phi / 2) * (2 + phi) := by
            dsimp [phi]; nlinarith [sq_s5, s5_bd.2]
          nlinarith [sq_pos_of_pos hc_pos]
        exact ⟨Q, hQT, (fc_ei hQ5
          (hw₀v ▸ hmem_of w₀ hw₀ (by
            rw [show eD w₀ (fun k => w₀ k + w k) = eD w₀ w₀ + eD w₀ w by
              dsimp [eD, euclidDot]; ring, d6_u hw₀, hdw]))
          (hmem_of w hw6 (by
            rw [show eD w (fun k => w₀ k + w k) = eD w₀ w + eD w w by
              dsimp [eD, euclidDot]; ring, d6_u hw6, hdw]; ring))).mpr fun e => by
            rw [sL_inj hfex sS_p (hw₀v.trans e), d6_u hw6] at hdw
            dsimp [phi] at hdw; linarith [s5_bd.2]⟩
      have hmap_u : ∀ w ∈ Iw0, ∃ u ∈ Iu1, sL v e sS u = sL x ex sS w := by
        intro w hw
        obtain ⟨u, hu, he⟩ : ∃ u, D6 u ∧ sL v e sS u = sL x ex sS w :=
          (Set.ext_iff.mp hlink _).mp (hall_w0 w hw)
        refine ⟨u, mem_filter.mpr ⟨(m_f2I u).mpr hu, ?_⟩, he⟩
        have hl := sL_in hfe sS sS u₁ u; rw [he] at hl; have hr := spbai hfex sS w
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show sinh sS ^ 2 *
          (eD u₁ u - phi / 2) = 0 by linarith)).resolve_left (pow_ne_zero 2 hsh.ne'))
      choose fu hfu using hmap_u
      have himg : (Iw0.attach.image fun w => fu w.1 w.2) = Iu1 := eq_of_subset_of_card_le
          (fun u hu => by rcases mem_image.mp hu with ⟨w, _, rfl⟩; exact (hfu w.1 w.2).1)
          (by rw [(ico_f hu₁).1, card_image_of_injective _ fun w₁ w₂ h =>
            Subtype.ext (sL_inj hfex sS_p
              (((hfu w₁.1 w₁.2).2.symm.trans (by rw [h])).trans (hfu w₂.1 w₂.2).2)),
            Finset.card_attach, (ico_f hw₀).1])
      have : u₂ ∈ Iw0.attach.image fun w => fu w.1 w.2 :=
        himg ▸ mem_filter.mpr ⟨(m_f2I u₂).mpr hu₂, hd⟩
      rcases mem_image.mp this with ⟨w, _, rfl⟩
      rw [(hfu w.1 w.2).2]; change _ ∈ {y | adj x y}; rw [hlx]
      exact ⟨w.1, (m_f2I w.1).mp (mem_filter.mp w.2).1, rfl⟩
  exact ⟨hR_eq, hadj_link⟩

/-- Complete classification of `k`-fold 24-cell partial diminishings `k-pd{3,3,3,5}` of any
order-5 regular 5-cell honeycomb `T` in `H4` (`0 <= k <= 6`): such a diminishing exists if
and only if `k = 0` or `k = 6`, refuting all five intermediate conjectures `k = 1, 2, 3, 4, 5`
(W. Krieger, 2013; R. Klitzing). -/
theorem partial_diminishing_3335_iff (T : Set (Finset (Fin 5 → ℝ)))
    (hT : IsConvexHoneycomb T)
    (hcells : ∀ P ∈ T, ∃ s, IsRegularFiveCell s P)
    (hvf : ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSixHundredCellDir u} T v)
    (k : ℕ) (hk : k ≤ 6) :
    (∃ S : Set (Fin 5 → ℝ), IsPartialDiminishing3335 T k S) ↔ k = 0 ∨ k = 6 := by
  classical
  let adj : R5 → R5 → Prop := fun x y => ∃ P ∈ T, pE P x y
  have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨P, hP, hx, hy, hxy, n, hnn, hpos, hz⟩ =>
    ⟨P, hP, hy, hx, hxy.symm, n, hnn, hpos, fun w hw => or_comm.trans (hz w hw)⟩
  have hadj_vert : ∀ x y, adj x y → y ∈ hV T := fun _ _ ⟨P, hP, _, hy, _⟩ => ⟨P, hP, hy⟩
  obtain ⟨hR_eq, hadj_link⟩ := fc_ha hT hcells hvf
  have hcompl : ∀ m, 1 ≤ m → m ≤ 5 → ∀ S, IsPartialDiminishing3335 T m S →
      IsPartialDiminishing3335 T (6 - m) (hV T \ S) := by
    intro m hm1 hm5 S ⟨_, hout, hin⟩
    have hmc : ∀ v (e : Fin 4 → R5) R, {y | adj v y} = sL v e R '' {u | D6 u} →
        {u | D6 u ∧ sL v e R u ∈ hV T \ S} =
        {u | D6 u ∧ u ∉ {w | D6 w ∧ sL v e R w ∈ S}} := by
      intro v e R hl; ext u; simp only [Set.mem_ofPred, Set.mem_sdiff]
      exact ⟨fun ⟨hu, _, hn⟩ => ⟨hu, fun ⟨_, hs⟩ => hn hs⟩, fun ⟨hu, hn⟩ =>
        ⟨hu, ⟨hadj_vert v _ (by change _ ∈ {y | adj v y}; rw [hl]; exact ⟨u, hu, rfl⟩),
          fun hs => hn ⟨hu, hs⟩⟩⟩⟩
    refine ⟨fun _ h => h.1, fun v hv hnv => ?_, fun v ⟨hv, hnv⟩ => ?_⟩
    · obtain ⟨e, R, hR, hfe, hl, hU⟩ := hin v (not_not.mp fun h => hnv ⟨hv, h⟩)
      exact ⟨e, R, hR, hfe, hl, by rw [hmc v e R hl, show 6 - m = 5 - (m - 1) by omega]
                                   exact isco hU⟩
    · obtain ⟨e, R, hR, hfe, hl, hU⟩ := hout v hv hnv
      exact ⟨e, R, hR, hfe, hl, by rw [hmc v e R hl, show 6 - m - 1 = 5 - m by omega]
                                   exact isco hU⟩
  have hS_ne : ∀ m ≥ 1, ∀ S, IsPartialDiminishing3335 T m S → S.Nonempty := by
    intro m hm S ⟨_, hout, _⟩; by_contra hSe
    replace hSe := Set.not_nonempty_iff_eq_empty.mp hSe; subst hSe
    obtain ⟨P, hP⟩ := hT.1; obtain ⟨_, h5⟩ := hcells P hP
    obtain ⟨v, hv⟩ := card_pos.mp (by linarith [h5.2.1] : 0 < P.card)
    obtain ⟨e, R, _, _, _, ⟨C, hC, _, hCe⟩⟩ := hout v ⟨P, hP, hv⟩ (Set.notMem_empty v)
    obtain ⟨a, b, hab⟩ := (i24_e (C ⟨0, hm⟩)).mp (hC ⟨0, hm⟩)
    have hm1 : qM (qM (g5P a) qU) (g5P b) ∈ C ⟨0, hm⟩ := by
      rw [hab]; exact ⟨qU, d24_1, rfl⟩
    have : qM (qM (g5P a) qU) (g5P b) ∈
        {u | D6 u ∧ sL v e R u ∈ (∅ : Set _)} := by
      rw [hCe]; exact Set.mem_iUnion.mpr ⟨⟨0, hm⟩, hm1⟩
    exact this.2
  have hnot_23 : ∀ m, m = 2 ∨ m = 3 → ¬ ∃ S, IsPartialDiminishing3335 T m S := by
    rintro m hm ⟨S, hpd⟩
    obtain ⟨s, hsS⟩ := hS_ne m (by rcases hm with rfl | rfl <;> omega) S hpd
    have hsV : s ∈ hV T := hpd.1 hsS; obtain ⟨es, Rs, hRs, hfes, hls, hUs⟩ := hpd.2.2 s hsS
    obtain ⟨rfl, _⟩ := hR_eq s hsV es Rs hRs hfes hls
    obtain ⟨u, w, hu6, hw6, huU, hwU, hduw, hru_in, hrw_out⟩ :=
      ex_ae (by rcases hm with rfl | rfl <;> simp) hUs
    let x := sL s es sS u; let y := sL s es sS w
    have hax : adj s x := by change x ∈ {z | adj s z}; rw [hls]; exact ⟨u, hu6, rfl⟩
    have hay : adj s y := by change y ∈ {z | adj s z}; rw [hls]; exact ⟨w, hw6, rfl⟩
    have hxy : adj x y := (hadj_link s hsV es hfes hls u w hu6 hw6).mpr hduw
    have hcard_l : ∀ (a b c : R5) (ha : a ∈ hV T) (ea : Fin 4 → R5) (hfea : OTF a ea)
        (hla : {z | adj a z} = sL a ea sS '' {p | D6 p})
        (ub uc : R4), D6 ub → D6 uc →
        sL a ea sS ub = b → sL a ea sS uc = c →
        Set.ncard {z | adj a z ∧ adj b z ∧ adj c z ∧ z ∈ S} =
          (f2I.filter fun p => eD ub p = phi / 2 ∧ eD uc p = phi / 2 ∧
            p ∈ {p | D6 p ∧ sL a ea sS p ∈ S}).card := by
      intro a b c ha ea hfea hla ub uc hb6 hc6 eb ec
      let Fa := f2I.filter fun p => eD ub p = phi / 2 ∧ eD uc p = phi / 2 ∧
        p ∈ {p | D6 p ∧ sL a ea sS p ∈ S}
      have heq : {z | adj a z ∧ adj b z ∧ adj c z ∧ z ∈ S} =
          (↑(Fa.image (sL a ea sS)) : Set _) := by
        ext z; simp only [Fa, coe_image, Set.mem_image, mem_coe, mem_filter, m_f2I, Set.mem_ofPred]
        refine ⟨fun ⟨haz, hbz, hcz, hzS⟩ => ?_, ?_⟩
        · obtain ⟨p, hp6, rfl⟩ : ∃ p, D6 p ∧ sL a ea sS p = z := (Set.ext_iff.mp hla _).mp haz
          exact ⟨p, ⟨hp6, (hadj_link a ha ea hfea hla ub p hb6 hp6).mp (eb.symm ▸ hbz),
            (hadj_link a ha ea hfea hla uc p hc6 hp6).mp (ec.symm ▸ hcz), hp6, hzS⟩, rfl⟩
        · rintro ⟨p, ⟨hp6, d1, d2, _, hpS⟩, rfl⟩
          exact ⟨by change _ ∈ {q | adj a q}; rw [hla]; exact ⟨p, hp6, rfl⟩,
            by rw [← eb]; exact (hadj_link a ha ea hfea hla ub p hb6 hp6).mpr d1,
            by rw [← ec]; exact (hadj_link a ha ea hfea hla uc p hc6 hp6).mpr d2, hpS⟩
      rw [heq, Set.ncard_coe_finset, card_image_of_injective _ (sL_inj hfea sS_p)]
    have hanti : ∀ (a b q r : R5) (ha : a ∈ hV T) (ea : Fin 4 → R5) (hfea : OTF a ea)
        (hla : {z | adj a z} = sL a ea sS '' {p | D6 p})
        (ub uq : R4), D6 ub → D6 uq →
        sL a ea sS ub = b → sL a ea sS uq = q → eD ub uq = phi / 2 →
        (r = sL a ea sS (pSt uq ub) ↔ adj a r ∧ adj b r ∧ q ≠ r ∧ ¬ adj q r ∧
          ¬ ∃ z, adj a z ∧ adj b z ∧ adj q z ∧ adj r z) := by
      intro a b q r ha ea hfea hla ub uq hb6 hq6 eb eq dbq; have hal := hadj_link a ha ea hfea hla
      have dqb : eD uq ub = phi / 2 := by rwa [eD_c]
      have hpr := pSt_6 hq6 hb6 dqb; have hpd := pSt_d (d6_u hq6) (d6_u hb6) dqb
      refine ⟨fun hr => ?_, fun ⟨har, hbr, hqr, hnqr, hno⟩ => ?_⟩
      · subst hr
        have hc := ((ico_f hb6).2.2.1 uq (pSt uq ub) hq6 hpr dbq hpd.1).2.mp hpd.2.1
        exact ⟨by change _ ∈ {z | adj a z}; rw [hla]; exact ⟨_, hpr, rfl⟩,
          eb ▸ (hal _ _ hb6 hpr).mpr hpd.1,
          fun e => hc.1 (sL_inj hfea sS_p (eq.trans e)),
          fun h => hc.2.1 ((hal _ _ hq6 hpr).mp (eq.symm ▸ h)),
          fun ⟨z, haz, hbz, hqz, hrz⟩ => by
            obtain ⟨uz, huz, rfl⟩ : ∃ p, D6 p ∧ sL a ea sS p = z := (Set.ext_iff.mp hla _).mp haz
            exact hc.2.2 ⟨uz, huz, (hal _ _ hb6 huz).mp (eb.symm ▸ hbz),
              (hal _ _ hq6 huz).mp (eq.symm ▸ hqz), (hal _ _ hpr huz).mp hrz⟩⟩
      · obtain ⟨ur, hur, rfl⟩ : ∃ p, D6 p ∧ sL a ea sS p = r := (Set.ext_iff.mp hla _).mp har
        have ic := (ico_f hb6).2.2.1 uq ur hq6 hur dbq ((hal _ _ hb6 hur).mp (eb.symm ▸ hbr))
        exact congrArg (sL a ea sS) (ic.1.mpr (ic.2.mpr
          ⟨fun e => hqr (eq ▸ e ▸ rfl), fun d => hnqr (eq ▸ (hal _ _ hq6 hur).mpr d),
           fun ⟨uz, huz, dbz, dqz, drz⟩ => hno ⟨sL a ea sS uz,
             by change _ ∈ {z | adj a z}; rw [hla]; exact ⟨uz, huz, rfl⟩,
             eb ▸ (hal _ _ hb6 huz).mpr dbz, eq ▸ (hal _ _ hq6 huz).mpr dqz,
             (hal _ _ hur huz).mpr drz⟩⟩))
    have hNs : Set.ncard {z | adj s z ∧ adj x z ∧ adj y z ∧ z ∈ S} = m := by
      have hap_s := (anpau hUs hu6 hw6 hduw hwU).1 huU
      rw [hcard_l s x y hsV es hfes hls u w hu6 hw6 rfl rfl,
        hap_s, if_pos hru_in, if_neg hrw_out]; omega
    have hxV := hadj_vert s x hax; have hyV := hadj_vert s y hay
    obtain ⟨ex, Rx, hRx, hfex, hlx, hUx⟩ := hpd.2.1 x hxV (fun h => huU ⟨hu6, h⟩)
    obtain ⟨rfl, _⟩ := hR_eq x hxV ex Rx hRx hfex hlx
    obtain ⟨ey, Ry, hRy, hfey, hly, hUy⟩ := hpd.2.1 y hyV (fun h => hwU ⟨hw6, h⟩)
    obtain ⟨rfl, _⟩ := hR_eq y hyV ey Ry hRy hfey hly
    obtain ⟨us_x, hus_x, eus_x⟩ : ∃ p, D6 p ∧ sL x ex sS p = s :=
      (Set.ext_iff.mp hlx _).mp (hadj_symm s x hax)
    obtain ⟨uy_x, huy_x, euy_x⟩ : ∃ p, D6 p ∧ sL x ex sS p = y := (Set.ext_iff.mp hlx _).mp hxy
    obtain ⟨us_y, hus_y, eus_y⟩ : ∃ p, D6 p ∧ sL y ey sS p = s :=
      (Set.ext_iff.mp hly _).mp (hadj_symm s y hay)
    obtain ⟨ux_y, hux_y, eux_y⟩ : ∃ p, D6 p ∧ sL y ey sS p = x :=
      (Set.ext_iff.mp hly _).mp (hadj_symm x y hxy)
    have dx := (hadj_link x hxV ex hfex hlx us_x uy_x hus_x huy_x).mp
      (eus_x.symm ▸ euy_x.symm ▸ hay)
    have dy := (hadj_link y hyV ey hfey hly us_y ux_y hus_y hux_y).mp
      (eus_y.symm ▸ eux_y.symm ▸ hax)
    have hswap : ∀ {a b q r : R5},
        (adj a r ∧ adj b r ∧ q ≠ r ∧ ¬ adj q r ∧ ¬ ∃ z, adj a z ∧ adj b z ∧ adj q z ∧ adj r z) →
        (adj b r ∧ adj a r ∧ q ≠ r ∧ ¬ adj q r ∧ ¬ ∃ z, adj b z ∧ adj a z ∧ adj q z ∧ adj r z) :=
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3, h4, fun ⟨z, g1, g2, g3, g4⟩ => h5 ⟨z, g2, g1, g3,
        g4⟩⟩
    have hrx : sL x ex sS (pSt uy_x us_x) = sL s es sS (pSt w u) :=
      ((hanti x s y _ hxV ex hfex hlx us_x uy_x hus_x huy_x eus_x euy_x dx).mpr
        (hswap ((hanti s x y _ hsV es hfes hls u w hu6 hw6 rfl rfl hduw).mp rfl))).symm
    have hry : sL y ey sS (pSt ux_y us_y) = sL s es sS (pSt u w) :=
      ((hanti y s x _ hyV ey hfey hly us_y ux_y hus_y hux_y eus_y eux_y dy).mpr
        (hswap ((hanti s y x _ hsV es hfes hls w u hw6 hu6 rfl rfl (eD_c u w ▸ hduw)).mp rfl))).symm
    let s' := sL x ex sS (pSt us_x uy_x)
    have hs'_e : sL y ey sS (pSt us_y ux_y) = s' :=
      ((hanti y x s s' hyV ey hfey hly ux_y us_y hux_y hus_y eux_y eus_y (eD_c us_y ux_y ▸ dy)).mpr
        (hswap ((hanti x y s s' hxV ex hfex hlx uy_x us_x huy_x hus_x euy_x eus_x
          (eD_c us_x uy_x ▸ dx)).mp rfl))).symm
    have hap_x := (anpau hUx hus_x huy_x dx
      (fun h => hwU ⟨hw6, by have h2 := h.2; simp only [sL_] at h2; rwa [euy_x] at h2⟩)).2
      ⟨hus_x, by simp only [sL_]; rwa [eus_x]⟩
    have hap_y := (anpau hUy hus_y hux_y dy
      (fun h => huU ⟨hu6, by have h2 := h.2; simp only [sL_] at h2; rwa [eux_y] at h2⟩)).2
      ⟨hus_y, by simp only [sL_]; rwa [eus_y]⟩
    have hset_x : {z | adj s z ∧ adj x z ∧ adj y z ∧ z ∈ S} =
        {z | adj x z ∧ adj s z ∧ adj y z ∧ z ∈ S} :=
      Set.ext fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, c, d⟩, fun ⟨b, a, c, d⟩ => ⟨a, b, c, d⟩⟩
    have hset_y : {z | adj s z ∧ adj x z ∧ adj y z ∧ z ∈ S} =
        {z | adj y z ∧ adj s z ∧ adj x z ∧ z ∈ S} :=
      Set.ext fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨c, a, b, d⟩, fun ⟨c, a, b, d⟩ => ⟨a, b, c, d⟩⟩
    have hcx := hcard_l x s y hxV ex hfex hlx us_x uy_x hus_x huy_x eus_x euy_x
    have hcy := hcard_l y s x hyV ey hfey hly us_y ux_y hus_y hux_y eus_y eux_y
    rw [← hset_x, hNs, hap_x, if_pos ⟨pSt_6 huy_x hus_x
      (by rwa [eD_c]), by
        have h2 := hru_in.2; simp only [sL_] at h2; rwa [← hrx] at h2⟩] at hcx
    rw [← hset_y, hNs, hap_y, if_neg fun h => hrw_out ⟨pSt_6 hu6 hw6 hduw,
      by have h2 := h.2; simp only [sL_] at h2; rwa [hry] at h2⟩] at hcy
    have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
    have hgx : pSt us_x uy_x ∉
        {p | D6 p ∧ sL x ex sS p ∈ S} := fun g => by
      rw [if_pos g] at hcx; omega
    have hgy : pSt us_y ux_y ∈
        {p | D6 p ∧ sL y ey sS p ∈ S} := by
      by_contra g; rw [if_neg g] at hcy; omega
    exact hgx ⟨pSt_6 hus_x huy_x dx, by have h2 := hgy.2; rwa [hs'_e] at h2⟩
  have hnot_1 : ¬ ∃ S, IsPartialDiminishing3335 T 1 S := by
    rintro ⟨S, hpd⟩
    obtain ⟨s, hsS⟩ := hS_ne 1 le_rfl S hpd; have hsV : s ∈ hV T := hpd.1 hsS
    obtain ⟨es, Rs, hRs, hfes, hls, ⟨C0, _, _, hC0e⟩⟩ := hpd.2.2 s hsS
    obtain ⟨rfl, _⟩ := hR_eq s hsV es Rs hRs hfes hls
    have hlink_nS : ∀ u, D6 u → sL s es sS u ∉ S := fun u hu h => by
      have : u ∈ ⋃ i : Fin 0, C0 i := by rw [← hC0e]; exact ⟨hu, h⟩
      simp at this
    let X : Finset R4 → Prop := fun K => ∃ z ∈ S, z ≠ s ∧ ∀ u ∈ K, adj (sL s es sS u) z
    have hsh : 0 < sinh sS := sinh_pos_iff.mpr sS_p
    have hcorona : ∀ u, D6 u → ∃ Cu, I24 Cu ∧ u ∈ Cu ∧
        ∀ K, IsTet600 K → u ∈ K → (X K ↔ tetDual u K ∈ Cu) := by
      intro u hu; set x := sL s es sS u
      have hax : adj s x := by change x ∈ {z | adj s z}; rw [hls]; exact ⟨u, hu, rfl⟩
      have hxV := hadj_vert s x hax
      obtain ⟨ex, Rx, hRx, hfex, hlx, ⟨Du, hDu, _, hDue⟩⟩ := hpd.2.1 x hxV (hlink_nS u hu)
      obtain ⟨rfl, _⟩ := hR_eq x hxV ex Rx hRx hfex hlx
      have hD_eq : Du 0 = {p | D6 p ∧ sL x ex sS p ∈ S} := by
        rw [hDue]; ext p; simp [Fin.exists_fin_one]
      obtain ⟨us, hus, eus⟩ : ∃ p, D6 p ∧ sL x ex sS p = s :=
        (Set.ext_iff.mp hlx _).mp (hadj_symm s x hax)
      have hmap_Iu : ∀ w, D6 w → eD u w = phi / 2 → ∃ w', D6 w' ∧ eD us w' = phi / 2 ∧
            sL x ex sS w' = sL s es sS w := fun w hw duw => by
        obtain ⟨w', hw', he⟩ : ∃ w', D6 w' ∧ sL x ex sS w' = sL s es sS w :=
          (Set.ext_iff.mp hlx _).mp ((hadj_link s hsV es hfes hls u w hu hw).mpr duw)
        exact ⟨w', hw', (hadj_link x hxV ex hfex hlx us w' hus hw').mp
          (eus.symm ▸ he.symm ▸ by change _ ∈ {z | adj s z}; rw [hls]; exact ⟨w, hw, rfl⟩), he⟩
      have hphi_eq : (1 + sqrt 5) / 4 = phi / 2 := by dsimp [phi]; ring
      obtain ⟨Φ, Ψ, hΦ_dot, hΨ_dot, hL, hR, _, hΨ_600, hΦ_u, hΦ_rel⟩ := tr_a6 hu hus
          (rel := fun w w' => sL x ex sS w' = sL s es sS w)
          (fun y₁ y₂ u₁ u₂ e1 e2 => by
            have i1 := sL_in hfes sS sS y₁ y₂; have i2 := sL_in hfex sS sS u₁ u₂; rw [e1, e2] at i2
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show sinh sS ^ 2 *
              (eD u₁ u₂ - eD y₁ y₂) = 0 by linarith)).resolve_left
              (pow_ne_zero 2 hsh.ne')))
          hmap_Iu
      let Cu : Set R4 := Ψ '' Du 0; rcases (hDu 0).2 with ⟨fD, hfD, heD⟩
      refine ⟨Cu, ⟨by rintro _ ⟨w, hw, rfl⟩; exact hΨ_600 w ((hDu 0).1 hw),
        ⟨Ψ ∘ fD, fun a b => (hΨ_dot _ _).trans (hfD a b),
          by dsimp only [Cu]; rw [heD, Set.image_comp]⟩⟩,
        ⟨us, by rw [hD_eq]; exact ⟨hus, eus.symm ▸ hsS⟩, by rw [← hΦ_u, hL]⟩,
        fun K hK huK => ?_⟩
      obtain ⟨w₁, w₂, w₃, n12, n13, n23, hKer⟩ := card_eq_three.mp
        (show (K.erase u).card = 3 by rw [card_erase_of_mem huK, hK.1])
      have mK : ∀ w ∈ ({w₁, w₂, w₃} : Finset _), w ∈ K ∧ D6 (Φ w) ∧
          eD us (Φ w) = phi / 2 ∧ sL x ex sS (Φ w) = sL s es sS w :=
        fun w hw => by
          have hwe : w ∈ K.erase u := hKer ▸ hw; have wm := mem_of_mem_erase hwe
          have duw := (hK.2.2 u huK w wm (mem_erase.mp hwe).1.symm).trans hphi_eq
          obtain ⟨w', hw', duw', he⟩ := hmap_Iu w (hK.2.1 w wm) duw
          rw [hΦ_rel w w' (hK.2.1 w wm) duw duw' he]; exact ⟨wm, hw', duw', he⟩
      have p1 := mK w₁ (by simp); have p2 := mK w₂ (by simp); have p3 := mK w₃ (by simp)
      set d := Φ (tetDual u K)
      have hd_eq : d = fun k => iq * (Φ w₁ k + Φ w₂ k + Φ w₃ k) - us k := by
        have htd : tetDual u K = fun k => iq * (w₁ k + w₂ k + w₃ k) + (-1) * u k := by
          funext k; dsimp [tetDual, iq]; rw [hKer, sum_insert (by simp [n12, n13]),
            sum_insert (by simp [n23]), sum_singleton]; ring
        have l1 := o4_l hΦ_dot iq (-1) (fun k => w₁ k + w₂ k + w₃ k) u
        have l2 := o4_l hΦ_dot 1 1 (fun k => w₁ k + w₂ k) w₃; have l3 := o4_l hΦ_dot 1 1 w₁ w₂
        dsimp only [d]; rw [htd, l1, hΦ_u]; funext k
        have e2 := congrFun l2 k; have e3 := congrFun l3 k
        simp only [one_mul] at e2 e3; rw [e2, e3]; ring
      have htd_d := teoft hus p1.2.1 p2.2.1 p3.2.1 p1.2.2.1 p2.2.2.1 p3.2.2.1
        (by rw [hΦ_dot]; exact (hK.2.2 w₁ p1.1 w₂ p2.1 n12).trans hphi_eq)
        (by rw [hΦ_dot]; exact (hK.2.2 w₁ p1.1 w₃ p3.1 n13).trans hphi_eq)
        (by rw [hΦ_dot]; exact (hK.2.2 w₂ p2.1 w₃ p3.1 n23).trans hphi_eq)
      rw [← hd_eq] at htd_d
      rw [show (tetDual u K ∈ Cu) ↔ sphereLift x ex sS d ∈ S from
        ⟨fun ⟨w, hw, he⟩ => by
          have hwd : w = d := by dsimp only [d]; rw [← he, hR]
          rw [hwd, hD_eq] at hw; exact hw.2,
         fun hdS => ⟨d, by rw [hD_eq]; exact ⟨htd_d.1, hdS⟩, hL _⟩⟩]
      have hal := hadj_link x hxV ex hfex hlx
      refine ⟨fun ⟨z, hzS, hzs, hzad⟩ => ?_, fun hdS => ⟨sL x ex sS d, hdS,
        fun e => by
          have hd2 := htd_d.2.1; rw [sL_inj hfex sS_p (e.trans eus.symm), d6_u hus] at hd2
          norm_num at hd2,
        fun w hw => by
          by_cases hwu : w = u
          · rw [hwu]; change _ ∈ {z | adj x z}; rw [hlx]; exact ⟨d, htd_d.1, rfl⟩
          · have hwe : w ∈ ({w₁, w₂, w₃} : Finset _) := hKer ▸ mem_erase.mpr ⟨hwu, hw⟩
            simp only [mem_insert, mem_singleton] at hwe; rcases hwe with rfl | rfl | rfl
            · exact p1.2.2.2 ▸ (hal _ _ p1.2.1 htd_d.1).mpr htd_d.2.2.1
            · exact p2.2.2.2 ▸ (hal _ _ p2.2.1 htd_d.1).mpr htd_d.2.2.2.1
            · exact p3.2.2.2 ▸ (hal _ _ p3.2.1 htd_d.1).mpr htd_d.2.2.2.2⟩⟩
      obtain ⟨dz, hdz, rfl⟩ : ∃ dz, D6 dz ∧ sL x ex sS dz = z :=
        (Set.ext_iff.mp hlx _).mp (hzad u huK)
      have hsum : eD dz us + eD dz d = 3 / 2 := by
        rw [show eD dz us + euclidDot dz d =
          iq * (eD (Φ w₁) dz + eD (Φ w₂) dz + eD (Φ w₃) dz) by
          rw [hd_eq]; dsimp [eD, euclidDot]; ring,
          (hal _ _ p1.2.1 hdz).mp (p1.2.2.2.symm ▸ hzad w₁ p1.1),
          (hal _ _ p2.2.1 hdz).mp (p2.2.2.2.symm ▸ hzad w₂ p2.1),
          (hal _ _ p3.2.1 hdz).mp (p3.2.2.2.symm ▸ hzad w₃ p3.1)]; nlinarith [ph_ip]
      have hs5 := s5_bd
      have hdz_eq : dz = d := by
        rcases d6_sp hdz htd_d.1 with r | r | r | r | r | r | r | r | r
        · exact (undoe (d6_u hdz) (d6_u htd_d.1)).mp r
        · exfalso; rcases d6_sp hdz hus with a | a | a | a | a | a | a | a | a <;>
            (dsimp [phi, iq] at *; linarith)
        · exact (hzs (eus ▸ congrArg (sL x ex sS)
            ((undoe (d6_u hdz) (d6_u hus)).mp (by linarith)))).elim
        all_goals
          exfalso
          have hle1 : eD dz us ≤ 1 := by
            have hcs := eucas dz us; rw [d6_u hdz, d6_u hus, one_mul, ← one_pow 2] at hcs
            exact (abs_le_of_sq_le_sq' hcs zero_le_one).2
          have hp1 : (3 / 2 : ℝ) < phi := by dsimp only [phi]; linarith [s5_bd.1]
          have hi1 : iq < 3 / 4 := by dsimp only [iq]; linarith [s5_bd.2]
          have hi0 : 0 < iq := ip_p; linarith
      exact hdz_eq ▸ hzS
    exact no_gc X hcorona
  refine ⟨fun ⟨S, hpd⟩ => ?_, fun h => ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hnot_1 ⟨S, hpd⟩).elim
    · exact (hnot_23 2 (Or.inl rfl) ⟨S, hpd⟩).elim
    · exact (hnot_23 3 (Or.inr rfl) ⟨S, hpd⟩).elim
    · exact (hnot_23 2 (Or.inl rfl) ⟨_, hcompl 4 (by omega) (by omega) S hpd⟩).elim
    · exact (hnot_1 ⟨_, hcompl 5 (by omega) (by omega) S hpd⟩).elim
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact ⟨∅, Set.empty_subset _, fun v hv _ => by
        obtain ⟨e, R, hR, hfe, hl⟩ := hvf v hv
        exact ⟨e, R, hR, hfe, hl, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩,
        fun _ h => h.elim⟩
    · refine ⟨hV T, subset_rfl, fun _ hv hnv => (hnv hv).elim, fun v hv => ?_⟩
      obtain ⟨e, R, hR, hfe, hl⟩ := hvf v hv
      refine ⟨e, R, hR, hfe, hl, fun b => c24 0 b, fun b => c24_in 0 b,
        fun b₁ b₂ h => (c24_dj 0 b₁ 0 b₂).mpr (Or.inl ⟨rfl, h⟩), ?_⟩
      ext u; simp only [Set.mem_ofPred, Set.mem_iUnion]
      exact ⟨fun ⟨hu, _⟩ => (ropa 0 u).mp hu, fun ⟨b, hb⟩ =>
        ⟨(c24_in 0 b).1 hb, hadj_vert v _
          (by change _ ∈ {z | adj v z}; rw [hl]; exact ⟨u, (c24_in 0 b).1 hb, rfl⟩)⟩⟩

/-- Nonexistence of a 24-cell-linked 6-coloring of any `{3,3,3,5}` honeycomb `T` in `H4`. -/
theorem not_exists_six_coloring_3335 (T : Set (Finset (Fin 5 → ℝ)))
    (hT : IsConvexHoneycomb T)
    (hcells : ∀ P ∈ T, ∃ s, IsRegularFiveCell s P)
    (hvf : ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSixHundredCellDir u} T v) :
    ¬ ∃ c : (Fin 5 → ℝ) → Fin 6, IsSixColoring3335 T c := by
  rintro ⟨c, hc⟩
  have hpd : IsPartialDiminishing3335 T 1 {v ∈ hV T | c v = 0} := by
    refine ⟨fun _ h => h.1, fun v hv hnv => ?_, fun v ⟨hv, hcv⟩ => ?_⟩
    · obtain ⟨e, R, hR, hfe, hl, hcol⟩ := hc v hv
      refine ⟨e, R, hR, hfe, hl, fun _ => {u | D6 u ∧ c (sL v e R u) = 0},
        fun _ => hcol 0 fun h0 => hnv ⟨hv, h0.symm⟩,
        fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩
      ext u; simp only [Set.mem_ofPred, Set.mem_iUnion, Fin.exists_fin_one]
      exact ⟨fun ⟨hu, _, h0⟩ => ⟨hu, h0⟩, fun ⟨hu, h0⟩ => ⟨hu, by
        obtain ⟨P, hP, he⟩ : ∃ P ∈ T, pE P v (sL v e R u) := (Set.ext_iff.mp hl _).mpr ⟨u, hu, rfl⟩
        exact ⟨P, hP, he.2.1⟩, h0⟩⟩
    · obtain ⟨e, R, hR, hfe, hl, hcol⟩ := hc v hv
      refine ⟨e, R, hR, hfe, hl, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      ext u; constructor
      · rintro ⟨hu, _, h0⟩
        let Ca : Fin 5 → Set R4 := fun i => {w | D6 w ∧ c (sL v e R w) = i.succ}
        rcases isco (m := 5) ⟨Ca,
          fun i => hcol i.succ (hcv ▸ Fin.succ_ne_zero i),
          fun i j hij => Set.disjoint_left.mpr fun _ h1 h2 => hij (Fin.succ_inj.mp
            (h1.2.symm.trans h2.2)),
          rfl⟩ with ⟨D, _, _, hDe⟩
        have : u ∈ ⋃ i : Fin 0, D i := by
          rw [← hDe]; exact ⟨hu, fun hm => by
            rcases Set.mem_iUnion.mp hm with ⟨i, _, hi⟩
            exact Fin.succ_ne_zero i (hi.symm.trans h0)⟩
        rcases Set.mem_iUnion.mp this with ⟨i, _⟩; exact i.elim0
      · intro h; rcases Set.mem_iUnion.mp h with ⟨i, _⟩; exact i.elim0
  rcases (partial_diminishing_3335_iff T hT hcells hvf 1 (by omega)).mp ⟨_, hpd⟩ with h | h <;>
    omega
private lemma sc_fs :
    let u₁ : R4 := fun | 0 => 2 * phi + 1 | _ => 1
    let u₂ : R4 := fun | 0 => 2 * phi + 1 | 1 => 0 | 2 => phi | 3 => iq
    let k2 : R4 := fun | 0 => phi / 2 | 1 => 0 | 2 => iq / 2 | 3 => 1 / 2
    let k3 : R4 := fun | 0 => phi / 2 | 1 => 1 / 2 | 2 => 0 | 3 => iq / 2
    let k4 : R4 := fun | 0 => phi / 2 | 1 => -iq / 2 | 2 => 1 / 2 | 3 => 0
    ∀ w, D6 w → (eD u₁ w ≤ 2 * phi + 1 ∧
        (eD u₁ w = 2 * phi + 1 ↔ w = qU ∨ w = g10 ∨ w = k2 ∨ w = k3)) ∧
      (eD u₂ w ≤ 2 * phi + 1 ∧ (eD u₂ w = 2 * phi + 1 ↔ w = qU ∨ w = g10 ∨ w = k2 ∨ w = k4)) := by
  intro u₁ u₂ k2 k3 k4 w hw; have hp := ph_sq; have hi := ip_eq; have hpi := ph_ip
  have hp1 : (3 / 2 : ℝ) < phi := by dsimp only [phi]; linarith [s5_bd.1]
  have ha0 : 0 < 2 * phi + 1 := by linarith
  have p1 : (2 * phi + 1) * (phi / 2) = (3 * phi + 2) / 2 := by nlinarith [hp]
  have p2 : (2 * phi + 1) * (iq / 2) = (phi + 1) / 2 := by rw [hi]; nlinarith [hp]
  have p3 : phi * (phi / 2) = (phi + 1) / 2 := by nlinarith [hp]
  have p4 : phi * (iq / 2) = 1 / 2 := by linarith [hpi]
  have p5 : iq * (phi / 2) = 1 / 2 := by linarith [hpi]
  have p6 : iq * (iq / 2) = (2 - phi) / 2 := by rw [hi]; nlinarith [hp]
  have eph : (1 + sqrt 5) / 4 = phi / 2 := by dsimp only [phi]; ring
  have eip : (sqrt 5 - 1) / 4 = iq / 2 := by dsimp only [iq]; ring
  have eqm : ∀ {a x b : ℝ}, 0 < a → a * x = a * b → x = b := fun ha h => mul_left_cancel₀ ha.ne' h
  have go : ∀ {P : Prop} {x : ℝ}, (P ∨ x < 2 * phi + 1) → (P → x = 2 * phi + 1) →
      x ≤ 2 * phi + 1 ∧ (x = 2 * phi + 1 ↔ P) := fun h he =>
    ⟨h.elim (fun p => (he p).le) le_of_lt, ⟨fun e => h.resolve_right (by linarith), he⟩⟩
  have fl : ∀ {P : Prop} {x b : ℝ}, x ≤ b →
      (b < 2 * phi + 1 ∨ b = 2 * phi + 1 ∧ (x = b → P)) → P ∨ x < 2 * phi + 1 :=
    fun hle h => h.elim (fun hb => Or.inr (lt_of_le_of_lt hle hb))
      fun ⟨hb, hp⟩ => (lt_or_eq_of_le hle).elim (fun hx => Or.inr (hb ▸ hx)) (Or.inl ∘ hp)
  have c0 := mul_le_mul_of_nonneg_left (le_abs_self (w 0)) ha0.le
  have d1 : eD u₁ w = (2 * phi + 1) * w 0 + w 1 + w 2 + w 3 := by
    simp only [eD, euclidDot, u₁, Fin.isValue, one_mul]
  have d2 : eD u₂ w = (2 * phi + 1) * w 0 + phi * w 2 + iq * w 3 := by
    simp only [eD, euclidDot, u₂, Fin.isValue]; ring
  have fx : ∀ (v : R4), w 0 = v 0 → w 1 = v 1 → w 2 = v 2 → w 3 = v 3 → w = v :=
    fun v e0 e1 e2 e3 => funext fun k => by fin_cases k <;> assumption
  refine ⟨go ?_ fun h => by rcases h with rfl | rfl | rfl | rfl <;>
      (simp only [eD, euclidDot, u₁, qU, g10, k2, k3, Fin.isValue]; linarith),
    go ?_ fun h => by rcases h with rfl | rfl | rfl | rfl <;>
      (simp only [eD, euclidDot, u₂, qU, g10, k2, k4, Fin.isValue]; linarith)⟩
  · have c1 := le_abs_self (w 1); have c2 := le_abs_self (w 2); have c3 := le_abs_self (w 3)
    apply fl (b := (2 * phi + 1) * |w 0| + |w 1| + |w 2| + |w 3|) (by linarith)
    rcases hw with (⟨i, hi1, hij⟩ | hall) | ⟨σ, hss, s0, s1, s2, s3⟩
    · have h0 : ∀ k, k ≠ i → |w k| = 0 := fun k hk => by rw [hij k hk, abs_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi1 hij h0
      · refine Or.inr ⟨by rw [hi1, h0 1 (by simp), h0 2 (by simp), h0 3 (by simp)]; ring,
          fun he => Or.inl (fx qU ?_ (hij 1 (by simp)) (hij 2 (by simp)) (hij 3 (by simp)))⟩
        rw [hi1, h0 1 (by simp), h0 2 (by simp), h0 3 (by simp)] at he
        exact eqm ha0 (by dsimp [qU]; linarith [hij 1 (by simp), hij 2 (by simp), hij 3 (by simp)])
      · left; rw [h0 0 (by simp), hi1, h0 2 (by simp), h0 3 (by simp)]; linarith only [hp1]
      · left; rw [h0 0 (by simp), h0 1 (by simp), hi1, h0 3 (by simp)]; linarith only [hp1]
      · left; rw [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp), hi1]; linarith only [hp1]
    · left; simp only [hall]; linarith only [hp1]
    · obtain ⟨m, hm⟩ := ep12_c σ hss
      rw [hm 0, eph] at s0; rw [hm 1, eip] at s1; rw [hm 2] at s2; rw [hm 3] at s3
      fin_cases m <;> (dsimp only [ep12] at s0 s1 s2 s3; simp only [s0, s1, s2, s3, abs_zero,
        mul_zero] at c0 c1 c2 c3 ⊢)
      · exact Or.inr ⟨by rw [p1, hi]; ring, fun he => Or.inr (Or.inl (fx g10 (eqm ha0 (by
            dsimp [g10]; linarith only [d1, he, c0, c1, c2, s3]))
          (by dsimp [g10]; linarith only [d1, he, c0, c1, c2, s3])
          (by dsimp [g10]; linarith only [d1, he, c0, c1, c2, s3]) s3))⟩
      · exact Or.inr ⟨by rw [p1, hi]; ring, fun he => Or.inr (Or.inr (Or.inl (fx k2 (eqm ha0 (by
            dsimp [k2]; linarith only [d1, he, c0, c2, c3, s3])) s3
          (by dsimp [k2]; linarith only [d1, he, c0, c2, c3, s3])
          (by dsimp [k2]; linarith only [d1, he, c0, c2, c3, s3]))))⟩
      · exact Or.inr ⟨by rw [p1, hi]; ring, fun he => Or.inr (Or.inr (Or.inr (fx k3 (eqm ha0 (by
            dsimp [k3]; linarith only [d1, he, c0, c1, c3, s3]))
          (by dsimp [k3]; linarith only [d1, he, c0, c1, c3, s3]) s3
          (by dsimp [k3]; linarith only [d1, he, c0, c1, c3, s3]))))⟩
      all_goals left; linarith only [p1, p2, hp1, hi]
  · have c2 := mul_le_mul_of_nonneg_left (le_abs_self (w 2)) ph_p.le
    have c3 := mul_le_mul_of_nonneg_left (le_abs_self (w 3)) ip_p.le
    apply fl (b := (2 * phi + 1) * |w 0| + phi * |w 2| + iq * |w 3|) (by linarith)
    rcases hw with (⟨i, hi1, hij⟩ | hall) | ⟨σ, hss, s0, s1, s2, s3⟩
    · have h0 : ∀ k, k ≠ i → |w k| = 0 := fun k hk => by rw [hij k hk, abs_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi1 hij h0
      · refine Or.inr ⟨by rw [hi1, h0 2 (by simp), h0 3 (by simp)]; ring,
          fun he => Or.inl (fx qU ?_ (hij 1 (by simp)) (hij 2 (by simp)) (hij 3 (by simp)))⟩
        rw [hi1, h0 2 (by simp), h0 3 (by simp)] at he
        simp only [hij 2 (by simp), hij 3 (by simp), mul_zero, add_zero] at d2
        exact eqm ha0 (by dsimp [qU]; linarith)
      · left; rw [h0 0 (by simp), h0 2 (by simp), h0 3 (by simp)]; linarith only [hp1]
      · left; rw [h0 0 (by simp), hi1, h0 3 (by simp)]; linarith only [hp1]
      · left; rw [h0 0 (by simp), h0 2 (by simp), hi1]; linarith only [hp1, hi]
    · left; simp only [hall]; linarith only [hp1, hi]
    · obtain ⟨m, hm⟩ := ep12_c σ hss
      rw [hm 0, eph] at s0; rw [hm 1, eip] at s1; rw [hm 2] at s2; rw [hm 3] at s3
      fin_cases m <;> (dsimp only [ep12] at s0 s1 s2 s3; simp only [s0, s1, s2, s3, abs_zero,
        mul_zero] at c0 c2 c3 ⊢)
      · refine Or.inr ⟨by rw [p1]; ring, fun he => ?_⟩
        rw [s3, mul_zero, add_zero] at d2
        exact (ab_pm (half_pos ip_p).le s1).elim
          (fun e1 => Or.inr (Or.inl (fx g10 (eqm ha0 (by dsimp [g10]; linarith only [d2, he, c0,
              c2])) e1 (eqm ph_p (by dsimp [g10]; linarith only [d2, he, c0, c2])) s3)))
          (fun e1 => Or.inr (Or.inr (Or.inr (fx k4 (eqm ha0 (by dsimp [k4]; linarith only [d2, he,
              c0, c2])) (by dsimp [k4]; linarith only [e1])
            (eqm ph_p (by dsimp [k4]; linarith only [d2, he, c0, c2])) s3))))
      · refine Or.inr ⟨by rw [p1, p4, hi]; ring, fun he => ?_⟩
        rw [p1] at c0 he; rw [p4] at c2 he
        exact Or.inr (Or.inr (Or.inl (fx k2
          (eqm ha0 (by dsimp [k2]; rw [p1]; linarith only [d2, he, c0, c2, c3])) s3
          (eqm ph_p (by dsimp [k2]; rw [p4]; linarith only [d2, he, c0, c2, c3]))
          (eqm ip_p (by dsimp [k2]; linarith only [d2, he, c0, c2, c3])))))
      all_goals left; linarith only [p1, p2, p3, p4, p5, p6, hp1, hi]
private lemma sc_st {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hden : 0 < 1 - phi / 2) (hsh2 : sinh R ^ 2 = (cosh s - 1) / (1 - phi / 2)) :
    S6 s (f2I.image (sL st st1 R)) := by
  classical
  let c := cosh s; let lift := sL st st1 R; let P := f2I.image lift
  have hf0 := sF_on; have hinj := sL_inj hf0 hR
  have hcr : cosh R ^ 2 = 1 + sinh R ^ 2 := by linarith [cosh_sq_sub_sinh_sq R]
  have h600 : S6 s P := ⟨hs, st, st1, R, hR, hf0,
     by ext x; simp only [P, lift, coe_image, Set.mem_image, mem_coe, m_f2I, Set.mem_ofPred],
     fun x hx y hy hxy => by
       rcases mem_image.mp hx with ⟨u, hu, rfl⟩; rcases mem_image.mp hy with ⟨v, hv, rfl⟩
       have hu6 := (m_f2I u).mp hu; have hv6 := (m_f2I v).mp hv
       have hle := d6_le hu6 hv6 fun e => hxy (e ▸ rfl)
       rw [← cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hs.le)
         (Set.mem_Ici.mpr (hd_nn (sL_H4 hf0 R (d6_u hu6)) (sL_H4 hf0 R (d6_u hv6)))),
         ch_d (sL_H4 hf0 R (d6_u hu6))
           (sL_H4 hf0 R (d6_u hv6)), sL_in hf0 R R u v]
       have hc_eq : 1 + sinh R ^ 2 * (1 - phi / 2) = c := by
         rw [hsh2, div_mul_cancel₀ _ hden.ne']; ring
       nlinarith [hcr, hc_eq, sq_nonneg (sinh R), hle],
     ⟨lift qU, mem_image_of_mem _ ((m_f2I _).mpr (Or.inl d24_1)),
      lift g10, mem_image_of_mem _ ((m_f2I _).mpr (g10_6)),
      fun e => by have := congrFun (hinj e) 2; norm_num [qU, g10] at this,
      (hyeqi (sL_H4 hf0 R (ditwu d24_1))
        (sL_H4 hf0 R (d6_u (g10_6))) hs.le).mpr (by
        rw [sL_in hf0 R R qU g10,
          show eD qU g10 = phi / 2 by dsimp [eD, euclidDot, qU, g10]; ring]
        have hc_eq : 1 + sinh R ^ 2 * (1 - phi / 2) = c := by
          rw [hsh2, div_mul_cancel₀ _ hden.ne']; ring
        dsimp [c] at hc_eq; nlinarith [hcr, hc_eq])⟩⟩
  exact h600
private lemma sc_fc {R : ℝ} (hR : 0 < R) :
    let lift := sL st st1 R
    let k2 : R4 := fun | 0 => phi / 2 | 1 => 0 | 2 => iq / 2 | 3 => 1 / 2
    let k3 : R4 := fun | 0 => phi / 2 | 1 => 1 / 2 | 2 => 0 | 3 => iq / 2
    let k4 : R4 := fun | 0 => phi / 2 | 1 => -iq / 2 | 2 => 1 / 2 | 3 => 0
    let S₁ : Finset R4 := {qU, g10, k2, k3}; let S₂ : Finset R4 := {qU, g10, k2, k4}
    S₁ ⊆ f2I ∧ S₂ ⊆ f2I ∧ (S₁.image lift).card = 4 ∧
      (S₂.image lift).card = 4 ∧ (S₁.image lift ∩ S₂.image lift).card = 3 := by
  classical
  intro lift k2 k3 k4 S₁ S₂; have hinj := sL_inj sF_on hR
  have hk2 : D6 k2 := by convert (icme 4).1 using 1; funext j; fin_cases j <;> simp [iC, k2]
  have hk3 : D6 k3 := by convert (icme 8).1 using 1; funext j; fin_cases j <;> simp [iC, k3]
  have hk4 : D6 k4 := (show iC 1 = k4 by funext j; fin_cases j <;> simp [iC, k4, neg_div]) ▸
    (icme 1).1
  have ne : ∀ (a b : R4) (i : Fin 4), a i ≠ b i → a ≠ b := fun a b i h e => h (congrFun e i)
  have n1 : qU ∉ ({g10, k2, k3} : Finset R4) := by
    simp [ne qU g10 2 (by norm_num [qU, g10]), ne qU k2 3 (by norm_num [qU, k2]),
      ne qU k3 1 (by norm_num [qU, k3])]
  have n2 : qU ∉ ({g10, k2, k4} : Finset R4) := by
    simp [ne qU g10 2 (by norm_num [qU, g10]), ne qU k2 3 (by norm_num [qU, k2]),
      ne qU k4 2 (by norm_num [qU, k4])]
  have n3 : g10 ∉ ({k2, k3} : Finset R4) := by
    simp [ne g10 k2 3 (by norm_num [g10, k2]), ne g10 k3 2 (by norm_num [g10, k3])]
  have n4 : g10 ∉ ({k2, k4} : Finset R4) := by
    simp [ne g10 k2 3 (by norm_num [g10, k2]), ne g10 k4 1 (by dsimp [g10, k4]; linarith [ip_p])]
  have n34 : k3 ∉ S₂ := by
    simp [S₂, ne k3 qU 1 (by norm_num [k3, qU]), ne k3 g10 2 (by norm_num [k3, g10]),
      ne k3 k2 1 (by norm_num [k3, k2]), ne k3 k4 2 (by norm_num [k3, k4])]
  refine ⟨fun w hw => (m_f2I w).mpr (by
      rcases by simpa [S₁] using hw with rfl | rfl | rfl | rfl
      exacts [Or.inl d24_1, g10_6, by simpa [iC, k2] using hk2, by simpa [iC, k3] using hk3]),
    fun w hw => (m_f2I w).mpr (by
      rcases by simpa [S₂] using hw with rfl | rfl | rfl | rfl
      exacts [Or.inl d24_1, g10_6, by simpa [iC, k2] using hk2, by simpa [iC, k4,
        neg_div] using hk4]),
    by rw [card_image_of_injective _ hinj, card_insert_of_notMem n1, card_insert_of_notMem n3,
         card_pair (ne k2 k3 1 (by norm_num [k2, k3]))],
    by rw [card_image_of_injective _ hinj, card_insert_of_notMem n2, card_insert_of_notMem n4,
         card_pair (ne k2 k4 3 (by norm_num [k2, k4]))],
    by rw [← image_inter _ _ hinj, show S₁ ∩ S₂ = {qU, g10, k2} by
         ext w; simp only [S₁, S₂, mem_inter, mem_insert, mem_singleton]
         exact ⟨fun ⟨a, b⟩ => a.elim Or.inl fun a => a.elim (Or.inr ∘ Or.inl) fun a =>
           a.elim (Or.inr ∘ Or.inr) fun e => (n34 (by simpa [S₂, e] using b)).elim,
           by rintro (rfl | rfl | rfl) <;> simp⟩,
         card_image_of_injective _ hinj,
         card_insert_of_notMem (by simp [ne qU g10 2 (by norm_num [qU, g10]),
           ne qU k2 3 (by norm_num [qU, k2])]),
         card_pair (ne g10 k2 3 (by norm_num [g10, k2]))]⟩
private lemma sc_dr (s : ℝ) (hs : 0 < s) :
    ∃ P : Finset R5, S6 s P ∧ ∃ (F₁ F₂ : Finset R5) (n₁ n₂ : R5),
        F₁ ⊆ P ∧ F₂ ⊆ P ∧ F₁.card = 4 ∧ F₂.card = 4 ∧ (F₁ ∩ F₂).card = 3 ∧
        mI n₁ n₁ = 1 ∧ mI n₂ n₂ = 1 ∧
        (∀ w ∈ P, 0 ≤ mI n₁ w ∧ (w ∈ F₁ ↔ mI n₁ w = 0)) ∧
        (∀ w ∈ P, 0 ≤ mI n₂ w ∧ (w ∈ F₂ ↔ mI n₂ w = 0)) ∧
        arccos (-mI n₁ n₂) = sixHundredCellDihedral s := by
  classical
  let c := cosh s; have hc1 : 1 < c := one_lt_cosh.mpr hs.ne'
  have hden : 0 < 1 - phi / 2 := by dsimp [phi]; linarith [s5_bd.2]
  let R := arcosh (sqrt (1 + (c - 1) / (1 - phi / 2)))
  have harg : 1 < sqrt (1 + (c - 1) / (1 - phi / 2)) := by
    have hc1' : 1 < c := one_lt_cosh.mpr hs.ne'
    exact lt_sqrt_of_sq_lt (by linarith [div_pos (sub_pos.mpr hc1') hden])
  have hR : 0 < R := arcosh_pos harg; have hsh : 0 < sinh R := sinh_pos_iff.mpr hR
  have hch : 0 < cosh R := cosh_pos R
  have hcr : cosh R ^ 2 = 1 + sinh R ^ 2 := by linarith [cosh_sq_sub_sinh_sq R]
  have hsh2 : sinh R ^ 2 = (c - 1) / (1 - phi / 2) := by
    have : cosh R ^ 2 = 1 + (c - 1) / (1 - phi / 2) := by
      rw [cosh_arcosh harg.le, sq_sqrt (by positivity)]
    linarith
  let lift := sL st st1 R; let P := f2I.image lift; have hf0 := sF_on; have hinj := sL_inj hf0 hR
  have h600 : S6 s P := sc_st hs hR hden hsh2; have hp := ph_sq; have hi := ip_eq
  have hp3 : phi ^ 3 = 2 * phi + 1 := by nlinarith [hp]
  let u₁ : R4 := fun | 0 => 2 * phi + 1 | _ => 1
  let u₂ : R4 := fun | 0 => 2 * phi + 1 | 1 => 0 | 2 => phi | 3 => iq
  let k2 : R4 := fun | 0 => phi / 2 | 1 => 0 | 2 => iq / 2 | 3 => 1 / 2
  let k3 : R4 := fun | 0 => phi / 2 | 1 => 1 / 2 | 2 => 0 | 3 => iq / 2
  let k4 : R4 := fun | 0 => phi / 2 | 1 => -iq / 2 | 2 => 1 / 2 | 3 => 0
  let S₁ : Finset R4 := {qU, g10, k2, k3}; let S₂ : Finset R4 := {qU, g10, k2, k4}
  have hdl : ∀ w, D6 w → (eD u₁ w ≤ 2 * phi + 1 ∧ (eD u₁ w = 2 * phi + 1 ↔ w ∈ S₁)) ∧
      (eD u₂ w ≤ 2 * phi + 1 ∧ (eD u₂ w = 2 * phi + 1 ↔ w ∈ S₂)) := fun w hw => by
    simpa only [S₁, S₂, mem_insert, mem_singleton] using sc_fs w hw
  let mkM : R4 → R5 := fun u =>
    fun | 0 => -phi ^ 3 * sinh R | 1 => -cosh R * u 0
        | 2 => -cosh R * u 1 | 3 => -cosh R * u 2 | 4 => -cosh R * u 3
  have hml : ∀ u w, mI (mkM u) (lift w) =
      sinh R * cosh R * (2 * phi + 1 - eD u w) := fun u w => by
    rw [← hp3]; have l0 : lift w 0 = cosh R := by simp [lift, sphereLift, st, st1]
    have l1 : lift w 1 = sinh R * w 0 := by simp [lift, sphereLift, st, st1]
    have l2 : lift w 2 = sinh R * w 1 := by simp [lift, sphereLift, st, st1]
    have l3 : lift w 3 = sinh R * w 2 := by simp [lift, sphereLift, st, st1]
    have l4 : lift w 4 = sinh R * w 3 := by simp [lift, sphereLift, st, st1]
    simp only [mkM, mI, minkowskiInner, eD, euclidDot, Fin.isValue, l0, l1, l2, l3, l4]; ring
  set N := (3 * c + 1) / (1 - phi / 2); have hNp : 0 < N := div_pos (by linarith) hden
  have hsN : 0 < sqrt N := sqrt_pos.mpr hNp
  have hp6 : phi ^ 6 = 8 * phi + 5 := by
    rw [show phi ^ 6 = (phi ^ 3) ^ 2 by ring, hp3]; nlinarith [hp]
  have hdm : (c - 1) / (1 - phi / 2) * (1 - phi / 2) = c - 1 := div_mul_cancel₀ _ hden.ne'
  have hmN : ∀ u, eD u u = 8 * phi ^ 2 → mI (mkM u) (mkM u) = N :=
    fun u hu => by
    rw [show mI (mkM u) (mkM u) = -phi ^ 6 * sinh R ^ 2 +
      cosh R ^ 2 * eD u u by
        simp only [mkM, mI, minkowskiInner, eD, euclidDot, Fin.isValue]; ring,
      hu, hcr, hsh2, hp6]; dsimp only [N]
    rw [eq_div_iff hden.ne']; nlinarith [hp, hdm]
  have hm12 : mI (mkM u₁) (mkM u₂) = (sqrt 5 * c + phi) / (1 - phi / 2) := by
    rw [show mI (mkM u₁) (mkM u₂) = -phi ^ 6 * sinh R ^ 2 +
      cosh R ^ 2 * eD u₁ u₂ by
        simp only [mkM, mI, minkowskiInner, eD, euclidDot, Fin.isValue]; ring,
      show eD u₁ u₂ = 10 * phi + 4 by
        simp only [eD, euclidDot, u₁, u₂, Fin.isValue]; nlinarith [hp, hi],
      hcr, hsh2, hp6, eq_div_iff hden.ne']
    have h2p : 2 * phi - 1 = sqrt 5 := by dsimp only [phi]; ring
    rw [← h2p]; nlinarith [hp, hdm]
  let n₁ := (1 / sqrt N) • mkM u₁; let n₂ := (1 / sqrt N) • mkM u₂
  obtain ⟨hS1, hS2, hcS1, hcS2, hcSi⟩ := sc_fc hR
  exact ⟨P, h600, S₁.image lift, S₂.image lift, n₁, n₂,
    image_subset_image hS1, image_subset_image hS2, hcS1, hcS2, hcSi,
    by have hu1 : eD u₁ u₁ = 8 * phi ^ 2 := by
         simp only [eD, euclidDot, u₁, Fin.isValue]; nlinarith [hp]
       dsimp only [n₁]; erw [mI_sl, mI_c (mkM u₁),
         mI_sl, hmN u₁ hu1, ← mul_assoc, one_div_mul_one_div,
         ← sqrt_mul hNp.le, sqrt_mul_self hNp.le, one_div_mul_cancel hNp.ne'],
    by have hu2 : eD u₂ u₂ = 8 * phi ^ 2 := by
         simp only [eD, euclidDot, u₂, Fin.isValue]; erw [hi]; nlinarith [hp]
       dsimp only [n₂]; erw [mI_sl, mI_c (mkM u₂),
         mI_sl, hmN u₂ hu2, ← mul_assoc, one_div_mul_one_div,
         ← sqrt_mul hNp.le, sqrt_mul_self hNp.le, one_div_mul_cancel hNp.ne'],
    fun x hx => by
      rcases mem_image.mp hx with ⟨w, hw, rfl⟩; obtain ⟨hd1, hd2⟩ := (hdl w ((m_f2I w).mp hw)).1
      have hpos : 0 < (1 / sqrt N) * (sinh R * cosh R) :=
        mul_pos (one_div_pos.mpr hsN) (mul_pos hsh hch)
      have he : mI n₁ (lift w) =
          (1 / sqrt N) * (sinh R * cosh R) * (2 * phi + 1 - eD u₁ w) := by
        dsimp only [n₁]; erw [mI_sl, hml, ← mul_assoc]
      rw [he, hinj.mem_finset_image]
      exact ⟨mul_nonneg hpos.le (sub_nonneg.mpr hd1),
        by rw [mul_eq_zero, iff_false_intro hpos.ne', false_or, sub_eq_zero, eq_comm, hd2]⟩,
    fun x hx => by
      rcases mem_image.mp hx with ⟨w, hw, rfl⟩; obtain ⟨hd1, hd2⟩ := (hdl w ((m_f2I w).mp hw)).2
      have hpos : 0 < (1 / sqrt N) * (sinh R * cosh R) :=
        mul_pos (one_div_pos.mpr hsN) (mul_pos hsh hch)
      have he : mI n₂ (lift w) =
          (1 / sqrt N) * (sinh R * cosh R) * (2 * phi + 1 - eD u₂ w) := by
        dsimp only [n₂]; erw [mI_sl, hml, ← mul_assoc]
      rw [he, hinj.mem_finset_image]
      exact ⟨mul_nonneg hpos.le (sub_nonneg.mpr hd1),
        by rw [mul_eq_zero, iff_false_intro hpos.ne', false_or, sub_eq_zero, eq_comm, hd2]⟩,
    by have h12 : mI n₁ n₂ = (sqrt 5 * c + phi) / (3 * c + 1) := by
         dsimp only [n₁, n₂]; erw [mI_sl, mI_c (mkM u₁), mI_sl, mI_c (mkM u₂), hm12]
         have hN2 : sqrt N * sqrt N = N := by rw [← sq, sq_sqrt hNp.le]
         calc 1 / sqrt N * (1 / sqrt N * ((sqrt 5 * c + phi) / (1 - phi / 2)))
             = (sqrt 5 * c + phi) / (1 - phi / 2) / (sqrt N * sqrt N) := by ring
           _ = (sqrt 5 * c + phi) / (3 * c + 1) := by
               rw [hN2]; dsimp only [N]; rw [div_div_div_cancel_right₀ hden.ne']
       rw [h12]; dsimp only [sixHundredCellDihedral, phi, c]; congr 1; ring⟩

/-- Geometric facet-normal realization of `fiveCellDihedral s` and `sixHundredCellDihedral s`
and existence of `IsRegularSixHundredCell s P` for every edge length `s > 0`. -/
theorem regular_polytope_dihedral_realization (s : ℝ) (hs : 0 < s) :
    (∀ (P : Finset (Fin 5 → ℝ)), IsRegularFiveCell s P → ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ →
        ∃ n₁ n₂ : Fin 5 → ℝ, minkowskiInner n₁ n₁ = 1 ∧ minkowskiInner n₂ n₂ = 1 ∧
          (∀ w ∈ P, 0 ≤ minkowskiInner n₁ w ∧ (w ∈ P.erase v₁ ↔ minkowskiInner n₁ w = 0)) ∧
          (∀ w ∈ P, 0 ≤ minkowskiInner n₂ w ∧ (w ∈ P.erase v₂ ↔ minkowskiInner n₂ w = 0)) ∧
          Real.arccos (-minkowskiInner n₁ n₂) = fiveCellDihedral s) ∧
    ∃ P : Finset (Fin 5 → ℝ), IsRegularSixHundredCell s P ∧
      ∃ (F₁ F₂ : Finset (Fin 5 → ℝ)) (n₁ n₂ : Fin 5 → ℝ),
        F₁ ⊆ P ∧ F₂ ⊆ P ∧ F₁.card = 4 ∧ F₂.card = 4 ∧ (F₁ ∩ F₂).card = 3 ∧
        minkowskiInner n₁ n₁ = 1 ∧ minkowskiInner n₂ n₂ = 1 ∧
        (∀ w ∈ P, 0 ≤ minkowskiInner n₁ w ∧ (w ∈ F₁ ↔ minkowskiInner n₁ w = 0)) ∧
        (∀ w ∈ P, 0 ≤ minkowskiInner n₂ w ∧ (w ∈ F₂ ↔ minkowskiInner n₂ w = 0)) ∧
        Real.arccos (-minkowskiInner n₁ n₂) = sixHundredCellDihedral s := by
  classical
  set c := cosh s; have hc1 : 1 < c := one_lt_cosh.mpr hs.ne'
  refine ⟨fun P ⟨_, hcard, hQH, hdist⟩ v₁ hv₁ v₂ hv₂ h12 => ?_, ?_⟩
  · have hin : ∀ a ∈ P, ∀ b ∈ P, mI a b = if a = b then -1 else -c := fun a ha b hb =>
    by
      by_cases e : a = b
      · rw [if_pos e, e, mE ((hQH hb)).1]
      · rw [if_neg e]
        linarith [(hyeqi (hQH ha) (hQH hb) hs.le).mp (hdist a ha b hb e)]
    set δ := (4 * c + 1) * (c - 1) / (3 * c + 1)
    have hδ : 0 < δ := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hsδ : 0 < sqrt δ := sqrt_pos.mpr hδ
    let m : R5 → R5 := fun v => v + (-c / (3 * c + 1)) • ∑ u ∈ P.erase v, u
    have hmv : ∀ v ∈ P, ∀ w ∈ P, mI (m v) w = if w = v then δ else 0 :=
      fun v hv w hw => by
      dsimp [m]; rw [mI_al, mI_sl, mI_c (∑ u ∈ P.erase v, u) w, mI_sr]
      simp_rw [mI_c w]; have hd : 3 * c + 1 ≠ 0 := by linarith
      by_cases hwv : w = v
      · subst hwv; rw [if_pos rfl, hin w hw w hw, if_pos rfl, sum_congr rfl fun u hu => by
          rw [hin u (mem_of_mem_erase hu) w hw, if_neg (mem_erase.mp hu).1],
          Finset.sum_const, card_erase_of_mem hw, hcard, nsmul_eq_mul]
        norm_num; dsimp [δ]; field_simp [hd]; ring
      · have hwe : w ∈ P.erase v := mem_erase.mpr ⟨hwv, hw⟩
        rw [if_neg hwv, hin v hv w hw, if_neg (Ne.symm hwv), ← Finset.add_sum_erase _ _ hwe,
          hin w hw w hw, if_pos rfl, sum_congr rfl fun u hu => by
            rw [hin u (mem_of_mem_erase (mem_of_mem_erase hu)) w hw, if_neg (mem_erase.mp hu).1],
          Finset.sum_const, card_erase_of_mem hwe, card_erase_of_mem hv,
          hcard, nsmul_eq_mul]; norm_num; field_simp [hd]; ring
    have hmi : ∀ a ∈ P, ∀ b ∈ P, mI (m a) (m b) =
        if a = b then δ else -c / (3 * c + 1) * δ := fun a ha b hb => by
      change mI (m a) (b + (-c / (3 * c + 1)) • ∑ u ∈ P.erase b, u) = _
      rw [mI_c, mI_al, mI_sl, mI_c b, hmv a ha b hb, mI_c _ (m a), mI_sr]
      by_cases e : a = b
      · subst e
        have hs0 : ∑ u ∈ P.erase a, mI (m a) u = 0 :=
          sum_eq_zero fun u hu => by
            rw [hmv a ha u (mem_of_mem_erase hu), if_neg (mem_erase.mp hu).1]
        rw [if_pos rfl, if_pos rfl, hs0]; ring
      · rw [if_neg e, if_neg (Ne.symm e), zero_add,
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨e, ha⟩), hmv a ha a ha, if_pos rfl,
          sum_eq_zero fun u hu => by
            rw [hmv a ha u (mem_of_mem_erase (mem_of_mem_erase hu)),
              if_neg (mem_erase.mp hu).1], add_zero]
    exact ⟨(1 / sqrt δ) • m v₁, (1 / sqrt δ) • m v₂,
      by simp only [mI_]; rw [mI_sl, mI_c, mI_sl, mI_c,
           hmi v₁ hv₁ v₁ hv₁, if_pos rfl]; field_simp [hsδ.ne']; rw [sq_sqrt hδ.le],
      by simp only [mI_]; rw [mI_sl, mI_c, mI_sl, mI_c,
           hmi v₂ hv₂ v₂ hv₂, if_pos rfl]; field_simp [hsδ.ne']; rw [sq_sqrt hδ.le],
      fun w hw => ⟨by simp only [mI_]; rw [mI_sl, hmv v₁ hv₁ w hw]; split_ifs <;> positivity,
        by simp only [mI_]; rw [mem_erase, and_iff_left hw, mI_sl, mul_eq_zero,
             iff_false_intro (one_div_pos.mpr hsδ).ne', false_or, hmv v₁ hv₁ w hw]
           split_ifs with h <;> simp [h, hδ.ne']⟩,
      fun w hw => ⟨by simp only [mI_]; rw [mI_sl, hmv v₂ hv₂ w hw]; split_ifs <;> positivity,
        by simp only [mI_]; rw [mem_erase, and_iff_left hw, mI_sl, mul_eq_zero,
             iff_false_intro (one_div_pos.mpr hsδ).ne', false_or, hmv v₂ hv₂ w hw]
           split_ifs with h <;> simp [h, hδ.ne']⟩,
      by simp only [mI_]; rw [mI_sl, mI_c, mI_sl, mI_c,
           hmi v₁ hv₁ v₂ hv₂, if_neg h12]; dsimp [fiveCellDihedral, c]; congr 1
         field_simp [hsδ.ne', show 3 * cosh s + 1 ≠ 0 by linarith]
         rw [sq_sqrt hδ.le]⟩
  · exact sc_dr s hs
end Mathoverflow437153

/-- Disproof of the existence of a convex uniform tiling of hyperbolic 4-space with regular
5-cells and regular 600-cells as facets and a snub 24-cell as vertex figure. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437153.main) :=
  Mathoverflow437153.not_mathoverflow_437153
