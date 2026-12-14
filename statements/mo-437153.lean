import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.GroupTheory.Perm.Sign

namespace OMA.S_mo_437153

/-- The standard Minkowski bilinear form of signature `(1, 4)` on `Fin 5 → ℝ`. -/
def minkowskiInner (x y : Fin 5 → ℝ) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4

/-- The upper-sheet hyperboloid model of hyperbolic 4-space of sectional curvature `-1`. -/
def H4 : Set (Fin 5 → ℝ) :=
  {x | minkowskiInner x x = -1 ∧ 0 < x 0}

/-- Hyperbolic distance on `H4`. -/
noncomputable def hypDist (x y : Fin 5 → ℝ) : ℝ :=
  Real.arcosh (-minkowskiInner x y)

/-- A global hyperbolic isometry of `H4`. -/
def IsHypIsometry (g : (Fin 5 → ℝ) → (Fin 5 → ℝ)) : Prop :=
  (∀ x, x ∈ H4 → g x ∈ H4) ∧
  (∀ y ∈ H4, ∃ x ∈ H4, g x = y) ∧
  ∀ x y, x ∈ H4 → y ∈ H4 → hypDist (g x) (g y) = hypDist x y

/-- Closed geodesic convex hull in `H4` of a finite vertex set `P`. -/
def hypHull (P : Finset (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  {x | x ∈ H4 ∧ ∃ w : (Fin 5 → ℝ) → ℝ, (∀ v ∈ P, 0 ≤ w v) ∧ x = ∑ v ∈ P, w v • v}

/-- Metric interior of a subset `S` inside `H4`. -/
def hypInterior (S : Set (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  {x | x ∈ H4 ∧ ∃ r > 0, ∀ y ∈ H4, hypDist x y < r → y ∈ S}

/-- `F` is an exposed face of the hyperbolic polytope `P`. -/
def IsSupportingFace (P F : Finset (Fin 5 → ℝ)) : Prop :=
  F ⊆ P ∧ ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧
    (∀ v ∈ P, 0 ≤ minkowskiInner n v) ∧
    ∀ v ∈ P, v ∈ F ↔ minkowskiInner n v = 0

/-- `{u, v}` is an exposed 1-dimensional edge of the hyperbolic polytope `P`. -/
def IsPolytopeEdge (P : Finset (Fin 5 → ℝ)) (u v : Fin 5 → ℝ) : Prop :=
  u ∈ P ∧ v ∈ P ∧ u ≠ v ∧ ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧
    (∀ w ∈ P, 0 ≤ minkowskiInner n w) ∧
    ∀ w ∈ P, (w = u ∨ w = v) ↔ minkowskiInner n w = 0

/-- The vertex set of a honeycomb `T` in `H4`. -/
def honeycombVertices (T : Set (Finset (Fin 5 → ℝ))) : Set (Fin 5 → ℝ) :=
  {v | ∃ P ∈ T, v ∈ P}

/-- A locally finite face-to-face convex honeycomb of `H4` by compact geodesic convex
4-polytopes with nonempty interior and exposed vertices. -/
def IsConvexHoneycomb (T : Set (Finset (Fin 5 → ℝ))) : Prop :=
  T.Nonempty ∧
  (∀ P ∈ T, (↑P : Set (Fin 5 → ℝ)) ⊆ H4 ∧ (hypInterior (hypHull P)).Nonempty ∧
    ∀ v ∈ P, ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧
      (∀ w ∈ P, 0 ≤ minkowskiInner n w) ∧
      ∀ w ∈ P, w = v ↔ minkowskiInner n w = 0) ∧
  (∀ x ∈ H4, ∃ P ∈ T, x ∈ hypHull P) ∧
  (∀ P₁ ∈ T, ∀ P₂ ∈ T, P₁ ≠ P₂ →
    Disjoint (hypInterior (hypHull P₁)) (hypInterior (hypHull P₂))) ∧
  (∀ x ∈ H4, ∃ r > 0, {P ∈ T | ∃ y ∈ hypHull P, hypDist x y < r}.Finite) ∧
  ∀ P₁ ∈ T, ∀ P₂ ∈ T, P₁ ≠ P₂ →
    ∃ F : Finset (Fin 5 → ℝ), (∀ v, v ∈ F ↔ v ∈ P₁ ∧ v ∈ P₂) ∧
      hypHull P₁ ∩ hypHull P₂ = hypHull F ∧
      (F.Nonempty → IsSupportingFace P₁ F ∧ IsSupportingFace P₂ F)

/-- A convex uniform honeycomb of `H4`: a face-to-face locally finite convex honeycomb whose
hyperbolic isometry group acts transitively on its vertices. -/
def IsConvexUniformHoneycomb (T : Set (Finset (Fin 5 → ℝ))) : Prop :=
  IsConvexHoneycomb T ∧
  ∀ u ∈ honeycombVertices T, ∀ v ∈ honeycombVertices T,
    ∃ g : (Fin 5 → ℝ) → (Fin 5 → ℝ), IsHypIsometry g ∧ g u = v ∧
      ∀ P : Finset (Fin 5 → ℝ), P ∈ T ↔
        ∃ Q ∈ T, g '' (↑Q : Set (Fin 5 → ℝ)) = (↑P : Set (Fin 5 → ℝ))

/-- An orthonormal frame of the tangent space to `H4` at `o`. -/
def IsOrthonormalTangentFrame (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ) : Prop :=
  o ∈ H4 ∧
  (∀ i : Fin 4, minkowskiInner o (e i) = 0) ∧
  (∀ i : Fin 4, minkowskiInner (e i) (e i) = 1) ∧
  ∀ i j : Fin 4, i ≠ j → minkowskiInner (e i) (e j) = 0

/-- Exponential-map lift of a tangent vector `u` to the hyperbolic 3-sphere of radius `R`
centered at `o` in the orthonormal frame `e`. -/
noncomputable def sphereLift (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ)
    (R : ℝ) (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  fun k => Real.cosh R * o k +
    Real.sinh R * (u 0 * e 0 k + u 1 * e 1 k + u 2 * e 2 k + u 3 * e 3 k)

/-- `P` is the vertex set of a regular hyperbolic 5-cell `{3,3,3}` of edge length `s`. -/
def IsRegularFiveCell (s : ℝ) (P : Finset (Fin 5 → ℝ)) : Prop :=
  0 < s ∧ P.card = 5 ∧ (↑P : Set (Fin 5 → ℝ)) ⊆ H4 ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → hypDist x y = s

/-- Unit-sphere vertices of the regular 24-cell `{3,4,3}` in `ℝ⁴`. -/
def IsTwentyFourCellDir (u : Fin 4 → ℝ) : Prop :=
  (∃ i : Fin 4, |u i| = 1 ∧ ∀ j : Fin 4, j ≠ i → u j = 0) ∨
  ∀ i : Fin 4, |u i| = 1 / 2

/-- Unit-sphere vertices of the uniform snub 24-cell in `ℝ⁴`. -/
def IsSnub24CellDir (u : Fin 4 → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧
    |u (σ 0)| = (1 + Real.sqrt 5) / 4 ∧
    |u (σ 1)| = (Real.sqrt 5 - 1) / 4 ∧
    |u (σ 2)| = 1 / 2 ∧
    u (σ 3) = 0

/-- Unit-sphere vertices of the regular 600-cell `{3,3,5}` in `ℝ⁴`. -/
def IsSixHundredCellDir (u : Fin 4 → ℝ) : Prop :=
  IsTwentyFourCellDir u ∨ IsSnub24CellDir u

/-- `P` is the vertex set of a regular hyperbolic 600-cell `{3,3,5}` of edge length `s`. -/
def IsRegularSixHundredCell (s : ℝ) (P : Finset (Fin 5 → ℝ)) : Prop :=
  0 < s ∧ ∃ (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ) (R : ℝ),
    0 < R ∧ IsOrthonormalTangentFrame o e ∧
    (↑P : Set (Fin 5 → ℝ)) = sphereLift o e R '' {u | IsSixHundredCellDir u} ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → s ≤ hypDist x y) ∧
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ hypDist x y = s

/-- The honeycomb `T` has vertex figure congruent to `U` at vertex `v`. -/
def HasVertexFigure (U : Set (Fin 4 → ℝ)) (T : Set (Finset (Fin 5 → ℝ)))
    (v : Fin 5 → ℝ) : Prop :=
  ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ),
    0 < R ∧ IsOrthonormalTangentFrame v e ∧
    {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' U

/-- Does there exist a convex uniform tiling of hyperbolic 4-space with regular
5-cells and regular 600-cells as facets and a snub 24-cell as vertex figure? -/
theorem main :
    ∃ T : Set (Finset (Fin 5 → ℝ)),
      IsConvexUniformHoneycomb T ∧
      (∀ P ∈ T, (∃ s, IsRegularFiveCell s P) ∨ (∃ s, IsRegularSixHundredCell s P)) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSnub24CellDir u} T v := by
  sorry

end OMA.S_mo_437153
