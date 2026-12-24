import Mathlib

/-!
MathOverflow 366980
Source: https://mathoverflow.net/questions/366980/an-explicit-maybe-algebraic-isometric-embedding-of-the-double-torus-with-const
Credit: @asieke

Question: is there an explicit isometric embedding of a genus 2 surface with a metric of
constant curvature -1 into a finite dimensional Hilbert space?

Answer formalized here: yes. The theorem `main` has no hypotheses and all geometric inputs are
written down with numerical values.

* `Surface` is a subset of `ℝ⁴` given by polynomial equations and inequalities. It consists of four
  copies of the right-angled hexagon which in the Klein disc is `|x| ≤ 4/5`, `0 ≤ y ≤ 4/5`,
  `|x| + y ≤ 5/4`, glued along their sides. The copies are numbered by the signs of `u` and `v`;
  `u` vanishes on three alternate sides (first colour) and `v` on the other three (second colour).
* `surfaceDist` is the hyperbolic distance after unfolding across sides, cut off at `1/16`.
* `surfaceAtlas` consists of `2000000` hyperbolic discs of radius `1/32`. Their centres are the
  points of a grid, their charts are compositions of at most two reflections with a translation, and
  the parameters are `R = 1/64`, `ε = 1/64000000`, `s = 1/10^13`.
* `AtlasData.embedding` is a closed formula (elementary functions, a standard smooth step, and two
  one-variable quadratures). The target has dimension
  `2000000 * (7 + 2000000 * 4) * 2 = 32000028000000`.

`main` says that `surfaceDist` is a metric of constant curvature `-1` on `Surface`, that `Surface`
is a closed orientable surface of genus 2 (it has an oriented triangulation with `V - E + F = -2`),
and that `surfaceAtlas.embedding` is a smooth isometric embedding.

All notions below (curvature, smoothness, isometry in the Riemannian sense) only use distances of
nearby points, so the cutoff of the distance plays no role for them.
-/

open UpperHalfPlane Metric Finset
open scoped ContDiff

noncomputable section

namespace OMA.S_mo_366980

/-! ### The notions in the question -/

/-- `φ` maps the hyperbolic disc of centre `z` and radius `r` isometrically onto the disc of
centre `φ z` and radius `r` in `M`. -/
def IsLocalParam {M : Type*} [MetricSpace M] (φ : ℍ → M) (z : ℍ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ a ∈ ball z r, ∀ b ∈ ball z r, dist (φ a) (φ b) = dist a b) ∧
    φ '' ball z r = ball (φ z) r

/-- Constant curvature `-1`: every point is the centre of a disc isometric to a disc of the
hyperbolic plane. -/
def HasCurvatureNegOne (M : Type*) [MetricSpace M] : Prop :=
  ∀ x : M, ∃ (φ : ℍ → M) (z : ℍ) (r : ℝ), φ z = x ∧ IsLocalParam φ z r

/-- A finite oriented triangulated closed connected surface with vertex set `V` and set of
triangles `F`. The vertices of the triangle `f` are `t f 0, t f 1, t f 2`, in this cyclic order. -/
structure TriangulatedSurface (V F : Type) where
  /-- the vertices of a triangle -/
  t : F → Fin 3 → V
  /-- the three vertices of a triangle are different -/
  vertices_ne : ∀ f, Function.Injective (t f)
  /-- a triangle is determined by its set of vertices -/
  triangles_ne : Function.Injective fun f => Set.range (t f)
  /-- every edge of a triangle belongs to exactly one other triangle, which induces the opposite
  orientation on it: the surface is closed and oriented -/
  edges : ∀ f i, ∃! e : F × Fin 3, t e.1 e.2 = t f (i + 1) ∧ t e.1 (e.2 + 1) = t f i
  /-- the triangles around a vertex form one cycle: one gets from each of them to each other one by
  crossing edges which contain the vertex -/
  links : ∀ d e : F × Fin 3, t d.1 d.2 = t e.1 e.2 →
    Relation.ReflTransGen (fun d e : F × Fin 3 =>
      t e.1 e.2 = t d.1 d.2 ∧ t e.1 (e.2 + 1) = t d.1 (d.2 + 2)) d e
  /-- a nonempty set of vertices which is closed under passing to neighbours is everything -/
  connected : ∀ S : Set V, S.Nonempty → (∀ f i, t f i ∈ S → t f (i + 1) ∈ S) → S = Set.univ

/-- The polyhedron of a triangulated surface, in barycentric coordinates: weights on the vertices
which are nonnegative, have sum `1`, and vanish outside of the vertices of some triangle. -/
def TriangulatedSurface.polyhedron {V F : Type} [Fintype V] (K : TriangulatedSurface V F) :
    Set (V → ℝ) :=
  {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ ∃ f, ∀ v, w v ≠ 0 → ∃ i, K.t f i = v}

/-- `M` is a closed connected orientable surface of genus `g`: it is homeomorphic to a finite
oriented triangulated closed connected surface with Euler characteristic `V - E + F = 2 - 2 g`.
(Each triangle has three edges, each edge is in two triangles, hence `2 E = 3 F`.) -/
def IsGenus (g : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (K : TriangulatedSurface V F) (E : ℕ),
    2 * E = 3 * Fintype.card F ∧
    (Fintype.card V : ℤ) - E + Fintype.card F = 2 - 2 * g ∧ Nonempty (M ≃ₜ K.polyhedron)

/-- `M` is a closed connected orientable surface of genus 2. -/
def IsGenusTwo (M : Type*) [TopologicalSpace M] : Prop := IsGenus 2 M

/-- `F` is a topological embedding which, in every isometric parametrization by a hyperbolic disc,
is smooth and pulls the Euclidean metric back to `(dx² + dy²) / y²`. -/
def IsSmoothIsometricEmbedding {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : M → E) : Prop :=
  Topology.IsEmbedding F ∧
    ∀ (φ : ℍ → M) (z : ℍ) (r : ℝ), IsLocalParam φ z r →
      ContDiffAt ℝ ∞ (fun w : ℂ => F (φ (ofComplex w))) (z : ℂ) ∧
      ∀ v : ℂ, ‖fderiv ℝ (fun w : ℂ => F (φ (ofComplex w))) (z : ℂ) v‖ = ‖v‖ / z.im

/-! ### The hyperbolic plane in coordinates -/

/-- Hyperboloid coordinates of a point of the hyperbolic plane; the base point is `I`. -/
def hT (z : ℍ) : ℝ := (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)
/-- Second hyperboloid coordinate. -/
def hA (z : ℍ) : ℝ := (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)
/-- Third hyperboloid coordinate. -/
def hB (z : ℍ) : ℝ := z.re / z.im

/-- The point of the hyperbolic plane with hyperboloid coordinates `(T, A, B)`. -/
def ofHyperboloid (T A B : ℝ) : ℍ := ofComplex (⟨B / (T - A), 1 / (T - A)⟩ : ℂ)

/-- The point of the hyperbolic plane with Klein coordinates `(x, y)`, `x² + y² < 1`. -/
def ofKlein (x y : ℝ) : ℍ :=
  ofComplex (⟨y / (1 - x), Real.sqrt (1 - x ^ 2 - y ^ 2) / (1 - x)⟩ : ℂ)

/-- The isometry `z ↦ (z - Re w) / Im w` of the hyperbolic plane; it maps `w` to `I`. -/
def toI (w z : ℍ) : ℍ := ofComplex (⟨(z.re - w.re) / w.im, z.im / w.im⟩ : ℂ)

/-- A linear form `t T + a A + b B` in the hyperboloid coordinates; its zero set is a geodesic. -/
structure Form where
  /-- coefficient of `T` -/
  t : ℝ
  /-- coefficient of `A` -/
  a : ℝ
  /-- coefficient of `B` -/
  b : ℝ

/-- The value of a form at a point. -/
def Form.val (n : Form) (z : ℍ) : ℝ := n.t * hT z + n.a * hA z + n.b * hB z
/-- The Lorentz norm of a form. -/
def Form.N (n : Form) : ℝ := n.a ^ 2 + n.b ^ 2 - n.t ^ 2
/-- The reflection in the geodesic `n = 0`. -/
def Form.refl (n : Form) (z : ℍ) : ℍ :=
  ofHyperboloid (hT z + 2 * n.val z / n.N * n.t) (hA z - 2 * n.val z / n.N * n.a)
    (hB z - 2 * n.val z / n.N * n.b)

/-! ### The surface -/

/-- The sides of the hexagon of the first colour: `y = 0`, `4x + 4y = 5`, `-4x + 4y = 5`. -/
def fa : Fin 3 → Form := ![⟨0, 0, 1⟩, ⟨5, -4, -4⟩, ⟨5, 4, -4⟩]
/-- The sides of the hexagon of the second colour: `y = 4/5`, `x = 4/5`, `x = -4/5`. -/
def fb : Fin 3 → Form := ![⟨4, 0, -5⟩, ⟨4, -5, 0⟩, ⟨4, 5, 0⟩]

/-- The surface: `(x, y)` is a point of the hexagon, and the signs of `u` and `v` number the four
copies. `u² = y (5 - 4x - 4y) (5 + 4x - 4y)` vanishes on the sides of the first colour, and
`v² = (4 - 5y) (4 - 5x) (4 + 5x)` on those of the second colour. -/
structure Surface where
  /-- first Klein coordinate -/
  x : ℝ
  /-- second Klein coordinate -/
  y : ℝ
  /-- first sheet coordinate -/
  u : ℝ
  /-- second sheet coordinate -/
  v : ℝ
  hx : |x| ≤ 4 / 5
  hy : 0 ≤ y ∧ y ≤ 4 / 5
  hxy : |x| + y ≤ 5 / 4
  hu : u ^ 2 = y * ((5 - 4 * x - 4 * y) * (5 + 4 * x - 4 * y))
  hv : v ^ 2 = (4 - 5 * y) * ((4 - 5 * x) * (4 + 5 * x))

/-- The point of the hexagon below a point of the surface. -/
def Surface.pt (q : Surface) : ℍ := ofKlein q.x q.y

/-- Minimum of three numbers. -/
def min3 (g : Fin 3 → ℝ) : ℝ := min (min (g 0) (g 1)) (g 2)

/-- `cosh d(z, R w) - cosh d(z, w)` for the reflection `R` in the geodesic `f i = 0`. -/
def pr (f : Fin 3 → Form) (z w : ℍ) (i : Fin 3) : ℝ := 2 / (f i).N * ((f i).val z * (f i).val w)

/-- The correction of `cosh` of the distance for two points with sheet coordinates `a` and `b`: if
these have opposite signs, then one has to cross one of the sides `f 0, f 1, f 2`. -/
def cross (f : Fin 3 → Form) (z w : ℍ) (a b : ℝ) : ℝ :=
  if 0 ≤ a * b then 0 else min3 (pr f z w)

/-- `cosh` of the hyperbolic distance after unfolding. -/
def coshDist (q q' : Surface) : ℝ :=
  Real.cosh (dist q.pt q'.pt) + cross fa q.pt q'.pt q.u q'.u + cross fb q.pt q'.pt q.v q'.v

/-- The distance of the surface: the hyperbolic distance, cut off at `1/16`. -/
def surfaceDist (q q' : Surface) : ℝ := min (Real.arcosh (coshDist q q')) (1 / 16)

/-! ### The formula -/

/-- The angle profile: `0` for `t ≤ cosh (R/2)` and `π/2` for `t ≥ cosh (3R/4)`. -/
def angle (R t : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition
    ((t - Real.cosh (R / 2)) / (Real.cosh (3 * R / 4) - Real.cosh (R / 2)))

/-- The data which enter the formula: a finite number of discs with centres `p 0, …, p (N-1)` and
charts `e 0, …, e (N-1)`, the distance function `d`, and three numbers. -/
structure AtlasData (M : Type*) where
  /-- distance -/
  d : M → M → ℝ
  /-- number of discs -/
  N : ℕ
  /-- centres -/
  p : ℕ → M
  /-- charts -/
  e : ℕ → M → ℍ
  /-- radius -/
  R : ℝ
  /-- first small parameter -/
  ε : ℝ
  /-- second small parameter -/
  s : ℝ

namespace AtlasData

variable {M : Type*} (D : AtlasData M)

/-- `α_i(x) = angle (cosh d(x, p_i))`. -/
def α (i : ℕ) (x : M) : ℝ := angle D.R (Real.cosh (D.d x (D.p i)))

/-- The weights `ρ_j = sin α_0 ⋯ sin α_{j-1} cos α_j`; their squares add up to `1`. -/
def ρ (j : ℕ) (x : M) : ℝ := (∏ i ∈ range j, Real.sin (D.α i x)) * Real.cos (D.α j x)

/-- Hyperboloid coordinates of the centre `p i` in the chart `e j` (zero if it is far away or
if `j < i`). -/
def vT (j i : ℕ) : ℝ := if i ≤ j ∧ D.d (D.p i) (D.p j) < 2 * D.R then hT (D.e j (D.p i)) else 0
/-- Second coordinate. -/
def vA (j i : ℕ) : ℝ := if i ≤ j ∧ D.d (D.p i) (D.p j) < 2 * D.R then hA (D.e j (D.p i)) else 0
/-- Third coordinate. -/
def vB (j i : ℕ) : ℝ := if i ≤ j ∧ D.d (D.p i) (D.p j) < 2 * D.R then hB (D.e j (D.p i)) else 0

/-- `K_j = ε ∑_i |v_{ji}|²`. -/
def K (j : ℕ) : ℝ := D.ε * ∑ i ∈ range D.N, (D.vT j i ^ 2 + D.vA j i ^ 2 + D.vB j i ^ 2)

/-- First quadrature. -/
def W (j : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..t,
    Real.sqrt ((1 - D.K j) * ((3 - u ^ 2) * (1 + u ^ 2) / (4 * u ^ 4)) - 2 * D.K j)

/-- Second quadrature. -/
def w (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.sqrt (D.ε - (7 + 4 * D.N) * D.s ^ 2 * deriv (angle D.R) u ^ 2)

/-- The seven basic local functions, in terms of hyperboloid coordinates `(T, A, B)`. -/
def basic (j : ℕ) (T A B : ℝ) : Fin 7 → ℝ :=
  ![Real.sqrt (1 - D.K j - D.s ^ 2) * (A / T),
    Real.sqrt (1 - D.K j - D.s ^ 2) * (B / T),
    D.s * (A / T),
    D.s * (B / T),
    Real.sqrt (1 - D.K j) * ((A ^ 2 - B ^ 2) / (2 * T)),
    Real.sqrt (1 - D.K j) * (A * B / T),
    D.W j T]

/-- The four local functions which compensate the cutoff around `p i`. -/
def corr (j i : ℕ) (T A B : ℝ) : Fin 4 → ℝ :=
  ![D.w (T * D.vT j i - A * D.vA j i - B * D.vB j i),
    Real.sqrt D.ε * (D.vT j i * A + D.vA j i * T),
    Real.sqrt D.ε * (D.vT j i * B + D.vB j i * T),
    Real.sqrt D.ε * (D.vA j i * B - D.vB j i * A)]

/-- All local functions for the disc `j`. -/
def loc (j : ℕ) (x : M) : Fin 7 ⊕ (Fin D.N × Fin 4) → ℝ
  | Sum.inl k => D.basic j (hT (D.e j x)) (hA (D.e j x)) (hB (D.e j x)) k
  | Sum.inr (i, k) => D.corr j i (hT (D.e j x)) (hA (D.e j x)) (hB (D.e j x)) k

/-- The index set of the coordinates of the target space. -/
abbrev Index : Type := Fin D.N × (Fin 7 ⊕ (Fin D.N × Fin 4)) × Fin 2

/-- The explicit isometric embedding: its coordinates are
`s ρ_j cos (f_{jk} / s)` and `s ρ_j sin (f_{jk} / s)`. -/
def embedding (x : M) : EuclideanSpace ℝ D.Index :=
  WithLp.toLp 2 fun q =>
    D.s * D.ρ q.1 x *
      (if q.2.2 = 0 then Real.cos (D.loc q.1 x q.2.1 / D.s)
        else Real.sin (D.loc q.1 x q.2.1 / D.s))

end AtlasData

/-! ### The numerical atlas of the surface -/

/-- `1` for nonnegative and `-1` for negative numbers. -/
def sgn (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

/-- First coordinate of the `k`-th centre; `k % 1000` numbers the columns of the grid. -/
def gridX (k : ℕ) : ℝ := (2 * (k % 1000 : ℕ) + 1) / 1250 - 4 / 5

/-- Second coordinate of the `k`-th centre; `k / 1000 % 500` numbers the rows of the grid. -/
def gridY (k : ℕ) : ℝ := min ((2 * (k / 1000 % 500 : ℕ) + 1) / 1250) (5 / 4 - |gridX k|)

/-- The point of the surface over the point `(x, y)` of the hexagon, on the sheet with signs `σ`
and `τ`. -/
def Surface.over (x y σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (hx : |x| ≤ 4 / 5)
    (hy : 0 ≤ y ∧ y ≤ 4 / 5) (hxy : |x| + y ≤ 5 / 4) : Surface where
  x := x
  y := y
  u := σ * Real.sqrt (y * ((5 - 4 * x - 4 * y) * (5 + 4 * x - 4 * y)))
  v := τ * Real.sqrt ((4 - 5 * y) * ((4 - 5 * x) * (4 + 5 * x)))
  hx := hx
  hy := hy
  hxy := hxy
  hu := by
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt]
    exact mul_nonneg hy.1 (mul_nonneg (by linarith [le_abs_self x]) (by linarith [neg_abs_le x]))
  hv := by
    rw [mul_pow, hτ, one_mul, Real.sq_sqrt]
    exact mul_nonneg (by linarith [hy.2]) (mul_nonneg
      (by linarith [le_abs_self x]) (by linarith [neg_abs_le x]))

/-- The centres of the discs. There are `1000 * 500` grid points on each of the four sheets; the
signs of the sheet are given by the parities of `k / 500000` and `k / 1000000`. -/
def centre (k : ℕ) : Surface := by
  have gridX_abs (k : ℕ) : |gridX k| ≤ 4 / 5 := by
    have h : ((k % 1000 : ℕ) : ℝ) ≤ 999 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt k (by norm_num))
    have h0 : (0 : ℝ) ≤ ((k % 1000 : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold gridX
    rw [abs_le]
    constructor <;> linarith
  have gridY_mem (k : ℕ) : 0 ≤ gridY k ∧ gridY k ≤ 4 / 5 := by
    have h : ((k / 1000 % 500 : ℕ) : ℝ) ≤ 499 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt (k / 1000) (by norm_num))
    have h0 : (0 : ℝ) ≤ ((k / 1000 % 500 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 := gridX_abs k
    unfold gridY
    constructor
    · apply le_min <;> linarith
    · exact (min_le_left _ _).trans (by linarith)
  have gridXY (k : ℕ) : |gridX k| + gridY k ≤ 5 / 4 := by
    have : gridY k ≤ 5 / 4 - |gridX k| := min_le_right _ _
    linarith
  have neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact Surface.over (gridX k) (gridY k) ((-1) ^ (k / 500000)) ((-1) ^ (k / 1000000))
    (neg_one_pow_sq _) (neg_one_pow_sq _) (gridX_abs k) (gridY_mem k) (gridXY k)

/-- The side of the first colour across which one unfolds near `(x, y)`. -/
def sideA (x y : ℝ) : Fin 3 := if y < 1 / 4 then 0 else if 0 ≤ x then 1 else 2

/-- The side of the second colour across which one unfolds near `(x, y)`. -/
def sideB (x y : ℝ) : Fin 3 := if 13 / 20 < y then 0 else if 0 ≤ x then 1 else 2

/-- The point `q` after unfolding into the sheet of `w`: if the sheet coordinates have opposite
signs, then one reflects in the corresponding side near `w`. -/
def unfoldAt (w q : Surface) : ℍ :=
  if sgn w.u * q.u < 0 then
    (fa (sideA w.x w.y)).refl
      (if sgn w.v * q.v < 0 then (fb (sideB w.x w.y)).refl q.pt else q.pt)
  else if sgn w.v * q.v < 0 then (fb (sideB w.x w.y)).refl q.pt else q.pt

/-- The chart around `w`; it maps `w` to `I`. -/
def chart (w q : Surface) : ℍ := toI w.pt (unfoldAt w q)

/-- The atlas of the surface, with numerical parameters. -/
def surfaceAtlas : AtlasData Surface where
  d := surfaceDist
  N := 2000000
  p := centre
  e := fun k => chart (centre k)
  R := 1 / 64
  ε := 1 / 64000000
  s := 1 / 10 ^ 13

/-- The explicit distance `surfaceDist` is a metric of constant curvature `-1` on the closed genus 2
surface `Surface`, and the explicit map `surfaceAtlas.embedding` is a smooth isometric embedding of
this surface into a Euclidean space of dimension `32000028000000`. -/
theorem main : ∃ _ : MetricSpace Surface, (∀ q q' : Surface, dist q q' = surfaceDist q q') ∧
    IsGenusTwo Surface ∧ HasCurvatureNegOne Surface ∧
      IsSmoothIsometricEmbedding surfaceAtlas.embedding := by
  sorry

end OMA.S_mo_366980
