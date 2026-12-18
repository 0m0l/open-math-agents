import Mathlib

/-!
# Generalized flag complex?

Source: https://mathoverflow.net/questions/139274

Anton Petrunin asks whether, when gluing an `n`-dimensional colored simplicial complex `K` from
copies of a spherical Coxeter simplex `Δ` (such as the quotient `Δ_n = S^n / S_{n+2}`) so that
vertex colors match, the `CAT(1)` property of the resulting piecewise spherical space can be
characterized by a combinatorial condition analogous to the flag condition for right-angled
simplices (namely, forbidding a finite family of finite subcomplexes).

We formalize:
- The spherical Coxeter simplex `Δ_n = S^n / S_{n+2}` realized as the fundamental chamber of the
  symmetric group `S_{n+2}` acting by coordinate permutations on the unit sphere `S^n` inside the
  zero-sum hyperplane `{x ∈ ℝ^{n+2} | ∑ i, x_i = 0}`, with vertices `coxeterVertex n c`
  indexed by color `c : Fin (n + 1)`.
- Finite colored `n`-dimensional simplicial complexes `FinColoredComplex n` with proper vertex
  colorings into `Fin (n + 1)` and purity `IsPure` (every simplex lies in an `n`-simplex).
- The geometric realization `Realization K` with Bridson–Haefliger's intrinsic piecewise spherical
  metric `psEDist K` (the infimum of lengths of finite chains stepping within shared simplices).
- The `CAT(1)` comparison condition `IsCAT1 K` (every pair of points at distance `< π` is joined
  by a unit-speed geodesic, and every geodesic triangle of perimeter `< 2π` is no thicker than its
  comparison triangle in `S^2`).
- Color-preserving induced subcomplex embeddings `HasInducedSubcomplex K H`.

The theorem states that for every `n ≥ 2`, no family `F` of finite colored simplicial complexes
(finite or infinite) can characterize `IsCAT1` on pure `n`-dimensional complexes glued from `Δ_n`
by forbidding members of `F` as induced subcomplexes.
-/

namespace OMA.S_mo_139274

/-- The `c`-th vertex of the fundamental spherical Coxeter simplex `Δ_n = S^n / S_{n+2}` inside
the zero-sum hyperplane of `EuclideanSpace ℝ (Fin (n + 2))`. Its first `c + 1` coordinates are
positive and equal, its remaining `n + 1 - c` coordinates are negative and equal, the coordinates
sum to `0`, and its Euclidean norm is `1`. -/
noncomputable def coxeterVertex (n : ℕ) (c : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  let k : ℕ := c.val + 1
  let m : ℕ := n + 1 - c.val
  let denom : ℝ := Real.sqrt ((k * m * (n + 2) : ℕ) : ℝ)
  WithLp.equiv 2 (Fin (n + 2) → ℝ) |>.symm fun i =>
    if i.val ≤ c.val then (m : ℝ) / denom else -(k : ℝ) / denom

/-- A finite colored simplicial complex with vertex colors in `Fin (n + 1)`, so that every simplex
has pairwise distinct vertex colors and corresponds to a face of `Δ_n`. -/
structure FinColoredComplex (n : ℕ) where
  numVertices : ℕ
  color : Fin numVertices → Fin (n + 1)
  simplices : Set (Finset (Fin numVertices))
  nonempty_of_mem : ∀ {σ}, σ ∈ simplices → σ.Nonempty
  down_closed : ∀ {σ τ}, σ ∈ simplices → τ ⊆ σ → τ.Nonempty → τ ∈ simplices
  color_injOn : ∀ {σ}, σ ∈ simplices → Set.InjOn color (σ : Set (Fin numVertices))
  singleton_mem : ∀ v : Fin numVertices, ({v} : Finset (Fin numVertices)) ∈ simplices

/-- A colored simplicial complex is pure `n`-dimensional if it is nonempty and every simplex is
contained in an `n`-simplex (a simplex of cardinality `n + 1`, glued from a copy of `Δ_n`). -/
def FinColoredComplex.IsPure {n : ℕ} (K : FinColoredComplex n) : Prop :=
  K.simplices.Nonempty ∧
  ∀ σ ∈ K.simplices, ∃ τ ∈ K.simplices, σ ⊆ τ ∧ τ.card = n + 1

/-- `H` embeds into `K` as a color-preserving induced (full) subcomplex. -/
def HasInducedSubcomplex {n : ℕ} (K H : FinColoredComplex n) : Prop :=
  ∃ f : Fin H.numVertices → Fin K.numVertices,
    Function.Injective f ∧
    (∀ v, K.color (f v) = H.color v) ∧
    (∀ σ : Finset (Fin H.numVertices), σ ∈ H.simplices ↔ σ.image f ∈ K.simplices)

/-- A point of the piecewise spherical geometric realization `|K|` glued from copies of `Δ_n`,
represented by nonnegative spherical barycentric coordinates supported on a simplex of `K`. -/
structure Realization {n : ℕ} (K : FinColoredComplex n) where
  coord : Fin K.numVertices → ℝ
  nonneg : ∀ v, 0 ≤ coord v
  support_mem : (Finset.univ.filter fun v => coord v ≠ 0) ∈ K.simplices
  norm_eq_one : ‖∑ v : Fin K.numVertices, coord v • coxeterVertex n (K.color v)‖ = 1

/-- The image of a point of `|K|` inside the model simplex `Δ_n ⊆ EuclideanSpace ℝ (Fin (n + 2))`. -/
noncomputable def modelEmbed {n : ℕ} (K : FinColoredComplex n) (x : Realization K) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  ∑ v : Fin K.numVertices, x.coord v • coxeterVertex n (K.color v)

/-- Two points of `|K|` lie in a common closed simplex of `K`. -/
def SameSimplex {n : ℕ} (K : FinColoredComplex n) (x y : Realization K) : Prop :=
  (Finset.univ.filter fun v => x.coord v ≠ 0) ∪ (Finset.univ.filter fun v => y.coord v ≠ 0) ∈
    K.simplices

/-- Spherical distance `arccos ⟪u, v⟫` between unit vectors in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def sphereDist {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.arccos (inner ℝ u v)

/-- Spherical distance between two points of `|K|` inside a shared copy of `Δ_n`. -/
noncomputable def simplexDist {n : ℕ} (K : FinColoredComplex n) (x y : Realization K) : ℝ :=
  sphereDist (modelEmbed K x) (modelEmbed K y)

/-- A finite chain (`m`-string in the sense of Bridson–Haefliger) from `x` to `y` in `|K|`, where
each consecutive pair lies in a common simplex of `K`. -/
inductive Chain {n : ℕ} (K : FinColoredComplex n) : Realization K → Realization K → Type
  | nil (x : Realization K) : Chain K x x
  | cons {x y z : Realization K} (h : SameSimplex K x y) (c : Chain K y z) : Chain K x z

/-- Total spherical length of a finite chain in `|K|`. -/
noncomputable def Chain.length {n : ℕ} {K : FinColoredComplex n} :
    {x y : Realization K} → Chain K x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons (x := x) (y := y) _ c => simplexDist K x y + c.length

/-- The intrinsic piecewise spherical extended distance on `|K|` (Bridson–Haefliger I.7.4). -/
noncomputable def psEDist {n : ℕ} (K : FinColoredComplex n)
    (x y : Realization K) : ENNReal :=
  ⨅ (c : Chain K x y), ENNReal.ofReal c.length

/-- A unit-speed geodesic segment of length `L` from `x` to `y` in `(|K|, psEDist K)`. -/
def IsGeodesic {n : ℕ} (K : FinColoredComplex n) (L : ℝ) (x y : Realization K)
    (γ : ℝ → Realization K) : Prop :=
  0 ≤ L ∧ γ 0 = x ∧ γ L = y ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
    psEDist K (γ s) (γ t) = ENNReal.ofReal |t - s|

/-- A unit-speed spherical geodesic segment of length `L` from `u` to `v` on the unit 2-sphere
`S^2 ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def IsSphereGeodesic (L : ℝ) (u v : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 ≤ L ∧ γ 0 = u ∧ γ L = v ∧
  (∀ t : ℝ, 0 ≤ t → t ≤ L → ‖γ t‖ = 1) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
    sphereDist (γ s) (γ t) = |t - s|

/-- The piecewise spherical complex `|K|` is `CAT(1)`: every pair of points at distance `< π` is
joined by a unit-speed geodesic, and every geodesic triangle of perimeter `< 2π` satisfies the
spherical triangle comparison inequality against comparison triangles on `S^2`. -/
def IsCAT1 {n : ℕ} (K : FinColoredComplex n) : Prop :=
  (∀ x y : Realization K, psEDist K x y < ENNReal.ofReal Real.pi →
    ∃ γ : ℝ → Realization K, IsGeodesic K (psEDist K x y).toReal x y γ) ∧
  (∀ (p q r : Realization K) (a b c : ℝ) (γpq γqr γrp : ℝ → Realization K),
    IsGeodesic K a p q γpq →
    IsGeodesic K b q r γqr →
    IsGeodesic K c r p γrp →
    a + b + c < 2 * Real.pi →
    ∀ (p' q' r' : EuclideanSpace ℝ (Fin 3))
      (γpq' γqr' γrp' : ℝ → EuclideanSpace ℝ (Fin 3)),
      ‖p'‖ = 1 → ‖q'‖ = 1 → ‖r'‖ = 1 →
      IsSphereGeodesic a p' q' γpq' →
      IsSphereGeodesic b q' r' γqr' →
      IsSphereGeodesic c r' p' γrp' →
      (∀ s t : ℝ, 0 ≤ s → s ≤ a → 0 ≤ t → t ≤ b →
        psEDist K (γpq s) (γqr t) ≤ ENNReal.ofReal (sphereDist (γpq' s) (γqr' t))) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ b → 0 ≤ t → t ≤ c →
        psEDist K (γqr s) (γrp t) ≤ ENNReal.ofReal (sphereDist (γqr' s) (γrp' t))) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ c → 0 ≤ t → t ≤ a →
        psEDist K (γrp s) (γpq t) ≤ ENNReal.ofReal (sphereDist (γrp' s) (γpq' t))))

/-- For every `n ≥ 2`, there is no family `F` of finite colored simplicial complexes such that a
finite pure `n`-dimensional colored simplicial complex glued from copies of `Δ_n = S^n / S_{n+2}`
is `CAT(1)` if and only if it contains no induced subcomplex isomorphic to any member of `F`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ¬ ∃ (F : Set (FinColoredComplex n)),
        ∀ K : FinColoredComplex n, K.IsPure →
          (IsCAT1 K ↔ ∀ H ∈ F, ¬ HasInducedSubcomplex K H) := by
  sorry

end OMA.S_mo_139274
