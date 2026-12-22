import Mathlib

/-!
# Converse to Euclid's fifth postulate

Source: https://mathoverflow.net/questions/283476/converse-to-euclids-fifth-postulate
Credit: @leonidasbuechler

The question (Burns and Knieper, 1991): *Is the Euclidean plane the only complete Riemannian
manifold homeomorphic to `ℝ²` which satisfies the fifth postulate, i.e., through any point outside
a complete geodesic `γ` there passes one and only one complete geodesic which does not intersect
`γ`?* `main` states the affirmative answer.

Conventions and how the source is translated:
* A smooth surface homeomorphic to `ℝ²` is diffeomorphic to `ℝ²` (dimension 2), so the manifold is
  `ℝ² = Fin 2 → ℝ` with a smooth Riemannian metric `g`, given in the global chart by its
  coefficients `g x i j`: smooth, symmetric and positive definite at every point.
* Geodesics are the solutions `γ : ℝ → ℝ²` of the geodesic equation
  `γ̈ᵏ + Σ Γᵏᵢⱼ γ̇ⁱ γ̇ʲ = 0` with the Christoffel symbols of the Levi-Civita connection,
  `Γᵏᵢⱼ = ½ Σₗ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)`. A *complete geodesic* is a geodesic defined on all of
  `ℝ`; it is required to be non-constant (`γ̇(0) ≠ 0`; geodesics have constant speed, so this is the
  same as non-constant).
* *Complete* manifold: by Hopf-Rinow, metric completeness is equivalent to geodesic completeness,
  stated here as: for every point `p` and vector `v` there is a geodesic `γ : ℝ → ℝ²` with
  `γ 0 = p`, `γ̇ 0 = v`.
* *One and only one complete geodesic through `p`*: there is a complete geodesic `σ` with
  `σ 0 = p` whose image misses the image of `γ`, and every complete geodesic `τ` with `τ 0 = p`
  whose image misses the image of `γ` is a reparametrisation `τ t = σ (a t)`, `a ≠ 0` (a geodesic
  through `p` counts once, whatever its affine parametrisation and orientation).
* *Is the Euclidean plane*: `(ℝ², g)` is isometric to the Euclidean plane, i.e. there is a smooth
  bijection `φ : ℝ² → ℝ²` with `φ^* (Euclidean metric) = g`, that is
  `g x i j = ⟪Dφ(x) eᵢ, Dφ(x) eⱼ⟫`. (Such a `φ` is a local diffeomorphism since `g` is positive
  definite, hence a diffeomorphism; for complete simply connected surfaces this is the same as
  curvature `≡ 0`, the source's "does the fifth postulate force the curvature to be zero?".)
-/

namespace OMA.S_mo_283476

/-- A smooth Riemannian metric on `ℝ² = Fin 2 → ℝ`, given by its coefficients in the global
chart: smooth, symmetric and positive definite at every point. -/
def IsRiemannianMetric (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun x => g x i j) ∧
  (∀ x i j, g x i j = g x j i) ∧
  (∀ x, (Matrix.of (g x)).PosDef)

/-- The partial derivative `∂ₗ gᵢⱼ` at `x`. -/
noncomputable def dg (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (l i j : Fin 2) : ℝ :=
  fderiv ℝ (fun y => g y i j) x (Pi.single l 1)

/-- The Christoffel symbol `Γᵏᵢⱼ(x) = ½ Σₗ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)`. -/
noncomputable def christoffel (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ)
    (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2,
    (Matrix.of (g x))⁻¹ k l * (dg g x i j l + dg g x j i l - dg g x l i j)

/-- `γ : ℝ → ℝ²` is a geodesic of `g` defined on all of `ℝ`: it is `C²` and solves the geodesic
equation `γ̈ᵏ + Σᵢⱼ Γᵏᵢⱼ(γ) γ̇ⁱ γ̇ʲ = 0` at every time. -/
def IsGeodesic (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  ContDiff ℝ 2 γ ∧
  ∀ t : ℝ, ∀ k : Fin 2,
    deriv (deriv fun s => γ s k) t +
      ∑ i : Fin 2, ∑ j : Fin 2,
        christoffel g (γ t) k i j * deriv (fun s => γ s i) t * deriv (fun s => γ s j) t = 0

/-- A complete geodesic: a non-constant geodesic defined on all of `ℝ`. -/
def IsCompleteGeodesic (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  IsGeodesic g γ ∧ deriv γ 0 ≠ 0

/-- Geodesic completeness (equivalent to metric completeness by Hopf-Rinow). -/
def IsGeodesicallyComplete (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ p v : Fin 2 → ℝ, ∃ γ : ℝ → Fin 2 → ℝ, IsGeodesic g γ ∧ γ 0 = p ∧ deriv γ 0 = v

/-- Playfair's fifth postulate: through every point `p` outside a complete geodesic `γ` there
passes one and only one (up to reparametrisation) complete geodesic not meeting `γ`. -/
def FifthPostulate (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ γ : ℝ → Fin 2 → ℝ, IsCompleteGeodesic g γ → ∀ p ∉ Set.range γ,
    ∃ σ : ℝ → Fin 2 → ℝ, IsCompleteGeodesic g σ ∧ σ 0 = p ∧
      Disjoint (Set.range σ) (Set.range γ) ∧
      ∀ τ : ℝ → Fin 2 → ℝ, IsCompleteGeodesic g τ → τ 0 = p →
        Disjoint (Set.range τ) (Set.range γ) → ∃ a : ℝ, a ≠ 0 ∧ ∀ t, τ t = σ (a * t)

/-- `(ℝ², g)` is isometric to the Euclidean plane: some smooth bijection `φ` pulls the Euclidean
metric back to `g`. -/
def IsEuclideanPlane (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∃ φ : (Fin 2 → ℝ) → (Fin 2 → ℝ), Function.Bijective φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
    ∀ x i j, g x i j =
      ∑ k : Fin 2, fderiv ℝ φ x (Pi.single i 1) k * fderiv ℝ φ x (Pi.single j 1) k

/-- Converse to Euclid's fifth postulate (Burns-Knieper): a complete Riemannian metric on `ℝ²`
satisfying the fifth postulate is the Euclidean plane. -/
theorem main : ∀ g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
    IsRiemannianMetric g → IsGeodesicallyComplete g → FifthPostulate g → IsEuclideanPlane g := by
  sorry

end OMA.S_mo_283476
