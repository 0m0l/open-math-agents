import Mathlib

/-!
# Compact negatively curved Einstein manifolds with isomorphic fundamental groups (Schoen–Yau Problem 13)

Source: https://mathoverflow.net/questions/184965
Citing Problem 13 from the Problem Section of Schoen and Yau, *Lectures on Differential Geometry*,
page 281:

"Let `M₁` and `M₂` be compact Einstein manifolds with negative curvature. Suppose that
`π₁(M₁) = π₁(M₂)` and `dim M₁ ≥ 3`. Is `M₁` isometric to `M₂`?"

Formalization notes:
* We model `M₁` and `M₂` as closed (compact, connected, boundaryless) smooth manifolds of
  dimensions `n₁ ≥ 3` and `n₂ ≥ 1` respectively, endowed with smooth Riemannian metrics
  `g₁`, `g₂` (`ContMDiffRiemannianMetric` of class `∞`).
* The Einstein condition (`Ric = λ g` with `λ < 0`) is stated directly in the smooth chart
  coordinates given by `extChartAt (𝓡 n) x`, using the coordinate pullback metric matrix
  and the explicit coordinate Ricci tensor (both `Ric` and `g` are covariant `(0, 2)`-tensors,
  so `Ric = λ g` is coordinate-invariant).
* Negative sectional curvature is expressed via the equivalent local Alexandrov/CAT(`-κ²`)
  triangle comparison inequality for some `κ > 0`: every point has a neighborhood `U` such
  that for all `p, x, y, z ∈ U` with `d x z + d z y = d x y` and `0 < d x y`,
  `sinh (κ c) * cosh (κ m) ≤ sinh (κ t) * cosh (κ a) + sinh (κ s) * cosh (κ b)`.
  (Checked via Stewart's theorem: as `κ → 0`, the `O(κ³)` term matches Euclidean equality
  and strictly favors `≤` in negative curvature.)
* Since rescaling a negatively curved Einstein metric by any positive constant preserves
  Einsteinness, negative sectional curvature, and `π₁`, "isometric" in Problem 13 means
  isometric up to constant rescaling (homothetic, equivalently isometric after normalizing
  both Einstein constants to `-1`). We state the conclusion as existence of `c > 0` and a
  bijection `f : M₁ ≃ M₂` multiplying `riemannianEDist` by `c`.
-/

namespace OMA.S_mo_184965

open Bundle Manifold Set
open scoped BigOperators Manifold ContDiff ENNReal

noncomputable section

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Partial derivative with respect to the `k`-th standard coordinate on `E n`. -/
noncomputable def partialDir {n : ℕ} (k : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

/-- Christoffel symbols of the second kind `Γᵏᵢⱼ(x)` of a metric `g` on `E n`. -/
noncomputable def christoffel {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ k m *
    (partialDir i (fun y => g y j m) x +
     partialDir j (fun y => g y i m) x -
     partialDir m (fun y => g y i j) x)

/-- Ricci curvature tensor `Ricᵢⱼ(x)` of a metric `g` on `E n` (positive on round spheres). -/
noncomputable def ricci {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (i j : Fin n) : ℝ :=
  (∑ k : Fin n, partialDir k (fun y => christoffel g y k i j) x) -
  (∑ k : Fin n, partialDir j (fun y => christoffel g y k i k) x) +
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k k l * christoffel g x l i j) -
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k j l * christoffel g x l i k)

/-- Pullback of a smooth Riemannian metric `g` into the chart `extChartAt (𝓡 n) x₀`. -/
noncomputable def chartMetric {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (fun x : M => TangentSpace (𝓡 n) x))
    (x₀ : M) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let φ := (extChartAt (𝓡 n) x₀).symm
  Matrix.of fun i j =>
    g.toRiemannianMetric.inner (φ y)
      (mfderiv (𝓡 n) (𝓡 n) φ y (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) φ y (EuclideanSpace.single j 1))

/-- `(M, g)` is Einstein with negative Einstein constant `λ < 0`. -/
def IsNegEinstein {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (fun x : M => TangentSpace (𝓡 n) x)) : Prop :=
  ∃ lam : ℝ, lam < 0 ∧
    ∀ x₀ : M, ∀ y ∈ (extChartAt (𝓡 n) x₀).target,
      ricci (chartMetric g x₀) y = lam • chartMetric g x₀ y

/-- Local Alexandrov `CAT(-κ²)` comparison inequality for some `κ > 0` (strictly negative
sectional curvature for a compact smooth Riemannian manifold). -/
def HasNegSectionalCurvature {M : Type} [TopologicalSpace M] (d : M → M → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ u : M, ∃ U ∈ nhds u, ∀ p ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      let a := d p x
      let b := d p y
      let c := d x y
      let s := d x z
      let t := d z y
      let m := d p z
      s + t = c → 0 < c →
        Real.sinh (κ * c) * Real.cosh (κ * m) ≤
          Real.sinh (κ * t) * Real.cosh (κ * a) + Real.sinh (κ * s) * Real.cosh (κ * b)

/-- Schoen–Yau Problem 13: any two compact negatively curved Einstein manifolds `M₁, M₂` with
`dim M₁ ≥ 3` and isomorphic fundamental groups are isometric (up to constant rescaling). -/
theorem main :
    ∀ (n₁ n₂ : ℕ), 3 ≤ n₁ → 1 ≤ n₂ →
      ∀ (M₁ : Type) [TopologicalSpace M₁] [CompactSpace M₁] [ConnectedSpace M₁]
        [T2Space M₁] [SecondCountableTopology M₁]
        [ChartedSpace (E n₁) M₁] [IsManifold (𝓡 n₁) ∞ M₁]
        (M₂ : Type) [TopologicalSpace M₂] [CompactSpace M₂] [ConnectedSpace M₂]
        [T2Space M₂] [SecondCountableTopology M₂]
        [ChartedSpace (E n₂) M₂] [IsManifold (𝓡 n₂) ∞ M₂]
        (g₁ : ContMDiffRiemannianMetric (𝓡 n₁) ∞ (E n₁) (fun x : M₁ => TangentSpace (𝓡 n₁) x))
        (g₂ : ContMDiffRiemannianMetric (𝓡 n₂) ∞ (E n₂) (fun x : M₂ => TangentSpace (𝓡 n₂) x)),
        letI : RiemannianBundle (fun x : M₁ => TangentSpace (𝓡 n₁) x) := ⟨g₁.toRiemannianMetric⟩
        letI : RiemannianBundle (fun x : M₂ => TangentSpace (𝓡 n₂) x) := ⟨g₂.toRiemannianMetric⟩
        let d₁ : M₁ → M₁ → ℝ := fun x y => (riemannianEDist (𝓡 n₁) x y).toReal
        let d₂ : M₂ → M₂ → ℝ := fun x y => (riemannianEDist (𝓡 n₂) x y).toReal
        IsNegEinstein g₁ →
        IsNegEinstein g₂ →
        HasNegSectionalCurvature d₁ →
        HasNegSectionalCurvature d₂ →
        (∃ (x₁ : M₁) (x₂ : M₂),
          Nonempty (FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)) →
        ∃ (c : ℝ) (f : M₁ ≃ M₂), 0 < c ∧
          ∀ x y : M₁,
            riemannianEDist (𝓡 n₂) (f x) (f y) =
              ENNReal.ofReal c * riemannianEDist (𝓡 n₁) x y := by
  sorry

end

end OMA.S_mo_184965
