import Mathlib

/-!
MathOverflow 70590: Kernel of the conformal Laplacian.

Let M be a smooth, closed manifold of dimension n > 2, and let
  L_g = -Δ_g + ((n - 2) / (4 * (n - 1))) * R_g
be the conformal Laplacian of a C² Riemannian metric g on M, where Δ_g is the
Laplace-Beltrami operator (with nonpositive spectrum on a closed manifold) and
R_g is the scalar curvature. The question asks whether the set of C² Riemannian
metrics g on M for which L_g has trivial kernel (on C²(M)) is dense with respect
to the C² topology (induced by any fixed finite compactly contained atlas).

Source: https://mathoverflow.net/questions/70590
-/

open scoped BigOperators ContDiff

namespace OMA.S_mo_70590

/-- Coordinate partial derivative in the k-th standard basis direction. -/
noncomputable def partialDir {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

/-- Christoffel symbols Γ^k_{ij}(x) of a coordinate metric g. -/
noncomputable def christoffel {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ k m *
    (partialDir i (fun y => g y j m) x +
     partialDir j (fun y => g y i m) x -
     partialDir m (fun y => g y i j) x)

/-- Ricci curvature tensor R_{ij}(x) in coordinates.
For the unit round sphere S^n in stereographic coordinates, R_{ij} = (n - 1) g_{ij}. -/
noncomputable def ricci {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  (∑ k : Fin n, partialDir k (fun y => christoffel g y k i j) x) -
  (∑ k : Fin n, partialDir j (fun y => christoffel g y k i k) x) +
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k k l * christoffel g x l i j) -
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k j l * christoffel g x l i k)

/-- Scalar curvature R_g(x) = g^{ij}(x) R_{ij}(x).
For the unit round sphere S^n, R_g = n * (n - 1). -/
noncomputable def scalarCurv {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j * ricci g x i j

/-- Laplace-Beltrami operator Δ_g u = g^{ij} (∂_i ∂_j u - Γ^k_{ij} ∂_k u).
On Euclidean space this is ∑ ∂_i^2 u, so -Δ_g has nonnegative spectrum. -/
noncomputable def laplaceBeltrami {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j *
    (partialDir i (partialDir j u) x -
     ∑ k : Fin n, christoffel g x k i j * partialDir k u x)

/-- Conformal Laplacian L_g u = -Δ_g u + ((n - 2) / (4 * (n - 1))) * R_g * u. -/
noncomputable def conformalLaplace {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -laplaceBeltrami g u x +
    ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) * scalarCurv g x * u x

/-- A finite smooth atlas with a compactly contained shrinking cover on a closed n-manifold M. -/
structure ClosedAtlas (M : Type) [TopologicalSpace M] (n : ℕ) where
  k : ℕ
  charts : Fin k → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
  cover : ∀ p : M, ∃ a : Fin k, p ∈ (charts a).source
  transSmooth : ∀ a b : Fin k,
    ContDiffOn ℝ ∞ ((charts b) ∘ (charts a).symm)
      ((charts a).target ∩ (charts a).symm ⁻¹' (charts b).source)
  compactSet : Fin k → Set M
  compactSet_compact : ∀ a : Fin k, IsCompact (compactSet a)
  compactSet_sub : ∀ a : Fin k, compactSet a ⊆ (charts a).source
  compactSet_cover : ∀ p : M, ∃ a : Fin k, p ∈ compactSet a

/-- A C² Riemannian metric expressed in the charts of a finite smooth atlas. -/
structure C2Metric {M : Type} [TopologicalSpace M] {n : ℕ} (A : ClosedAtlas M n) where
  g : Fin A.k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  symm : ∀ a x, x ∈ (A.charts a).target → (g a x).IsSymm
  posDef : ∀ a x, x ∈ (A.charts a).target → (g a x).PosDef
  c2 : ∀ a i j, ContDiffOn ℝ 2 (fun x => g a x i j) (A.charts a).target
  compat : ∀ a b x,
    x ∈ (A.charts a).target →
    (A.charts a).symm x ∈ (A.charts b).source →
    ∀ i j : Fin n,
      g a x i j = ∑ p : Fin n, ∑ q : Fin n,
        fderiv ℝ ((A.charts b) ∘ (A.charts a).symm) x (EuclideanSpace.single i 1) p *
        g b ((A.charts b) ((A.charts a).symm x)) p q *
        fderiv ℝ ((A.charts b) ∘ (A.charts a).symm) x (EuclideanSpace.single j 1) q

/-- A C² real-valued function on M. -/
def IsC2Func {M : Type} [TopologicalSpace M] {n : ℕ} (A : ClosedAtlas M n) (u : M → ℝ) : Prop :=
  ∀ a : Fin A.k, ContDiffOn ℝ 2 (u ∘ (A.charts a).symm) (A.charts a).target

/-- Two C² metrics are ε-close in the C² norm induced by the compact shrinking cover. -/
def C2Close {M : Type} [TopologicalSpace M] {n : ℕ} (A : ClosedAtlas M n)
    (g₁ g₂ : C2Metric A) (ε : ℝ) : Prop :=
  ∀ a : Fin A.k, ∀ x ∈ A.charts a '' A.compactSet a, ∀ i j : Fin n,
    |g₁.g a x i j - g₂.g a x i j| < ε ∧
    (∀ p : Fin n, |partialDir p (fun y => g₁.g a y i j - g₂.g a y i j) x| < ε) ∧
    (∀ p q : Fin n,
      |partialDir p (partialDir q (fun y => g₁.g a y i j - g₂.g a y i j)) x| < ε)

/-- The conformal Laplacian L_g has trivial kernel on C²(M). -/
def HasTrivialKernel {M : Type} [TopologicalSpace M] {n : ℕ} (A : ClosedAtlas M n)
    (mg : C2Metric A) : Prop :=
  ∀ u : M → ℝ, IsC2Func A u →
    (∀ a : Fin A.k, ∀ x ∈ (A.charts a).target,
      conformalLaplace (mg.g a) (u ∘ (A.charts a).symm) x = 0) →
    ∀ p : M, u p = 0

/-- For every smooth closed manifold M of dimension n > 2, the set of C² Riemannian metrics
whose conformal Laplacian has trivial kernel is dense in the C² topology. -/
theorem main :
    ∀ (n : ℕ), 2 < n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      (A : ClosedAtlas M n) (g₀ : C2Metric A) (ε : ℝ),
      0 < ε →
      ∃ g : C2Metric A, C2Close A g g₀ ε ∧ HasTrivialKernel A g := by
  sorry

end OMA.S_mo_70590
