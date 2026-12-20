import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gradient almost Ricci solitons as locally multiply warped products

Source: https://mathoverflow.net/questions/492460/are-all-gradient-almost-ricci-solitons-locally-multiply-warped-products
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

This is the displayed conjecture in the question. The smooth Riemannian
manifold has positive dimension. The local model uses open coordinates on
each Einstein fibre and an open interval on the one-dimensional base.
Changing to coordinates on the fibres preserves their Einstein condition.
-/

namespace OMA.S_mo_492460

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coefficients (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ

def coordDeriv {n : ℕ} (i : Fin n) (f : E n → ℝ) (z : E n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

def christoffel {n : ℕ} (G : Coefficients n) (z : E n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z)

def curvature {n : ℕ} (G : Coefficients n) (z : E n) (a i j b : Fin n) : ℝ :=
  coordDeriv i (fun y => christoffel G y a j b) z -
    coordDeriv j (fun y => christoffel G y a i b) z +
    ∑ d, (christoffel G z a i d * christoffel G z d j b -
      christoffel G z a j d * christoffel G z d i b)

def ricci {n : ℕ} (G : Coefficients n) (z : E n) (i j : Fin n) : ℝ :=
  ∑ a : Fin n, curvature G z a a i j

def hessian {n : ℕ} (G : Coefficients n) (f : E n → ℝ) (z : E n) (i j : Fin n) : ℝ :=
  coordDeriv i (coordDeriv j f) z -
    ∑ a : Fin n, christoffel G z a i j * coordDeriv a f z

def bilinear {n : ℕ} (G : Coefficients n) (z a b : E n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, G z i j * a i * b j

def IsEinsteinMetric {n : ℕ} (V : Set (E n)) (G : Coefficients n) : Prop :=
  (∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => G z i j) V) ∧
    (∀ z ∈ V, (∀ i j : Fin n, G z i j = G z j i) ∧
      ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a) ∧
    ∃ c : ℝ, ∀ z ∈ V, ∀ i j : Fin n, ricci G z i j = c * G z i j

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (TangentSpace (𝓡 n) (M := M))

def metricInChart (g : SmoothMetric (n := n) (M := M)) (p : M) : Coefficients n :=
  fun z i j =>
    let inv := (chartAt (E n) p).symm
    let D := mfderiv (𝓡 n) (𝓡 n) inv z
    g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def IsGradientAlmostSoliton (g : SmoothMetric (n := n) (M := M))
    (f rate : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ rate ∧
    (∃ x y, f x ≠ f y) ∧ (∃ x y, rate x ≠ rate y) ∧
    ∀ p : M, let c := chartAt (E n) p
      ∀ z ∈ c.target, ∀ i j : Fin n,
        let G := metricInChart g p
        ricci G z i j + hessian G (fun v => f (c.symm v)) z i j =
          rate (c.symm z) * G z i j

def HasMultiplyWarpedNeighborhood (g : SmoothMetric (n := n) (M := M)) (p : M) : Prop :=
  ∃ (k : ℕ) (d : Fin k → ℕ)
    (split : E n ≃L[ℝ] ℝ × ((i : Fin k) → E (d i)))
    (lo hi : ℝ) (V : (i : Fin k) → Set (E (d i)))
    (G : (i : Fin k) → Coefficients (d i)) (w : Fin k → ℝ → ℝ)
    (e : OpenPartialHomeomorph (E n) M),
    (∀ i, 0 < d i ∧ IsOpen (V i) ∧ IsEinsteinMetric (V i) (G i)) ∧
    (∀ i, ContDiffOn ℝ ∞ (w i) (Ioo lo hi) ∧ ∀ s ∈ Ioo lo hi, 0 < w i s) ∧
    e.source = {z | (split z).1 ∈ Ioo lo hi ∧ ∀ i, (split z).2 i ∈ V i} ∧
    p ∈ e.target ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
    ∀ z ∈ e.source, ∀ a b : E n,
      let D := mfderiv (𝓡 n) (𝓡 n) e z
      g.inner (e z) (D a) (D b) =
        (split a).1 * (split b).1 +
          ∑ i : Fin k, (w i (split z).1) ^ 2 *
            bilinear (G i) ((split z).2 i) ((split a).2 i) ((split b).2 i)

end

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
      (g : SmoothMetric (n := n) (M := M)) (f rate : M → ℝ),
      IsGradientAlmostSoliton g f rate → ∀ p : M, HasMultiplyWarpedNeighborhood g p := by
  sorry

end

end OMA.S_mo_492460
