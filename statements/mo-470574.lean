import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Openness of base points with an incomplete spacelike direction

Source: https://mathoverflow.net/questions/470574/do-the-points-in-a-closed-lorentzian-manifold-at-which-the-exponential-map-is-un
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The Lorentzian metric has one negative direction. The exponential map is
defined at a vector when its affinely parametrized geodesic is defined
on an open interval containing both zero and one.
-/

namespace OMA.S_mo_470574

open Manifold Set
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

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev MetricField (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ

def chartMetric (g : MetricField n M) (p : M) : Coefficients n :=
  fun z =>
    let inv := (chartAt (E n) p).symm
    let D := mfderiv (𝓡 n) (𝓡 n) inv z
    fun i j => g (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def HasSignature (g : MetricField n M) (q : ℕ) : Prop :=
  ∀ x : M, ∃ B : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
    ∀ i j, g x (B i) (B j) = if i = j then (if i.val < q then -1 else 1) else 0

def IsSmoothMetric (g : MetricField n M) : Prop :=
  ∀ (p : M) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun z => chartMetric g p z i j) (chartAt (E n) p).target


def IsGeodesicOn (g : MetricField n M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo a b) ∧
  ∀ (t : ℝ), t ∈ Ioo a b → ∀ k : Fin n,
    let c := chartAt (E n) (γ t)
    let z := fun s => c (γ s)
    let v := fun i : Fin n => deriv (fun s => z s i) t
    deriv (deriv (fun s => z s k)) t +
      ∑ i : Fin n, ∑ j : Fin n,
        christoffel (chartMetric g (γ t)) (z t) k i j * v i * v j = 0

def ExpDefined (g : MetricField n M) (p : M) (v : TangentSpace (𝓡 n) p) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → M), a < 0 ∧ 1 < b ∧ γ 0 = p ∧
    deriv (fun t => chartAt (E n) p (γ t)) 0 =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (E n) p) p v ∧
    IsGeodesicOn g γ a b

end

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : MetricField n M),
      HasSignature g 1 → IsSmoothMetric g →
      IsOpen {p : M | ∃ v : TangentSpace (𝓡 n) p, 0 < g p v v ∧ ¬ ExpDefined g p v} := by
  sorry

end

end OMA.S_mo_470574
