import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Pluriclosed flow on balanced manifolds with vanishing first Chern class

Anna Fino and Luigi Vezzoni, Conjecture 1.2 and Section 2,
https://arxiv.org/abs/2606.03176. The hypothesis is vanishing of the real
first Chern class, expressed by exactness of its Bismut–Ricci representative
as in Section 2. All metric and differential-form data are in holomorphic charts.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2606_03176

open Set Filter
open scoped Manifold ContDiff

universe u

abbrev Coordinates (n : ℕ) := Fin n → ℂ
noncomputable abbrev ComplexModel (n : ℕ) := 𝓘(ℂ, Coordinates n)
abbrev BilinearForm (n : ℕ) := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ
abbrev Connection (n : ℕ) :=
  Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] Coordinates n
abbrev MetricData (n : ℕ) (M : Type u) := M → Coordinates n → BilinearForm n

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

def J (v : Coordinates n) : Coordinates n := Complex.I • v

def coordinateVector (i : Fin n) : Coordinates n := fun j => if i = j then 1 else 0

def transitionDerivative (a b x : M) : Coordinates n →L[ℝ] Coordinates n :=
  fderiv ℝ (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
    (chartAt (Coordinates n) a x)

def IsHermitianMetric (g : MetricData n M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (g a) (chartAt (Coordinates n) a).target ∧
    ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
      g a z u v = g a z v u ∧ g a z (J u) (J v) = g a z u v ∧
      (u ≠ 0 → 0 < g a z u u)) ∧
  ∀ (a b x : M), x ∈ (chartAt (Coordinates n) a).source →
    x ∈ (chartAt (Coordinates n) b).source → ∀ u v : Coordinates n,
    g a (chartAt (Coordinates n) a x) u v =
      g b (chartAt (Coordinates n) b x)
        (transitionDerivative a b x u) (transitionDerivative a b x v)

def fundamentalForm (g : Coordinates n → BilinearForm n) (z u v : Coordinates n) : ℝ :=
  g z (J u) v

def exteriorDerivative (g : Coordinates n → BilinearForm n) (z u v w : Coordinates n) : ℝ :=
  fderiv ℝ (fun y => fundamentalForm g y v w) z u -
    fderiv ℝ (fun y => fundamentalForm g y u w) z v +
      fderiv ℝ (fun y => fundamentalForm g y u v) z w

/-- Vanishing of the contraction of dω by ω, equivalently d(ωⁿ⁻¹) = 0. -/
def IsBalanced (g : MetricData n M) : Prop :=
  ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target,
    ∀ e : Fin (2 * n) → Coordinates n,
      (∀ i j, g a z (e i) (e j) = if i = j then 1 else 0) →
      ∀ v, ∑ i : Fin (2 * n), exteriorDerivative (g a) z (e i) (J (e i)) v = 0

/-- Vanishing of ddᶜω, using the J-transform of dω for dᶜω. -/
def IsPluriclosed (g : MetricData n M) : Prop :=
  ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w r : Coordinates n,
    let H := fun y p q s => exteriorDerivative (g a) y (J p) (J q) (J s)
    fderiv ℝ (fun y => H y v w r) z u - fderiv ℝ (fun y => H y u w r) z v +
      fderiv ℝ (fun y => H y u v r) z w - fderiv ℝ (fun y => H y u v w) z r = 0

/-- Local coefficients for the Hermitian connection of alternating torsion. -/
def IsBismutConnection (U : Set (Coordinates n)) (g : Coordinates n → BilinearForm n)
    (Γ : Connection n) : Prop :=
  ContDiffOn ℝ ∞ Γ U ∧ ∀ z ∈ U, ∀ u v w : Coordinates n,
    fderiv ℝ (fun y => g y v w) z u = g z (Γ z u v) w + g z v (Γ z u w) ∧
      Γ z u (J v) = J (Γ z u v) ∧
      g z (Γ z u v - Γ z v u) w = g z (Γ z v w - Γ z w v) u

def curvature (Γ : Connection n) (z u v w : Coordinates n) : Coordinates n :=
  fderiv ℝ (fun y => Γ y v w) z u - fderiv ℝ (fun y => Γ y u w) z v +
    Γ z u (Γ z v w) - Γ z v (Γ z u w)

/-- The Ricci form is half the real trace of J composed with curvature.
The trace is computed in the real coordinate frame eᵢ, Jeᵢ. -/
def ricciForm (Γ : Connection n) (z u v : Coordinates n) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n,
    (((J (curvature Γ z u v (coordinateVector i))) i).re +
      ((J (curvature Γ z u v (J (coordinateVector i)))) i).im))

def HasExactRicciForm (g : MetricData n M) : Prop :=
  ∃ b : M → Coordinates n → Coordinates n →L[ℝ] ℝ,
    (∀ a, ContDiffOn ℝ ∞ (b a) (chartAt (Coordinates n) a).target) ∧
    (∀ (a c x : M), x ∈ (chartAt (Coordinates n) a).source →
      x ∈ (chartAt (Coordinates n) c).source → ∀ v : Coordinates n,
        b a (chartAt (Coordinates n) a x) v =
          b c (chartAt (Coordinates n) c x) (transitionDerivative a c x v)) ∧
    ∀ a, ∃ Γ : Connection n,
      IsBismutConnection (chartAt (Coordinates n) a).target (g a) Γ ∧
      ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
        fderiv ℝ (fun y => b a y v) z u - fderiv ℝ (fun y => b a y u) z v =
          ricciForm Γ z u v

/-- The unnormalized equation in Section 2, with its (1,1) projection. -/
def IsPluriclosedFlow (g₀ : MetricData n M) (g : ℝ → MetricData n M) : Prop :=
  (∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, g 0 a z = g₀ a z) ∧
  (∀ t ≥ 0, IsHermitianMetric (g t) ∧ IsPluriclosed (g t)) ∧
  (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates n => g p.1 a p.2)
    (Ici 0 ×ˢ (chartAt (Coordinates n) a).target)) ∧
  ∀ t > 0, ∀ a, ∃ Γ : Connection n,
    IsBismutConnection (chartAt (Coordinates n) a).target (g t a) Γ ∧
    ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
      deriv (fun s => fundamentalForm (g s a) z u v) t =
        -(ricciForm Γ z u v + ricciForm Γ z (J u) (J v)) / 2

def ConvergesSmoothly (g : ℝ → MetricData n M) (gLimit : MetricData n M) : Prop :=
  ∀ (a : M) (k : ℕ) (K : Set (Coordinates n)), IsCompact K →
    K ⊆ (chartAt (Coordinates n) a).target →
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ k (g t a))
      (iteratedFDeriv ℝ k (gLimit a)) atTop K

/-- Fino and Vezzoni's Conjecture 1.2. -/
theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (ComplexModel n) ω M],
    ∀ gB g₀ : MetricData n M,
      IsHermitianMetric gB → IsBalanced gB → HasExactRicciForm gB →
      IsHermitianMetric g₀ → IsPluriclosed g₀ →
      ∃ (g : ℝ → MetricData n M) (gLimit : MetricData n M),
        IsPluriclosedFlow g₀ g ∧ IsHermitianMetric gLimit ∧
        (∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w : Coordinates n,
          exteriorDerivative (gLimit a) z u v w = 0) ∧
        ConvergesSmoothly g gLimit := by
  sorry

end

end OMA.S_arxiv_2606_03176
