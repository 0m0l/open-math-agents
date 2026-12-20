import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global estimates for minimizing biharmonic maps

Source: https://mathoverflow.net/questions/299031/global-estimate-for-biharmonic-function
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Both bienergies in the question are included. The prescribed map is in the
sphere-valued Sobolev domain of the bienergy. Equality of the traces of the
map and of its normal derivative on the sphere is expressed by membership of
the difference in the closure of compactly supported smooth maps in W^{2,2}.

The conjecture concerns the distributional bi-Laplacian on the whole ball.
For the separate displayed bound on the L¹ norm of the Laplacian, the
extrinsic energy yields the bound by Cauchy–Schwarz and minimality.
For the intrinsic energy, the great-circle maps
`x ↦ (cos (k x₁), sin (k x₁), 0, …, 0)` have zero bienergy and satisfy
`Δu = -k²u`. Taking the prescribed map to be the minimizer itself
gives unbounded L¹ norms of the Laplacian at zero intrinsic energy.
-/

namespace OMA.S_mo_299031

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

abbrev Domain := EuclideanSpace ℝ (Fin 4)
abbrev Target (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def ball : Set Domain := Metric.ball 0 1

abbrev dx : Measure Domain := volume.restrict ball

def IsTest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Domain → V) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball

def coordDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 4) (f : Domain → V) (x : Domain) : V :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def IsWeakPartial {n : ℕ} (i : Fin 4) (f g : Domain → Target n) : Prop :=
  ∀ t : Domain → ℝ, IsTest t →
    (∫ x, coordDeriv i t x • f x ∂dx) = -(∫ x, t x • g x ∂dx)

structure SobolevMap (n : ℕ) where
  value : Domain → Target n
  grad : Fin 4 → Domain → Target n
  hess : Fin 4 → Fin 4 → Domain → Target n
  value_mem : MemLp value 2 dx
  grad_mem : ∀ i, MemLp (grad i) 2 dx
  hess_mem : ∀ i j, MemLp (hess i j) 2 dx
  grad_weak : ∀ i, IsWeakPartial (n := n) i value (grad i)
  hess_weak : ∀ i j, IsWeakPartial (n := n) i (grad j) (hess i j)
  sphere : ∀ᵐ x ∂dx, ‖value x‖ = 1

def weakLap {n : ℕ} (u : SobolevMap n) (x : Domain) : Target n :=
  ∑ i, u.hess i i x

def lapTest (t : Domain → ℝ) (x : Domain) : ℝ :=
  ∑ i : Fin 4, coordDeriv i (coordDeriv i t) x

def SameTrace {n : ℕ} (u v : SobolevMap n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ w : Domain → Target n, IsTest w ∧
    (∫ x, ‖u.value x - v.value x - w x‖ ^ 2 ∂dx) +
    (∑ i : Fin 4, ∫ x, ‖u.grad i x - v.grad i x - coordDeriv i w x‖ ^ 2 ∂dx) +
    (∑ i : Fin 4, ∑ j : Fin 4,
      ∫ x, ‖u.hess i j x - v.hess i j x - coordDeriv i (coordDeriv j w) x‖ ^ 2 ∂dx) < δ

def bienergy {n : ℕ} (intrinsic : Bool) (u : SobolevMap n) : ℝ :=
  ∫ x, ‖if intrinsic then
    weakLap u x - inner ℝ (u.value x) (weakLap u x) • u.value x
  else weakLap u x‖ ^ 2 ∂dx

def IsMinimizer {n : ℕ} (intrinsic : Bool) (φ u : SobolevMap n) : Prop :=
  SameTrace u φ ∧
    ∀ v : SobolevMap n, SameTrace v φ → bienergy intrinsic u ≤ bienergy intrinsic v

def IntegrableBiLaplacian {n : ℕ} (u : SobolevMap n) : Prop :=
  ∃ g : Domain → Target n, Integrable g dx ∧
    ∀ t : Domain → ℝ, IsTest t →
      (∫ x, lapTest t x • weakLap u x ∂dx) = (∫ x, t x • g x ∂dx)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ intrinsic : Bool,
      ∃ ε : ℝ, 0 < ε ∧ ∀ φ u : SobolevMap n,
        bienergy intrinsic φ ≤ ε → IsMinimizer intrinsic φ u → IntegrableBiLaplacian u := by
  sorry

end

end OMA.S_mo_299031
