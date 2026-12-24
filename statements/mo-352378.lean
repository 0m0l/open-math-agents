import Mathlib

/-!
# The exterior single-layer identity does not force a geodesic ball

Source: https://mathoverflow.net/questions/352378
Credit: @Cameron-Lyons

We answer the question about a general Riemannian version in the negative,
using the Laplace–Beltrami Green kernel in place of the Newtonian kernel.
In fact the identity holds here for EVERY function harmonic across the closed
domain, hence for the Green kernel with any pole outside. Nevertheless the
boundary has two points at different intrinsic distances from the pole at 0.

Everything is in one global chart on real three-space. The domain is the
coordinate unit ball. The metric agrees with the Euclidean metric near its
boundary, so ordinary unit-sphere measure is its Riemannian surface measure.
-/

namespace OMA.S_mo_352378

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real NNReal ContDiff InnerProductSpace

noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev S := sphere (0 : V) 1
def axis : V := EuclideanSpace.single 0 1
def area : Measure S := (volume : Measure V).toSphere

def factor (b : V → ℝ) (x : V) : ℝ := 1 + b x * ‖x‖^2

/-- The metric in Cartesian coordinates is a (I + b x xᵀ), with a = 1 + b |x|². -/
def metric (b : V → ℝ) (x v w : V) : ℝ :=
  factor b x * (⟪v,w⟫_ℝ + b x * ⟪x,v⟫_ℝ * ⟪x,w⟫_ℝ)

def gram (b : V → ℝ) (x : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => metric b x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The conductivity √det(g) g⁻¹, verified against the metric below. -/
def conduct (b : V → ℝ) (x v : V) : V := factor b x • v - (b x * ⟪x,v⟫_ℝ) • x

def pathLen (b : V → ℝ) (γ : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (metric b (γ t) (deriv γ t) (deriv γ t))

/-- Intrinsic distance from the origin, using C¹ paths on [0,1]. -/
def fromPole (b : V → ℝ) (z : V) : ℝ :=
  sInf {d : ℝ | ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = z ∧ pathLen b γ = d}

/-- Weak Dirichlet form of the Laplace–Beltrami equation in polar coordinates.
Tests are Lipschitz and zero on the boundary. The r² is the polar Jacobian.
The function is C¹ near the closed ball, with arbitrary values farther away. -/
def harmonic (b : V → ℝ) (u : V → ℝ) : Prop :=
  (∀ x : V, ‖x‖ ≤ 1 → ContDiffAt ℝ 1 u x) ∧
  ∀ φ : V → ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) → (∀ x : S, φ x = 0) →
    (∫ w : S, (∫ r in (0 : ℝ)..1,
      let x := r • (w : V)
      r^2 * fderiv ℝ φ x (conduct b x (gradient u x))) ∂area) = 0

/-- Arbitrarily small smooth perturbations, supported away from both the
pole and the boundary, can destroy geodesic rigidity while retaining the
full boundary mean value identity. The final clause spells out its
single-layer consequence for kernels harmonic in the first argument. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ b : V → ℝ,
    ContDiff ℝ ∞ b ∧ (∀ x, 0 ≤ b x ∧ b x ≤ ε) ∧
    (∀ x, ‖x‖ ≤ 1/4 ∨ 3/4 ≤ ‖x‖ → b x = 0) ∧
    (∀ x v, v ≠ 0 → 0 < metric b x v v) ∧
    (∀ x v w, metric b x v (conduct b x w) =
      Real.sqrt (gram b x).det * ⟪v,w⟫_ℝ) ∧
    ‖axis‖ = 1 ∧ fromPole b (-axis) = 1 ∧ 1 < fromPole b axis ∧
    0 < area.real univ ∧
    (∀ u : V → ℝ, harmonic b u → (∫ x : S, u x ∂area) = area.real univ * u 0) ∧
    (∀ G : V → V → ℝ, (∀ y, 1 < ‖y‖ → harmonic b (fun x => G x y)) →
      ∀ y, 1 < ‖y‖ → (∫ x : S, G x y ∂area) = area.real univ * G 0 y) := by
  sorry

end

end OMA.S_mo_352378
