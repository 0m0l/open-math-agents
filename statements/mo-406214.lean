import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-!
# Conditions for the SDE be transitive

Source: https://mathoverflow.net/questions/406214

A sufficient condition for the diffusion in the question is approximate controllability by a
single frozen derivative. For each pair of unit vectors and each positive tolerance, some
matrix `Df(z)` has a projected flow taking the first vector within that tolerance of the second.
This criterion concerns ordinary constant-matrix flows, which can be computed by normalizing
`exp(t Df(z))` applied to the initial vector. The point `z` can lie anywhere in the base space,
since the question imposes no restriction on the trajectory between the starting and target states.

The diffusion is specified by its pathwise integral equation in the base and its ordinary
angular differential equation, with three independent standard Brownian coordinates. Each
coordinate uses the grid and Brownian bridge characterization of standard Brownian motion.
The grid spacings are $1/(n+1)$. At each spacing the increments on the grid are independent
centered Gaussians with variance equal to the spacing. The difference between the path and its
polygonal interpolant is independent of all values on the grid. For a standard Brownian motion,
this independence follows from joint Gaussianity and zero covariance with every grid value.
Conversely, the grid laws and continuity determine every finite-dimensional law, by
approximating each of finitely many times along the same sequence of grids. The Gaussian
density is specified up to a positive normalizing constant, fixed by the probability law.

A target
is the intersection of an ambient open set with the open unit ball times the unit sphere.
Positive measure of the event is equivalent to positive expectation of its indicator.
Smoothness is expressed by the recursive definition of continuous differentiability at
every finite order. Coordinates use the product topology of three copies of the real line.
The ball, sphere and angular projection use the Euclidean dot product explicitly.
-/

namespace OMA.S_mo_406214

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Interval

noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n + 1 : ℕ)

noncomputable def cell (n : ℕ) (s : ℝ≥0) : ℕ := ⌊(s : ℝ) * (n + 1 : ℕ)⌋₊

noncomputable def weight (n : ℕ) (s : ℝ≥0) : ℝ :=
  (s : ℝ) * (n + 1 : ℕ) - cell n s

noncomputable def interp (n : ℕ) (g : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  (1 - weight n s) * g (grid n (cell n s)) + weight n s * g (grid n (cell n s + 1))

noncomputable def normalDensity (c v : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c * Real.exp (-(x ^ 2) / (2 * v)))

structure IsGridBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop where
  cont : ∀ᵐ ω ∂μ, Continuous (B · ω)
  initial : ∀ᵐ ω ∂μ, B 0 ω = 0
  gridIndep : ∀ n : ℕ, iIndepFun (fun k ω => B (grid n (k + 1)) ω - B (grid n k) ω) μ
  incrementLaw : ∀ n k : ℕ,
    let I := fun ω => B (grid n (k + 1)) ω - B (grid n k) ω
    AEMeasurable I μ ∧ ∃ c : ℝ, 0 < c ∧
      μ.map I = volume.withDensity (normalDensity c (1 / (n + 1 : ℕ)))
  bridgeIndep : ∀ n : ℕ,
    IndepFun (fun ω t => B t ω - interp n (B · ω) t) (fun ω k => B (grid n k) ω) μ

abbrev E := Fin 3 → ℝ

def dot (a b : E) : ℝ := ∑ i, a i * b i

noncomputable def angular (A : E →L[ℝ] E) (v : E) : E := A v - dot v (A v) • v

def FrozenControl (f : E → E) : Prop :=
  ∀ θ σ : E, dot θ θ = 1 → dot σ σ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ z : E, ∃ T : ℝ, 0 < T ∧ ∃ r : ℝ → E,
      r 0 = θ ∧ (∀ t, dot (r t) (r t) = 1) ∧
      (∀ t, HasDerivAt r (angular (fderiv ℝ f z) (r t)) t) ∧ dist (r T) σ < ε

def stateSpace : Set (E × E) := {x : E | dot x x < 1} ×ˢ {v : E | dot v v = 1}

def IsDiffusion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : E → E) (x θ : E) (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (X S : ℝ → Ω → E) : Prop :=
  (∀ i, IsGridBrownian (W i) μ) ∧
  iIndepFun (fun i ω t => W i t ω) μ ∧
  (∀ t, AEMeasurable (X t) μ) ∧ (∀ t, AEMeasurable (S t) μ) ∧
  ∀ᵐ ω ∂μ,
    Continuous (X · ω) ∧ S 0 ω = θ ∧ (∀ t, dot (S t ω) (S t ω) = 1) ∧
    (∀ t : ℝ, 0 ≤ t →
      X t ω = x + (∫ u in 0..t, f (X u ω)) + (fun i => W i t.toNNReal ω)) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (S · ω)
      (angular (fderiv ℝ f (X t ω)) (S t ω)) (Ici 0) t)

def smoothOrder :
    ℕ → ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], (E → F) → Prop
  | 0, _, _, _, f => Continuous f
  | n + 1, _, _, _, f => Differentiable ℝ f ∧ smoothOrder n (fderiv ℝ f)

def Smooth (f : E → E) : Prop := ∀ n, smoothOrder n f

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : E → E) (x θ : E) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (X S : ℝ → Ω → E),
      Smooth f → (∃ L : ℝ≥0, LipschitzWith L f) → FrozenControl f →
      (x, θ) ∈ stateSpace → IsDiffusion μ f x θ W X S →
      ∀ V : Set (E × E), IsOpen V → (V ∩ stateSpace).Nonempty →
        ∃ t : ℝ, 0 < t ∧ 0 < μ {ω | (X t ω, S t ω) ∈ V ∩ stateSpace} := by sorry

end OMA.S_mo_406214
