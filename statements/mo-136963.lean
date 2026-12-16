import Mathlib

/-!
# Showalter's parabolic weak formulation

Source: https://mathoverflow.net/questions/136963

The question asks for (c) ⇒ (a) in Chapter III, Proposition 2.1 of Showalter.
Let 0 < T, let V embed continuously and densely in a real Hilbert space H,
and set 𝒱 = L²(0,T;V). The operator 𝒜 acts from 𝒱 to its continuous dual
by integration of the time-dependent spatial form A(t).
Given f ∈ 𝒱' and u₀ ∈ H, suppose u ∈ 𝒱 has initial trace u₀ and, for every
v ∈ V, satisfies d/dt (u(t),v)ₕ + A(t)u(t)(v) = f(t)(v) in distributions
on (0,T). Then u ∈ W₂(0,T), its weak time derivative satisfies
u' + 𝒜u = f in 𝒱', and its initial trace is u₀.

The distribution on the right acts on φ as f(φ v).
The initial condition uses the essential strong right limit in H, which
agrees with evaluation at zero for a continuous representative.
The weak derivative is an element of the continuous dual of the time space.
Its defining identity is an equality in V' for each scalar time test.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_136963

noncomputable abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

noncomputable abbrev TimeSpace (V : Type*) [NormedAddCommGroup V] (T : ℝ) :=
  Lp V 2 (timeMeasure T)

noncomputable abbrev TimeDual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℝ) :=
  StrongDual ℝ (TimeSpace V T)

/-- Smooth scalar test functions compactly supported in the open time interval. -/
structure TimeTest (T : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun
  interior : tsupport toFun ⊆ Ioo 0 T

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The continuous linear map sending a spatial vector to the separated test φ(t) • v. -/
noncomputable def separatedTest {T : ℝ} (φ : TimeTest T) : V →L[ℝ] TimeSpace V T :=
  let hφ : MemLp φ.toFun 2 (timeMeasure T) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  let scale : V →L[ℝ] ℝ →L[ℝ] V := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  (scale.compLpL₂ 2 (timeMeasure T)).flip (hφ.toLp φ.toFun)

/-- A family of spatial operators and its action on the dual of the time space. -/
structure SpatialOperator (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℝ) where
  atTime : ℝ → V →L[ℝ] StrongDual ℝ V
  onTime : TimeSpace V T → TimeDual V T
  integrable : ∀ u w : TimeSpace V T,
    Integrable (fun t => atTime t (u t) (w t)) (timeMeasure T)
  pairing : ∀ u w : TimeSpace V T,
    onTime u w = ∫ t, atTime t (u t) (w t) ∂timeMeasure T

/-- The initial value of the almost-everywhere class, taken from within the interval. -/
def HasInitialValue {T : ℝ} (i : V →L[ℝ] H) (u : TimeSpace V T) (u₀ : H) : Prop :=
  Tendsto (fun t => i (u t)) (𝓝 0 ⊓ ae (timeMeasure T)) (𝓝 u₀)

/-- The weak derivative in the dual of the time space. The left side is the
V'-valued distributional derivative applied to the scalar time test. -/
def HasWeakTimeDerivative {T : ℝ} (i : V →L[ℝ] H)
    (u : TimeSpace V T) (g : TimeDual V T) : Prop :=
  ∀ φ : TimeTest T,
    - (innerSL ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T)).comp i =
      g.comp (separatedTest φ)

/-- Formulation (c), tested against one spatial vector and one scalar time test. -/
def ScalarFormulation {T : ℝ} (i : V →L[ℝ] H) (A : SpatialOperator V T)
    (u : TimeSpace V T) (f : TimeDual V T) (u₀ : H) : Prop :=
  (∀ (v : V) (φ : TimeTest T),
    -(∫ t, deriv φ.toFun t * inner ℝ (i (u t)) (i v) ∂timeMeasure T) +
      (∫ t, φ.toFun t * A.atTime t (u t) v ∂timeMeasure T) = f (separatedTest φ v)) ∧
    HasInitialValue i u u₀

/-- Formulation (a), an evolution equation in the continuous dual of the time space. -/
def DualFormulation {T : ℝ} (i : V →L[ℝ] H) (A : SpatialOperator V T)
    (u : TimeSpace V T) (f : TimeDual V T) (u₀ : H) : Prop :=
  (∃ g : TimeDual V T, HasWeakTimeDerivative i u g ∧ g + A.onTime u = f) ∧
    HasInitialValue i u u₀

theorem main :
    ∀ {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : ℝ), 0 < T → ∀ (i : V →L[ℝ] H), Function.Injective i → DenseRange i →
      ∀ (A : SpatialOperator V T) (u : TimeSpace V T) (f : TimeDual V T) (u₀ : H),
        ScalarFormulation i A u f u₀ → DualFormulation i A u f u₀ := by
  sorry

end OMA.S_mo_136963
