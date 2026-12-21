import Mathlib

/-!
For https://mathoverflow.net/questions/377498 decide whether Brownian
motion evaluated at its first hit of the unit sphere is Malliavin
differentiable. We use the Gaussian rotation characterization of the
first Wiener Sobolev space: for two independent noises, the squared
mean increment of the functional under rotation through h is O(h²).
The starting angle is arbitrary by rotation invariance.

We present the two independent Brownian paths with their standard
stopped Itô isometry. For one coordinate of two rotated noises the
cross bracket per unit time is the cosine of the angle difference.
Stopping the integrals at any two integrable stopping times gives a
cross moment proportional to the expected minimum of the two times.
The support condition records a basic Wiener small-ball event: the
first path is outside the ball at time one while the independent second
path stays inside up to time one. The common filtration can be the
usual joint Brownian filtration. First exit from the unit ball has
finite mean. The positive question is whether a vector exit value in
any positive dimension can belong to D(1,2), equivalently whether all
its finitely many coordinates can do so.
Thomas Kojar also answered negatively on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_377498

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def rot {Ω : Type*} {d : ℕ} (W Z : ℝ → Ω → Space d)
    (a t : ℝ) (ω : Ω) := Real.cos a • W t ω + Real.sin a • Z t ω

def Stopping {Ω : Type*} (F : ℝ → MeasurableSpace Ω) (T : Ω → ℝ) :=
  (∀ ω, 0 ≤ T ω) ∧ ∀ t, MeasurableSet[F t] {ω | T ω ≤ t}

def WienerD12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a h : ℝ, 0 < h → h ≤ 1 →
    (∫ ω, (X (a+h) ω - X a ω)^2 ∂P) ≤ C*h^2

structure WienerPair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ) where
  W : ℝ → Ω → Space d
  Z : ℝ → Ω → Space d
  F : ℝ → MeasurableSpace Ω
  brownianW : ∀ j, IsBrownianReal (fun (t : ℝ≥0) ω => W t ω j) P
  brownianZ : ∀ j, IsBrownianReal (fun (t : ℝ≥0) ω => Z t ω j) P
  coordsW : iIndepFun (fun j ω (t : ℝ≥0) => W t ω j) P
  coordsZ : iIndepFun (fun j ω (t : ℝ≥0) => Z t ω j) P
  independent : IndepFun (fun ω (t : ℝ≥0) => W t ω) (fun ω (t : ℝ≥0) => Z t ω) P
  starts : ∀ᵐ ω ∂P, W 0 ω = 0
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => W t ω) (Icc 0 1)
  supportEvent : P {ω | 1 < ‖W 1 ω‖ ∧ ∀ t ∈ Icc 0 1, ‖Z t ω‖ < 1} ≠ 0
  isometry : ∀ a b (U V : Ω → ℝ), Stopping F U → Stopping F V →
    Integrable U P → Integrable V P → ∀ j : Fin d,
    Integrable (fun ω => rot W Z a (U ω) ω j * rot W Z b (V ω) ω j) P ∧
    (∫ ω, rot W Z a (U ω) ω j * rot W Z b (V ω) ω j ∂P) =
      Real.cos (a-b) * ∫ ω, min (U ω) (V ω) ∂P

theorem main : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (d : ℕ) (B : WienerPair P d) (T : ℝ → Ω → ℝ), 0 < d ∧
    (∀ a, Stopping B.F (T a)) ∧ (∀ a, Integrable (T a) P) ∧
    (∀ a, ∀ᵐ ω ∂P, IsLeast {t | 0 ≤ t ∧ ‖rot B.W B.Z a t ω‖ = 1} (T a ω)) ∧
    ∀ j : Fin d, WienerD12 P (fun a ω => rot B.W B.Z a (T a ω) ω j) := by sorry

end OMA.S_mo_377498
