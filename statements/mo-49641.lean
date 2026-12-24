import Mathlib

/-!
# Steinness of the base of a strip domain

Source: https://mathoverflow.net/questions/49641
Credit: @xstreck1
-/

namespace OMA.S_mo_49641

open Set Metric
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Test subharmonicity on holomorphic discs using harmonic majorants of the
boundary values. The value minus infinity is allowed. -/
def Plurisubharmonic (u : M → EReal) : Prop :=
  (∀ p, u p ≠ ⊤) ∧ UpperSemicontinuous u ∧
  ∀ d : ℂ → M, ContinuousOn d (closedBall 0 1) →
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) →
    ∀ h : ℂ → ℝ, ContinuousOn h (closedBall 0 1) →
      InnerProductSpace.HarmonicOnNhd h (ball 0 1) →
      (∀ z ∈ sphere 0 1, u (d z) ≤ (h z : EReal)) →
      ∀ z ∈ ball 0 1, u (d z) ≤ (h z : EReal)

/-- A Hausdorff complex manifold is Stein when it is holomorphically
separable and the holomorphic hull of each compact set is compact.
Functions on the open set are represented by arbitrary extensions off it. -/
def SteinOn {H Y : Type*} [TopologicalSpace H] [TopologicalSpace Y]
    [ChartedSpace H Y] (I : ModelWithCorners ℂ E H) (s : Set Y) : Prop :=
  IsOpen s ∧ T2Space s ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    ∃ f : Y → ℂ, ContMDiffOn I 𝓘(ℂ) ∞ f s ∧ f x ≠ f y) ∧
  ∀ K : Set Y, K ⊆ s → IsCompact K →
    IsCompact {x ∈ s | ∀ f : Y → ℂ, ContMDiffOn I 𝓘(ℂ) ∞ f s →
      ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖}

/-- The first question assumes that the base is Hausdorff. The second asks
whether Hausdorffness already follows from the hypotheses on the strip. -/
theorem main :
    ∀ (n : ℕ) (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
      [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
      (a b : X → EReal),
    Plurisubharmonic (E := Fin n → ℂ) a →
    Plurisubharmonic (E := Fin n → ℂ) b →
    (∀ p, a p < -b p) →
    SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      {q : ℂ × X | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2} →
    (T2Space X → SteinOn 𝓘(ℂ, Fin n → ℂ) (univ : Set X)) ∧ T2Space X := by
  sorry

end OMA.S_mo_49641
