import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isolating a stable but non-attracting equilibrium from periodic orbits

Source: https://mathoverflow.net/questions/490419
Credit: @OriRune
-/

namespace OMA.S_mo_490419

open Filter Metric

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Flow := ℝ → Space → Space

def IsC1Flow (φ : Flow) : Prop :=
  ContDiff ℝ 1 (fun z : ℝ × Space => φ z.1 z.2) ∧
    (∀ x, φ 0 x = x) ∧
    ∀ s t x, φ (s + t) x = φ s (φ t x)

def Stationary (φ : Flow) (p : Space) : Prop :=
  ∀ t : ℝ, φ t p = p

def OnNonstationaryPeriodicOrbit (φ : Flow) (x : Space) : Prop :=
  ¬ Stationary φ x ∧ ∃ T : ℝ, 0 < T ∧ φ T x = x

def LyapunovStable (φ : Flow) (p : Space) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ ball p δ, ∀ t : ℝ, 0 ≤ t → φ t x ∈ ball p ε

def LocallyAttracting (φ : Flow) (p : Space) : Prop :=
  ∃ δ > 0, ∀ x ∈ ball p δ, Tendsto (fun t : ℝ => φ t x) atTop (nhds p)

/-- The positive answer to the existence question in dimension three. -/
theorem main :
    ∃ (φ : Flow) (p : Space),
      IsC1Flow φ ∧ Stationary φ p ∧
      (∃ r > 0, ∀ x ∈ ball p r, Stationary φ x → x = p) ∧
      LyapunovStable φ p ∧ ¬ LocallyAttracting φ p ∧
      (∃ r > 0, ∀ x ∈ ball p r, ¬ OnNonstationaryPeriodicOrbit φ x) := by
  sorry

end OMA.S_mo_490419
