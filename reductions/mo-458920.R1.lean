import OMAStatements.S_mo_458920
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_458920_R1

open Set
open OMA.S_mo_458920 (Plane HasBilliardOrbit direction reflect)
open scoped ContDiff RealInnerProductSpace

/-- The regular polygon case: all periods at least three occur in the standard disk. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    HasBilliardOrbit (Metric.ball (0 : Plane) 1)
      (fun t => WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) n

/-- The remaining admissible pairs, excluding the standard disk with its fixed parametrization. -/
def H2 : Prop :=
  ∀ (D : Set Plane) (γ : ℝ → Plane),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    ContDiff ℝ ∞ γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    (∀ t, deriv γ t ≠ 0) → Set.range γ = frontier D →
    ¬ (D = Metric.ball (0 : Plane) 1 ∧
      γ = (fun t => WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])) →
    ∀ N : ℕ, 0 < N → ∃ n : ℕ, N ≤ n ∧ HasBilliardOrbit D γ n

theorem main : H1 → H2 → type_of% @OMA.S_mo_458920.main := by
  classical
  intro hDisk hOther D γ hOpen hConn hBound hSmooth hPer hInj hDer hFront N hN
  by_cases h : D = Metric.ball (0 : Plane) 1 ∧
      γ = (fun t => WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨max N 3, le_max_left _ _, hDisk _ (le_max_right _ _)⟩
  · exact hOther D γ hOpen hConn hBound hSmooth hPer hInj hDer hFront h N hN

end OMA.R_mo_458920_R1
