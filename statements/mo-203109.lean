import Mathlib

/-!
# MathOverflow 203109: existence of optimal control

Source: https://mathoverflow.net/questions/203109
Credit: @YevhenDiachenko0

The post asks for an existence result for optimal controls in the following class: given `T > 0`,
`xbar, xhat ∈ ℝ^d`, a bounded lower semicontinuous cost `c : ℝ^d × ℝ^m → ℝ`, a `C^1` map
`f : ℝ^d × ℝ^m → ℝ^d` and a compact `U ⊆ ℝ^m`, minimize `∫_0^T c(x(t), u(t)) dt` over measurable
controls `u : [0,T] → U` with `x' = f(x, u)`, `x(0) = xbar`, `x(T) = xhat`, assuming some admissible
control exists. We state the claim that an optimal control always exists in this class.

Conventions. `ℝ^k` is `Fin k → ℝ`. A control is a measurable `u : ℝ → ℝ^m` (only its values on
`[0,T]` matter) with values in `U` on `[0,T]`; its trajectory `x` is a Carathéodory solution:
`s ↦ f(x s, u s)` is integrable on `[0,T]` and `x t = xbar + ∫_0^t f(x s, u s) ds` for `t ∈ [0,T]`.
Lower semicontinuity and the `C^1` condition are joint in `(x, u)`.
-/

namespace OMA.S_mo_203109

/-- `(u, x)` is an admissible control together with its trajectory. -/
def Admissible (d m : ℕ) (T : ℝ) (xbar xhat : Fin d → ℝ) (U : Set (Fin m → ℝ))
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (u : ℝ → (Fin m → ℝ))
    (x : ℝ → (Fin d → ℝ)) : Prop :=
  Measurable u ∧ (∀ t ∈ Set.Icc 0 T, u t ∈ U) ∧
    IntervalIntegrable (fun s => f (x s) (u s)) MeasureTheory.volume 0 T ∧
    (∀ t ∈ Set.Icc 0 T, x t = xbar + ∫ s in (0:ℝ)..t, f (x s) (u s)) ∧ x T = xhat

/-- The cost `∫_0^T c(x(t), u(t)) dt`. -/
noncomputable def cost (d m : ℕ) (T : ℝ) (c : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (u : ℝ → (Fin m → ℝ)) (x : ℝ → (Fin d → ℝ)) : ℝ :=
  ∫ t in (0:ℝ)..T, c (x t) (u t)

theorem main : ∀ (d m : ℕ) (T : ℝ) (xbar xhat : Fin d → ℝ)
    (c : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (U : Set (Fin m → ℝ)),
    0 < T → (∃ M : ℝ, ∀ x u, |c x u| ≤ M) →
    LowerSemicontinuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) => c p.1 p.2) →
    ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin m → ℝ) => f p.1 p.2) → IsCompact U →
    (∃ u x, Admissible d m T xbar xhat U f u x) →
    ∃ u x, Admissible d m T xbar xhat U f u x ∧
      ∀ u' x', Admissible d m T xbar xhat U f u' x' → cost d m T c u x ≤ cost d m T c u' x' := by
  sorry

end OMA.S_mo_203109
