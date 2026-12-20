import Mathlib

/-!
Source: https://mathoverflow.net/questions/445241

The question asks for a curve construction that reveals every finite order of contact of a
smooth plane curve with a line or circle. The contact order is `k` when the pullback of
the defining equation vanishes at the contact parameter together with derivatives
`1, ..., k-1`, and derivative `k` is nonzero. The source uses analytic pullbacks.

Start with the graph of `F ∘ γ` over the parameter axis. In coordinates
`u = t - t₀, y = F (γ t)`, the chart map `(u, v) ↦ (u, u * v)` of the point
blow-up sends the graph of the analytic quotient back to the original graph. The
horizontal axis has strict transform `v = 0`. Iterate at the point over `t₀` as long
as the graph meets this axis. The exact claim is that the first graph missing the axis
over `t₀` occurs after exactly `k` steps if and only if the contact order is `k`.
For the graphs `y = t^5` and `y = t^7` against `y = 0`, five steps give `y = 1` and
`y = t^2`, respectively. Only the latter still meets the axis over zero.
-/

namespace OMA.S_mo_445241

open Filter
open scoped Topology

/-- Defining equations of nondegenerate lines and circles in the plane. -/
inductive ReferenceCurve where
  | line (a b c : ℝ) (normal_ne_zero : a ≠ 0 ∨ b ≠ 0)
  | circle (center : ℝ × ℝ) (radius : ℝ) (radius_pos : 0 < radius)

def ReferenceCurve.equation : ReferenceCurve → ℝ × ℝ → ℝ
  | .line a b c _, p => a * p.1 + b * p.2 + c
  | .circle center radius _, p =>
      (p.1 - center.1) ^ 2 + (p.2 - center.2) ^ 2 - radius ^ 2

/-- The index zero records intersection. The positive indices are the derivative tests. -/
def HasContactOrder (f : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) : Prop :=
  (∀ i < k, iteratedDeriv i f t₀ = 0) ∧ iteratedDeriv k f t₀ ≠ 0

/-- At step zero the graph misses the axis over the base point. A successor step lifts
the graph through the point blow-up. The local identity also forces the current graph
to meet the axis, and specifies its analytic lift without division at the base point. -/
def SeparatesAfter (t₀ : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => f t₀ ≠ 0
  | n + 1, f =>
      ∃ g : ℝ → ℝ, AnalyticAt ℝ g t₀ ∧
        (∀ᶠ t in 𝓝 t₀, f t = (t - t₀) * g t) ∧ SeparatesAfter t₀ n g

theorem main :
    ∀ (γ : ℝ → ℝ × ℝ) (C : ReferenceCurve) (t₀ : ℝ) (k : ℕ),
      ContDiffAt ℝ ⊤ γ t₀ → 0 < k → AnalyticAt ℝ (C.equation ∘ γ) t₀ →
        (HasContactOrder (C.equation ∘ γ) t₀ k ↔
          SeparatesAfter t₀ k (C.equation ∘ γ)) := by
  sorry

end OMA.S_mo_445241
