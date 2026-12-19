import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.NumberTheory.Real.Irrational

/-!
# A universal construction of an incommensurable hyperbolic segment?

Source: https://mathoverflow.net/questions/201160 (Conifold).
Credit: @LDJAI

Use the Poincaré upper half-plane of curvature -1. Normalize the given segment
to the vertical segment from i to exp(t) i, of hyperbolic length t. In this
model a geodesic is a vertical line or a circle orthogonal to the boundary,
and a metric circle is a Euclidean circle. Coordinates of the intersections
are computed by field operations and square roots. A sign test allows the
usual order choices and also covers adaptive algorithms.

A stage is a finite coordinate calculation for a terminating path. Its guard
is positive exactly when that path may return. A fixed sequence of stages
allows arbitrarily long finite computations. Every input must reach a return,
and every enabled return must give two points of the plane with the required
distance ratio. Even arbitrary sequences of stage descriptions are allowed.
-/

namespace OMA.S_mo_201160

inductive Expr where
  | input
  | rat (q : ℚ)
  | add (u v : Expr)
  | mul (u v : Expr)
  | inv (u : Expr)
  | sqrt (u : Expr)
  | positive (u : Expr)

noncomputable def Expr.eval (x : ℝ) : Expr → ℝ
  | .input => x
  | .rat q => q
  | .add u v => u.eval x + v.eval x
  | .mul u v => u.eval x * v.eval x
  | .inv u => (u.eval x)⁻¹
  | .sqrt u => Real.sqrt (u.eval x)
  | .positive u => if 0 < u.eval x then 1 else 0

structure Stage where
  guard : Expr
  x₁ : Expr
  y₁ : Expr
  x₂ : Expr
  y₂ : Expr

def Stage.Enabled (s : Stage) (t : ℝ) : Prop := 0 < s.guard.eval (Real.exp t)

/-- The point at signed distance t from i on the upward vertical geodesic. -/
noncomputable def axis (t : ℝ) : UpperHalfPlane := ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩

def Stage.Correct (s : Stage) (t : ℝ) : Prop :=
  ∃ p q : UpperHalfPlane,
    p.re = s.x₁.eval (Real.exp t) ∧ p.im = s.y₁.eval (Real.exp t) ∧
    q.re = s.x₂.eval (Real.exp t) ∧ q.im = s.y₂.eval (Real.exp t) ∧
    Irrational (dist p q / dist (axis 0) (axis t))

theorem main : ¬ ∃ program : ℕ → Stage,
    (∀ t : ℝ, 0 < t → ∃ n, (program n).Enabled t) ∧
    (∀ t : ℝ, 0 < t → ∀ n, (program n).Enabled t → (program n).Correct t) := by
  sorry

end OMA.S_mo_201160
