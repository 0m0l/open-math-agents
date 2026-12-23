import Mathlib

/-!
# L² well-posedness of the transport equation `w_t + x/(T-t) w_x = 0` on `[0,1]`

Source: https://mathoverflow.net/questions/118847

The asker studies `w_t + x/(T - t) w_x = 0` for `x ∈ [0,1]` with continuous initial data
`w(x,0) = w₀(x)`. Energy estimates only control the `L²` norm on `[0, T - ε]`, while the solution
at the final time is the constant `w₀(0)`. The question: is the problem well posed in `L²` on the
whole interval `[0,T]`?

We prove the following complete answer for classical solutions (continuous on `[0,1] × [0,T]`,
differentiable on the open rectangle `(0,1) × (0,T)` where the equation holds, with
`w(x,0) = w₀(x)`), writing `‖f‖² = ∫₀¹ f(x)² dx`:

1. (stability before the final time) every classical solution satisfies
   `‖w(·,t)‖² ≤ T/(T - t) · ‖w₀‖²` for all `0 ≤ t < T`; in particular the problem is well posed in
   `L²` on every interval `[0, T - ε]`, with constant `T/ε`;
2. (sharpness) for each `t ∈ [0,T)` the constant `T/(T - t)` is optimal: for every `c < T/(T - t)`
   there is a classical solution with `‖w(·,t)‖² > c · ‖w₀‖²`;
3. (no well-posedness on `[0,T]`) there is no constant `C` such that every classical solution
   satisfies `‖w(·,t)‖² ≤ C · ‖w₀‖²` for all `t ∈ [0,T]`.

So the problem is not well posed in `L²` on `[0,T]`: continuous dependence on the data fails at
the final time (the data-to-solution map `w₀ ↦ w(·,T) = w₀(0)` is unbounded in `L²`), although it
is well posed in `L²` on each `[0, T - ε]` (and in the sup norm on `[0,T]`). The proof of 1 runs
along the characteristics `x (T - s) = const`; the examples in 2 and 3 are
`w(x,t) = (1 - x (T - t)/T)^n` with `n` large.
-/

namespace OMA.S_mo_118847

/-- `w` is a classical solution of `w_t + x/(T - t) w_x = 0` on `[0,1] × [0,T]` with initial data
`w₀`: continuous on the closed rectangle, equal to `w₀` at `t = 0`, and differentiable (as a
function of `(x,t)`) on the open rectangle, where the equation holds. -/
def IsClassicalSolution (T : ℝ) (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, w x 0 = w₀ x) ∧
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.1 p.2) (x, t) ∧
    deriv (fun s => w x s) t + x / (T - t) * deriv (fun y => w y t) x = 0

/-- The squared `L²(0,1)` norm `∫₀¹ f(x)² dx`. -/
noncomputable def L2sq (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x ^ 2

theorem main :
    ∀ T : ℝ, 0 < T →
      (∀ (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ), IsClassicalSolution T w₀ w →
        ∀ t ∈ Set.Ico 0 T, L2sq (fun x => w x t) ≤ T / (T - t) * L2sq w₀) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ c < T / (T - t), ∃ (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ),
        IsClassicalSolution T w₀ w ∧ c * L2sq w₀ < L2sq (fun x => w x t)) ∧
      ¬ ∃ C : ℝ, ∀ (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ), IsClassicalSolution T w₀ w →
        ∀ t ∈ Set.Icc 0 T, L2sq (fun x => w x t) ≤ C * L2sq w₀ := by
  sorry

end OMA.S_mo_118847
