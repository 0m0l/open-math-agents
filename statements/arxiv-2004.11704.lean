import Mathlib

/-!
# An explicit solution of `u'' + λ² c_λ(t) u = 0` for the asymptotic activators

Source: https://arxiv.org/abs/2004.11704, proof of Proposition "Asymptotic activators -- Growth of
solutions" (Marina Ghisi and Massimo Gobbino, "Finite vs infinite derivative loss for abstract
wave equations with singular time-dependent propagation speed"), the step "it is possible to check
that `v_λ(t)` has the explicit form" on the interval `[a_λ, b_λ]`.

There the coefficient is (equation `defn:cl`, with `ĉ(t) ≡ γ²` on that interval)
`c_λ(t) = γ² - ε_λ(t)/(4γλ) sin(2γλt) - ε_λ'(t)/(8γ²λ²) sin²(γλt) - ε_λ(t)²/(64γ⁴λ²) sin⁴(γλt)`,
and the claimed solution of `v'' + λ² c_λ(t) v = 0` (equation `eqn:uc-lambda`) is
`v_λ(t) = sin(γλt)/(γλ) · exp((1/(8γ²)) ∫_{a_λ}^t ε_λ(s) sin²(γλs) ds)`.

Conventions. `γ, λ` are nonzero reals (`l` stands for `λ`), `ε : ℝ → ℝ` is differentiable with
derivative `ε'`, and the integral `∫_{a}^t ε(s) sin²(γλs) ds` is replaced by any function `E`
with `E' = ε sin²(γλ ·)` (any primitive; the choice of `a` only multiplies `v` by a constant).

Stated here: `v` is twice differentiable with `v'' = -λ² c v` on all of `ℝ`, i.e. `v` solves the
equation. Not stated: the paper's main results (finite versus infinite derivative loss), the
choice of `ε_λ`, and the growth estimates derived from this formula.
-/

namespace OMA.S_arxiv_2004_11704

open Real

/-- The coefficient `c_λ(t)` with `ĉ ≡ γ²`. -/
noncomputable def c (γ l : ℝ) (ε ε' : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ ^ 2 - ε t / (4 * γ * l) * sin (2 * γ * l * t) - ε' t / (8 * γ ^ 2 * l ^ 2) * sin (γ * l * t) ^ 2
    - ε t ^ 2 / (64 * γ ^ 4 * l ^ 2) * sin (γ * l * t) ^ 4

/-- The claimed explicit solution `v_λ(t)`, with `E` a primitive of `ε(s) sin²(γλs)`. -/
noncomputable def v (γ l : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  sin (γ * l * t) / (γ * l) * exp (E t / (8 * γ ^ 2))

theorem main : ∀ (γ l : ℝ) (ε ε' E : ℝ → ℝ), γ ≠ 0 → l ≠ 0 →
    (∀ t, HasDerivAt ε (ε' t) t) → (∀ t, HasDerivAt E (ε t * sin (γ * l * t) ^ 2) t) →
    ∃ v' : ℝ → ℝ, (∀ t, HasDerivAt (v γ l E) (v' t) t) ∧
      ∀ t, HasDerivAt v' (-(l ^ 2 * c γ l ε ε' t * v γ l E t)) t := by
  sorry

end OMA.S_arxiv_2004_11704
