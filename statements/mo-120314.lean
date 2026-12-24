import Mathlib

/-!
# Obstruction to approximating a 2D cone metric by continuous Riemannian metrics via curve lengths

Source: https://mathoverflow.net/q/120314 (comment [0] by Sergei Ivanov on the 2-dimensional cone
singularity and loops near the apex wrapping many times around it, and OP's reply clarifying
additive approximation of curve lengths).

The question asks whether a piecewise Euclidean metric `g₀` with cone singularities can be
approximated by a smooth Riemannian metric changing lengths of curves and volume by arbitrarily
small amounts. Comment [0] observes that even in dimension 2, a cone metric cannot be approximated
in curve lengths by considering loops near the apex wrapping many times around it.

For a 2D cone of total angle `α ∈ (0, 2π)` (modeled in polar coordinates by
`ds₀² = dr² + (α / (2π))² r² dθ²` on `ℝ²`), we use the standard Riemannian arc-length functional
`riemLen g γ = ∫ t in 0..2π, √(v(t)ᵀ g(γ(t)) v(t))` (where `v(t) = deriv γ t`) and two explicit
families of `C^∞` closed loops inside the open unit ball `B(0, 1)` around the apex, parametrized
on `[0, 2π]` with winding/repetition count `n ≥ 1`:
- concentric circles `circleLoop r n t = (r cos (n t), r sin (n t))` of cone length `n α r`;
- radial out-and-back loops `radialLoop r θ n t = (r (1 - cos (n t)) / 2) (cos θ, sin θ)` of
  cone length `2 n r`.

We formalize three exact results:
1. Exact scaling: for every continuous metric `g`, `riemLen g (circleLoop r n) = n * riemLen g (circleLoop r 1)`
   and `riemLen g (radialLoop r θ n) = n * riemLen g (radialLoop r θ 1)`.
2. Additive obstruction: there is no continuous positive-definite metric `g : ℝ² → Matrix (Fin 2) (Fin 2) ℝ`
   and finite bound `δ ≥ 0` such that `|riemLen g γ - L₀(γ)| ≤ δ` for all `circleLoop r n` and
   `radialLoop r θ n` with `0 < r < 1`, `θ ∈ ℝ`, `n ≥ 1`. (Indeed, dividing by `n` kills `δ` and
   forces `g(0)(e_θ, e_θ) = 1`, yielding `riemLen g (circleLoop r 1) / r → 2π ≠ α`.)
3. Multiplicative obstruction: for every `0 < ε < (2π - α) / (2π + α)`, there is no continuous
   positive-definite metric `g` such that `(1 - ε) L₀(γ) ≤ riemLen g γ ≤ (1 + ε) L₀(γ)` for all
   `circleLoop r 1` and `radialLoop r θ 1` with `0 < r < 1`, `θ ∈ ℝ`. (Radial loops force
   `g(0)(e_θ, e_θ) ≥ (1 - ε)²`, contradicting `2π (1 - ε) > α (1 + ε)`.)

What is not stated: the higher-dimensional codimension-2 case, volume approximation, smoothings
that modify the homeomorphism/diffeomorphism class (or relax the lower bound on radial curves),
and the Reshetnyak isothermal-coordinates theorem cited in the answer.

Credit: @yhay81
-/

namespace OMA.S_mo_120314

open scoped Matrix

theorem main :
    let vec : ℝ × ℝ → Fin 2 → ℝ := fun p => ![p.1, p.2]
    let riemLen : (ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) → (ℝ → ℝ × ℝ) → ℝ :=
      fun g γ =>
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (vec (deriv γ t) ⬝ᵥ (g (γ t)).mulVec (vec (deriv γ t)))
    let circleLoop : ℝ → ℕ → ℝ → ℝ × ℝ :=
      fun r n t => (r * Real.cos ((n : ℝ) * t), r * Real.sin ((n : ℝ) * t))
    let radialLoop : ℝ → ℝ → ℕ → ℝ → ℝ × ℝ :=
      fun r θ n t =>
        (r * (1 - Real.cos ((n : ℝ) * t)) / 2 * Real.cos θ,
          r * (1 - Real.cos ((n : ℝ) * t)) / 2 * Real.sin θ)
    ∀ α : ℝ, 0 < α → α < 2 * Real.pi →
      -- 1. n-fold loops scale Riemannian length linearly in n.
      (∀ g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ, Continuous g →
        ∀ r θ : ℝ, ∀ n : ℕ, 1 ≤ n →
          riemLen g (circleLoop r n) = (n : ℝ) * riemLen g (circleLoop r 1) ∧
          riemLen g (radialLoop r θ n) = (n : ℝ) * riemLen g (radialLoop r θ 1)) ∧
      -- 2. No continuous positive-definite metric changes these loop lengths by a bounded additive δ.
      (¬ ∃ (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ),
        Continuous g ∧
        (∀ p : ℝ × ℝ, (g p).PosDef) ∧
        0 ≤ δ ∧
        (∀ r : ℝ, 0 < r → r < 1 → ∀ n : ℕ, 1 ≤ n →
          |riemLen g (circleLoop r n) - (n : ℝ) * α * r| ≤ δ) ∧
        (∀ r θ : ℝ, 0 < r → r < 1 → ∀ n : ℕ, 1 ≤ n →
          |riemLen g (radialLoop r θ n) - (n : ℝ) * 2 * r| ≤ δ)) ∧
      -- 3. No continuous positive-definite metric achieves multiplicative distortion ε < (2π - α)/(2π + α).
      (∀ ε : ℝ, 0 < ε → ε < (2 * Real.pi - α) / (2 * Real.pi + α) →
        ¬ ∃ g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ,
          Continuous g ∧
          (∀ p : ℝ × ℝ, (g p).PosDef) ∧
          (∀ r : ℝ, 0 < r → r < 1 →
            (1 - ε) * (α * r) ≤ riemLen g (circleLoop r 1) ∧
            riemLen g (circleLoop r 1) ≤ (1 + ε) * (α * r)) ∧
          (∀ r θ : ℝ, 0 < r → r < 1 →
            (1 - ε) * (2 * r) ≤ riemLen g (radialLoop r θ 1) ∧
            riemLen g (radialLoop r θ 1) ≤ (1 + ε) * (2 * r))) := by
  sorry

end OMA.S_mo_120314
