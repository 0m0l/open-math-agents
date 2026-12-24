import Mathlib

/-!
# Scaling Obstructions and Non-Embedding for Quasilinear Diffusion Interpolation

Source: https://mathoverflow.net/q/375799 (question body and comments on page 828's
Gagliardo–Nirenberg interpolation argument for global strong `L^p`-solutions of
`∂_t u = ∇ · (a(u) ∇ u)` on `ℝ^n`).

We formalize three exact, self-contained parts of the discussion:
1. **Parabolic scaling invariance** of the scalar quasilinear diffusion equation
   `∂_t u = ∑_i ∂_i (a(u) ∂_i u)` under `u_λ(t, x) = u(λ² t, λ • x)` (`λ > 0`).
2. **Non-embedding `C^ε_b(ℝ^n) ⊄ L^q(ℝ^n)`** (supporting comment `[1]`'s obstruction
   that a priori `C^ε(ℝ^n)` control does not imply `H^{ε, q}(ℝ^n)` control on the
   whole space): for every `n ≥ 1`, `ε ∈ (0, 1)`, and `q ≥ 1`, there is a non-constant
   bounded globally `ε`-Hölder function (`sin (x 0)`) not in `L^q(ℝ^n)`.
3. **Exact dilation scaling laws and exponent balance** for the Gagliardo–Nirenberg
   interpolation inequality discussed in the comments:
   - `L^r` integral scaling `∫ |f(λ • x)|^r = λ^{-n} ∫ |f(y)|^r` and `L^r` norm scaling
     `λ^{-n/r}`, first-derivative `L^{2p}` norm scaling `λ^{1 - n/(2p)}`, second-derivative
     `L^p` norm scaling `λ^{2 - n/p}`, and exact homogeneous `C^ε` seminorm scaling `λ^ε`.
   - Necessary scaling balance `(1/2 - θ)(2 - n/p) = (1 - θ) ε` for the homogeneous
     inequality `A₁ λ^{1 - n/(2p)} ≤ C (A₂ λ^{2 - n/p})^θ (A₃ λ^ε)^{1 - θ}` over all `λ > 0`,
     showing that for `p > n/2` and `θ ∈ (0, 1)` we have `θ = 1/2 ↔ ε = 0` and
     `θ < 1/2 ↔ 0 < ε`. (Note honestly: comment `[0]` remarked that `θ < 1/2` forces
     `ε = 0`; the exact scaling identity proves the sign goes the other way, while the
     inhomogeneous bound with `A₄ + A₃ λ^ε` gives both `1 - n/(2p) ≤ θ(2 - n/p) + (1 - θ) ε`
     as `λ → ∞` and `θ ≤ 1/2` as `λ → 0⁺`.)

Not stated here: global vs. local existence of strong `L^p`-solutions, maximal
`L^p`-regularity, Besov spaces `B_{pp}^{2 - 2/p}`, matrix-valued `a(u)`, or the full
`H^{ε, q}` fractional Sobolev norm.

Credit: @yhay81
-/

namespace OMA.S_mo_375799

theorem main :
    (∀ (n : ℕ) (a : ℝ → ℝ) (u : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (lam : ℝ),
      0 < lam →
      DifferentiableAt ℝ (fun s => u s (lam • x)) (lam ^ 2 * t) →
      ContDiffAt ℝ (2 : ℕ) (u (lam ^ 2 * t)) (lam • x) →
      DifferentiableAt ℝ a (u (lam ^ 2 * t) (lam • x)) →
      deriv (fun s => u s (lam • x)) (lam ^ 2 * t) =
        ∑ i : Fin n,
          deriv (fun w => a (u (lam ^ 2 * t) (Function.update (lam • x) i w)) *
            deriv (fun r => u (lam ^ 2 * t) (Function.update (Function.update (lam • x) i w) i r)) w)
            ((lam • x) i) →
      deriv (fun s => u (lam ^ 2 * s) (lam • x)) t =
        ∑ i : Fin n,
          deriv (fun w => a (u (lam ^ 2 * t) (lam • Function.update x i w)) *
            deriv (fun r => u (lam ^ 2 * t) (lam • Function.update (Function.update x i w) i r)) w)
            (x i)) ∧
    (∀ (n : ℕ) (eps q : ℝ),
      1 ≤ n → 0 < eps → eps < 1 → 1 ≤ q →
      ∃ f : (Fin n → ℝ) → ℝ,
        (∃ x y : Fin n → ℝ, f x ≠ f y) ∧
        (∀ x : Fin n → ℝ, |f x| ≤ 1) ∧
        (∀ x y : Fin n → ℝ, |f x - f y| ≤ 2 * (dist x y) ^ eps) ∧
        ¬ MeasureTheory.MemLp f (ENNReal.ofReal q) MeasureTheory.volume) ∧
    (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (r lam : ℝ),
      0 < lam →
      (∫ x : Fin n → ℝ, |f (lam • x)| ^ r) =
        lam ^ (-(n : ℝ)) * ∫ y : Fin n → ℝ, |f y| ^ r) ∧
    (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (p lam : ℝ),
      0 < p → 0 < lam →
      (∫ x : Fin n → ℝ, ‖fderiv ℝ (fun y => f (lam • y)) x‖ ^ (2 * p)) ^ (1 / (2 * p)) =
        lam ^ (1 - (n : ℝ) / (2 * p)) * (∫ y : Fin n → ℝ, ‖fderiv ℝ f y‖ ^ (2 * p)) ^ (1 / (2 * p)) ∧
      (∫ x : Fin n → ℝ, ‖fderiv ℝ (fderiv ℝ (fun y => f (lam • y))) x‖ ^ p) ^ (1 / p) =
        lam ^ (2 - (n : ℝ) / p) * (∫ y : Fin n → ℝ, ‖fderiv ℝ (fderiv ℝ f) y‖ ^ p) ^ (1 / p)) ∧
    (∀ (n : ℕ) (p theta eps C A1 A2 A3 : ℝ),
      0 < p → 0 < C → 0 < A1 → 0 < A2 → 0 < A3 →
      (∀ lam : ℝ, 0 < lam →
        A1 * lam ^ (1 - (n : ℝ) / (2 * p)) ≤
          C * (A2 * lam ^ (2 - (n : ℝ) / p)) ^ theta * (A3 * lam ^ eps) ^ (1 - theta)) →
      (1 / 2 - theta) * (2 - (n : ℝ) / p) = (1 - theta) * eps ∧
      ((n : ℝ) / 2 < p → 0 < theta → theta < 1 →
        (theta = 1 / 2 ↔ eps = 0) ∧ (theta < 1 / 2 ↔ 0 < eps))) ∧
    (∀ (n : ℕ) (p theta eps C A1 A2 A3 A4 : ℝ),
      (n : ℝ) / 2 < p → 0 < theta → theta < 1 → 0 ≤ eps →
      0 < C → 0 < A1 → 0 < A2 → 0 < A3 → 0 < A4 →
      (∀ lam : ℝ, 0 < lam →
        A1 * lam ^ (1 - (n : ℝ) / (2 * p)) ≤
          C * (A2 * lam ^ (2 - (n : ℝ) / p)) ^ theta * (A4 + A3 * lam ^ eps) ^ (1 - theta)) →
      theta ≤ 1 / 2 ∧ (1 / 2 - theta) * (2 - (n : ℝ) / p) ≤ (1 - theta) * eps) := by
  sorry

end OMA.S_mo_375799
