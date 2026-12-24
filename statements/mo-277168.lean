import Mathlib

/-!
# Degeneration of Negative Kahler-Einstein Metrics: Obstruction, Scaling ODE, and Uniqueness

Source: https://mathoverflow.net/questions/277168
(Question body, comments, and answer by Jason Starr: given a family `pi : X -> Delta` of
compact complex manifolds whose fibers `X_t` (`t != 0`) admit negatively curved Kahler-Einstein
metrics, whether `X_0` also admits a smooth negatively curved KE metric. The answer explains
the `c_1(TX_0)` sign obstruction, and comment [3] writes the fiberwise scaling ODE
`df/ds = -f + I_{omega}^{omega'}` where `I_{omega}^{omega'} = log(omega^n / omega'^n)`.)

What is formalized here:
1. `c_1(TX_0)` sign obstruction to smooth Kahler-Einstein metrics (from the answer):
   If `c_1 = mu * omega` for a real scalar `mu` and two positive-area curves satisfy
   `omega(C_1) > 0` and `omega(C_2) > 0`, then it is impossible to have both `c_1(C_1) < 0`
   and `c_1(C_2) = 0` (and likewise impossible to have `c_1(C_1) > 0` and `c_1(C_2) <= 0`).
   Also records the bidegree `(1, d)` discriminant count `4 * (d - 1)^3 > 0` for `d >= 5`
   from the answer's counterexample construction.
2. Fiberwise scaling ODE from comment [3], `f'(s) = -f(s) + I(s)`:
   - Exact variation-of-parameters solution:
     `f(s) = exp(-s) * (f(0) + integral_0^s exp(r) * I(r) dr)` for any continuous `I` and
     differentiable `f` solving `f' = -f + I`.
   - When `I(r) = 0` for all `r`, `f(s) = exp(-s) * f(0) -> 0` as `s -> +infinity`.
   - Uniform a priori bound: if `|I(r)| <= M` on `[0, s]` (`s >= 0, M >= 0`), then
     `|f(s)| <= exp(-s) * |f(0)| + (1 - exp(-s)) * M <= max |f(0)| M`.
3. Algebraic properties of the relative volume ratio `volLog a b = log(a / b)` (`I_omega^{omega'}`):
   - Vanishes on the diagonal `volLog a a = 0`.
   - Antisymmetry `volLog b a = -volLog a b`.
   - Cocycle identity `volLog a c = volLog a b + volLog b c` for positive `a, b, c`.
   - Scale transformation `volLog (lam^n * a) b = n * log lam + volLog a b`.
4. Uniqueness of negative Kahler-Einstein metrics (Yau-Aubin maximum principle):
   - For positive definite diagonal/eigenvalue matrices `A = diag(a_i)` and `H = diag(h_i)` with
     `a_i > 0` and `a_i + h_i > 0`: if `log(prod_i (a_i + h_i) / prod_i a_i) = phi` and
     `h_i <= 0` for all `i`, then `phi <= 0`; dually if `h_i >= 0` for all `i`, then `phi >= 0`.
   - Hence any `C^2` potential `phi` on a compact interval `[a, b]` solving the 1D negative
     KE Monge-Ampere equation `exp(phi(x)) = 1 + phi''(x) / g(x)` (with `g(x) > 0`) and
     `phi(a) = phi(b) = 0` satisfies `phi(x) = 0` identically on `[a, b]`!

What is NOT formalized:
- The algebraic-geometric construction of the small resolution of the ramified double cover
  of a Lefschetz pencil in `P^1 x P^n`, or the existence of singular KE metrics via
  Boucksom-Eyssidieux-Guedj-Zeriahi pluripotential theory.

Conventions:
- `volLog a b = Real.log (a / b)`.

Credit: @yhay81
-/

namespace OMA.S_mo_277168

open Filter MeasureTheory

noncomputable def volLog (a b : ℝ) : ℝ :=
  Real.log (a / b)

theorem main : (∀ (μ ω1 ω2 c1 c2 : ℝ) (d : ℕ), (0 < ω1 → 0 < ω2 → c1 = μ * ω1 → c2 = μ * ω2 → ¬(c1 < 0 ∧ c2 = 0) ∧ ¬(0 < c1 ∧ c2 ≤ 0) ∧ ¬(c1 < 0 ∧ 0 < c2)) ∧ (5 ≤ d → 0 < 4 * ((d : ℤ) - 1) ^ 3)) ∧ (∀ (f I : ℝ → ℝ) (M s : ℝ), Continuous I → (∀ r : ℝ, HasDerivAt f (-f r + I r) r) → f s = Real.exp (-s) * (f 0 + ∫ r in (0 : ℝ)..s, Real.exp r * I r) ∧ ((∀ r, I r = 0) → f s = Real.exp (-s) * f 0 ∧ Tendsto f atTop (nhds 0)) ∧ (0 ≤ s → 0 ≤ M → (∀ r ∈ Set.Icc (0 : ℝ) s, |I r| ≤ M) → |f s| ≤ Real.exp (-s) * |f 0| + (1 - Real.exp (-s)) * M ∧ |f s| ≤ max |f 0| M)) ∧ (∀ (n : ℕ) (a b c lam : ℝ), 0 < a → 0 < b → 0 < c → 0 < lam → volLog a a = 0 ∧ volLog b a = -volLog a b ∧ volLog a c = volLog a b + volLog b c ∧ volLog (lam ^ n * a) b = (n : ℝ) * Real.log lam + volLog a b) ∧ (∀ (n : ℕ) (a h : Fin n → ℝ) (φ : ℝ), (∀ i, 0 < a i) → (∀ i, 0 < a i + h i) → Real.log ((∏ i : Fin n, (a i + h i)) / (∏ i : Fin n, a i)) = φ → ((∀ i, h i ≤ 0) → φ ≤ 0) ∧ ((∀ i, 0 ≤ h i) → 0 ≤ φ)) ∧ (∀ (φ g : ℝ → ℝ) (a b : ℝ), a ≤ b → ContDiff ℝ 2 φ → (∀ x ∈ Set.Icc a b, 0 < g x) → φ a = 0 → φ b = 0 → (∀ x ∈ Set.Icc a b, Real.exp (φ x) = 1 + deriv (deriv φ) x / g x) → ∀ x ∈ Set.Icc a b, φ x = 0) := by sorry

end OMA.S_mo_277168
