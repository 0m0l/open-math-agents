import Mathlib

/-!
# Higher-Dimensional Harmonic Map Heat Flow, n-Energy Conformal Invariance, and Singular Maps

Source: https://mathoverflow.net/questions/236399
(Question body: generalizing harmonic map heat flow from 2D Riemann surfaces to dimension `n > 2`,
where 2D conformal invariance of Dirichlet energy fails, and asking whether the `n`-energy
`int_M |nabla u|^n` is the right conformally invariant integral in `n` dimensions.)

What is formalized here (exact scaling laws, singular map integrability, and energy dissipation):
1. Conformal scaling of `p`-energy `int_{R^n} |grad u_lam|^p dx = lam^{p - n} * int_{R^n} |grad u|^p dx`
   under `u_lam(x) = u(lam * x)` (`lam > 0`):
   - Dirichlet energy (`p = 2`): strictly invariant (`lam^0 = 1`) iff `n = 2`, strictly
     supercritical (`lam^{2-n} < 1` as `lam -> +infinity`) for all `n >= 3`!
   - `n`-energy (`p = n`): conformally scale-invariant (`lam^0 = 1`) in EVERY dimension `n >= 1`!
2. Radial energy of the equator/hedgehog map `hedgehog n x = x / |x| : R^n \ {0} -> S^{n-1}`:
   - Exact gradient norm squared `|D hedgehog x|^2 = (n - 1) / |x|^2` (verified pointwise via
     partial derivatives for all `x != 0`).
   - Exact radial `2`-energy integral on `B_1 \ B_eps` (`int_eps^1 (n - 1) r^{n - 3} dr`):
     - In `n = 2`: `(1) * int_eps^1 r^{-1} dr = -log eps -> +infinity` as `eps -> 0+` (infinite
       energy — bubbling prevents `x / |x|` from lying in `W^{1,2}`!).
     - In `n >= 3`: converges to finite value `(n - 1) / (n - 2)` as `eps -> 0+` (finite
       Dirichlet energy — explaining why singular harmonic maps like `x / |x|` appear in `n >= 3`!).
   - Exact radial `n`-energy integral on `B_1 \ B_eps` (`int_eps^1 (n - 1)^{n/2} r^{-1} dr`):
     diverges logarithmically (`-> +infinity` as `eps -> 0+`) in ALL dimensions `n >= 2`!
3. Harmonic map heat flow energy dissipation identity (`1D` / abstract gradient flow):
   - For any `C^1` map `u : R -> R -> R` with `u(t, 0) = u(t, L) = 0` or any energy curve `E(t)`
     satisfying `E'(t) = -2 * D(t)` with `D(t) >= 0`: `E` is nonincreasing (`E(t) <= E(0)`), and
     satisfies the exact integrated energy identity `E(t) + 2 * int_0^t D(s) ds = E(0)`.
   - Exact `S^1` harmonic map heat flow mode: `u(t, x) = exp(-k^2 t) * sin(k x)` solves
     `u_t = u_xx` with exact decaying Dirichlet energy `exp(-2 k^2 t) * E_0`.

What is NOT formalized:
- Classification of finite-time blow-up singularities for harmonic map heat flow in dimension
  `n > 2` or relations to mean curvature flow of special Lagrangians (the open question asked
  in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_236399

open Filter MeasureTheory

noncomputable def normSq (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j ^ 2

noncomputable def pDeriv (n : ℕ) (j : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

noncomputable def hedgehog (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i / Real.sqrt (normSq n x)

theorem main : (∀ (n : ℕ) (p lam : ℝ), 1 ≤ n → 0 < lam → (lam ^ (2 : ℝ) * lam ^ (-(n : ℝ)) = 1 ↔ lam = 1 ∨ n = 2) ∧ (3 ≤ n → 1 < lam → lam ^ ((2 : ℝ) - (n : ℝ)) < 1) ∧ lam ^ (n : ℝ) * lam ^ (-(n : ℝ)) = 1 ∧ lam ^ p * lam ^ (-(n : ℝ)) = lam ^ (p - (n : ℝ))) ∧ (∀ (n : ℕ) (x : Fin n → ℝ) (ε : ℝ), 2 ≤ n → x ≠ 0 → (∑ i : Fin n, ∑ j : Fin n, (pDeriv n j (fun y => hedgehog n y i) x) ^ 2 = ((n : ℝ) - 1) / normSq n x) ∧ (n = 2 → (0 < ε → ε ≤ 1 → ∫ r in ε..1, ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) = -Real.log ε) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3)) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧ (3 ≤ n → (0 < ε → ε ≤ 1 → ∫ r in ε..1, ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) = ((n : ℝ) - 1) * (1 - ε ^ ((n : ℝ) - 2)) / ((n : ℝ) - 2)) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (((n : ℝ) - 1) / ((n : ℝ) - 2)))) ∧ Tendsto (fun δ : ℝ => ∫ r in δ..1, ((n : ℝ) - 1) ^ ((n : ℝ) / 2) * r ^ (-(1 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) atTop) ∧ (∀ (E D : ℝ → ℝ) (k t x : ℝ), (Continuous D → (∀ s : ℝ, 0 ≤ D s) → (∀ s : ℝ, HasDerivAt E (-2 * D s) s) → 0 ≤ t → E t + 2 * ∫ s in (0 : ℝ)..t, D s = E 0 ∧ E t ≤ E 0) ∧ (let u := fun (s y : ℝ) => Real.exp (-(k ^ 2) * s) * Real.sin (k * y); deriv (fun s => u s x) t = deriv (deriv (fun y => u t y)) x ∧ (deriv (fun y => u t y) x) ^ 2 = Real.exp (-2 * k ^ 2 * t) * (k * Real.cos (k * x)) ^ 2)) := by sorry

end OMA.S_mo_236399
