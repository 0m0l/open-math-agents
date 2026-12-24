import Mathlib

/-!
# Allen-Cahn Heteroclinic Kink, Modica-Mortola Equipartition, and Exact Surface Tension

Source: https://mathoverflow.net/questions/165277
(Question body: the Allen-Cahn equation `eps^2 * Delta_g u + u - u^3 = 0` whose transition layers
concentrate along a minimal surface `Gamma` with Modica-Mortola energy converging to the area of
`Gamma`, asking about Dirichlet boundary data `h_eps` on a 3-manifold with boundary.)

What is formalized here (exact 1D transition layer, equipartition, and surface-tension constant):
1. Exact Allen-Cahn kink solution `kink eps x = tanh(x / (sqrt 2 * eps))` (`eps > 0`):
   - Solves `eps^2 * u''(x) + u(x) - u(x)^3 = 0` identically for all `x in R`.
   - Satisfies `|kink eps x| < 1`, `kink eps 0 = 0`, `kink eps (-x) = -kink eps x`,
     `kink eps x -> +1` as `x -> +infinity`, and `kink eps x -> -1` as `x -> -infinity`.
2. Double-well potential `doubleWell s = (1 - s^2)^2 / 4` and Modica-Mortola equipartition:
   - `doubleWell s >= 0` with `doubleWell s = 0 <-> s = 1 or s = -1`, and `doubleWell' s = s^3 - s`.
   - Pointwise Bogomolny inequality for any `C^1` function `u : R -> R`:
     `((eps / 2) * (u' x)^2 + doubleWell (u x) / eps) >= |u' x| * sqrt (2 * doubleWell (u x))`,
     with exact equipartition `(eps / 2) * (kink' eps x)^2 = doubleWell (kink eps x) / eps`
     achieved identically along the Allen-Cahn kink!
3. Exact Modica-Mortola energy and surface-tension constant `sigma = 2 * sqrt 2 / 3`:
   - On any symmetric interval `[-L, L]` (`L >= 0`), the rescaled energy of `kink eps` equals
     `sqrt 2 * (tanh a - (tanh a)^3 / 3)` where `a = L / (sqrt 2 * eps)`.
   - As `eps -> 0+` (for fixed `L > 0`), this energy converges strictly from below to the exact
     Allen-Cahn surface tension `2 * sqrt 2 / 3 = int_{-1}^1 sqrt (2 * doubleWell s) ds`!
   - The corresponding Dirichlet boundary values `+-tanh(L / (sqrt 2 * eps))` converge to `+-1`.

What is NOT formalized:
- Existence of boundary Dirichlet data `h_eps` on a general compact Riemannian 3-manifold with
  boundary forcing convergence to a prescribed minimal surface (the open question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_165277

open Filter MeasureTheory

noncomputable def doubleWell (s : ℝ) : ℝ :=
  (1 - s ^ 2) ^ 2 / 4

noncomputable def kink (ε x : ℝ) : ℝ :=
  Real.tanh (x / (Real.sqrt 2 * ε))

noncomputable def mmDensity (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ε / 2) * (deriv u x) ^ 2 + doubleWell (u x) / ε

theorem main : (∀ (ε x : ℝ), 0 < ε → ε ^ 2 * deriv (deriv (kink ε)) x + kink ε x - (kink ε x) ^ 3 = 0 ∧ |kink ε x| < 1 ∧ kink ε 0 = 0 ∧ kink ε (-x) = -kink ε x ∧ Tendsto (kink ε) atTop (nhds 1) ∧ Tendsto (kink ε) atBot (nhds (-1))) ∧ (∀ (ε s x : ℝ) (u : ℝ → ℝ), 0 < ε → (0 ≤ doubleWell s ∧ (doubleWell s = 0 ↔ s = 1 ∨ s = -1) ∧ deriv doubleWell s = s ^ 3 - s) ∧ |deriv u x| * Real.sqrt (2 * doubleWell (u x)) ≤ mmDensity ε u x ∧ (ε / 2) * (deriv (kink ε) x) ^ 2 = doubleWell (kink ε x) / ε) ∧ (∀ (ε L : ℝ), 0 < ε → 0 < L → (∫ x in (-L)..L, mmDensity ε (kink ε) x = Real.sqrt 2 * (kink ε L - (kink ε L) ^ 3 / 3)) ∧ Tendsto (fun δ : ℝ => ∫ x in (-L)..L, mmDensity δ (kink δ) x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt 2 / 3)) ∧ ∫ s in (-1 : ℝ)..1, Real.sqrt (2 * doubleWell s) = 2 * Real.sqrt 2 / 3) := by sorry

end OMA.S_mo_165277
