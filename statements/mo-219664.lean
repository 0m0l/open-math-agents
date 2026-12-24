import Mathlib

/-!
# Green's Function, 2D Harmonic Parametrix, and Fredholm Reduction for Elliptic Operators

Source: https://mathoverflow.net/questions/219664
(Question body: finding a smooth parametrix away from the origin for an elliptic or hypoelliptic
pseudodifferential operator so that solving the PDE reduces to a Fredholm integral equation.)

What is formalized here (exact 1D Green's function inversion, 2D harmonic parametrix, and
Fredholm reduction via Neumann series):
1. Exact 1D Dirichlet Green's function `green1 x y = min x y - x * y` on `[0, 1]`:
   - Symmetric (`green1 x y = green1 y x`), vanishes at the boundary (`green1 0 y = green1 1 y = 0`),
     and satisfies `0 <= green1 x y <= 1 / 4` on `[0, 1]^2` (attaining `1 / 4` at `(1/2, 1/2)`).
   - For every continuous `f : R -> R`, the integral operator
     `greenOp f x = (1 - x) * int_0^x y * f y dy + x * int_x^1 (1 - y) * f y dy`
     satisfies `greenOp f 0 = 0`, `greenOp f 1 = 0`, equals `int_0^1 green1 x y * f y dy` for all
     `x in [0, 1]`, and solves the Poisson equation `-d_xx (greenOp f) x = f x` identically on `R`!
2. Smooth 2D logarithmic parametrix `logParam x y = (1 / (2 * pi)) * log (sqrt (x^2 + y^2))`:
   - Smooth and strictly harmonic (`d_xx logParam + d_yy logParam = 0`) everywhere on `R^2 \ {(0, 0)}`
     (explicit example of a parametrix smooth away from the origin!).
3. Left-parametrix Fredholm reduction and uniqueness:
   - On any real vector space `V` with linear operators `L, P, K : V ->ₗ[R] V` satisfying the left
     parametrix identity `P o L = id - K`: `L u = f` implies the Fredholm equation `(id - K) u = P f`.
   - Exact finite Neumann identity `(sum_{k=0}^{m-1} K^k) o (id - K) = id - K^m` in any
     `Ring` / `End V`.
   - Contraction uniqueness & decay: on any normed space `E`, if `||K v|| <= q * ||v||` with
     `0 <= q < 1`, then `||K^m v|| <= q^m * ||v|| -> 0` as `m -> +infinity`, and the Fredholm
     equation `(id - K) u = g` has at most one solution!

What is NOT formalized:
- Variable-coefficient hypoelliptic pseudodifferential calculus / references (the literature
  question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_219664

open Filter MeasureTheory

def green1 (x y : ℝ) : ℝ :=
  min x y - x * y

noncomputable def greenOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * (∫ y in (0 : ℝ)..x, y * f y) + x * (∫ y in x..1, (1 - y) * f y)

noncomputable def logParam (x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.log (Real.sqrt (x ^ 2 + y ^ 2))

theorem main : (∀ (x y : ℝ), green1 x y = green1 y x ∧ (x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → green1 0 y = 0 ∧ green1 1 y = 0 ∧ 0 ≤ green1 x y ∧ green1 x y ≤ 1 / 4) ∧ green1 (1 / 2) (1 / 2) = 1 / 4) ∧ (∀ (f : ℝ → ℝ) (x : ℝ), Continuous f → greenOp f 0 = 0 ∧ greenOp f 1 = 0 ∧ (x ∈ Set.Icc 0 1 → greenOp f x = ∫ y in (0 : ℝ)..1, green1 x y * f y) ∧ -(deriv (deriv (greenOp f)) x) = f x) ∧ (∀ (x y : ℝ), x ^ 2 + y ^ 2 ≠ 0 → deriv (deriv (fun u => logParam u y)) x + deriv (deriv (fun v => logParam x v)) y = 0) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (L P K : V →ₗ[ℝ] V) (u f : V) (m : ℕ), P.comp L = (LinearMap.id : V →ₗ[ℝ] V) - K → (L u = f → ((LinearMap.id : V →ₗ[ℝ] V) - K) u = P f) ∧ ((∑ k ∈ Finset.range m, K ^ k) * (1 - K) = 1 - K ^ m)) ∧ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →ₗ[ℝ] E) (q : ℝ) (u₁ u₂ g : E), 0 ≤ q → q < 1 → (∀ v : E, ‖K v‖ ≤ q * ‖v‖) → (∀ m : ℕ, ‖(K ^ m) u₁‖ ≤ q ^ m * ‖u₁‖) ∧ Tendsto (fun m : ℕ => ‖(K ^ m) u₁‖) atTop (nhds 0) ∧ (u₁ - K u₁ = g → u₂ - K u₂ = g → u₁ = u₂)) := by sorry

end OMA.S_mo_219664
