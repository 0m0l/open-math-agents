import Mathlib

/-!
# Morse Gradient Flow, Graded Morse Complex, and Symplectic MMP on the One-Point Blow-Up

Source: https://mathoverflow.net/questions/283451
(Question body: comparing two ways to compute the rational cohomology of a compact symplectic
manifold: (I) the Morse complex `CM(X)` with boundary operator counting isolated gradient
trajectories, and (II) the symplectic minimal model program varying `omega_t = omega_0 - t * c_1`
until degeneration.)

What is formalized here (exact finite-dimensional models of both strategies):
1. Quadratic Morse model `f(x) = sum_i c_i * x_i^2` on `R^n`:
   - Nondegenerate diagonal Hessian (`prod_i (2 * c_i) != 0`) iff `forall i, c_i != 0`.
   - Exact negative gradient flow `gamma(t)_i = exp(-2 * c_i * t) * x_i` solves
     `gamma_i'(t) = -grad_i f(gamma(t))`, satisfies the energy dissipation identity
     `f(gamma(t)) + int_0^t |grad f(gamma(s))|^2 ds = f(x)` and monotone decrease `f(gamma(t)) <= f(x)`.
   - Stable directions (`c_i > 0`) decay to `0` as `t -> +infinity`; unstable directions
     (`c_i < 0`, `x_i != 0`) blow up in absolute value as `t -> +infinity`.
2. Finite graded rational Morse chain complex `d_k : Q^{n_{k+1}} -> Q^{n_k}` with `d_k o d_{k+1} = 0`
   and `d_N = 0`:
   - Weak Morse inequalities: Betti numbers `b_k = dim(ker d_{k-1}) - dim(im d_k)` satisfy
     `0 <= b_k <= n_k` for all `k`.
   - Exact Morse-Euler characteristic identity:
     `sum_{k=0}^N (-1)^k * n_k = sum_{k=0}^N (-1)^k * b_k`.
3. Symplectic MMP canonical ray `omega_t = omega_0 - t * c_1` on `Bl_1(CP^2)`:
   - With `omega_0 = a * H - b * E` (`0 < b < a`), `K = -c_1 = -3 * H + E`, so
     `omega_t = (a - 3 * t) * H - (b - t) * E`:
     - Curve areas are `areaH t = a - 3 * t`, `areaE t = b - t`, `areaF t = a - b - 2 * t`
       (the exceptional curve `E`, hyperplane `H`, and ruling fiber `F = H - E`).
     - Symplectic volume `(a - 3 * t)^2 - (b - t)^2 = (a - b - 2 * t) * (a + b - 4 * t)` is
       strictly positive for all `0 <= t < min b ((a - b) / 2)`.
     - Blow-down vs ruling-collapse bifurcation at `a = 3 * b`: if `3 * b <= a`, then `E` hits
       area `0` first at `t* = b` while `H` still has area `a - 3 * b >= 0` (and `> 0` when
       `3 * b < a`); if `a < 3 * b`, then the fiber `H - E` hits area `0` first at
       `t* = (a - b) / 2 < b` while `E` still has positive area `(3 * b - a) / 2 > 0`.

What is NOT formalized:
- General Floer homology, Gromov-Witten surgery invariance, or construction of cohomology bases
  for arbitrary compact symplectic manifolds via the symplectic MMP.

Credit: @yhay81
-/

namespace OMA.S_mo_283451

open Filter MeasureTheory

def morseF (n : ℕ) (c x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, c i * (x i) ^ 2

noncomputable def morseFlow (n : ℕ) (c x : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-2 * c i * t) * x i

def gradNormSq (n : ℕ) (c x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (2 * c i * x i) ^ 2

noncomputable def morseDimZ {n : ℕ → ℕ} (d : ∀ k, (Fin (n (k + 1)) → ℚ) →ₗ[ℚ] (Fin (n k) → ℚ)) : ℕ → ℕ
  | 0 => n 0
  | k + 1 => Module.finrank ℚ (LinearMap.ker (d k))

noncomputable def morseDimB {n : ℕ → ℕ} (d : ∀ k, (Fin (n (k + 1)) → ℚ) →ₗ[ℚ] (Fin (n k) → ℚ)) (k : ℕ) : ℕ :=
  Module.finrank ℚ (LinearMap.range (d k))

theorem main : (∀ (n : ℕ) (c x : Fin n → ℝ) (t : ℝ), ((∏ i : Fin n, (2 * c i)) ≠ 0 ↔ ∀ i : Fin n, c i ≠ 0) ∧ (∀ i : Fin n, deriv (fun s => morseFlow n c x s i) t = -(2 * c i * morseFlow n c x t i)) ∧ (0 ≤ t → morseF n c (morseFlow n c x t) + ∫ s in (0 : ℝ)..t, gradNormSq n c (morseFlow n c x s) = morseF n c x ∧ morseF n c (morseFlow n c x t) ≤ morseF n c x) ∧ (∀ i : Fin n, (0 < c i → Tendsto (fun s => morseFlow n c x s i) atTop (nhds 0)) ∧ (c i < 0 → x i ≠ 0 → Tendsto (fun s => |morseFlow n c x s i|) atTop atTop))) ∧ (∀ (N : ℕ) (n : ℕ → ℕ) (d : ∀ k, (Fin (n (k + 1)) → ℚ) →ₗ[ℚ] (Fin (n k) → ℚ)), (∀ k : ℕ, (d k).comp (d (k + 1)) = 0) → d N = 0 → (∀ k : ℕ, morseDimB d k ≤ morseDimZ d k ∧ morseDimZ d k - morseDimB d k ≤ n k) ∧ (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (n k : ℤ) = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * ((morseDimZ d k : ℤ) - (morseDimB d k : ℤ)))) ∧ (∀ (a b t : ℝ), 0 < b → b < a → let aH := a - 3 * t; let aE := b - t; let aF := a - b - 2 * t; (aH ^ 2 - aE ^ 2 = aF * (a + b - 4 * t)) ∧ (0 ≤ t → t < min b ((a - b) / 2) → 0 < aE ∧ 0 < aF ∧ 0 < aH ^ 2 - aE ^ 2) ∧ (3 * b < a → (a - b - 2 * b > 0 ∧ b - b = 0 ∧ 0 < a - 3 * b)) ∧ (a < 3 * b → let tStar := (a - b) / 2; tStar < b ∧ a - b - 2 * tStar = 0 ∧ 0 < b - tStar ∧ 0 < tStar)) := by sorry

end OMA.S_mo_283451
