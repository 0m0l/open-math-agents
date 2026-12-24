import Mathlib

/-!
# Euclidean Heat Kernel, Chapman-Kolmogorov Semigroup, and Schrodinger Barrier

Source: https://mathoverflow.net/questions/195091
(Question body: heat kernels for generalized Laplacians `D = nabla^* nabla + R` on non-compact
Riemannian manifolds, heat equation `(d_t + D) K = 0`, semigroup property, positivity/Gaussian
decay estimates.)

What is formalized here (exact Euclidean `R^n` heat kernel and generalized potential barrier):
1. `n`-dimensional Euclidean heat kernel `heatK n t x = (4 * pi * t)^{-n/2} * exp(-|x|^2 / (4 * t))`
   for `t > 0`:
   - Strictly positive everywhere and satisfies the pointwise `L^infinity` bound
     `heatK n t x <= (4 * pi * t)^{-n/2}` (with equality at `x = 0`).
   - Exact parabolic scaling homogeneity: `heatK n (lam^2 * t) (lam • x) = lam^{-n} * heatK n t x`
     for all `lam > 0`.
   - Exact `n`-dimensional heat equation: `d_t (heatK n t x) = Delta (heatK n t ·) x` for all
     `t > 0` and all `x : Fin n -> R`.
   - Uniform decay to `0` as `t -> +infinity` whenever `n >= 1`.
2. 1D mass normalization and Chapman-Kolmogorov semigroup identity:
   - `int_R heatK 1 t x dx = 1` for all `t > 0`.
   - `int_R heatK 1 s (x - y) * heatK 1 t y dy = heatK 1 (s + t) x` for all `s, t > 0` and `x : R`.
3. Generalized Laplacian (Schrodinger) barrier `u_c(t, x) = exp(-c * t) * heatK n t x`:
   - Solves exact damped heat equation `d_t u_c - Delta u_c + c * u_c = 0`.
   - For any potential `V(x) >= c`, `d_t u_c - Delta u_c + V(x) * u_c = (V(x) - c) * u_c >= 0`
     (exact supersolution barrier yielding pointwise decay `exp(-c * t) * (4 * pi * t)^{-n/2}`).

What is NOT formalized:
- Global parametrix construction of heat kernels for generalized Laplacians on general
  non-compact Riemannian manifolds (the literature question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_195091

open Filter MeasureTheory

noncomputable def normSq (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j ^ 2

noncomputable def pDeriv (n : ℕ) (j : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

noncomputable def lap (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, pDeriv n j (pDeriv n j f) x

noncomputable def heatK (n : ℕ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) * Real.exp (-normSq n x / (4 * t))

noncomputable def heatK1 (t x : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * t))

theorem main : (∀ (n : ℕ) (t lam : ℝ) (x : Fin n → ℝ), 0 < t → 0 < lam → 0 < heatK n t x ∧ heatK n t x ≤ (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) ∧ heatK n t 0 = (4 * Real.pi * t) ^ (-((n : ℝ) / 2)) ∧ heatK n (lam ^ 2 * t) (lam • x) = lam ^ (-(n : ℝ)) * heatK n t x ∧ deriv (fun s => heatK n s x) t = lap n (heatK n t) x ∧ (1 ≤ n → Tendsto (fun s : ℝ => heatK n s x) atTop (nhds 0))) ∧ (∀ (s t x : ℝ), 0 < s → 0 < t → (∫ y : ℝ, heatK1 t y = 1) ∧ (∫ y : ℝ, heatK1 s (x - y) * heatK1 t y = heatK1 (s + t) x)) ∧ (∀ (n : ℕ) (c V t : ℝ) (x : Fin n → ℝ), 0 < t → (let u := fun (s : ℝ) (z : Fin n → ℝ) => Real.exp (-c * s) * heatK n s z; deriv (fun s => u s x) t - lap n (u t) x + c * u t x = 0 ∧ (c ≤ V → 0 ≤ deriv (fun s => u s x) t - lap n (u t) x + V * u t x))) := by sorry

end OMA.S_mo_195091
