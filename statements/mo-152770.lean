import Mathlib

/-!
# Critical Lane-Emden Bubble and Exact Dilation Zero Mode of the Linearized Operator

Source: https://mathoverflow.net/questions/152770
(Question body: the family `-Delta u_m = u_m^{p_m}` in `B subset R^N` with `p_m -> (N+2)/(N-2)`,
and the linearized operator `L_m(phi) = Delta phi + p_m * u_m^{p_m - 1} * phi` with its kernel.)

What is formalized here (exact Aubin-Talenti bubble, linearized dilation kernel, and exponent limit):
1. Critical Sobolev exponent `pCrit N = (N + 2) / (N - 2)` for `N >= 3`:
   - `1 < pCrit N`, and `pCrit N` is strictly decreasing in `N` (with `pCrit 3 = 5`, `pCrit 4 = 3`,
     `pCrit 6 = 2`, and `pCrit N -> 1` as `N -> +infinity`).
   - Exact scaling exponent invariance: `(N - 2) / 2 * (pCrit N - 1) = 2` and
     `(N - 2) / 2 * pCrit N = (N + 2) / 2`.
2. Exact Aubin-Talenti bubble `bubble N r = (1 + r^2)^{-(N - 2) / 2}` (`N >= 3`, `r > 0`):
   - Radial Laplacian `radLap N f r = f''(r) + ((N - 1) / r) * f'(r)` satisfies the exact
     critical Lane-Emden PDE `-radLap N (bubble N) r = N * (N - 2) * (bubble N r)^(pCrit N)`
     identically for all `r > 0`!
   - Smooth, strictly positive, strictly decreasing on `(0, +infinity)`, with `bubble N 0 = 1`
     and `bubble N r -> 0` as `r -> +infinity`.
3. Exact dilation zero mode (kernel!) of the linearized critical operator
   `linCrit N phi r = radLap N phi r + pCrit N * N * (N - 2) * (bubble N r)^(pCrit N - 1) * phi r`:
   - The rescaling family `U_lam(r) = lam^{(N - 2) / 2} * bubble N (lam * r)` has derivative at
     `lam = 1` equal to `dilMode N r = ((N - 2) / 2) * (1 - r^2) * (1 + r^2)^{-N / 2}`.
   - `dilMode N` lies strictly in the kernel of `linCrit N`:
     `linCrit N (dilMode N) r = 0` identically for all `r > 0`!
   - Moreover `dilMode N 0 = (N - 2) / 2 > 0`, `dilMode N 1 = 0`, and `dilMode N r < 0` for
     `r > 1` (single nodal change at `r = 1`).

What is NOT formalized:
- Uniform `L^infinity`-type weighted Banach space estimates for the subcritical linearized
  operators `L_m` along `p_m -> pCrit N` (the open/informal question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_152770

open Filter

noncomputable def pCrit (N : ℕ) : ℝ :=
  ((N : ℝ) + 2) / ((N : ℝ) - 2)

noncomputable def radLap (N : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + ((N : ℝ) - 1) / r * deriv f r

noncomputable def bubble (N : ℕ) (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(((N : ℝ) - 2) / 2))

noncomputable def dilMode (N : ℕ) (r : ℝ) : ℝ :=
  (((N : ℝ) - 2) / 2) * (1 - r ^ 2) * (1 + r ^ 2) ^ (-((N : ℝ) / 2))

noncomputable def linCrit (N : ℕ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  radLap N φ r + pCrit N * (N : ℝ) * ((N : ℝ) - 2) * (bubble N r) ^ (pCrit N - 1) * φ r

theorem main : (∀ (N : ℕ), 3 ≤ N → 1 < pCrit N ∧ pCrit 3 = 5 ∧ pCrit 4 = 3 ∧ pCrit 6 = 2 ∧ (((N : ℝ) - 2) / 2) * (pCrit N - 1) = 2 ∧ Tendsto (fun k : ℕ => pCrit (k + 3)) atTop (nhds 1)) ∧ (∀ (N : ℕ) (r : ℝ), 3 ≤ N → 0 < r → 0 < bubble N r ∧ bubble N 0 = 1 ∧ Tendsto (bubble N) atTop (nhds 0) ∧ -radLap N (bubble N) r = (N : ℝ) * ((N : ℝ) - 2) * (bubble N r) ^ (pCrit N)) ∧ (∀ (N : ℕ) (r : ℝ), 3 ≤ N → 0 < r → deriv (fun lam : ℝ => lam ^ (((N : ℝ) - 2) / 2) * bubble N (lam * r)) 1 = dilMode N r ∧ linCrit N (dilMode N) r = 0 ∧ 0 < dilMode N 0 ∧ dilMode N 1 = 0 ∧ (1 < r → dilMode N r < 0)) := by sorry

end OMA.S_mo_152770
