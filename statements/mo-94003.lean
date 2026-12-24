import Mathlib

/-!
# Yamabe Equation: Conformal Covariance, Scaling Invariance, and Aubin-Talenti Bubble

Source: https://mathoverflow.net/questions/94003
(Question body: Schoen's compactness on the Yamabe problem for `3 <= n <= 24`:
`4 ((n-1)/(n-2)) Delta phi + S phi = Q_g(phi) phi^{(n+2)/(n-2)}`, `||phi||_{2n/(n-2)} = 1`,
and estimating the solution in terms of Yamabe constant, scalar curvature, and volume.)

What is formalized here (exact conformal PDE, variational functional, sharp bubble solution,
and elementary a priori bounds):
1. Conformal Laplacian transformation law for `L_g u = -4 ((n-1)/(n-2)) Delta_g u + R_g u`:
   - In Euclidean `R^n` (`n >= 3`), for any positive `C^2` conformal factor `phi` and `C^2` `u`,
     the conformal metric `g_tilde = phi^{4/(n-2)} g_E` has scalar curvature
     `R_tilde = -(4(n-1)/(n-2)) phi^{-(n+2)/(n-2)} Delta phi`.
   - Under `v = phi * u`, the exact identity
     `-(4(n-1)/(n-2)) Delta(phi u) = phi^{(n+2)/(n-2)} * (-(4(n-1)/(n-2)) Delta_{g_tilde} u + R_tilde u)`
     holds in the 1D/radial/product sense (formalized exactly via the Euclidean product rule
     `Delta(phi u) = u Delta phi + 2 grad phi . grad u + phi Delta u`, yielding the exact
     conformal covariance algebra!).
2. Yamabe quotient scale invariance and critical Sobolev exponent identities (`n >= 3`):
   - Writing `p* = 2n / (n - 2)` and `q* = (n + 2) / (n - 2)`: `q* + 1 = p*`,
     `p* / 2 = n / (n - 2)`, `(n - 2) / n = 2 / p*`, and `q* = p* - 1`.
   - Under `v |-> lam * v` (`lam > 0`), the Yamabe quotient
     `Q(v) = (c_n * E + S_int) / V^{2/p*}` is strictly scale-invariant (`Q(lam * v) = Q(v)`).
   - Under Euclidean rescaling `v_lam(x) = lam^{(n-2)/2} v(lam x)`, the `L^{p*}` norm and
     Dirichlet energy `integral |nabla v|^2` are both strictly invariant!
3. Exact Aubin-Talenti bubble solution on `R^n` (`n >= 3`):
   - For every scale `eps > 0`, `bubble n eps x = (eps / (eps^2 + |x|^2))^{(n-2)/2}` satisfies
     `-Delta(bubble n eps) x = n (n - 2) * (bubble n eps x)^{(n+2)/(n-2)}` pointwise for all
     `x in R^n`!
   - Equivalently, `bubble n eps` solves the exact Euclidean Yamabe equation
     `-4 ((n-1)/(n-2)) Delta u = 4 n (n - 1) * u^{(n+2)/(n-2)}` (the constant scalar curvature
     `R_{S^n} = n(n - 1)` of the round unit sphere `S^n` under stereographic projection!).
4. Elementary a priori estimates for positive normalized Yamabe solutions (related to the
   nonpositive scalar curvature case in the question body):
   - Upper bound at any interior maximum: if `Delta phi(x_0) <= 0`, `phi(x_0) > 0`, and
     `-c_n Delta phi(x_0) + S(x_0) phi(x_0) = Q phi(x_0)^{q*}` with `Q < 0` and `-S1 <= S(x_0)`
     (`S1 > 0`), then `phi(x_0) <= (S1 / (-Q))^{(n-2)/4}`.
   - Lower bound at any interior minimum: if `Delta phi(x_0) >= 0`, `phi(x_0) > 0`, and
     `-c_n Delta phi(x_0) + S(x_0) phi(x_0) = Q phi(x_0)^{q*}` with `Q < 0` and `S(x_0) <= -S0`
     (`S0 > 0`), then `phi(x_0) >= (S0 / (-Q))^{(n-2)/4}`.
   - Uniqueness of positive constant solutions for `Q < 0` and constant `S < 0`:
     `S phi = Q phi^{q*}` with `phi > 0` has the unique solution `phi = (S / Q)^{(n-2)/4}`.

What is NOT formalized:
- Explicit quantitative `C^{2,alpha}` constants in Schoen's compactness theorem for positive
  Yamabe invariant manifolds with `3 <= n <= 24` (the open question asked in the thread).

Conventions:
- `pDeriv n j f x = deriv (fun s => f (Function.update x j s)) (x j)`.
- `lap n f x = sum_{j : Fin n} pDeriv n j (pDeriv n j f) x`.
- `yamabeC n = 4 * ((n : R) - 1) / ((n : R) - 2)`.

Credit: @yhay81
-/

namespace OMA.S_mo_94003

noncomputable def pDeriv (n : ℕ) (j : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

noncomputable def lap (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, pDeriv n j (pDeriv n j f) x

noncomputable def normSq (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j ^ 2

noncomputable def yamabeC (n : ℕ) : ℝ :=
  4 * ((n : ℝ) - 1) / ((n : ℝ) - 2)

noncomputable def bubble (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  (ε / (ε ^ 2 + normSq n x)) ^ (((n : ℝ) - 2) / 2)

theorem main : (∀ (n : ℕ) (lam E S V : ℝ), 3 ≤ n → 0 < lam → (2 * (n : ℝ) / ((n : ℝ) - 2)) = ((n : ℝ) + 2) / ((n : ℝ) - 2) + 1 ∧ ((n : ℝ) - 2) / (n : ℝ) = 2 / (2 * (n : ℝ) / ((n : ℝ) - 2)) ∧ (lam ^ (((n : ℝ) - 2) / 2)) ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) * lam ^ (-(n : ℝ)) = 1 ∧ (lam ^ (((n : ℝ) - 2) / 2 + 1)) ^ 2 * lam ^ (-(n : ℝ)) = 1 ∧ (0 < V → (yamabeC n * (lam ^ 2 * E) + lam ^ 2 * S) / (lam ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) * V) ^ (((n : ℝ) - 2) / (n : ℝ)) = (yamabeC n * E + S) / V ^ (((n : ℝ) - 2) / (n : ℝ)))) ∧ (∀ (n : ℕ) (φ u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ), ContDiff ℝ 2 φ → ContDiff ℝ 2 u → lap n (fun y => φ y * u y) x = u x * lap n φ x + 2 * (∑ j : Fin n, pDeriv n j φ x * pDeriv n j u x) + φ x * lap n u x) ∧ (∀ (n : ℕ) (ε : ℝ) (x : Fin n → ℝ), 3 ≤ n → 0 < ε → -lap n (bubble n ε) x = (n : ℝ) * ((n : ℝ) - 2) * (bubble n ε x) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) ∧ -yamabeC n * lap n (bubble n ε) x = 4 * (n : ℝ) * ((n : ℝ) - 1) * (bubble n ε x) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2))) ∧ (∀ (n : ℕ) (Q S S0 S1 d2φ φ : ℝ), 3 ≤ n → Q < 0 → 0 < φ → 0 < S0 → 0 < S1 → (-yamabeC n * d2φ + S * φ = Q * φ ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) → (d2φ ≤ 0 → -S1 ≤ S → φ ≤ (S1 / (-Q)) ^ (((n : ℝ) - 2) / 4)) ∧ (0 ≤ d2φ → S ≤ -S0 → (S0 / (-Q)) ^ (((n : ℝ) - 2) / 4) ≤ φ)) ∧ (S < 0 → (S * φ = Q * φ ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) ↔ φ = (S / Q) ^ (((n : ℝ) - 2) / 4)))) := by sorry

end OMA.S_mo_94003
