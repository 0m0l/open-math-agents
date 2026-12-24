import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace OMA.S_mo_390895

/--
Infinitesimal generator $L$ of a one-dimensional jump-diffusion process
$dX_t = \mu(X_t)\,dt + \sigma_B(X_t)\,dW_t + \sigma_J\,dN_t$
with drift $\mu$, diffusion coefficient $D = \frac{1}{2}\sigma_B^2$, Poisson jump rate $\lambda$,
and jump size $\sigma_J$:
$$(L\varphi)(x) = \mu(x)\varphi'(x) + D(x)\varphi''(x) + \lambda\bigl(\varphi(x + \sigma_J) - \varphi(x)\bigr).$$
-/
noncomputable def jumpDiffusionGenerator (μ D : ℝ → ℝ) (lam σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x * deriv φ x + D x * deriv (deriv φ) x + lam * (φ (x + σ) - φ x)

/--
Formal $L^2$-adjoint (generalized Fokker–Planck operator) $L^*$ of `jumpDiffusionGenerator`:
$$(L^* p)(x) = -\frac{d}{dx}\bigl(\mu(x) p(x)\bigr) + \frac{d^2}{dx^2}\bigl(D(x) p(x)\bigr)
  + \lambda\bigl(p(x - \sigma_J) - p(x)\bigr).$$
-/
noncomputable def fokkerPlanckOperator (μ D : ℝ → ℝ) (lam σ : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y => μ y * p y) x + deriv (deriv (fun y => D y * p y)) x + lam * (p (x - σ) - p x)

/--
In MathOverflow question 390895 ("Generalized Fokker-Planck equation"), the asker asks how to
derive the generalized Fokker–Planck equation for a stochastic differential equation
$dX = \mu(X, t)\,dt + \sigma(X, t)\,dY$ when the driving noise $Y$ is a Poisson process or a
weighted sum of a Brownian motion and a Poisson process.

We prove the exact $L^2$-duality (weak-form Fokker–Planck derivation) between the jump-diffusion
infinitesimal generator $L$ and the generalized Fokker–Planck operator $L^*$: for any smooth
compactly supported test function $\varphi \in C_c^2(\mathbb{R})$, any $C^1$ drift $\mu$,
any $C^2$ diffusion coefficient $D$, any Poisson jump rate $\lambda$ and jump size $\sigma$,
and any $C^2$ density $p$,
$$\int_{\mathbb{R}} (L\varphi)(x)\,p(x)\,dx = \int_{\mathbb{R}} \varphi(x)\,(L^* p)(x)\,dx.$$
Equivalently, $\frac{d}{dt}\mathbb{E}[\varphi(X_t)] = \mathbb{E}[(L\varphi)(X_t)]$ implies the
generalized Fokker–Planck equation
$\partial_t p = -\partial_x(\mu p) + \partial_x^2(D p) + \lambda(p(\cdot - \sigma) - p)$.

Credit: @yhay81
-/
theorem main :
    ∀ (μ D p φ : ℝ → ℝ) (lam σ : ℝ),
      ContDiff ℝ 1 μ →
      ContDiff ℝ 2 D →
      ContDiff ℝ 2 p →
      ContDiff ℝ 2 φ →
      HasCompactSupport φ →
      ∫ x : ℝ, jumpDiffusionGenerator μ D lam σ φ x * p x =
        ∫ x : ℝ, φ x * fokkerPlanckOperator μ D lam σ p x := by
  sorry

end OMA.S_mo_390895
