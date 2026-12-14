import Mathlib

/-!
# Simplification and asymptotic behaviour of a two-dimensional Gamma–Fourier integral

Source: https://mathoverflow.net/questions/67995

MathOverflow 67995 (Ian Martin, from *The Lucas Orchard*) considers the two-dimensional
Fourier integral
$$
I(u_1, u_2) := \int_{-\infty}^{\infty} \int_{-\infty}^{\infty}
  \frac{e^{i u_1 z_1 + i u_2 z_2}\,\Gamma(a + i z_1 + i z_2)\,\Gamma(a - i z_1)\,\Gamma(a - i z_2)}
       {\lambda - \left\{(a - 1 + i z_1 + i z_2)^2 + (a - i z_1)^2 + (a - i z_2)^2\right\}}
  \, dz_1 \, dz_2
$$
for real $u_1, u_2$ and real parameters $a > 0$ and $\lambda > (a - 1)^2 + a^2 + a^2$.
The question asks:
1. Whether the integral can be simplified.
2. What its qualitative and asymptotic behaviour is as $u_1 \to \infty$ (with $u_2$ fixed) and as
   $u_1, u_2 \to \infty$ with $u_1 - u_2 = K$ constant, especially in the regime where $\lambda$
   is small ($\lambda \approx (a - 1)^2 + a^2 + a^2$).

Let $\kappa = \sqrt{\frac{2}{3}\left(\lambda - 3\left(a - \frac{1}{3}\right)^2\right)} > \frac{2}{3}$
and let $K_0(r) = \int_0^\infty e^{-r \cosh t}\,dt$ be the modified Bessel function of the second
kind of order $0$. `theorem main` establishes four results for every $a > 0$ and
$\lambda > (a - 1)^2 + a^2 + a^2$:

1. **Exact real $K_0$-convolution simplification and strict positivity**: for all $u_1, u_2 \in \mathbb{R}$,
   $I(u_1, u_2)$ is real and strictly positive and equals
   $$
   \frac{2\pi\,\Gamma(3a)}{\sqrt{3}} \int_{\mathbb{R}} \int_{\mathbb{R}}
     \frac{e^{a(v_1 + v_2)}}{(1 + e^{v_1} + e^{v_2})^{3a}}
     e^{\frac{(u_1 - v_1) + (u_2 - v_2)}{3}}
     K_0\!\left(\kappa \sqrt{(u_1 - v_1)^2 - (u_1 - v_1)(u_2 - v_2) + (u_2 - v_2)^2}\right)
     dv_2 \, dv_1.
   $$
2. **Exact diagonal exponential decay rate** ($u_1 = u + K$, $u_2 = u$, $u \to +\infty$):
   $$
   \lim_{u \to +\infty} \frac{-\log(\operatorname{Re} I(u + K, u))}{u}
     = \min\!\left(a, \; \kappa - \frac{2}{3}\right),
   $$
   showing the phase transition at $\lambda = \frac{9}{2} a^2 + 1$.
3. **Sharp leading diagonal asymptotic in the small-$\lambda$ regime**
   ($\lambda < \frac{9}{2} a^2 + 1$, equivalently $\kappa - \frac{2}{3} < a$):
   $$
   \lim_{u \to +\infty} \sqrt{u}\, e^{(\kappa - 2/3) u}\, \operatorname{Re} I(u + K, u)
     = \sqrt{\frac{2\pi^3}{3\kappa}}\,
       \Gamma\!\left(a - \kappa + \frac{2}{3}\right)
       \Gamma\!\left(a + \frac{\kappa}{2} - \frac{1}{3}\right)^2
       e^{-\left(\frac{\kappa}{2} - \frac{1}{3}\right) K}.
   $$
4. **Exact axis exponential decay rate** ($u_1 \to +\infty$ with $u_2$ fixed):
   $$
   \lim_{u_1 \to +\infty} \frac{-\log(\operatorname{Re} I(u_1, u_2))}{u_1}
     = \begin{cases}
       \kappa - \frac{1}{3} & \text{if } a > \frac{2}{3} \text{ and } \lambda \le (3a - 1)^2, \\
       \frac{a - 1 + \sqrt{2\lambda - (3a - 1)^2}}{2}
         & \text{if } \neg\bigl(a > \frac{2}{3} \wedge \lambda \le (3a - 1)^2\bigr)
           \text{ and } \lambda < 9a^2 + 1, \\
       2a & \text{if } \lambda \ge 9a^2 + 1.
     \end{cases}
   $$
-/

namespace OMA.S_mo_67995

open Filter MeasureTheory

/-- The two-dimensional Fourier integral `I(u₁, u₂)` from MathOverflow 67995. -/
noncomputable def fourierIntegral (a lam u₁ u₂ : ℝ) : ℂ :=
  ∫ z₁ : ℝ, ∫ z₂ : ℝ,
    (Complex.exp (Complex.I * ((u₁ : ℂ) * (z₁ : ℂ) + (u₂ : ℂ) * (z₂ : ℂ))) *
      Complex.Gamma ((a : ℂ) + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) *
      Complex.Gamma ((a : ℂ) - Complex.I * (z₁ : ℂ)) *
      Complex.Gamma ((a : ℂ) - Complex.I * (z₂ : ℂ))) /
    ((lam : ℂ) -
      (((a : ℂ) - 1 + Complex.I * (z₁ : ℂ) + Complex.I * (z₂ : ℂ)) ^ 2 +
        ((a : ℂ) - Complex.I * (z₁ : ℂ)) ^ 2 +
        ((a : ℂ) - Complex.I * (z₂ : ℂ)) ^ 2))

/-- Modified Bessel function of the second kind of order `0`:
`K₀(r) = ∫_{0}^{∞} exp (-r * cosh t) dt`. -/
noncomputable def besselK0 (r : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * Real.cosh t)

/-- The Bessel decay parameter `κ = √((2/3) * (λ - 3 * (a - 1/3)^2))`. -/
noncomputable def kappa (a lam : ℝ) : ℝ :=
  Real.sqrt ((2 / 3 : ℝ) * (lam - 3 * (a - 1 / 3) ^ 2))

/-- The real positive `K₀`-convolution representation of `fourierIntegral a lam u₁ u₂`. -/
noncomputable def besselConv (a lam u₁ u₂ : ℝ) : ℝ :=
  (2 * Real.pi * Real.Gamma (3 * a) / Real.sqrt 3) *
    ∫ v₁ : ℝ, ∫ v₂ : ℝ,
      (Real.exp (a * (v₁ + v₂)) / (1 + Real.exp v₁ + Real.exp v₂) ^ (3 * a)) *
        Real.exp (((u₁ - v₁) + (u₂ - v₂)) / 3) *
        besselK0 (kappa a lam *
          Real.sqrt ((u₁ - v₁) ^ 2 - (u₁ - v₁) * (u₂ - v₂) + (u₂ - v₂) ^ 2))

/-- The exact exponential decay rate of `I(u₁, u₂)` as `u₁ → +∞` with `u₂` fixed. -/
noncomputable def axisDecayRate (a lam : ℝ) : ℝ :=
  if (2 / 3 : ℝ) < a ∧ lam ≤ (3 * a - 1) ^ 2 then
    kappa a lam - 1 / 3
  else if lam < 9 * a ^ 2 + 1 then
    (a - 1 + Real.sqrt (2 * lam - (3 * a - 1) ^ 2)) / 2
  else
    2 * a

/-- Simplification, strict positivity, and exact asymptotic behaviour of the MathOverflow 67995
Fourier integral in both the diagonal limit `u₁ - u₂ = K`, `u₁, u₂ → +∞` (including the sharp
leading asymptotic in the small-`λ` regime) and the axis limit `u₁ → +∞` with `u₂` fixed. -/
theorem main :
    ∀ (a lam : ℝ), 0 < a → (a - 1) ^ 2 + a ^ 2 + a ^ 2 < lam →
      (∀ u₁ u₂ : ℝ,
        fourierIntegral a lam u₁ u₂ = (besselConv a lam u₁ u₂ : ℂ) ∧
        0 < besselConv a lam u₁ u₂) ∧
      (∀ K : ℝ,
        Tendsto (fun u : ℝ => -Real.log (fourierIntegral a lam (u + K) u).re / u)
          atTop (nhds (min a (kappa a lam - 2 / 3)))) ∧
      (lam < (9 / 2 : ℝ) * a ^ 2 + 1 → ∀ K : ℝ,
        Tendsto
          (fun u : ℝ =>
            Real.sqrt u * Real.exp ((kappa a lam - 2 / 3) * u) *
              (fourierIntegral a lam (u + K) u).re)
          atTop
          (nhds
            (Real.sqrt (2 * Real.pi ^ 3 / (3 * kappa a lam)) *
              Real.Gamma (a - kappa a lam + 2 / 3) *
              Real.Gamma (a + kappa a lam / 2 - 1 / 3) ^ 2 *
              Real.exp (-(kappa a lam / 2 - 1 / 3) * K)))) ∧
      (∀ u₂ : ℝ,
        Tendsto (fun u₁ : ℝ => -Real.log (fourierIntegral a lam u₁ u₂).re / u₁)
          atTop (nhds (axisDecayRate a lam))) := by
  sorry

end OMA.S_mo_67995
