import Mathlib

/-!
# Large-order asymptotics of the Hankel function for fixed real argument

Source: https://mathoverflow.net/questions/357204

For real $z > 0$ and complex order $\nu = r e^{i\theta}$ with $0 < \theta < \pi$, we formalize:
1. The series asymptotic $J_\nu(z) \sim \frac{(z/2)^\nu}{\Gamma(\nu+1)}$ as $r \to \infty$ for all
   $\theta \in (0, \pi)$.
2. Disproof of the conjectured asymptotic $H_\nu^{(1)}(z) \to 2 J_\nu(z) \to \frac{2(z/2)^\nu}{\Gamma(\nu+1)}$
   on $\theta \in (0, \pi/2)$ (which includes $\pi/3 < \theta < \pi/2$): as $r \to \infty$,
   $|H_\nu^{(1)}(z) / (2 J_\nu(z))| \to \infty$ and $|H_\nu^{(1)}(z) - 2 J_\nu(z)| \to \infty$.
3. Proof that the asymptotic $H_\nu^{(1)}(z) \sim 2 J_\nu(z) \sim \frac{2(z/2)^\nu}{\Gamma(\nu+1)}$
   instead holds for $\theta \in (\pi/2, \pi)$, so the true transition is at $\theta = \pi/2$.
-/

namespace OMA.S_mo_357204

/-- The Bessel function of the first kind $J_\nu(z)$ defined by its power series. -/
noncomputable def besselJ (ν z : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * Complex.Gamma (ν + m + 1))) *
    (z / 2) ^ (ν + 2 * m)

/-- The Hankel function of the first kind $H_\nu^{(1)}(z)$ expressed via $J_{\pm \nu}(z)$. -/
noncomputable def hankelH1 (ν z : ℂ) : ℂ :=
  (besselJ (-ν) z - Complex.exp (-Complex.I * Real.pi * ν) * besselJ ν z) /
    (Complex.I * Complex.sin (Real.pi * ν))

/-- Complex order $\nu = r e^{i\theta}$ along a ray at angle $\theta$. -/
noncomputable def rayOrder (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Complete asymptotic behavior of $J_\nu(z)$ and $H_\nu^{(1)}(z)$ for fixed $z > 0$ and
$\nu = r e^{i\theta}$ ($0 < \theta < \pi$, $\theta \neq \pi/2$) as $r \to \infty$, disproving the
conjecture $H_\nu^{(1)}(z) \sim 2 J_\nu(z)$ on $(0, \pi/2)$ (including $(\pi/3, \pi/2)$) and
establishing it on $(\pi/2, \pi)$. -/
theorem main :
    (∀ z : ℝ, 0 < z → ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      Filter.Tendsto
        (fun r : ℝ =>
          besselJ (rayOrder r θ) z /
            ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)))
        Filter.atTop (nhds 1)) ∧
    (∀ z : ℝ, 0 < z → ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      Filter.Tendsto
        (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z)‖)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z‖)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto
        (fun r : ℝ => hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z))
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun r : ℝ => hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z)
        Filter.atTop (nhds 0)) ∧
    (∀ z : ℝ, 0 < z → ∀ θ : ℝ, Real.pi / 2 < θ → θ < Real.pi →
      Filter.Tendsto
        (fun r : ℝ => hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun r : ℝ =>
          hankelH1 (rayOrder r θ) z /
            (2 * (z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)))
        Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_357204
