import Mathlib

/-!
# Weighted integral decay of the hard-sphere Boltzmann linearized kernel

Source: https://arxiv.org/abs/2304.01129 (Section 3, Lemma `\ref{lem:kernel-operator}`;
also citing Guo 2010 Lemma 3 and Guo--Jang--Jiang 2010 Lemma 2.3).

For the hard-sphere Boltzmann equation with global Maxwellian
$$M(v) = (2\pi)^{-3/2} e^{-|v|^2/2},$$
collision frequency
$$\nu(v) = \int_{\mathbb{R}^3} \int_{\mathbb{S}^2} q_0 |\omega \cdot (v-u)| M(u)\,d\omega\,du
  = \int_{\mathbb{R}^3} 2\pi q_0 |v-u| M(u)\,du,$$
and polynomial-Gaussian weight $\langle v \rangle^{\theta} e^{\varrho |v|^2/2}$
with $0 \le \varrho < 1/2$ and $\theta \ge 0$, Lemma `\ref{lem:kernel-operator}`
states that the linearized kernel $k(u,v)$ satisfies the Grad bound
$$|k(u,v)| \lesssim (|u-v| + |u-v|^{-1})
  \exp\left(-\frac{|u-v|^2}{4} - \frac{(|u|^2 - |v|^2)^2}{4|u-v|^2}\right),$$
and that for $\delta > 0$ sufficiently small and all $v \in \mathbb{R}^3$,
$$\int_{\mathbb{R}^3} e^{\delta |u-v|^2} |k(u,v)|
  \frac{\langle v \rangle^{\theta} e^{\varrho |v|^2/2}}
       {\langle u \rangle^{\theta} e^{\varrho |u|^2/2}}\,du
  \lesssim \nu(v)^{-1}.$$

Conventions mapped to Mathlib:
- Velocity space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure `volume`.
- The Japanese bracket is `√(1 + ‖v‖ ^ 2)`.
- We prove the weighted integral estimate in the sharp quantitative form
  for all `0 ≤ ϱ < 1 / 2`, `0 ≤ θ`, and every `0 < δ < (1 - ϱ ^ 2) / 4`:
  assuming the Grad pointwise bound on `k` (for `u ≠ v`) with constant `C₀ > 0`
  and `AEStronglyMeasurable (fun u => k u v) volume`, the weighted integrand is
  Lebesgue-integrable for every `v` and bounded above by `C / (1 + ‖v‖)`.
- We also prove that for every `q₀ > 0`, the hard-sphere collision frequency
  `hardSphereNu q₀ v = ∫ u, (2 * π * q₀ * ‖v - u‖) * M u` is strictly positive
  and satisfies `hardSphereNu q₀ v ≤ C_ν * (1 + ‖v‖)`, yielding the stated
  `C' / hardSphereNu q₀ v` bound uniformly in `v`.

Not stated: deriving the Grad pointwise bound on `k` from the Carleman
representation of `Q*[M, M^{1/2} f]`, nor evaluating the elementary sphere
integral `∫_{S^2} |ω · z| dω = 2π ‖z‖`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2304_01129

open MeasureTheory Real

/-- Three-dimensional Euclidean velocity space. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Japanese bracket `⟨v⟩ = √(1 + ‖v‖²)`. -/
noncomputable def jpBr (v : Vel) : ℝ := √(1 + ‖v‖ ^ 2)

/-- Global Maxwellian `M(v) = (2π)^(-3/2) exp(-‖v‖² / 2)`. -/
noncomputable def maxwellian (v : Vel) : ℝ :=
  (2 * π) ^ (-(3 : ℝ) / 2) * exp (-(‖v‖ ^ 2) / 2)

/-- Hard-sphere collision frequency `ν(v) = ∫ 2π q₀ ‖v - u‖ M(u) du`. -/
noncomputable def hardSphereNu (q₀ : ℝ) (v : Vel) : ℝ :=
  ∫ u : Vel, (2 * π * q₀ * ‖v - u‖) * maxwellian u

/-- Weighted Grad-kernel integrand in Lemma `\ref{lem:kernel-operator}`. -/
noncomputable def weightedIntegrand (k : Vel → Vel → ℝ) (δ ϱ θ : ℝ) (v u : Vel) : ℝ :=
  exp (δ * ‖u - v‖ ^ 2) * |k u v| *
    (((jpBr v) ^ θ * exp (ϱ * ‖v‖ ^ 2 / 2)) / ((jpBr u) ^ θ * exp (ϱ * ‖u‖ ^ 2 / 2)))

theorem main :
    ∀ (k : Vel → Vel → ℝ) (C₀ ϱ θ δ q₀ : ℝ)
      (_hC₀ : 0 < C₀)
      (_hϱ0 : 0 ≤ ϱ) (_hϱ1 : ϱ < 1 / 2)
      (_hθ : 0 ≤ θ)
      (_hδ0 : 0 < δ) (_hδ1 : δ < (1 - ϱ ^ 2) / 4)
      (_hq₀ : 0 < q₀)
      (_hmeas : ∀ v : Vel, AEStronglyMeasurable (fun u : Vel => k u v) volume)
      (_hgrad : ∀ u v : Vel, u ≠ v →
        |k u v| ≤ C₀ * (‖u - v‖ + ‖u - v‖⁻¹) *
          exp (-(‖u - v‖ ^ 2) / 4 - (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 / (4 * ‖u - v‖ ^ 2))),
      (∃ C : ℝ, 0 < C ∧ ∀ v : Vel,
        Integrable (weightedIntegrand k δ ϱ θ v) volume ∧
        ∫ u : Vel, weightedIntegrand k δ ϱ θ v u ≤ C / (1 + ‖v‖)) ∧
      (∃ Cν : ℝ, 0 < Cν ∧ ∀ v : Vel,
        0 < hardSphereNu q₀ v ∧ hardSphereNu q₀ v ≤ Cν * (1 + ‖v‖)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ v : Vel,
        Integrable (weightedIntegrand k δ ϱ θ v) volume ∧
        ∫ u : Vel, weightedIntegrand k δ ϱ θ v u ≤ C' / hardSphereNu q₀ v) := by sorry

end OMA.S_arxiv_2304_01129
