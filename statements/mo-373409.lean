import Mathlib

/-!
# Fourier transformation of a distribution

Source: https://mathoverflow.net/questions/373409/fourier-transformation-of-a-distribution

For spacetime dimension `d = n + 1`, the post asks for the distributional Fourier transform
with phase `exp(-i E t + i p · r)` of the right-hand limit, as `ε → 0`, of
`(-t² + ‖r‖² - i ε t)^(-α) (-t² + ‖r‖² + i ε t)^(-Δ)`.
It proposes the density
`|E² - ‖p‖|^(Δ - d/2)` times a constant on each of the positive-energy,
negative-energy, and spacelike regions selected by the displayed Heaviside factors.
The constants depend only on `d`, `α`, and `Δ`. It also proposes invariance
under `(E, α, Δ) ↦ (-E, Δ, α)`.

We take the exponents real and use principal complex powers. The initial question
does not impose a range on the exponents. The range in the post's calculation is for
its separate `α = 0` contour argument. The proposed general density uses `‖p‖` as
printed. We take the Heaviside function to vanish at zero, which has no effect on
the density as a distribution. The integrals against Schwartz tests define the
weak limit before Fourier transformation.
-/

open Filter MeasureTheory
open scoped Topology FourierTransform

namespace OMA.S_mo_373409

abbrev Spacetime (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def time {n : ℕ} (x : Spacetime n) : ℝ := x 0

noncomputable def spatialSq {n : ℕ} (x : Spacetime n) : ℝ :=
  ∑ i : Fin n, (x i.succ) ^ 2

noncomputable def kernel {n : ℕ} (α Δ ε : ℝ) (x : Spacetime n) : ℂ :=
  let q : ℂ := ((spatialSq x - (time x)^2 : ℝ) : ℂ)
  let s : ℂ := ((ε * time x : ℝ) : ℂ) * Complex.I
  (q - s) ^ (-(α : ℂ)) * (q + s) ^ (-(Δ : ℂ))

noncomputable def step (x : ℝ) : ℂ := if 0 < x then 1 else 0

noncomputable def density (n : ℕ) (Δ : ℝ) (a b c : ℂ) (E pNorm : ℝ) : ℂ :=
  let s := E^2 - pNorm
  (((|s| ^ (Δ - ((n : ℝ) + 1) / 2) : ℝ)) : ℂ) *
    (a * step s * step E + b * step s * step (-E) + c * step (-s))

theorem main :
    ∀ n : ℕ, ∃ a b c : ℝ → ℝ → ℂ,
      (∀ α Δ : ℝ, ∃ T : TemperedDistribution (Spacetime n) ℂ,
        (∀ φ : SchwartzMap (Spacetime n) ℂ,
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x => kernel α Δ ε x * φ x)) ∧
          Tendsto (fun ε => ∫ x, kernel α Δ ε x * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (T φ))) ∧
        (∀ ψ : SchwartzMap (Spacetime n) ℂ,
          let f := fun ξ : Spacetime n =>
            density n Δ (a α Δ) (b α Δ) (c α Δ)
              (2 * Real.pi * time ξ) (2 * Real.pi * Real.sqrt (spatialSq ξ)) * ψ ξ
          Integrable f ∧ (𝓕 T) ψ = ∫ ξ, f ξ)) ∧
      (∀ (α Δ E pNorm : ℝ), 0 ≤ pNorm →
        (n = 0 → pNorm = 0) →
        density n Δ (a α Δ) (b α Δ) (c α Δ) E pNorm =
        density n α (a Δ α) (b Δ α) (c Δ α) (-E) pNorm) := by
  sorry

end OMA.S_mo_373409
