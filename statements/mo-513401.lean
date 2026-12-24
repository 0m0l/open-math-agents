import Mathlib

/-!
# Mellin transform of a product of two Whittaker / K-Bessel functions

Source: https://mathoverflow.net/q/513401
Claim location: Question body (the weight-zero reduction `W_{0, μ}(2x) = √(2x/π) K_μ(x)`
and Gradshteyn–Ryzhik 6.576.4:
`∫₀^∞ K_μ(x) K_ν(x) x^{s-1} dx = (2^{s-3} / Γ(s)) Γ((s+μ+ν)/2) Γ((s+μ-ν)/2) Γ((s-μ+ν)/2) Γ((s-μ-ν)/2)`
for `Re s > |Re μ| + |Re ν|`, plus critical-line analysis `s = 1/2 + it`, `μ = ir₁`, `ν = ir₂`).

Formalized claims:
1. Symmetries (`μ ↦ -μ`, `ν ↦ -ν`, `μ ↔ ν`) and conjugation equivariance of the GR 6.576.4
   Gamma ratio `grGammaRatio s μ ν`, including reality at `s = 1/2`, `μ = ir₁`, `ν = ir₂`
   and full sign/swap symmetry of `‖grGammaRatio (1/2 + it) (ir₁) (ir₂)‖`.
2. Holomorphicity (`DifferentiableAt`) and non-vanishing of `grGammaRatio s μ ν` on the
   convergence half-plane `|Re μ| + |Re ν| < Re s`.
3. Exact evaluation of the actual Mellin integral in Gradshteyn–Ryzhik 6.576.4 at `μ = ν = 1/2`
   (where `K_{1/2}(x) = √(π / (2x)) e^{-x}`): for every `s : ℂ` with `1 < Re s`,
   `∫ x in Ioi 0, K_{1/2}(x)^2 · x^{s-1} = grGammaRatio s (1/2) (1/2) = π · 2^{-s} · Γ(s - 1)`.
4. Exact weight-zero Whittaker-to-`K`-Bessel Mellin reduction: for `W_f(x) = √(x/π) f(x/2)`
   and `W_g(x) = √(x/π) g(x/2)`,
   `∫ x in Ioi 0, W_f(x) W_g(x) x^{s-1} = (2^{s+1} / π) ∫ u in Ioi 0, f(u) g(u) u^s`,
   verified explicitly for `W_{0, 1/2}(x) = e^{-x/2}` giving `Γ(s)` for all `0 < Re s`.
5. Exact central special value `grGammaRatio (1/2) 0 0 = 2^{-5/2} · Γ(1/4)^4 / √π`.

Not formalized: the general `μ, ν ∈ ℂ` proof of GR 6.576.4 (beyond `μ = ν = 1/2`), the
half-integral weight `κ = 1/4` hypergeometric expansion GR 7.611.7, and uniform asymptotic
bounds as `r₁ ≈ r₂ → ∞`.
Credit: @yhay81
-/

namespace OMA.S_mo_513401

/-- The Gradshteyn–Ryzhik 6.576.4 Gamma-factor ratio. -/
noncomputable def grGammaRatio (s μ ν : ℂ) : ℂ :=
  ((2 : ℂ) ^ (s - 3) / Complex.Gamma s) *
    Complex.Gamma ((s + μ + ν) / 2) *
    Complex.Gamma ((s + μ - ν) / 2) *
    Complex.Gamma ((s - μ + ν) / 2) *
    Complex.Gamma ((s - μ - ν) / 2)

/-- The modified Bessel function `K_{1/2}(x) = √(π / (2x)) e^{-x}`. -/
noncomputable def besselKHalf (x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)

/-- Weight-zero Whittaker transform `W_f(x) = √(x / π) · f(x / 2)` (so `W_f(2u) = √(2u/π) f(u)`). -/
noncomputable def whittakerZero (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (x / Real.pi) : ℂ) * f (x / 2)

theorem main :
    (∀ s μ ν : ℂ,
      grGammaRatio s (-μ) ν = grGammaRatio s μ ν ∧
      grGammaRatio s μ (-ν) = grGammaRatio s μ ν ∧
      grGammaRatio s ν μ = grGammaRatio s μ ν ∧
      starRingEnd ℂ (grGammaRatio s μ ν) =
        grGammaRatio (starRingEnd ℂ s) (starRingEnd ℂ μ) (starRingEnd ℂ ν)) ∧
    (∀ t r₁ r₂ : ℝ,
      ‖grGammaRatio (1 / 2 + t * Complex.I) (-r₁ * Complex.I) (r₂ * Complex.I)‖ =
        ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)‖ ∧
      ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (-r₂ * Complex.I)‖ =
        ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)‖ ∧
      ‖grGammaRatio (1 / 2 + t * Complex.I) (r₂ * Complex.I) (r₁ * Complex.I)‖ =
        ‖grGammaRatio (1 / 2 + t * Complex.I) (r₁ * Complex.I) (r₂ * Complex.I)‖ ∧
      (grGammaRatio (1 / 2) (r₁ * Complex.I) (r₂ * Complex.I)).im = 0) ∧
    (∀ s μ ν : ℂ, |μ.re| + |ν.re| < s.re →
      DifferentiableAt ℂ (fun z ↦ grGammaRatio z μ ν) s ∧ grGammaRatio s μ ν ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re →
      grGammaRatio s (1 / 2) (1 / 2) =
        (Real.pi : ℂ) * (2 : ℂ) ^ (-s) * Complex.Gamma (s - 1) ∧
      (∫ x in Set.Ioi (0 : ℝ), ((besselKHalf x : ℂ) ^ 2) * (x : ℂ) ^ (s - 1)) =
        grGammaRatio s (1 / 2) (1 / 2)) ∧
    (∀ (f g : ℝ → ℂ) (s : ℂ),
      (∫ x in Set.Ioi (0 : ℝ), whittakerZero f x * whittakerZero g x * (x : ℂ) ^ (s - 1)) =
        ((2 : ℂ) ^ (s + 1) / (Real.pi : ℂ)) *
          (∫ u in Set.Ioi (0 : ℝ), f u * g u * (u : ℂ) ^ s)) ∧
    (∀ s : ℂ, 0 < s.re →
      (∀ x : ℝ, 0 < x → whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x = Complex.exp (-(x : ℂ) / 2)) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x *
          whittakerZero (fun u ↦ (besselKHalf u : ℂ)) x * (x : ℂ) ^ (s - 1)) =
        Complex.Gamma s) ∧
    (grGammaRatio (1 / 2) 0 0 =
      (2 : ℂ) ^ (-(5 / 2 : ℂ)) * Complex.Gamma (1 / 4) ^ 4 / (Real.sqrt Real.pi : ℂ)) := by
  sorry

end OMA.S_mo_513401
