import Mathlib

/-!
# Bloch projection quasiperiodicity, smoothness, Poisson representation, and inner product identity

Source: https://arxiv.org/abs/1805.06860 (Section 3, eq. (quasip), (Pi-def), (eq:Frep), and
Lemma \ref{three-one}: for Schwartz functions f, g, the Bloch projection Pi_alpha satisfies
quasiperiodicity, smoothness, Poisson summation representation, recovery by integrating over
alpha in [0, 1), and <Pi_alpha f, g> = <f, Pi_alpha g> = <Pi_alpha f, Pi_alpha g>_alpha =
sum_{m in Z} hat f(m + alpha) conj(hat g(m + alpha))).
Credit: @yhay81

Conventions:
- Specialized to dimension `d = 1`, where Schwartz functions are Mathlib's `SchwartzMap ℝ ℂ`.
- `eChar t = Complex.exp (2 * Real.pi * Complex.I * t)`.
- `𝓕 (f : ℝ → ℂ)` is Mathlib's `Fourier.fourier` (`open scoped FourierTransform`), which by
  `Real.fourier_real_eq` equals `y ↦ ∫ x : ℝ, eChar (-(x * y)) * f x`, matching eq. (FT).
- `blochProj α f x = ∑' m : ℤ, eChar (-(m : ℝ) * α) * f (x + m)`, matching eq. (eq:Frep).
- `innerR f g = ∫ x : ℝ, f x * star (g x)` and
  `innerAlpha f g = ∫ x in Set.Ico (0 : ℝ) 1, f x * star (g x)`.
- `ℋ_α` membership is expressed by `Quasiperiodic α`, `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`, and
  `MeasureTheory.IntegrableOn (fun x => ‖blochProj α f x‖ ^ 2) (Set.Ico (0 : ℝ) 1)`.

Not stated here: higher dimensions `d ≥ 2`, the Hilbert-Schmidt kernel version (Lemma 3.2),
or the homogenization limit theorems of the paper.
-/

namespace OMA.S_arxiv_1805_06860

open scoped FourierTransform

/-- The additive character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- The Bloch projection `Π_α f(x) = ∑_{m ∈ ℤ} e(-m α) f(x + m)`. -/
noncomputable def blochProj (α : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) : ℂ :=
  ∑' m : ℤ, eChar (-(m : ℝ) * α) * f (x + m)

/-- The `α`-quasiperiodicity condition `ψ(x + k) = e(k α) ψ(x)` for all `k ∈ ℤ`. -/
def Quasiperiodic (α : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ∀ (x : ℝ) (k : ℤ), ψ (x + k) = eChar ((k : ℝ) * α) * ψ x

/-- The `L²(ℝ)` inner product `⟨f, g⟩ = ∫_ℝ f(x) conj(g(x)) dx`. -/
noncomputable def innerR (f g : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, f x * star (g x)

/-- The `ℋ_α` inner product `⟨φ, ψ⟩_α = ∫_{[0,1)} φ(x) conj(ψ(x)) dx`. -/
noncomputable def innerAlpha (f g : ℝ → ℂ) : ℂ :=
  ∫ x in Set.Ico (0 : ℝ) 1, f x * star (g x)

theorem main :
    ∀ (α : ℝ) (f g : SchwartzMap ℝ ℂ),
      Quasiperiodic α (blochProj α f) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (blochProj α f) ∧
      MeasureTheory.IntegrableOn (fun x => ‖blochProj α f x‖ ^ 2) (Set.Ico (0 : ℝ) 1) ∧
      (∀ x : ℝ, blochProj α f x = ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * eChar ((m + α) * x)) ∧
      (∀ x : ℝ, ∫ β in Set.Ico (0 : ℝ) 1, blochProj β f x = f x) ∧
      innerR (blochProj α f) g = innerR f (blochProj α g) ∧
      innerR (blochProj α f) g = innerAlpha (blochProj α f) (blochProj α g) ∧
      innerR (blochProj α f) g =
        ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * star (𝓕 (g : ℝ → ℂ) (m + α)) := by
  sorry

end OMA.S_arxiv_1805_06860
