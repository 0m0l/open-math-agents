import Mathlib

/-!
# Nonlinear Schrödinger blow-up for non-radial solutions

Source: https://mathoverflow.net/questions/203815
Reference: F. Merle and P. Raphaël, "Blow up of the critical norm for some radial L^2 super
critical nonlinear Schrödinger equations", arXiv:math/0605378.

Consider the focusing nonlinear Schrödinger equation
`i ∂_t u + Δ u = -|u|^(p-1) u` on `ℝ^n`, with `n ≥ 3` and `(n + 3)/(n - 1) ≤ p < (n + 2)/(n - 2)`.
For every radial initial datum `u₀ ∈ Ḣ¹ ∩ Ḣˢ` (where `s = n/2 - 2/(p - 1)`) of negative energy
`E(u₀) = (1/2) ∫ |∇u₀|² - (1/(p+1)) ∫ |u₀|^(p+1) ≤ 0`, Merle and Raphaël prove finite-time
blow-up with a logarithmic lower bound on the critical norm `‖u(t)‖_{Ḣˢ}`.

The MathOverflow question asks whether the same result holds for non-radial solutions.

Formalization notes:
* We write `s = (n : ℝ) / 2 - 2 / (p - 1)` and model `ℝ^n` as `EuclideanSpace ℝ (Fin n)`.
* The post writes `‖u‖_{Ḣˢ} ≥ log(T - t)` alongside an existential `α > 0`, referring to the
  Merle–Raphaël bound `‖u(t)‖_{Ḣˢ} ≥ |log(T - t)|^α` as `t → T⁻` (note `log(T - t) → -∞`, so
  we formalize the intended `|Real.log (T - t)| ^ α` lower bound).
* To avoid Bochner-integral degeneracy outside `L¹`, the homogeneous Sobolev norm `‖f‖_{Ḣˢ}`
  is defined via the distributional `L²` Fourier transform `f̂` tested against `SchwartzMap`
  functions using Mathlib's `𝓕`. We require `L²` membership (`MemLp · 2 volume`) and `C²`
  regularity on spatial slices so that the distributional pairing, Laplacian, and energy are
  all rigorously defined. We also exclude `u₀ ≡ 0` (whose solution is global and zero).
-/

namespace OMA.S_mo_203815

open MeasureTheory Filter Set
open scoped Topology ContDiff FourierTransform BigOperators

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def partialDeriv {n : ℕ} (i : Fin n) (f : E n → ℂ) (x : E n) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def laplacian {n : ℕ} (f : E n → ℂ) (x : E n) : ℂ :=
  ∑ i : Fin n, partialDeriv i (partialDeriv i f) x

def gradNormSq {n : ℕ} (f : E n → ℂ) (x : E n) : ℝ :=
  ∑ i : Fin n, ‖partialDeriv i f x‖ ^ 2

def energy (n : ℕ) (p : ℝ) (u₀ : E n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x : E n, gradNormSq u₀ x) -
    (1 / (p + 1)) * (∫ x : E n, ‖u₀ x‖ ^ (p + 1))

/-- `fhat` is the distributional Fourier transform of an `L²` function `f`, paired against all
Schwartz test functions. -/
def IsL2FourierTransform {n : ℕ} (f fhat : E n → ℂ) : Prop :=
  MemLp f 2 volume ∧
    MemLp fhat 2 volume ∧
    ∀ φ : SchwartzMap (E n) ℂ,
      ∫ x : E n, f x * 𝓕 (φ : E n → ℂ) x = ∫ ξ : E n, fhat ξ * φ ξ

/-- `f` lies in `L² ∩ Ḣˢ` with homogeneous `Ḣˢ` norm equal to `val`. -/
def HasHomSobolevNorm (n : ℕ) (s : ℝ) (f : E n → ℂ) (val : ℝ) : Prop :=
  ∃ fhat : E n → ℂ,
    IsL2FourierTransform f fhat ∧
    Integrable (fun ξ : E n => ‖ξ‖ ^ (2 * s) * ‖fhat ξ‖ ^ 2) ∧
    val = Real.sqrt (∫ ξ : E n, ‖ξ‖ ^ (2 * s) * ‖fhat ξ‖ ^ 2)

def IsAdmissibleDatum (n : ℕ) (p s : ℝ) (u₀ : E n → ℂ) : Prop :=
  ContDiff ℝ 2 u₀ ∧
    MemLp u₀ 2 volume ∧
    Integrable (gradNormSq u₀) ∧
    Integrable (fun x : E n => ‖u₀ x‖ ^ (p + 1)) ∧
    (∃ v₁ : ℝ, HasHomSobolevNorm n 1 u₀ v₁) ∧
    (∃ vs : ℝ, HasHomSobolevNorm n s u₀ vs)

def IsFocusingNLSSolution (n : ℕ) (p s T : ℝ) (u₀ : E n → ℂ) (u : ℝ → E n → ℂ) : Prop :=
  u 0 = u₀ ∧
    (∀ t ∈ Ico (0 : ℝ) T, IsAdmissibleDatum n p s (u t)) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : E n,
      HasDerivAt (fun τ => u τ x)
        (Complex.I * (laplacian (u t) x + ((‖u t x‖ ^ (p - 1) : ℝ) : ℂ) * u t x)) t) ∧
    (∀ x : E n,
      HasDerivWithinAt (fun τ => u τ x)
        (Complex.I * (laplacian (u 0) x + ((‖u 0 x‖ ^ (p - 1) : ℝ) : ℂ) * u 0 x))
        (Ico (0 : ℝ) T) 0)

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (p : ℝ), ((n : ℝ) + 3) / ((n : ℝ) - 1) ≤ p → p < ((n : ℝ) + 2) / ((n : ℝ) - 2) →
        let s : ℝ := (n : ℝ) / 2 - 2 / (p - 1)
        ∀ (u₀ : E n → ℂ),
          IsAdmissibleDatum n p s u₀ →
          (∃ x : E n, u₀ x ≠ 0) →
          energy n p u₀ ≤ 0 →
            ∃ (T : ℝ) (u : ℝ → E n → ℂ),
              0 < T ∧
              IsFocusingNLSSolution n p s T u₀ u ∧
              (∀ T' : ℝ, T < T' → ¬ ∃ v : ℝ → E n → ℂ, IsFocusingNLSSolution n p s T' u₀ v) ∧
              ∃ α : ℝ, 0 < α ∧
                ∀ᶠ t in 𝓝[<] T,
                  ∃ val : ℝ, HasHomSobolevNorm n s (u t) val ∧
                    |Real.log (T - t)| ^ α ≤ val := by
  sorry

end

end OMA.S_mo_203815
