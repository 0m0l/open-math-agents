import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.

The Crofton sampled-derivative upper bound of Teng Zhang (arXiv:2611.12830, Lemma
`lem:new-crofton` and Lemma `lem:sampled-derivative` with target line `ℝ`, that is `ψ = 0`)
splits into three leaves. Write `N(θ, h)` for the number of distinct real zeros of
`x ↦ Im G(e^{iθ}(x + i h))`, `P = (n!/(n-k)!)⁻¹ G^{(k)}`, `m = n - k`, and `N_k(θ, h)` for the
number of distinct real zeros of the sampled slice `x ↦ Im (e^{ikθ} P(e^{iθ}(x + i h)))`.

- `H1`: measure theory. The real-axis slice deficit `n - N` has a finite double lower
  integral over `(0, π) × ℝ` (finiteness of `Δ(G, ℝ)` in `lem:new-crofton`, Borel
  measurability of `N`), so its Bochner double integral equals its double lower integral.
- `H2`: iterated Rolle. The `k`-th `x`-derivative of the slice of `G` is `n!/(n-k)!` times the
  sampled slice of `P`, so `m - N_k(θ, h) ≤ n - N(θ, h)` for every line.
- `H3`: sampled Crofton estimate (Steps 1–3 of `lem:sampled-derivative`). The planar root energy
  `U(ξ)` of `P` is at most the sampled slice deficit `Λ_k = (1/2) ∫∫ (m - N_k)` plus the
  Fourier quadrature error `R * E_{n,k}` (Step 2 for `|z| ≤ 2R`, contour shift for `|z| ≥ 2R`).

The main theorem chains them: `U(ξ) ≤ Λ_k + R E_{n,k} ≤ (1/2) ∫∫ (n - N) + R E_{n,k}`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

/-- The real-axis slice deficit of a monic `G` has finite double lower integral, so the Bochner
double integral of `n - N(θ, h)` agrees with its double lower integral (`lem:new-crofton`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ G : ℂ[X], G.Monic → G.natDegree = n →
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))

/-- Iterated Rolle on one slice: differentiating `x ↦ Im G(e^{iθ}(x + i h))` `k` times gives a
nonzero multiple of `x ↦ Im (e^{ikθ} P(e^{iθ}(x + i h)))`, so the deficit can only drop. -/
def H2 : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ G : ℂ[X], ∀ θ h : ℝ,
    ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard :
          ℝ) ≤
      (n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)

/-- Sampled Crofton estimate (`lem:sampled-derivative`, target angle `ψ = 0`): the planar root
energy of `P` is at most its sampled slice deficit plus `R * E_{n,k}`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ c : ℝ, 0 ≤ c →
        ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (((n - k : ℕ) : ℝ) -
            (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
            ENNReal.ofReal c →
        ENNReal.ofReal (1 / π) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal (c + R * (2 * π * ((n - k : ℕ) : ℝ) *
            (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
              4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef hdef ξ hξ R hR
  refine h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef ξ hξ R hR (4 / 5) (by norm_num) ?_
  have hI := h1 n (by omega) G hmon hdeg
  have hmono := lintegral_mono (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) π))
    (fun θ => lintegral_mono (μ := (volume : Measure ℝ))
      (fun h => ENNReal.ofReal_le_ofReal (h2 n k (by omega) G θ h)))
  calc _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ,
        ((n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) := by
        gcongr
        exact hmono.trans hI.le
    _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hdef

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1
