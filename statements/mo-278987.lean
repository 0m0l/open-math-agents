import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Embedding of ℓ₂ in Lᵖ([0,1])

Source: https://mathoverflow.net/questions/278987

Lebesgue measure restricted to the unit interval represents measure on `[0,1]`.
The Gaussians are independent, centered circular complex Gaussians with any common
positive scale, specified by their characteristic function as real two-dimensional
random variables. This is the Gaussian convention under which the stated basis map
is an isometry after division by the common `Lᵖ` norm. The range of exponents is
`1 < p < ∞`, as confirmed by the author.

A projection onto the Gaussian range is expressed in ℓ₂ coordinates using the
isometry `j`. This preserves the projection's operator norm. The formula specifies
the Gaussian projection coming from the `L²` coefficients and gives its exact
norm. It also addresses arbitrary projections onto the same range, whose norms
are bounded below by one and are unbounded above.
-/

namespace OMA.S_mo_278987

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexConjugate

noncomputable def intervalVolume : Measure ℝ := volume.restrict (Icc 0 1)

def IsCircularGaussian (σ : ℝ) (ν : Measure ℂ) : Prop :=
  ∀ t : ℂ, charFun ν t = Complex.exp (-((σ * ‖t‖ : ℝ) : ℂ) ^ 2 / 2)

noncomputable abbrev GaussianLp (p : ℝ) := Lp ℂ (ENNReal.ofReal p) intervalVolume

noncomputable abbrev Coefficients := lp (fun _ : ℕ ↦ ℂ) 2

noncomputable def moment (g : ℝ → ℂ) (p : ℝ) : ℝ :=
  lpNorm g (ENNReal.ofReal p) intervalVolume

theorem main :
    ∀ (p q : ℝ) (hpq : p.HolderConjugate q),
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le⟩;
    ∀ (σ : ℝ), 0 < σ →
    ∀ (g : ℕ → ℝ → ℂ), (∀ n, AEMeasurable (g n) intervalVolume) →
      iIndepFun g intervalVolume →
      (∀ n, IsCircularGaussian σ (intervalVolume.map (g n))) →
      ∃ j : Coefficients →ₗᵢ[ℂ] GaussianLp p,
        (∀ n, (j (lp.single 2 n 1) : ℝ → ℂ) =ᵐ[intervalVolume]
          fun x ↦ ((moment (g 0) p)⁻¹ : ℝ) • g n x) ∧
        (∃ P : GaussianLp p →L[ℂ] Coefficients,
          (∀ a, P (j a) = a) ∧
          (∀ f n, (P f) n =
            ((moment (g 0) p / moment (g 0) 2 ^ 2 : ℝ) : ℂ) *
              ∫ x, conj (g n x) * f x ∂intervalVolume) ∧
          ‖P‖ = moment (g 0) p * moment (g 0) q / moment (g 0) 2 ^ 2) ∧
        (∀ P : GaussianLp p →L[ℂ] Coefficients, (∀ a, P (j a) = a) → 1 ≤ ‖P‖) ∧
        (∀ C : ℝ, ∃ P : GaussianLp p →L[ℂ] Coefficients,
          (∀ a, P (j a) = a) ∧ C < ‖P‖) := by
  sorry

end OMA.S_mo_278987
