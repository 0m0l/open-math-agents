import Mathlib

/-!
# Evaluating a Hilbert basis coefficient on a generalized eigenfunction

Source: https://mathoverflow.net/questions/444848/representation-of-an-operator-on-a-generalized-eigenfunction
Credit: @kent234535

Scope: the direct-substitution question for a given expansion, including its
coefficient integrals. The witness uses the zero-frequency plane wave and a
bounded self-adjoint operator. Its countable Hilbert expansion is recoverable
from the integral coefficients on Schwartz inputs, but one of those integrands
fails to be integrable after direct substitution of the generalized eigenfunction.
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform

namespace OMA.S_mo_444848

noncomputable section

abbrev S := SchwartzMap ℝ ℂ
abbrev H := Lp ℂ 2 (volume : Measure ℝ)
abbrev D : S →L[ℂ] S := SchwartzMap.derivCLM ℂ ℂ

/-- The regular tempered distribution defined by the zero-frequency plane wave. -/
def oneWave : TemperedDistribution ℝ ℂ := (volume : Measure ℝ).toTemperedDistribution

theorem main :
    ∃ (A : H →L[ℂ] H) (T : S →L[ℂ] S) (m : ℝ → ℂ),
      IsSelfAdjoint A ∧
      (∀ f : S, A (f.toLp 2 volume) = (T f).toLp 2 volume) ∧
      (∀ f : S, D (D (T f)) = T (D (D f))) ∧
      (∀ (f : S) (ξ : ℝ), 𝓕 (⇑(T f)) ξ = m ξ * 𝓕 (⇑f) ξ) ∧
      (∃ f : S, f 1 = 0 ∧ T f 1 ≠ 0) ∧
      oneWave ≠ 0 ∧ (¬ MemLp (fun _ : ℝ => (1 : ℂ)) 2 volume) ∧
      (∀ f : S, oneWave (T f) = (2 : ℂ) * oneWave f) ∧
      ∃ (w : Set H) (b : HilbertBasis w ℂ H) (i : w),
        Countable w ∧
        (∀ f : S, HasSum (fun j => (b.repr (A (f.toLp 2 volume)) j) • b j)
          (A (f.toLp 2 volume))) ∧
        (∀ (f : S) (j : w), b.repr (A (f.toLp 2 volume)) j =
          ∫ x : ℝ, ⟪b j x, T f x⟫_ℂ) ∧
        ¬ Integrable (fun x : ℝ => ⟪b i x, (2 : ℂ)⟫_ℂ) volume := by
  sorry

end

end OMA.S_mo_444848
