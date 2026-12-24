import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# An obstruction to Itô–Stratonovich conversion for Borel coefficients
Source: https://mathoverflow.net/questions/277077

For the proposed definition a semimartingale integrand is required.
Even b = 0 and bounded Borel σ(t,x) = f(t) can fail: the deterministic
Itô integrand below has no right-continuous representative, even modulo
Lebesgue null sets. In particular allowing a random càdlàg representative
does not help: by Fubini almost every path would give such a representative.
The Itô solution is just the stochastic integral of f.

The second assertion gives the precise extra condition for absorption
of the bracket into an ordinary drift. On each path, B is the cumulative
original drift, I the Itô integral, C the covariation, h the proposed
drift correction. Thus a bracket density 2h suffices and is necessary
for this correction, when the integrand is a semimartingale as stipulated.
-/

open MeasureTheory Set

namespace OMA.S_mo_277077

theorem main : (∃ f : ℝ → ℝ, Measurable f ∧ (∀ t, f t = 0 ∨ f t = 1) ∧
    MemLp f 2 (volume.restrict (Icc 0 1)) ∧
    ∀ g : ℝ → ℝ, g =ᵐ[volume.restrict (Icc 0 1)] f →
      ¬ ContinuousWithinAt g (Ici 0) 0) ∧
    ∀ (B I C h : ℝ → ℝ), IntegrableOn h (Icc 0 1) →
    ((∀ t ∈ Icc (0 : ℝ) 1, B t + (I t + C t / 2) =
      B t + (∫ s in Ioc 0 t, h s) + I t) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, C t = ∫ s in Ioc 0 t, 2 * h s) := by
  sorry

end OMA.S_mo_277077
