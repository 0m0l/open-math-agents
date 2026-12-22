import Mathlib

/-!
# MathOverflow 254149: the Hölder to Besov embedding on the circle

Source: https://mathoverflow.net/questions/254149
For which nonnegative regularities α does the inclusion of C^α into
B^{1/p}_{p,p} on the circle define a bounded map, for real 1 ≤ p < ∞?
We use complex-valued periodic lifts with period one and the usual classical
C^α convention. The derivatives through the integer part of α are continuous
and uniformly bounded. When α has a positive fractional part the highest
derivative additionally obeys the corresponding Hölder bound.
The Besov norm is encoded by the sum of its L^p term and integrated second
difference term, both raised to the p-th power. Second differences also encode
the case p = 1, where the target smoothness is one. Lebesgue measure on a unit
interval is Haar probability in the periodic coordinate.
There was no posted MathOverflow answer. The answer, α > 1/p, follows the standard
embedding theory of Besov spaces (for example Triebel's monographs).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_254149

open MeasureTheory Set
open scoped ENNReal

def HolderBound (α : ℝ) (f : ℝ → ℂ) (M : ℝ) : Prop :=
  Function.Periodic f 1 ∧ ContDiff ℝ (⌊α⌋₊ : ℕ) f ∧
  (∀ k ≤ ⌊α⌋₊, ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ M) ∧
  (0 < α - (⌊α⌋₊ : ℕ) → ∀ x y : ℝ,
    ‖iteratedDeriv ⌊α⌋₊ f x - iteratedDeriv ⌊α⌋₊ f y‖ ≤
      M * |x - y| ^ (α - (⌊α⌋₊ : ℕ)))

def secondDiff (f : ℝ → ℂ) (h x : ℝ) : ℂ :=
  (f (x + h + h) - f (x + h)) - (f (x + h) - f x)

noncomputable def besovEnergy (p : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ x : ℝ in Ioc 0 1, ENNReal.ofReal (‖f x‖ ^ p)) +
  ∫⁻ h : ℝ in Ioo 0 1, ENNReal.ofReal (h⁻¹ ^ 2) *
      ∫⁻ x : ℝ in Ioc 0 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p)

theorem main :
    ∀ (p α : ℝ), 1 ≤ p → 0 ≤ α →
      ((∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound α f M →
        besovEnergy p f ≤ ENNReal.ofReal ((C * M) ^ p)) ↔ 1 / p < α) := by
  sorry

end OMA.S_mo_254149
