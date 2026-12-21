import Mathlib

/-!
# The variation of the proposed Fourier jump detector

Source: https://mathoverflow.net/questions/208867
Credit: @Cameron-Lyons

A negative answer to the "Main Question in complex form". We give a counterexample
in which the jump set is empty. Thus the proposed right hand side is zero for
every choice of the universal constant. The variation on a fixed open interval
is unbounded along cutoffs tending to infinity. The example has locally bounded
variation even for every derivative in the older version of the question.

We use the angular frequency Fourier transform, with no prefactor. Multiplying the
transform by a nonzero constant just scales K by the modulus of that constant.
Our function is also in L¹, so the ordinary Fourier integral suffices. The
variation is Mathlib's extended nonnegative total variation. We use the equivalent
form (g ∫ |L|² |f̂| − |∫ L |f̂||²) / g² for the quantity under the square root,
and explicitly require positive g at the cutoffs witnessing the failure.
-/

namespace OMA.S_mo_208867

open Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

def wave (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * x * Complex.I)

def spectrum (f : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * wave (-u) x

def partialSum (F : ℝ → ℂ) (t u : ℝ) : ℂ :=
  ∫ v in Ioc (0 : ℝ) u, F v * wave t v

def mass (F : ℝ → ℂ) (w : ℝ) : ℝ :=
  ∫ u in Ioc (0 : ℝ) w, ‖F u‖

def firstMoment (F : ℝ → ℂ) (t w : ℝ) : ℂ :=
  ∫ u in Ioc (0 : ℝ) w, partialSum F t u * (‖F u‖ : ℂ)

def secondMoment (F : ℝ → ℂ) (t w : ℝ) : ℝ :=
  ∫ u in Ioc (0 : ℝ) w, ‖partialSum F t u‖ ^ 2 * ‖F u‖

def spread (F : ℝ → ℂ) (t w : ℝ) : ℝ :=
  Real.sqrt ((mass F w * secondMoment F t w - ‖firstMoment F t w‖ ^ 2) / (mass F w) ^ 2)

def detector (f : ℝ → ℝ) (w t : ℝ) : ℝ :=
  spread (spectrum f) t w / Real.log w

theorem main :
    ∃ (f : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ f ∧
      (∀ x < 0, f x = 0) ∧ Integrable f ∧ MemLp f 2 volume ∧
      (∀ (k : ℕ) (c d : ℝ), BoundedVariationOn (iteratedDeriv k f) (Icc c d)) ∧
      0 < a ∧ a < b ∧
      ∀ M W : ℝ, ∃ w : ℝ, W < w ∧ 1 < w ∧ 0 < mass (spectrum f) w ∧
        ENNReal.ofReal M < eVariationOn (detector f w) (Ioo a b) := by
  sorry

end

end OMA.S_mo_208867
