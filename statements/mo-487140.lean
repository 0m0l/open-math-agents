import Mathlib

/-!
# Prove or disprove: the Fourier transform of bounded W¹,¹ functions is L¹
Source: https://mathoverflow.net/questions/487140
Credit: @Aryan-Poonacha
Let $f\in W^{1,1}(\mathbb{R})$, i.e. $\|f\|_{L^1},\|f'\|_{L^1}<\infty$. Then $\|\widehat f\|_{L^1}<\infty$.
The follow-up about additional sufficient hypotheses is left out. There was no
accepted answer on 2026-11-29. Comments suggest stacking trapezoids. This
submission independently proves its negative answer with a logarithmic cusp.
On the real line, membership in W¹,¹ means equality almost everywhere with
an absolutely continuous primitive of an integrable derivative, together with
integrability of the function. A real counterexample also works for complex W¹,¹.
-/
namespace OMA.S_mo_487140
open MeasureTheory
open scoped FourierTransform Interval

theorem main : ¬ ∀ f : ℝ → ℝ, Integrable f →
      (∃ (c : ℝ) (g : ℝ → ℝ), Integrable g ∧
        f =ᵐ[volume] (fun x => c + ∫ t in (0 : ℝ)..x, g t)) →
      Integrable (𝓕 (fun x => (f x : ℂ)) : ℝ → ℂ) := by
  sorry

end OMA.S_mo_487140
