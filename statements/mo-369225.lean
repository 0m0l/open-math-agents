import Mathlib

/-!
# MathOverflow 369225: What is the weak limit of `f_n sign(f_n - 1)` if `f_n → f` weakly in `L^p([0,1])`?

Source: https://mathoverflow.net/questions/369225
Credit: @YevhenDiachenko0

Let `f_n` be a uniformly bounded sequence in `L^p([0,1])` with `f_n → f` weakly, and suppose
`g_n = f_n * sign(f_n - 1)` converges weakly to `g`. The question asks what `g` is and, as its one
precise yes/no question, whether `g` can be written in terms of `f`. `main` asserts that for some
exponent `p ∈ [1, ∞]` there is a map `Φ` on `L^p([0,1])` with `g = Φ f` for all such sequences; its
refutation says that for no `p` is the weak limit `g` determined by the weak limit `f`.
Conventions: `sign` is `Real.sign` (`sign 0 = 0`); weak convergence means convergence against every
continuous linear functional; `uniformly bounded` is taken in both possible senses at once (a
common bound for the `L^p` norms and for the functions almost everywhere), which only weakens the
assertion; the weakly convergent sequences are already the (sub)sequences of the question.
-/

namespace OMA.S_mo_369225

open MeasureTheory Filter Topology

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- Weak convergence of a sequence in a real normed space. -/
def WeakTendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℕ → E) (l : E) : Prop :=
  ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ l))

theorem main : ∃ (p : ENNReal) (_ : Fact (1 ≤ p)) (Φ : Lp ℝ p μ → Lp ℝ p μ),
    ∀ (f g : ℕ → Lp ℝ p μ) (F G : Lp ℝ p μ),
      (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C ∧ ∀ᵐ x ∂μ, |f n x| ≤ C) →
      (∀ n, (g n : ℝ → ℝ) =ᵐ[μ] fun x => f n x * Real.sign (f n x - 1)) →
      WeakTendsto f F → WeakTendsto g G → G = Φ F := by
  sorry

end OMA.S_mo_369225
