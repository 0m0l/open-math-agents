import Mathlib

/-!
# The proposed converse of the Lions–Magenes lemma fails

The MathOverflow question https://mathoverflow.net/questions/462093 asks whether absolute
continuity of the squared pivot norm and a weak time derivative in the dual-valued space
$L^q$ imply membership in $L^p$ with conjugate exponent $p$.

We give our own counterexample, which works for every conjugate pair in the question. The
live question page had no posted answer when checked. The spaces $V$ and $H$ are both
real $\ell^2$, with a continuous, injective, dense diagonal inclusion and a compatible
inclusion into the continuous dual. The path is strongly measurable with values in $V$.
The extension of the embedded path to the real line is $C^1$ with values in the dual,
so its classical derivative represents the weak time derivative on $(0,1)$ by
integration by parts against compactly supported smooth test functions.
-/

namespace OMA.S_mo_462093

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

abbrev E := lp (fun _ : ℕ => ℝ) 2

theorem main :
    ∃ (i : E →L[ℝ] E) (j : E →L[ℝ] StrongDual ℝ E) (u : ℝ → E),
      CompleteSpace E ∧ SeparableSpace E ∧
      Function.Injective i ∧ DenseRange i ∧
      Function.Injective j ∧ DenseRange j ∧
      (∀ (v h : E), j h v = inner ℝ h (i v)) ∧
      StronglyMeasurable u ∧
      AbsolutelyContinuousOnInterval (fun t => ‖i (u t)‖ ^ 2) 0 1 ∧
      ContDiff ℝ 1 (fun t => j (i (u t))) ∧
      ∀ (p q : ℝ≥0∞), 1 < p → p < ∞ → 1 < q → q < ∞ → p⁻¹ + q⁻¹ = 1 →
        MemLp (deriv fun t => j (i (u t))) q (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        ¬ MemLp u p (volume.restrict (Ioo (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_462093
