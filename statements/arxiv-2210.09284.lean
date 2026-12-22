import Mathlib

/-!
# A set of large local density with no arithmetic progression of irrational difference

Source: https://arxiv.org/abs/2210.09284, Lemma 2.1 (Alex Burgin, Samuel Goldberg, Tamás Keleti,
Connor MacMahon and Xianzhi Wang, "Large sets avoiding infinite arithmetic / geometric
progressions")

For every ε > 0 there is a set E of non-negative reals that contains no (infinite) arithmetic
progression whose common difference is irrational, and such that the Lebesgue measure of
E ∩ [t, t + 1] is at least 1 - ε for every t ≥ 0.

Modelling notes. An arithmetic progression is a sequence b, b + Δ, b + 2Δ, ... indexed by the
natural numbers, as in the paper's proof; E contains it when every term lies in E. Irrational Δ is
in particular nonzero, so the progression is non-constant, as the paper requires. The measure
bound is stated in extended non-negative reals, with 1 - ε truncated at 0 when ε > 1. The set E
is additionally asserted to be measurable (the paper's set, a union of closed intervals, is, and
the paper uses the lemma with this in mind). This is the auxiliary Lemma 2.1 only; the paper's
main theorems and the questions it discusses on the Erdős similarity problem are not stated here.
-/

namespace OMA.S_arxiv_2210_09284

theorem main : ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Ici 0 ∧
      (∀ b Δ : ℝ, Irrational Δ → ¬ ∀ n : ℕ, b + n * Δ ∈ E) ∧
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal (1 - ε) ≤ MeasureTheory.volume (E ∩ Set.Icc t (t + 1)) := by
  sorry

end OMA.S_arxiv_2210_09284
