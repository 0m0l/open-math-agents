import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A pointwise obstruction to combining divergence and Fubini for gauge integrals

Source: https://mathoverflow.net/questions/451026
Credit: @samuelkahessay

We take the divergence theorem and Fubini in the sense of the question's
linked discussion (https://mathoverflow.net/questions/34077). An extension
should integrate divergences of everywhere differentiable vector fields,
and its integrable functions should have one-dimensional HK-integrable
slices in each direction at least almost everywhere. We ask for an
explicit obstruction on the unit square: an everywhere differentiable
field (F,0) whose divergence has NO HK-integrable vertical slice.

The pointwise form matters for the question about universal measurability.
It suffices in any setting where [0,1] is not null, independently of what
other sets are measurable. No choice of a nonmeasurable set is involved.
This is the analytic obstruction, not a formalization of a model of ZF.
In particular we do not append a universal measurability hypothesis to
Lean's classical foundations. For comparison, Jarník, Kurzweil and
Schwabik, Example 4 (https://dml.cz/dmlcz/118183), give an almost-everywhere
obstruction using measure estimates.
-/

namespace OMA.S_mo_451026

/-- Finite tagged partitions, built by concatenation. The gauge controls
the length of each interval at its tag. Equivalently one can require the
interval to lie in a ball about its tag, by rescaling gauges by two. -/
inductive FineSum (g δ : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | single {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) (hf : b - a < δ t) :
      FineSum g δ a b ((b - a) * g t)
  | join {a b c s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
      (left : FineSum g δ a b s) (right : FineSum g δ b c t) :
      FineSum g δ a c (s + t)

def HK (g : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧
    ∀ s, FineSum g δ 0 1 s → |s - L| < ε

theorem main : ∃ F : ℝ × ℝ → ℝ, Differentiable ℝ F ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ¬ HK (fun y => deriv (fun t => F (t, y)) x) := by
  sorry

end OMA.S_mo_451026
