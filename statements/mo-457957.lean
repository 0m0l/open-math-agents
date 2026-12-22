import Mathlib

/-!
# A random language is not computable with probability 1

Source: https://mathoverflow.net/questions/457957 (Complexity implications on computability;
unanswered). A side claim in a comment on the question: separations relative to a random
oracle implicitly use that a random language is, with probability 1, not computable (for
reasons of countable versus uncountable).

Formalization. A language is a subset of ℕ, given by its characteristic function ℕ → Bool.
A random language is drawn from the fair-coin product measure: the infinite product of the
uniform measure on Bool (`Measure.infinitePi`). The claim: the set of computable
characteristic functions (`Computable`) has measure 0.

The question itself (complexity-theoretic implications on computability) is not stated here.

Credit: @yhay81
-/

namespace OMA.S_mo_457957

open MeasureTheory

/-- The fair-coin measure on languages ℕ → Bool. -/
noncomputable def coin : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

theorem main : coin {f : ℕ → Bool | Computable f} = 0 := by sorry

end OMA.S_mo_457957
