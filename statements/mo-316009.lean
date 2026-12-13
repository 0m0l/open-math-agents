import Mathlib

/-!
MathOverflow 316009, A generalized Furstenberg times p, times q conjecture
Source: https://mathoverflow.net/questions/316009

The question asks whether an infinite compact metrizable space can carry an
action of a discrete amenable group by homeomorphisms, with each orbit finite
or dense and with two distinct ergodic nonatomic invariant Borel probability
measures. We write the group additively and express amenability by the finite-set
Følner criterion. Continuity of each group element gives homeomorphisms since
its inverse is also an action map. The Mathlib ergodicity predicate includes
invariance of the measure.

No answer was posted on MathOverflow, but the question was already answered
in the comments: Anthony Quas noted that the well-known minimal subshifts
that are not uniquely ergodic give such systems (an integer action whose
orbits are all dense), and a follow-up comment by YCor confirms this. The
present pair gives its own kernel-checked construction.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_316009

open MeasureTheory Set TopologicalSpace
open scoped Pointwise

def Amenable (G : Type) [AddGroup G] : Prop :=
  ∀ K : Set G, K.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ A : Set G, A.Finite ∧ A.Nonempty ∧
      ∀ g ∈ K, (symmDiff ((fun a => g + a) '' A) A).ncard ≤ ε * A.ncard

theorem main : ∃ (G X : Type) (_ : AddGroup G) (_ : TopologicalSpace X)
    (_ : T2Space X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : Infinite X) (_ : AddAction G X) (_ : ContinuousConstVAdd G X)
    (_ : MeasurableSpace X) (_ : BorelSpace X),
    Amenable G ∧ (∀ x : X, (range fun g : G => g +ᵥ x).Finite ∨ Dense (range fun g : G => g +ᵥ x)) ∧
    ∃ P Q : ProbabilityMeasure X, P ≠ Q ∧
      NullSingletonClass (P : Measure X) ∧ NullSingletonClass (Q : Measure X) ∧
      ErgodicVAdd G X (P : Measure X) ∧ ErgodicVAdd G X (Q : Measure X) := by
  sorry

end OMA.S_mo_316009
