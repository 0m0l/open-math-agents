import Mathlib

/-!
# Generalization of Jordan Curve Theorem

Source: https://mathoverflow.net/questions/188420
Credit: @KJWho

The Jordan curve theorem says that a plane continuum homeomorphic to the circle `S¹`
separates the plane into exactly two connected components.  The question (Hesam,
MathOverflow 188420) asks whether this separation property is a topological invariant:

*Let `α` and `β` be two homeomorphic plane continua.  Is it true that `α` separates the
plane into exactly two components if and only if `β` separates the plane into (exactly)
two components?*

This file states the affirmative answer: having exactly two complementary connected
components is invariant under a homeomorphism of the continua.  (The question's second
occurrence of "into two components" is read as "into exactly two components", as in the
first occurrence; the comments on the source confirm that this is the intended reading
and that the answer is affirmative, via Alexander duality.)

Modelling choices:
* The plane is `ℝ × ℝ` with its product topology; this is homeomorphic to the usual
  `ℝ²`, and the property below is a homeomorphism invariant.
* A *plane continuum* is a nonempty compact connected subset of the plane.  In Mathlib
  `IsConnected s` already contains `s.Nonempty`, so `IsCompact α` together with
  `IsConnected α` says exactly that `α` is a continuum.
* `α` and `β` are homeomorphic when `Nonempty (↥α ≃ₜ ↥β)`, using the subspace
  topologies.
* "The complement of `α` separates the plane into exactly two components" is
  `Nat.card (ConnectedComponents ↥(αᶜ)) = 2`.  Since `Nat.card` of an infinite type
  is `0`, this is false whenever the complement has infinitely many components, which
  matches the intended meaning of "exactly two".
-/

namespace OMA.S_mo_188420

/-- **MathOverflow 188420.**  If two plane continua are homeomorphic, then one separates
the plane into exactly two components if and only if the other does. -/
theorem main :
    ∀ (α β : Set (ℝ × ℝ)),
      IsCompact α → IsConnected α → IsCompact β → IsConnected β →
      Nonempty (↥α ≃ₜ ↥β) →
      (Nat.card (ConnectedComponents ↥(αᶜ)) = 2 ↔
        Nat.card (ConnectedComponents ↥(βᶜ)) = 2) := by
  sorry

end OMA.S_mo_188420
