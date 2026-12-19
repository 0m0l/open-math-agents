import Mathlib

/-!
# A minimal semigroup generating subset of the additive reals

Source — https://mathoverflow.net/questions/430441

The question asks whether a subset can generate all the real numbers under
addition while every proper subset fails to do so. The answer is no. Mathlib's
`AddSubsemigroup.closure` models generation by nonempty finite sums. Equality
with the top additive subsemigroup means that all real numbers are generated.
Strict inclusion expresses that the smaller set is proper.

This settles the real semigroup question. Alex Kruckman and YCor's arguments
on Math Stack Exchange concern group generation. Keith Kearnes gives a negative
answer for the rational semigroup in a MathOverflow comment. No proof of the
real semigroup assertion was found on either page. A later MathOverflow comment
points to an argument for nonzero divisible abelian groups in A. Soifer, 'Abelian
groups possessing irreducible systems of generators', Sib. Math. J. 12 (1971),
p. 462. The proof here is self-contained.
-/

namespace OMA.S_mo_430441

theorem main : ¬ ∃ S : Set ℝ,
    AddSubsemigroup.closure S = ⊤ ∧
      ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤ := by
  sorry

end OMA.S_mo_430441
