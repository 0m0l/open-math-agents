import Mathlib

/-!
# Can some product of these 3x3 matrices be the identity?

Source: https://arxiv.org/abs/2309.10943
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_identity_problem_sl3z

/-- The `3 × 3` integer matrix with rows `(a, b, c), (d, e, f), (g, h, i)`, read from a 9-tuple. -/
def toMat (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.1, x.2.1, x.2.2.1; x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1;
    x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2]

/-- The identity problem in `SL(3, ℤ)` for an input list: the list is nonempty, its matrices have
determinant 1, and some product of one or more of them (repetitions allowed, no inverses) is the
identity matrix. -/
def IdentityProblem (L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) : Prop :=
  L ≠ [] ∧ (∀ x ∈ L, (toMat x).det = 1) ∧
    ∃ w : List (Fin L.length), w ≠ [] ∧ (w.map fun k => toMat L[k]).prod = 1

/-- Is the identity problem for `SL(3, ℤ)` decidable: is there an algorithm (a computable
decision procedure in the sense of Mathlib's `ComputablePred`) that, given a nonempty finite list of
`3 × 3` integer matrices of determinant 1, decides whether some product of them is the identity?
Inputs that are not such lists are rejected, which is decidable, so this is the question as asked. -/
theorem main : ComputablePred IdentityProblem := by
  sorry

end OMA.S_identity_problem_sl3z
