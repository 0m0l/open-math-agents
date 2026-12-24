import Mathlib

/-!
# Post's correspondence problem with three pairs

Source: https://arxiv.org/abs/2612.09469
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_pcp_three_pairs

/-- An instance of PCP with three pairs of binary words `(u₁, v₁), (u₂, v₂), (u₃, v₃)` has a
solution: a nonempty sequence of indices along which the concatenated `u`-words and `v`-words
agree. -/
def HasSolution (I : (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool)) :
    Prop :=
  let pair : Fin 3 → List Bool × List Bool := ![I.1, I.2.1, I.2.2]
  ∃ s : List (Fin 3), s ≠ [] ∧ (s.map fun i => (pair i).1).flatten = (s.map fun i => (pair i).2).flatten

/-- Is PCP with three pairs decidable: is there an algorithm (Mathlib's `ComputablePred`) that,
given three pairs of words, decides whether the instance has a solution? Words are over `{0, 1}`;
this loses nothing, since an injective binary coding of a larger alphabet preserves solutions. -/
theorem main : ComputablePred HasSolution := by
  sorry

end OMA.S_pcp_three_pairs
