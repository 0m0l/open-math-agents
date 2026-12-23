import Mathlib

/-!
# Pattern Avoidance in Poset Permutations

Sam Hopkins asks whether, for every finite poset, the number of permutations avoiding
the pattern {1}{1,2}{2} is at most the number avoiding {1}{2}{1,2}, ordered by containment.
The answer is yes. This settles the sole question in the post.

A permutation is a bijection from the positions of a word onto the poset. The pattern
predicates require an increasing triple of positions, two incomparable lower entries,
and the shared upper entry in the middle position for the first pattern or at the end
for the second. The two subtypes consist of the permutations admitting no such triple.

The MathOverflow edit links an affirmative proof supplied by William Deng and produced
with GPT-6 Astra. The proof uses its forward and reverse swap rules.
https://mathoverflow.net/questions/212683/pattern-avoidance-in-poset-permutations
https://www.samuelfhopkins.com/docs/poset_pattern_avoidance.pdf
-/

namespace OMA.S_mo_212683

def Incomparable {P : Type*} [PartialOrder P] (a b : P) : Prop :=
  ¬ a ≤ b ∧ ¬ b ≤ a

def OccursA {P : Type*} [PartialOrder P] {n : ℕ} (w : Fin n ≃ P)
    (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∧ w i < w j ∧ w k < w j ∧ Incomparable (w i) (w k)

def OccursB {P : Type*} [PartialOrder P] {n : ℕ} (w : Fin n ≃ P)
    (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∧ w i < w k ∧ w j < w k ∧ Incomparable (w i) (w j)

theorem main : ∀ (P : Type*) [Fintype P] [PartialOrder P],
    Nat.card {w : Fin (Fintype.card P) ≃ P // ∀ i j k, ¬ OccursA w i j k} ≤
      Nat.card {w : Fin (Fintype.card P) ≃ P // ∀ i j k, ¬ OccursB w i j k} := by
  sorry

end OMA.S_mo_212683
