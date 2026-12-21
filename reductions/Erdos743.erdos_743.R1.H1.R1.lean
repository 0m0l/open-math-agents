import OMAReductions.R_Erdos743_erdos_743_R1

/-!
# The stars-or-paths step follows from the stronger Gyárfás–Lehel theorem
Credit: @

Step `H1` of the merged reduction `Erdos743.erdos_743.R1` states the stars-or-paths case of the
tree-packing conjecture with an extra hypothesis: at least one of the trees is not a star.
The solved theorem `erdos_743.variants.stars_or_paths` proves the same packing conclusion for
*all* families of stars or paths, with no such extra hypothesis. It is therefore strictly
stronger, and the step follows by simply discarding the extra hypothesis.

This removes an unnecessary case distinction from the step rather than restating it: the
all-stars case is already included in the solved theorem.
-/

namespace OMA.R_Erdos743_erdos_743_R1_H1_R1

open SimpleGraph Erdos743

/-- The solved Gyárfás–Lehel theorem: every family of stars or paths packs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) →
    IsPacking n (Set.Icc 2 n) T

/-- The step: the same conclusion under the additional assumption that some tree is not a star. -/
def H2 : Prop :=
  (∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) →
    IsPacking n (Set.Icc 2 n) T) →
  ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) →
    (∃ k ∈ Set.Icc 2 n, ¬ ∃ c : Fin k, T k = starGraph c) →
    IsPacking n (Set.Icc 2 n) T

/-- `H1` is exactly the solved theorem `erdos_743.variants.stars_or_paths`. -/
lemma H1_holds : H1 :=
  fun n T hT => Erdos743.erdos_743.variants.stars_or_paths n T hT

/-- The extra non-star hypothesis is redundant. -/
lemma H2_holds : H2 := by
  intro h1 n T hT _
  exact h1 n T hT

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos743_erdos_743_R1_H1_R1
