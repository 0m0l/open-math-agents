import OMAReductions.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R2

/-!
# The `q = 1` one-block step follows from the all-`q` Erdős–Graham theorem
Credit: @

Step `H1` of the merged reduction `Erdos46.erdos_46.variants.infinitely_many_disjoint.R2`
is the monochromatic Egyptian-fraction block at total `1`.  The solved theorem
`erdos_46.variants.positive_rat` proves the strictly stronger statement for every positive
rational `q`, not just `q = 1`.  The step is therefore the `q = 1` specialisation of a named
theorem that removes the restriction on the total.

`H1` is the all-`q` theorem, `H2` the `q = 1` deduction.  Both halves are proved, so the
implication is checked by the kernel.
-/

open scoped BigOperators

namespace OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R2_H1_R1

/-- Erdős–Graham for every positive rational total, not only `1`. -/
def H1 : Prop :=
  ∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite → ∀ q : ℚ, 0 < q →
    ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧ (∑ n ∈ S, (1 / n : ℚ)) = q ∧
      (𝓒 '' (S : Set ℕ)).Subsingleton

/-- The `q = 1` block required by the step. -/
def H2 : Prop :=
  (∀ (𝓒 : ℕ → ℕ), (Set.range 𝓒).Finite → ∀ q : ℚ, 0 < q →
    ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) ∧ (∑ n ∈ S, (1 / n : ℚ)) = q ∧
      (𝓒 '' (S : Set ℕ)).Subsingleton) →
  ∀ c : ℕ → ℕ, (Set.range c).Finite →
    ∃ s : Finset ℕ, (∀ n ∈ s, 2 ≤ n) ∧ (∑ n ∈ s, (1 / n : ℚ)) = 1 ∧
      (c '' (s : Set ℕ)).Subsingleton

/-- `H1` is the solved all-`q` theorem. -/
lemma H1_holds : H1 :=
  Erdos46.erdos_46.variants.positive_rat

/-- Set `q = 1` in the all-`q` theorem. -/
lemma H2_holds : H2 := by
  intro h1 c hc
  exact h1 c hc 1 (by norm_num)

theorem main : H1 → H2 →
    OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R2.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos46_erdos_46_variants_infinitely_many_disjoint_R2_H1_R1
