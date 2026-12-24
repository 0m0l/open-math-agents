import OMAStatements.S_oeis_a266181

-- Reduction oeis-a266181.R1 of A266181: k whose i-th decimal digit from the left equals
-- k mod (i + 1).
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a266181_R1

/-- No number outside the thirteen listed ones has the property (the open core). -/
def H1 : Prop :=
  ∀ k : ℕ, (0 < k ∧ ∀ i : ℕ, i < (Nat.digits 10 k).length →
      k % (i + 2) = (Nat.digits 10 k).reverse.getD i 0) →
      (k = 1 ∨ k = 11311 ∨ k = 1032327 ∨ k = 1210565 ∨ k = 11121217 ∨ k = 101033565 ∨
      k = 111214177 ∨ k = 113411719 ∨ k = 121254557 ∨ k = 123254387 ∨ k = 10333633323 ∨
      k = 12105652565 ∨ k = 11121314781937)

/-- Each of the thirteen listed numbers does (a finite check: the condition ranges over the digit
positions of k, at most fourteen of them even for the largest value). -/
def H2 : Prop :=
  ∀ k : ℕ,
      (k = 1 ∨ k = 11311 ∨ k = 1032327 ∨ k = 1210565 ∨ k = 11121217 ∨ k = 101033565 ∨
      k = 111214177 ∨ k = 113411719 ∨ k = 121254557 ∨ k = 123254387 ∨ k = 10333633323 ∨
      k = 12105652565 ∨ k = 11121314781937) →
    (0 < k ∧ ∀ i : ℕ, i < (Nat.digits 10 k).length →
      k % (i + 2) = (Nat.digits 10 k).reverse.getD i 0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> refine ⟨by norm_num, ?_⟩ <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266181.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 k h, fun h => h2 k h⟩

end OMA.R_oeis_a266181_R1
