import OMAStatements.S_oeis_a166088

-- Reduction oeis-a166088.R1 of A166088: odd k whose Jacobi-symbol partial sums vanish exactly
-- eight times.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a166088_R1

/-- No odd number outside the eight listed ones has exactly eight vanishing partial sums
(the open core). -/
def H1 : Prop :=
  ∀ k : ℕ, (Odd k ∧ _root_.OMA.S_oeis_a166088.zeroCount k = 8) → (k = 29 ∨ k = 37 ∨ k = 41 ∨ k = 65 ∨ k = 73 ∨ k = 97 ∨ k = 177 ∨ k = 193)

/-- Each of the eight listed numbers does (a finite check: the count runs over u in Ico 1 k, so
it is one evaluation per value). -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 29 ∨ k = 37 ∨ k = 41 ∨ k = 65 ∨ k = 73 ∨ k = 97 ∨ k = 177 ∨ k = 193) → (Odd k ∧ _root_.OMA.S_oeis_a166088.zeroCount k = 8)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 4000000 in
lemma h2_true : H2 := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, ?_⟩ <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166088.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 k h, fun h => h2 k h⟩

end OMA.R_oeis_a166088_R1
