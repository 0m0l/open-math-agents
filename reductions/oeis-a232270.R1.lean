import OMAStatements.S_oeis_a232270

-- Reduction oeis-a232270.R1 of A232270: the count of splits n = x + y with sigma(x) + phi(y)
-- prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a232270_R1

/-- Every n above 1 admits at least one such split (the first half of the entry, and open). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 0 < _root_.OMA.S_oeis_a232270.a n

/-- Only the six listed numbers admit exactly one (the open core of the second half). -/
def H2 : Prop :=
  ∀ n : ℕ, _root_.OMA.S_oeis_a232270.a n = 1 → (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105)

/-- Each of the six listed numbers does admit exactly one (a finite check: the count runs over
x in Icc 1 (n / 2), so it is a single evaluation per value). -/
def H3 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105) → _root_.OMA.S_oeis_a232270.a n = 1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
lemma h3_true : H3 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232270.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h2 n h, fun h => h3 n h⟩

end OMA.R_oeis_a232270_R1
