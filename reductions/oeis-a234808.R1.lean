import OMAStatements.S_oeis_a234808

-- Reduction oeis-a234808.R1 of A234808: n admitting no k with k + phi(n - k) and 2n - that
-- both prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a234808_R1

/-- Every positive n other than 1 and 8 admits such a k (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ,
    (0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ (k + Nat.totient (n - k)).Prime ∧
      (2 * n - (k + Nat.totient (n - k))).Prime) →
    (n = 1 ∨ n = 8)

/-- Neither 1 nor 8 admits such a k (a finite check: k is already bounded by n, so for n = 1 the
range is empty and for n = 8 there are seven cases). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 8) →
    (0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ (k + Nat.totient (n - k)).Prime ∧
      (2 * n - (k + Nat.totient (n - k))).Prime)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl <;>
    refine ⟨by norm_num, ?_⟩ <;>
    rintro ⟨k, hk0, hkn, ha, hb⟩ <;>
    interval_cases k <;>
    revert ha hb <;>
    decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234808.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a234808_R1
