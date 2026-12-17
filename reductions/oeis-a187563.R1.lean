import OMAStatements.S_oeis_a187563

-- Reduction oeis-a187563.R1 of A187563: primes p with no k < p making p * (p - k) a twin middle.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a187563_R1

/-- Every prime outside the eleven listed ones does admit such a k (the open core). -/
def H1 : Prop :=
  ∀ p : ℕ, (p.Prime ∧ ¬ ∃ k : ℕ, k < p ∧ (p * (p - k) - 1).Prime ∧ (p * (p - k) + 1).Prime) →
      (p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 31 ∨ p = 37 ∨ p = 53 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨
      p = 97 ∨ p = 127)

/-- None of the eleven listed primes admits such a k (a finite check: k is bounded by p, so each
case is two primality tests on a single number). -/
def H2 : Prop :=
  ∀ p : ℕ,
      (p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 31 ∨ p = 37 ∨ p = 53 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨
      p = 97 ∨ p = 127) →
    (p.Prime ∧ ¬ ∃ k : ℕ, k < p ∧ (p * (p - k) - 1).Prime ∧ (p * (p - k) + 1).Prime)

/-- Between every prime p at least 3 and its square there is a pair of twin primes
(the second half of the entry, and open). -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

lemma h2_true : H2 := by
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk, ha, hb⟩
    interval_cases k <;> revert ha hb <;> norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a187563.main := by
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 p h, fun h => h2 p h⟩

end OMA.R_oeis_a187563_R1
