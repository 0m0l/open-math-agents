import OMAStatements.S_oeis_a232465

namespace OMA.R_oeis_a232465_R1

open OMA.S_oeis_a232465

/-- The open core: the only positive indices with no admissible prime-index witness
are the three listed exceptional indices. -/
def H1 : Prop :=
  ∀ n : ℕ,
    1 ≤ n →
      (¬ ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ (prime k + prime (n - k) - 1).Prime) →
        n ∈ ({1, 3, 6} : Set ℕ)

/-- The finite check: each of the three listed exceptional indices has no admissible
prime-index witness. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({1, 3, 6} : Set ℕ) →
    ¬ ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ (prime k + prime (n - k) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232465.main := by
  intro h1 h2
  ext n
  constructor
  · intro hn
    exact h1 n hn.1 hn.2
  · intro hn
    have hn' : n = 1 ∨ n = 3 ∨ n = 6 := by
      simpa using hn
    rcases hn' with rfl | rfl | rfl
    · exact ⟨by norm_num, h2 1 (by norm_num)⟩
    · exact ⟨by norm_num, h2 3 (by norm_num)⟩
    · exact ⟨by norm_num, h2 6 (by norm_num)⟩

end OMA.R_oeis_a232465_R1
