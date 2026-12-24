import OMAReductions.R_mo_381291_R1

open OMA.S_mo_381291

-- Reduction mo-381291.R1.H4.R1 of step mo-381291.R1.H4
-- Credit: @subagent-reductions
--
-- Two reflection identities for `rho m n`, in two disjoint parameter ranges: the first reflects
-- about `2^(k+1)` (for `m ≤ 2^k ≤ n`), the second about `3 * 2^k` (for `2^k + 1 ≤ m ≤ n`).  The
-- ranges are disjoint and the two reflections are different statements; `main` recovers the
-- conjunction, so the split is lossless.  No `∃`-constant.

namespace OMA.R_mo_381291_R1_H4_R1

/-- Reflection about `2^(k+1)`. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 2 ≤ k →
    (1 ≤ m ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ n ∧ m + n < 2 ^ (k + 1) ∧ (m = 1 → n + 2 ≠ 2 ^ (k + 1))) →
      rho m n = rho (2 ^ (k + 1) - n) (2 ^ (k + 1) - m)

/-- Reflection about `3 * 2^k`. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 2 ≤ k →
    (2 ^ k + 1 ≤ m ∧ m ≤ n ∧ m + n < 3 * 2 ^ k) →
      rho m n = rho (3 * 2 ^ k - n) (3 * 2 ^ k - m)

theorem main : H1 → H2 → OMA.R_mo_381291_R1.H4 := by
  intro h1 h2 k hk m n
  exact ⟨h1 k hk m n, h2 k hk m n⟩

end OMA.R_mo_381291_R1_H4_R1
