import OMAStatements.S_oeis_a259504

/-!
Use three linear forms with different prescribed numbers of factors.
Every two simultaneous hits produce consecutive numbers with three
prime factors each. The remaining estimates concern single forms
against a common nonnegative weight.
-/

namespace OMA.R_oeis_a259504_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ (B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ S, B < n ∧ 0 ≤ w n) →
    (∑ n ∈ S, w n) <
      (∑ n ∈ S, (if (3*n+1).Prime then w n else 0)) +
      (∑ n ∈ S, (if cardFactors (10*n+3) = 2 then w n else 0)) +
      (∑ n ∈ S, (if cardFactors (4*n+1) = 2 then w n else 0)) →
    ∃ k : ℕ, B < k ∧ cardFactors k = 3 ∧ cardFactors (k+1) = 3

def H2 : Prop :=
  ∀ B : ℕ, ∃ (S : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ S, B < n ∧ 0 ≤ w n) ∧
    (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if (3*n+1).Prime then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (10*n+3) = 2 then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (4*n+1) = 2 then w n else 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259504.main := by
  intro convertHits estimates
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨S,w,good,a,b,c⟩ := estimates B
  obtain ⟨k,big,ok⟩ := convertHits B S w good (by linarith)
  exact ⟨k,ok,big⟩

end OMA.R_oeis_a259504_R1
