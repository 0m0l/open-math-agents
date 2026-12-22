import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1

/-!
At a first overshoot, put a = n - q(n-1), b = n - q(n-2).
The prior bound gives q(a) + q(b) ≤ a + b, so only a low preceding
pair can cause trouble. In that case compare the second summand q(b)
with the first summand q(b-1) at time n-1. If the rise is covered by
the other summand at time n-1, then q(b) ≤ q(n-1), exactly the budget
left after bounding q(a) by a. The jump estimate is an open sufficient
condition and ignores any additional slack a - q(a).
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1

/-- Finite initialization by evaluating the first sixteen terms. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 → (∀ n : ℕ, 2 < n → q n =
    if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
      q (n - q (n - 1)) + q (n - q (n - 2)) else 0) → ∀ k : ℕ, 0 < k → k ≤ 16 → q k ≤ k

/-- Only jumps sampled after a low pair on a bounded prior need control. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 → (∀ n : ℕ, 2 < n → q n =
    if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
      q (n - q (n - 1)) + q (n - q (n - 2)) else 0) → ∀ n : ℕ, 16 < n →
    (∀ k : ℕ, 0 < k → k < n → q k ≤ k) →
    (0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n) → q (n - 1) + q (n - 2) < n →
    let b := n - q (n - 2)
    q b - q (b - 1) ≤ q (n - 1 - q (n - 3))

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1.H2 := by
  intro init jumps q q1 q2 recq n hn
  have pos : 0 < n := by omega
  clear hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16
    · exact init q q1 q2 recq n pos small
    rw [recq n (by omega)]
    split
    case isFalse => exact Nat.zero_le _
    case isTrue g =>
      have prior : ∀ k : ℕ, 0 < k → k < n → q k ≤ k :=
        fun k hk lt => ih k lt hk
      have ha := prior (n - q (n - 1)) (by omega) (by omega)
      by_cases low : q (n - 1) + q (n - 2) < n
      · have jump := jumps q q1 q2 recq n (by omega) prior g low
        dsimp only at jump
        have prev := recq (n - 1) (by omega)
        rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
          show n - 1 - q (n - 2) = n - q (n - 2) - 1 by omega] at prev
        split at prev <;> omega
      · have hb := prior (n - q (n - 2)) (by omega) (by omega)
        omega

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1
