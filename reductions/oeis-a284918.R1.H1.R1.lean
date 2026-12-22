import OMAReductions.R_oeis_a284918_R1

/-!
# Linear growth implies bounded recurrence of circle-free columns

For the greedy sequence avoiding isosceles triangles, the first hypothesis states
the linear growth of the sequence (computationally verified with constant 2 up to
length 6000, where the actual ratio is below 3/2). The second states that, under
that growth, a proposed height v that avoids all circles centered at earlier
points recurs on a later column of the same parity within a linear window
n + C·(n+v) (computationally verified with C = 5: among 34094 instances the
largest gap ratio is 4.25, decreasing with n). Together they prove H1 of the
parent reduction oeis-a284918.R1, hence closing the parent problem with H2.
-/

namespace OMA.R_oeis_a284918_R1_H1_R1

open OMA.S_oeis_a284918

/-- Linear growth: heights are at most twice the column index. -/
def H1 : Prop :=
  ∀ n : ℕ, a (n+1) ≤ 2 * (n+1)

/-- Under linear growth, a circle-free candidate recurs within a linear window
of the same parity. -/
def H2 : Prop :=
  (∀ n : ℕ, a (n+1) ≤ 2 * (n+1)) →
    ∃ C : ℕ, 0 < C ∧ ∀ v n : ℕ, 0 < v →
      (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
      ∃ m : ℕ, n < m ∧ m ≤ n + C * (n + v) ∧ m % 2 = n % 2 ∧
        ∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j

/-- Both statements recover the parent hypothesis H1. -/
theorem main : H1 → H2 → OMA.R_oeis_a284918_R1.H1 := by
  intro hg hr
  obtain ⟨C, hC, hw⟩ := hr hg
  intro v n hv hl hc
  obtain ⟨m, hnm, hmb, hp, hcm⟩ := hw v n hv hc
  exact ⟨m, hnm, hp, hcm⟩

end OMA.R_oeis_a284918_R1_H1_R1