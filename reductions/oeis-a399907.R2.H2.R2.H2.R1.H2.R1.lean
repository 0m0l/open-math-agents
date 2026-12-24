import OMAReductions.R_oeis_a399907_R2_H2_R2_H2_R1

namespace OMA.R_oeis_a399907_R2_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a399907 Finset

/-- A first violation at index k forces a large increase in the first
entries of the next 1 + T(k-1) rows. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 0 < k →
    (∀ i : ℕ, 0 < i → i < k → row n i + 1 < row n 0) →
    row n 0 ≤ row n k + 1 →
    let t := ∑ i ∈ range (k-1), (i+1)
    2 * row n 0 + t ≤ row (n+1+t) 0

/-- It suffices to check only indices passing the growth test. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 0 < k → k+2 < row n 0 →
    let t := ∑ i ∈ range (k-1), (i+1)
    2 * row n 0 + t ≤ row (n+1+t) 0 → row n k + 1 < row n 0

theorem main : H1 → H2 → OMA.R_oeis_a399907_R2_H2_R2_H2_R1.H2 := by
  intro grow checked n hn k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hi
    by_contra! h
    have test := grow n k (by omega) hk (fun i ip lt => ih i lt ip (by omega)) h
    exact (not_lt_of_ge h) (checked n k hn hk hi test)

end OMA.R_oeis_a399907_R2_H2_R2_H2_R1_H2_R1
