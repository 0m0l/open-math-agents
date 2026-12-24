import OMAReductions.R_oeis_a399907_R2_H2_R2

namespace OMA.R_oeis_a399907_R2_H2_R2_H2_R1

open OMA.S_oeis_a399907

/-- A finite initial segment in each row suffices. The last unused
small entry is forced and all further entries follow in increasing order. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ i : ℕ, 4 ≤ i → i ≤ n → ∀ k : ℕ, 0 < k → k+2 < row i 0 →
      row i k + 1 < row i 0) →
    (∀ k : ℕ, row n k + 1 ≠ row n 0) ∧
    ∀ k : ℕ, row n 0 ≤ k+1 → row n k = k+2

/-- Only indices 1 through b-3 remain to check in a row starting at b. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, 0 < k → k+2 < row n 0 → row n k + 1 < row n 0

theorem main : H1 → H2 → OMA.R_oeis_a399907_R2_H2_R2.H2 := by
  intro force finite n hn
  exact (force n (by omega) (fun i hi _ => finite i hi)).1

end OMA.R_oeis_a399907_R2_H2_R2_H2_R1
