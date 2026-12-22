import OMAReductions.R_oeis_a399907_R2

/-!
# Greedy quasi-barrycade rows thirteen through twenty

The finite certificates encode each greedy prefix and its earlier forbidden
sums. Once the prefix has used every value in its initial interval except
the proposed omission, the triangular tails give every later entry.
-/

namespace OMA.R_oeis_a399907_R2_H2_R1

open OMA.S_oeis_a399907

/-- Every row from thirteen to twenty omits exactly the proposed single entry. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 20 →
    (1 < row n 0 ∧ ∀ k : ℕ, row n k ≠ row n 0 - 1) ∧
      ∀ v : ℕ, 0 < v → v ≠ row n 0 - 1 → ∃ k : ℕ, row n k = v

/-- Coverage in all later rows. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → ∀ v : ℕ, 0 < v → v ≠ row n 0 - 1 → ∃ k : ℕ, row n k = v

theorem main : H1 → H2 → OMA.R_oeis_a399907_R2.H2 := by
  intro finite later n hn v hv hne
  by_cases h : n ≤ 20
  · exact (finite n hn h).2 v hv hne
  · exact later n (by omega) v hv hne

end OMA.R_oeis_a399907_R2_H2_R1
