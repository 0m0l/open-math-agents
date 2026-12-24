import OMAReductions.R_oeis_a399907_R2

namespace OMA.R_oeis_a399907_R2_H1_R1

open OMA.S_oeis_a399907

/-- Every row after the first omits at least one positive integer. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m

/-- Identify any omission, without assuming that one exists. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ m : ℕ, 0 < m → (∀ k : ℕ, row n k ≠ m) → m + 1 = row n 0

theorem main : H1 → H2 → OMA.R_oeis_a399907_R2.H1 := by
  intro existence location n hn
  obtain ⟨m, hm, missing⟩ := existence n (by omega)
  have eq := location n hn m hm missing
  exact ⟨by omega, by rw [← eq, Nat.add_sub_cancel]; exact missing⟩

end OMA.R_oeis_a399907_R2_H1_R1
