import OMAStatements.S_mo_511288

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_511288_R1

open Filter S_mo_511288

/-- The full finite vanishing test for the seven partitions of five. -/
def H1 : Prop :=
  ∀ p q : Nat.Partition 5, detected p q → chi p q = 0

/-- Vanishing in every degree not covered by the finite computation. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p q : Nat.Partition n), n ≠ 5 → detected p q → chi p q = 0

/-- The comparison and strictness of the tests, and the asymptotic over all entries. -/
def H3 : Prop :=
  (∀ (n : ℕ) (p q : Nat.Partition n), typeI p q → stanley p q) ∧
  (∃ (n : ℕ) (p q : Nat.Partition n), detected p q ∧ ¬ stanley p q) ∧
  Tendsto (fun n : ℕ =>
    (countEntries n typeI : ℝ) * Real.log n / (Fintype.card (Nat.Partition n) : ℝ) ^ 2)
    atTop (nhds 2)

/-- The conjectural asymptotic over zero entries, not over the full table. -/
def H4 : Prop :=
  Tendsto (fun n : ℕ =>
    (countEntries n typeI : ℝ) / (countEntries n (fun p q => chi p q = 0) : ℝ))
    atTop (nhds 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_511288.main := by
  intro h1 h2 h3 h4
  obtain ⟨hInc, hStrict, hCount⟩ := h3
  refine ⟨hInc, ?_, hStrict, hCount, h4⟩
  intro n p q hd
  by_cases hn : n = 5
  · subst n
    exact h1 p q hd
  · exact h2 n p q hn hd

end OMA.R_mo_511288_R1
