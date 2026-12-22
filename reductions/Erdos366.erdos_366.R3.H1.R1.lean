import OMAReductions.R_Erdos366_erdos_366_R3

/-!
# Conjunction split of step `Erdos366.erdos_366.R3.H1`
Credit: @

The step asks for the squarefullness of the two Pell-side terms; the two 2-full and 3-full conclusions are independent.  The step is a pure conjunction, so it splits into two
independent hypotheses with the same binders and premises; `main` reassembles them.

`H1` is the first conjunct and `H2` the second.
-/



namespace OMA.R_Erdos366_erdos_366_R3_H1_R1

/-- First conjunct of the step. -/
def H1 : Prop :=
  ∀ A B X Y : ℕ, (0 < A) → (0 < B) → (0 < X) → (0 < Y) → (Nat.Full 2 (B ^ 2 * Y)) → (Nat.Full 2 (A ^ 3 * X ^ 2))

/-- Second conjunct of the step. -/
def H2 : Prop :=
  ∀ A B X Y : ℕ, (0 < A) → (0 < B) → (0 < X) → (0 < Y) → (Nat.Full 2 (B ^ 2 * Y)) → (Nat.Full 3 (B ^ 3 * Y ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro h1 h2 A B X Y hA hB hX hY hfull
  exact ⟨h1 A B X Y hA hB hX hY hfull, h2 A B X Y hA hB hX hY hfull⟩

end OMA.R_Erdos366_erdos_366_R3_H1_R1
