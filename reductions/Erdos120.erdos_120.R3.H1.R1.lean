import OMAReductions.R_Erdos120_erdos_120_R3

/-!
# Conjunction split of step `Erdos120.erdos_120.R3.H1`
Credit: @

The step asks for both measurability and positive measure of the residual set; the two conclusions are independent.  The step is a pure conjunction, so it splits into two
independent hypotheses with the same binders and premises; `main` reassembles them.

`H1` is the first conjunct and `H2` the second.
-/

open MeasureTheory Set Erdos120

namespace OMA.R_Erdos120_erdos_120_R3_H1_R1

/-- First conjunct of the step. -/
def H1 : Prop :=
  ∀ U : ℕ → Set ℝ, ((∀ m, IsOpen (U m))) → ((∑' m, volume (U m)) < 1) → (MeasurableSet (Icc (0 : ℝ) 1 \ ⋃ m, U m))

/-- Second conjunct of the step. -/
def H2 : Prop :=
  ∀ U : ℕ → Set ℝ, ((∀ m, IsOpen (U m))) → ((∑' m, volume (U m)) < 1) → (0 < volume (Icc (0 : ℝ) 1 \ ⋃ m, U m))

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro h1 h2 U hU hsum
  exact ⟨h1 U hU hsum, h2 U hU hsum⟩

end OMA.R_Erdos120_erdos_120_R3_H1_R1
