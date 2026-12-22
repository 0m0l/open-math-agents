import OMAReductions.R_Erdos1201_erdos_1201_R1

/-!
# Reduction of the Erdős range of Problem 1201 to the boundary case `ε = 1/2`
Credit: @

Step `H1` of the merged reduction `Erdos1201.erdos_1201.R1` is Erdős's range `ε ≥ 1/2`.
The solved boundary theorem `erdos_1201.variants.epsilon_half` proves the statement at
`ε = 1/2`; the set `Erdos1201Set ε k` grows with `ε`, so the boundary case implies every
`ε ≥ 1/2`.

`H1` is the boundary case, `H2` its monotone extension to the step.
-/

open Filter Erdos1201 Nat
open scoped Classical

namespace OMA.R_Erdos1201_erdos_1201_R1_H1_R1

/-- Erdős's boundary case `ε = 1/2`. -/
def H1 : Prop :=
  ∀ η > 0, ∃ k : ℕ,
    atTop.liminf (fun x : ℕ ↦
      (((count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x : ℝ) / (x : ℝ)) : EReal)) ≥
      (1 - η : EReal)

/-- Monotonicity in `ε` extends the boundary case to all `ε ≥ 1/2`. -/
def H2 : Prop :=
  (∀ η > 0, ∃ k : ℕ,
    atTop.liminf (fun x : ℕ ↦
      (((count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x : ℝ) / (x : ℝ)) : EReal)) ≥
      (1 - η : EReal)) →
  ∀ ε : ℝ, 1 / 2 ≤ ε → ∀ η > 0, ∃ k : ℕ,
    atTop.liminf (fun x : ℕ ↦
      (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥
      (1 - η : EReal)

theorem main : H1 → H2 → OMA.R_Erdos1201_erdos_1201_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos1201_erdos_1201_R1_H1_R1
