import OMAReductions.R_OeisA228623_conjecture_R3

-- Reduction OeisA228623.conjecture.R3.H2.R1 of step OeisA228623.conjecture.R3.H2
-- Credit: @PetrouilFan

namespace OMA.R_OeisA228623_conjecture_R3_H2_R1

/-- The prime-sum/difference Toeplitz minor is nonsingular. -/
def H1 : Prop := ∀ (size : ℕ) (wide : Bool),
  let n := 6*(size+1) + if wide then 5 else 1
  let side := size + if wide then 1 else 0
  120 < n → (2*n-3).Prime →
  let d := fun length : ℕ => (Matrix.of (fun row col : Fin length =>
    if (n+6*row.val-6*col.val).Prime ∧ (n+6*col.val-6*row.val).Prime then (1 : ℤ) else 0)).det
  d (size+1) ≠ 0

/-- Consecutive principal minors of that Toeplitz matrix differ in absolute value. -/
def H2 : Prop := ∀ (size : ℕ) (wide : Bool),
  let n := 6*(size+1) + if wide then 5 else 1
  let side := size + if wide then 1 else 0
  120 < n → (2*n-3).Prime →
  let d := fun length : ℕ => (Matrix.of (fun row col : Fin length =>
    if (n+6*row.val-6*col.val).Prime ∧ (n+6*col.val-6*row.val).Prime then (1 : ℤ) else 0)).det
  d (side+1)^2 ≠ d side^2

theorem main : H1 → H2 → OMA.R_OeisA228623_conjecture_R3.H2 := by
  intro h1 h2 size wide hn hp h120 hprime
  exact ⟨h1 size wide h120 hprime, h2 size wide h120 hprime⟩

end OMA.R_OeisA228623_conjecture_R3_H2_R1
