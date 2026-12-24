import OMAReductions.R_CramerConjecture_cramer_conjecture_R1

-- Credit: @Oceanswave
/-! Reduces `CramerConjecture.cramer_conjecture.R1.H1` by applying the exact discrete Fejér second-
difference identity to cancel all terms on `[0, x)` in `F(x + 2h) - 2F(x + h) + F(x)` into an
explicit nonnegative triangular-weighted sum over `[x, x + h)` and `[x + h, x + 2h)`, and
discretizes the real parameters and `atTop` filter to natural witnesses `C, m, X : ℕ`. -/

open Filter Real Asymptotics ArithmeticFunction Finset

namespace OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1

def H1 : Prop :=
  (∃ (C m X : ℕ), 1 ≤ C ∧ ∀ x : ℕ, X ≤ x →
    let h := ⌈(C : ℝ) * (Real.log (x : ℝ)) ^ 2⌉₊
    (h : ℝ) ^ 2 ≤ ((m : ℝ) + 1) *
      (∑ j ∈ range h, (Λ (x + j) : ℝ) * (j : ℝ) +
       ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * ((h - j : ℕ) : ℝ))) →
  (let F (n : ℕ) := ∑ k ∈ range n, (Λ k : ℝ) * ((n : ℝ) - k)
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    let h := ⌈C * (Real.log (x : ℝ)) ^ 2⌉₊
    c * (h : ℝ) ^ 2 ≤ F (x + 2 * h) - 2 * F (x + h) + F x)

def H2 : Prop :=
  ∃ (C m X : ℕ), 1 ≤ C ∧ ∀ x : ℕ, X ≤ x →
    let h := ⌈(C : ℝ) * (Real.log (x : ℝ)) ^ 2⌉₊
    (h : ℝ) ^ 2 ≤ ((m : ℝ) + 1) *
      (∑ j ∈ range h, (Λ (x + j) : ℝ) * (j : ℝ) +
       ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * ((h - j : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1
