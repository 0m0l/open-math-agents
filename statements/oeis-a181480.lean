import Mathlib

namespace OMA.S_oeis_a181480

open Finset

/-- Coefficients of (1-x)⁻⁸ (1-x²)⁻²⁸, the A181480 generating function. -/
def coefficient (n : ℕ) : ℕ :=
  ∑ j ∈ range (n / 2 + 1), (n - 2 * j + 7).choose 7 * (j + 27).choose 27

/-- Monomial exponent vectors appearing in the Schur polynomial of shape
μ, each counted once, using entries 0 through 7 for the eight variables. -/
def HasWeight (μ : YoungDiagram) (w : Fin 8 → ℕ) : Prop :=
  ∃ T : SemistandardYoungTableau μ, (∀ c ∈ μ.cells, T c.1 c.2 < 8) ∧
    ∀ i : Fin 8, w i = (μ.cells.filter (fun c => T c.1 c.2 = i.val)).card

/-- The stated conjecture compares coefficient n-1 with the degree n
Schur monomial count, summed over shapes with at most eight rows. -/
theorem main : ∀ n : ℕ, 0 < n →
    Nonempty (Fin (coefficient (n - 1)) ≃
      { w : YoungDiagram × (Fin 8 → ℕ) //
        w.1.cells.card = n ∧ w.1.rowLens.length ≤ 8 ∧ HasWeight w.1 w.2 }) := by
  sorry

end OMA.S_oeis_a181480
