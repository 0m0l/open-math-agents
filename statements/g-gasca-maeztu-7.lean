import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

/-!
# Gasca-Maeztu conjecture for n = 7

Source: https://arxiv.org/abs/2507.11207
Problem: https://lefttosolve.com/cs/p/g-gasca-maeztu-7
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_gasca_maeztu_7

def IsGC (n : ℕ) (X : Finset (ℝ × ℝ)) : Prop := X.card = (n+2)*(n+1)/2 ∧ ∀ x ∈ X, ∃ L : Fin n → (ℝ × ℝ × ℝ), (∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧ ∀ y ∈ X, (∃ i, (L i).1*y.1 + (L i).2.1*y.2 + (L i).2.2 = 0) ↔ y ≠ x

open scoped Classical

theorem main : ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      8 ≤ (X.filter fun p => a*p.1 + b*p.2 + c = 0).card := by
  sorry

end OMA.S_g_gasca_maeztu_7
