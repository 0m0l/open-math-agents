import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1
import Mathlib

-- Reduction of Brocard.brocard_conjecture.ferreira_large_n.R1.H1.R1.H1
-- Credit: @vantawhiteout
-- Splits on the parity of x: each branch asks for a prime in the interval (x(x-1), x^2).

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop, Even x → ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime

def H2 : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop, Odd x → ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime

theorem main : H1 → H2 →
    OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases h : Even x
  · exact hx1 h
  · exact hx2 (Nat.not_even_iff_odd.mp h)

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
