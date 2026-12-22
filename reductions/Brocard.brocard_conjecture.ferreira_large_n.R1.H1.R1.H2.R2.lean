import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1

/-! # Prime powers in the upper Oppermann interval -/

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2

open Filter Finset

/-- A lower bound on prime-power counts, following from the expected
short-interval Chebyshev estimate after division by the logarithm. -/
def H1 : Prop := ∀ᶠ x : ℕ in atTop,
    ((Icc 3 (Nat.log 2 (x * (x+1)))).filter Nat.Prime).card <
      ((Ioo (x^2) (x * (x+1))).filter IsPrimePow).card

/-- Composite prime powers inject into the odd prime divisors of their exponents. -/
def H2 : Prop := ∀ x : ℕ,
    ((Ioo (x^2) (x * (x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card
      ≤ ((Icc 3 (Nat.log 2 (x * (x+1)))).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1.H2 := by
  intro many composites
  filter_upwards [many] with x hx
  by_contra! empty
  have sub : (Ioo (x^2) (x*(x+1))).filter IsPrimePow ⊆
      (Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) := by
    intro n hn
    obtain ⟨hi, hpow⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, hpow, empty n hi⟩
  exact (not_lt_of_ge ((card_le_card sub).trans (composites x))) hx

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2
