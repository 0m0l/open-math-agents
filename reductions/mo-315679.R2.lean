import OMAStatements.S_mo_315679
import Mathlib.Tactic

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_315679_R2

open OMA.S_mo_315679 (PrimeProductsMinusTwo)

/-- The finite range for which explicit witnesses are checked. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 11 → ∃ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ) ∧
  (∀ n : ℕ, 2 < n → n ≤ 11 → ∃ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ)

/-- The unbounded range, where both parities are required. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n →
    (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ) ∧
    (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_315679.main := by
  intro hsmall hlarge
  constructor
  · intro n hn
    by_cases h : n ≤ 11
    · exact hsmall.1 n hn h
    · exact (hlarge n (by omega)).1
  · intro n hn
    by_cases h : n ≤ 11
    · exact hsmall.2 n hn h
    · exact (hlarge n (by omega)).2

end OMA.R_mo_315679_R2
