import OMAStatements.S_mo_453695

namespace OMA.R_mo_453695_R1

open OMA.S_mo_453695
open Finset

/-- The Catalan power-series coefficient formula for the entries. -/
def H1 : Prop :=
  ∀ L : ℕ → ℕ → ℕ, Satisfies L →
    ∀ n j : ℕ, (L (n+j) j : ℤ) = PowerSeries.coeff n (catalanInt^(j+1))

/-- The Catalan row-sum formula. -/
def H2 : Prop :=
  ∀ L : ℕ → ℕ → ℕ, Satisfies L →
    ∀ n : ℕ, (∑ j ∈ range (n+1), L n j) = catalan (n+1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_453695.main := by
  intro h1 h2 L hL
  exact ⟨h1 L hL, h2 L hL⟩

end OMA.R_mo_453695_R1
