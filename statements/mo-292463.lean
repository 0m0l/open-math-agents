import Mathlib

/-!
Source: https://mathoverflow.net/questions/292463
Credit: @Kay0k1

Rank-one period criterion in coordinates: for a character with a nonzero inverse eigenperiod in a field, all invariant periods form exactly one line over the fixed field, with unique fixed scalar. Does not construct the period from a shtuka.
-/

namespace OMA.S_mo_292463

theorem main :
  ∀ (G K : Type) [Field K] (σ : G → K ≃+* K) (χ : G → K)
    (u : K), u ≠ 0 → (∀ g, σ g u * χ g = u) →
    ∀ v : K, (∀ g, σ g v * χ g = v) ↔
      ∃! c : K, (∀ g, σ g c = c) ∧ v = c*u := by
  sorry

end OMA.S_mo_292463
