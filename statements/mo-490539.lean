import Mathlib

/-!
Source: https://mathoverflow.net/questions/490539
Credit: @Kay0k1

Fiberwise obstruction in any degree: if g>d and all g coordinate normalization hyperplanes occur in one fiber, their degree-d symmetric powers span the entire monomial space. No assertion that these branches occur globally or that a bundle extends.
-/

namespace OMA.S_mo_490539

theorem main :
  ∀ (g d : ℕ), d < g →
    let M := {a : Fin g → ℕ // ∑ i, a i = d}
    ∀ B : Submodule ℚ (M → ℚ),
      (∀ i : Fin g, ∀ v : M → ℚ, (∀ a : M, a.val i ≠ 0 → v a = 0) → v ∈ B) → B = ⊤ := by
  sorry

end OMA.S_mo_490539
