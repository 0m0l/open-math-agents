import Mathlib

/-!
Source: https://mathoverflow.net/questions/355315
Credit: @Kay0k1

Group type symmetric pairs over any group, including p-adic matrix groups: swap fixes the diagonal and the ratio parametrizes right diagonal orbits bijectively. No irreducibility classification.
-/

namespace OMA.S_mo_355315

theorem main :
  ∀ (G : Type) [Group G],
    (∀ x : G × G, x.swap = x ↔ x.1 = x.2) ∧
    Function.Surjective (fun x : G × G => x.1 * x.2⁻¹) ∧
    ∀ a b c d : G, a * b⁻¹ = c * d⁻¹ ↔ ∃ k : G, a * k = c ∧ b * k = d := by
  sorry

end OMA.S_mo_355315
