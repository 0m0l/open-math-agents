import Mathlib

/-!
# Cardinal bounds for the small object argument

Tim Campion, Case study: what does it take to formulate and prove Quillen's small
object argument in ZFC?, Question 2 and the cardinal criterion in the answer.
https://mathoverflow.net/questions/382466

The regular bounding cardinals are unbounded. Each smaller cardinal has an
infinite witness at least as large, closed under exponentiation with smaller bases
and exponents below the given cardinal. For regular inputs the witness can be
chosen strictly larger and regular, as in the discussion of presentability ranks.
-/

namespace OMA.S_mo_382466

open Cardinal

universe u

theorem main : ∀ bound : Cardinal.{u}, ∃ κ : Cardinal.{u},
    bound < κ ∧ Cardinal.IsRegular κ ∧ ∀ μ < κ, ∃ ρ < κ,
      ℵ₀ ≤ ρ ∧ μ ≤ ρ ∧ (Cardinal.IsRegular μ → μ < ρ ∧ Cardinal.IsRegular ρ) ∧
        ∀ a < μ, ∀ b < ρ, b ^ a < ρ := by
  sorry

end OMA.S_mo_382466
