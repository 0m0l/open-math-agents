import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

namespace OMA.S_mo_283443

open Cardinal Ordinal Order

/--
Cofinality analysis of the Cofinal Continuum Hypothesis (CFCH: `2^κ = ℵ_{κ⁺}`) versus
the Natural Continuum Hypothesis (NCH: `2^{ℵ₀} = ℵ_ω`) (MathOverflow 283443):
1. By König's theorem, `κ < cof(2^κ)` for every infinite cardinal `κ`.
2. Consequently, NCH fails in ZFC: `cof(ℵ_ω) = ℵ₀`, hence `2^{ℵ₀} ≠ ℵ_ω`.
3. By contrast, CFCH satisfies König's cofinality test for every infinite cardinal `κ`:
   `cof(ℵ_{κ⁺}) = κ⁺ > κ`.
-/
theorem main :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < ((2 : Cardinal.{0}) ^ κ).ord.cof) ∧
    ((ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ ∧ (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω : Ordinal.{0})) ∧
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      (ℵ_ (succ κ).ord).ord.cof = succ κ ∧ κ < (ℵ_ (succ κ).ord).ord.cof) := by
  sorry

end OMA.S_mo_283443
