import Mathlib.SetTheory.Cardinal.Regular

namespace OMA.S_mo_321543

open Cardinal Ordinal Order

/--
Consequences of the cardinal-arithmetic hypothesis "κ is a limit cardinal iff 2^κ is a limit
cardinal" (MathOverflow 321543, comment by Martin Goldstern):
In ZFC, if every infinite cardinal `κ` satisfies `IsSuccLimit κ ↔ IsSuccLimit (2 ^ κ)`, then:
1. The Continuum Hypothesis fails strongly: `ℵ_ω < 2^{ℵ₀}`.
2. The Singular Cardinal Hypothesis (SCH) fails: there exists a singular strong limit
   cardinal `κ` (namely `κ = ℶ_ω`) with `succ κ < 2 ^ κ`.
-/
theorem main :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (IsSuccLimit κ ↔ IsSuccLimit ((2 : Cardinal.{0}) ^ κ))) →
    (ℵ_ (ω : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀) ∧
    (∃ κ : Cardinal.{0}, IsStrongLimit κ ∧ IsSingular κ ∧ succ κ < (2 : Cardinal.{0}) ^ κ) := by
  sorry

end OMA.S_mo_321543
