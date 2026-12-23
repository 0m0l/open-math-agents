import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Formal Laurent series `k((π))` as the fraction field of formal power series `k[[π]]`

Source: https://mathoverflow.net/questions/144130, second comment on the question
("you have `F = k((π))` the field of Laurent series and `𝒪 = k[[π]]` its ring of integers").

We formalize this for any field `k`: the field of formal Laurent series `LaurentSeries k` is
the fraction field of the ring of formal power series `PowerSeries k`, i.e.,
`IsFractionRing (PowerSeries k) (LaurentSeries k)`.

Credit: @yhay81

Not stated here: integral stable conjugacy classes in semisimple simply connected algebraic
groups `G(k[[π]])`.
-/

namespace OMA.S_mo_144130

/-- For any field `k`, `LaurentSeries k` is the fraction field of `PowerSeries k`. -/
theorem main :
    ∀ (k : Type) [Field k], IsFractionRing (PowerSeries k) (LaurentSeries k) := by
  sorry

end OMA.S_mo_144130
