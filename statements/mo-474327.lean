import Mathlib

/-!
# The constants in a product formula for π from Mersenne exponents

The question asks for a proof of a product formula for `π` whose prefactor is `S₀ S₂ / (M₃ M₅)`, where
`S₀ = 4`, `S_i = S_{i-1}² - 2` is the Lucas-Lehmer sequence, and `M₃ = 2³ - 1`, `M₅ = 2⁵ - 1`. The post
states `S₂ = 194`. Formalized here: the post's constants: `S₂ = 194` for the Lucas-Lehmer sequence,
and `M₃ = 7`, `M₅ = 31` are prime.

Source: https://mathoverflow.net/questions/474327
-/

namespace OMA.S_mo_474327

theorem main : LucasLehmer.s 2 = 194 ∧ 2 ^ 3 - 1 = 7 ∧ 2 ^ 5 - 1 = 31 ∧ Nat.Prime (2 ^ 3 - 1) ∧ Nat.Prime (2 ^ 5 - 1) := by
  sorry

end OMA.S_mo_474327
