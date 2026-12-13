import Mathlib

/-!
# The ratio φ(m)/m at a prime

The question asks for the name of the ratio `φ(m)/m`, the totient analogue of the abundancy index
`σ(m)/m`. Formalized here: its value at a prime, given by `φ(p) = p - 1` for every prime `p`.

Source: https://mathoverflow.net/questions/215359
-/

namespace OMA.S_mo_215359

theorem main : ∀ p : ℕ, p.Prime → Nat.totient p = p - 1 := by
  sorry

end OMA.S_mo_215359
