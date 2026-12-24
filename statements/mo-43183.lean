import Mathlib

/-!
Source: https://mathoverflow.net/questions/43183
Credit: @Kay0k1

Combinatorics of split iterated projective lines on finite field points: each fiber is one affine chart plus infinity. Counts all set-theoretic sections of the final projection, not algebraic sections or twisted towers.
-/

namespace OMA.S_mo_43183

theorem main :
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ),
    Fintype.card {s : (Fin n → Option K) → (Fin n → Option K) × Option K //
      ∀ x, (s x).1 = x} = (Fintype.card K + 1)^((Fintype.card K + 1)^n) := by
  sorry

end OMA.S_mo_43183
