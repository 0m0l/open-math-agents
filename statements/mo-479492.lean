import Mathlib

/-!
# The canonical map from the exterior power of the dual to the dual of the exterior power
Source: https://mathoverflow.net/questions/479492
The asker wants to know under which conditions the canonical map `(Lambda^* M)^vee <- Lambda^*(M^vee)`
is an isomorphism, noting that the usual proofs need `M` finite dimensional over a field. Mathlib
has the canonical pairing `exteriorPower.pairingDual : Lambda^n (Dual M) -> Dual (Lambda^n M)`
(the determinant pairing). We show that finiteness cannot be dropped: for every field `K` and the
infinite dimensional vector space `M = K^(N)` (finitely supported sequences), the canonical map in
degree `2` is not surjective. So the isomorphism fails in the degree-2 piece already.
-/

namespace OMA.S_mo_479492

theorem main : ∀ (K : Type) [Field K],
    ¬ Function.Surjective (exteriorPower.pairingDual K (ℕ →₀ K) 2) := by
  sorry

end OMA.S_mo_479492
