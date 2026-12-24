import Mathlib

/-!
Source: https://mathoverflow.net/questions/466098
Credit: @Kay0k1

Degree zero, finite etale permutation model. The characteristic function of a subset is monodromy invariant exactly when the subset is stable. No construction of higher cycle classes.
-/

namespace OMA.S_mo_466098

theorem main : ∀ {G X K : Type} [Group G] [MulAction G X] [Field K]
    (Z : Set X) [DecidablePred (· ∈ Z)],
    (∀ (g : G) (x : X), (if g⁻¹ • x ∈ Z then (1 : K) else 0) =
      (if x ∈ Z then 1 else 0)) ↔ (∀ (g : G) (x : X), x ∈ Z → g • x ∈ Z) := by
  sorry

end OMA.S_mo_466098
