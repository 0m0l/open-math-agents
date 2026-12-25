import Mathlib

/-!
Source: https://mathoverflow.net/questions/337684
Credit: @Kay0k1

Finite disjoint union of rational points, degree zero: extension by zero identifies functions on the tube components with the kernel of restriction to the complement. No positive-dimensional dagger comparison.
-/

namespace OMA.S_mo_337684

theorem main :
  ∀ (I K : Type) [Fintype I] [Field K] (s : Set I) [DecidablePred (· ∈ s)],
    ∃ e : (s → K) → (I → K), Function.Injective e ∧
      (∀ f (i : s), e f i = f i) ∧
      Set.range e = {g | ∀ i, i ∉ s → g i = 0} := by
  sorry

end OMA.S_mo_337684
