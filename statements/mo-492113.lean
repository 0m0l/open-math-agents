import Mathlib

/-!
Source: https://mathoverflow.net/questions/492113
Credit: @Kay0k1

Split quadratic generic Hecke algebra K[T]/((T-a)(T-b)): count distinct geometric branches via roots, including collision. No level asymptotics or realization theorem.
-/

namespace OMA.S_mo_492113

theorem main :
  ∀ (K : Type) [Field K] [DecidableEq K] (a b : K),
    ∃ s : Finset K, (∀ x, x ∈ s ↔ x^2-(a+b)*x+a*b = 0) ∧
      s.card = if a = b then 1 else 2 := by
  sorry

end OMA.S_mo_492113
