import Mathlib

/-!
Source: https://mathoverflow.net/questions/504470
Credit: @Kay0k1

Split universal cover criterion in the cochain model. In every positive degree a contracting homotopy on cover cochains makes every cocycle a boundary, the acyclicity input to classifying-space descent. No arithmetic cover or descent theorem supplied.
-/

namespace OMA.S_mo_504470

theorem main :
  ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n+1)) (s : ∀ n, C (n+1) →+ C n),
    (∀ n x, d (n+1) (d n x) = 0) →
    (∀ n x, d n (s n x) + s (n+1) (d (n+1) x) = x) →
    ∀ n, (d (n+1)).ker = (d n).range := by
  sorry

end OMA.S_mo_504470
