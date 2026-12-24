import Mathlib

/-!
Source: https://mathoverflow.net/questions/502016
Credit: @Kay0k1

Numerical surface case: a chain of exceptional curves of self-intersections at most minus two. Explicit positive integral coefficients give strictly negative intersection at every vertex (zero boundary coefficients). No existence of resolutions or relative ampleness criterion formalized.
-/

open CategoryTheory

namespace OMA.S_mo_502016

theorem main : ∀ (n : ℕ) (i b : ℤ) (hi : 1 ≤ i) (hn : i ≤ (n : ℤ)) (hb : 2 ≤ b),
    let a := fun j : ℤ => j * ((n : ℤ) + 1 - j)
    a 0 = 0 ∧ a (n+1) = 0 ∧ 0 < a i ∧ a (i-1) - b * a i + a (i+1) ≤ -2 := by
  sorry

end OMA.S_mo_502016
