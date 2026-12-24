import Mathlib

/-!
Source: https://mathoverflow.net/questions/380916
Credit: @Kay0k1

Conic embedding of the projective line: unique fiberwise decomposition of all relations on x^(2q), x^q y^q, y^(2q) into the two adjacent degree-q syzygies for every positive q, including all Frobenius powers. This is the splitting calculation, not a general stability theorem.
-/

namespace OMA.S_mo_380916

theorem main :
  ∀ (K : Type) [Field K] (x y : K) (q : ℕ), 0 < q → (x ≠ 0 ∨ y ≠ 0) →
    let X := x^q
    let Y := y^q
    ∀ a b c : K, a*X^2+b*X*Y+c*Y^2 = 0 →
    ∃! t : K × K, a = -Y*t.1 ∧ b = X*t.1-Y*t.2 ∧ c = X*t.2 := by
  sorry

end OMA.S_mo_380916
