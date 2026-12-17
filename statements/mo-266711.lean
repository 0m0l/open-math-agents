import Mathlib

/-!
# When are the local parameters complex conjugates?

Source: https://mathoverflow.net/questions/266711
Credit: @kent234535

Fix a prime p, and write a for the normalized Fourier coefficient
a(p) / p^((k-1)/2) and c for the Dirichlet character value χ(p).
Comparing the linear and quadratic coefficients in the displayed
factorization gives α + β = a and α * β = c. A Dirichlet character
value is zero or has squared norm one. These are the only facts about
the cusp form needed for the criterion, which also covers primes dividing
the level and does not require an eigenform or a Ramanujan bound.

The parameters are complex conjugates precisely when both c and a vanish,
or when c is one and a is real and belongs to [-2, 2]. Peter Humphries's
comment on the source gives the specialization when α has modulus one.
-/

namespace OMA.S_mo_266711

theorem main : ∀ (α β a c : ℂ),
    α + β = a → α * β = c → (c = 0 ∨ Complex.normSq c = 1) →
    (β = star α ↔
      (c = 0 ∧ a = 0) ∨ (c = 1 ∧ a.im = 0 ∧ a.re ^ 2 ≤ 4)) := by
  sorry

end OMA.S_mo_266711
