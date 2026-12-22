import Mathlib

/-!
# Chebyshev (and Dickson) bases do not get around Abel's impossibility theorem
Source: https://mathoverflow.net/questions/348251

The asker proposes replacing the monomials `x^i` by another polynomial basis `p_i` (degree `i`)
and calling a root of `p_i(x) = α` a "generalized radical"; he suggests orthogonal polynomials.
Here `IsGenRadClosed p K` says that a subfield `K` of `ℂ` is closed under such generalized radicals
(every solution `x` of `p_i(x) = α` with `α ∈ K` and `i ≥ 1` lies in `K`), and `GenRadExpressible p x`
says `x` lies in the smallest such subfield (the numbers obtained from `ℚ` by field operations
and generalized radicals).

Claim: for the Chebyshev basis `T_i` (an orthogonal family of exact degree `i`) and for every
Dickson basis of the first kind `D_i(x, a)` with rational parameter `a` (these contain, up to a linear
change of variable, the Chebyshev polynomials, and for `a = 0` the monomials), no root of the
quintic `x^5 - 4x + 2` (whose Galois group is `S_5`) is expressible. So these bases give no
way around Abel's theorem.
-/

namespace OMA.S_mo_348251

open Polynomial

/-- A subfield of `ℂ` is closed under generalized radicals for the family `p` if it contains every
solution of `p i (x) = α` with `i ≥ 1` and `α` in the subfield. -/
def IsGenRadClosed (p : ℕ → ℚ[X]) (K : Subfield ℂ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ α ∈ K, ∀ x : ℂ, aeval x (p i) = α → x ∈ K

/-- `x` is obtained from `ℚ` by field operations and generalized radicals for `p`: it lies in every
subfield of `ℂ` closed under generalized radicals. -/
def GenRadExpressible (p : ℕ → ℚ[X]) (x : ℂ) : Prop :=
  ∀ K : Subfield ℂ, IsGenRadClosed p K → x ∈ K

theorem main :
    (∀ i : ℕ, (Chebyshev.T ℚ (i : ℤ)).natDegree = i) ∧
    (∀ x : ℂ, aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0 →
      ¬ GenRadExpressible (fun i : ℕ => Chebyshev.T ℚ (i : ℤ)) x) ∧
    (∀ a : ℚ, ∀ x : ℂ, aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0 →
      ¬ GenRadExpressible (fun i : ℕ => dickson 1 a i) x) := by
  sorry

end OMA.S_mo_348251
