import Mathlib

/-!
# MathOverflow 198866: Density of numbers whose prime factors all come from a fixed congruence class

Source: https://mathoverflow.net/questions/198866
Credit: @YevhenDiachenko0

For an integer `q > 1` and an integer `a` with `gcd(a, q) = 1` let `D(a,q)` be the set of
positive integers `n` such that every prime `p ∣ n` satisfies `p ≡ a (mod q)`, and let
`D(a,q;x) = {n ∈ D(a,q) : n ≤ x}`. The question asks for the value of the limit
`lim_{x → ∞} #D(a,q;x) / x` (the natural density of `D(a,q)`).

The statement asserts that the limit exists and equals `0` for `q > 2` and `1/2` for `q = 2`
(where `D(a,2)` is the set of odd numbers). Conventions: `x` ranges over the reals, the count
is `Set.ncard` of the (finite) set of `n ∈ D(a,q)` with `n ≤ x`, and `n = 1` belongs to `D(a,q)`
vacuously.
-/

namespace OMA.S_mo_198866

open Filter Topology

/-- `D(a,q)`: the positive integers all of whose prime factors are `≡ a (mod q)`. -/
def D (a : ℤ) (q : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ≡ a [ZMOD q]}

theorem main : ∀ q : ℕ, 1 < q → ∀ a : ℤ, Int.gcd a q = 1 →
    Tendsto (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ D a q ∧ (n : ℝ) ≤ x} : ℝ) / x) atTop
      (𝓝 (if q = 2 then 1 / 2 else 0)) := by
  sorry

end OMA.S_mo_198866
