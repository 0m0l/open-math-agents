import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# MathOverflow 133947 — Smooth affine curve over `k = k₀(t)` that is geometrically `𝔾_a` but has only one `k`-point

For any field `k₀` of prime characteristic `p > 2` and `k = k₀(t) = RatFunc k₀`, the smooth
affine curve `V : y^p = x - t x^p` (a `k`-subgroup of `𝔾_a²`) satisfies:
1. `V(k) = {(0, 0)}` (so `V` has a `k`-rational point, yet `V(k)` is finite and `V` is not
   unirational over `k`).
2. Over any field extension `L / k` containing a `p`-th root `α` of `t` (in particular over
   `k̄`), `V(L) ≃ L` via the polynomial isomorphism `u ↦ (u^p, u - α u^p)` with inverse
   `(x, y) ↦ y + α x`, so `V_{k̄} ≃ 𝔾_a` is geometrically rational (hence geometrically
   unirational).
-/

namespace OMA.S_mo_133947

/-- For every field `k₀` of prime characteristic `p > 2`, over `k = RatFunc k₀` with
`t = RatFunc.X`:
1. The only solution `(x, y) ∈ k × k` to `y^p = x - t * x^p` is `(0, 0)`.
2. For any field extension `L / k` containing `α` with `α^p = algebraMap k L t`,
   the curve `{ (x, y) ∈ L × L | y^p = x - t * x^p }` is in bijection with `L`. -/
theorem main :
    ∀ (k₀ : Type) [Field k₀] (p : ℕ) [Fact p.Prime] [CharP k₀ p],
      2 < p →
      (∀ x y : RatFunc k₀,
        y ^ p = x - RatFunc.X * x ^ p → x = 0 ∧ y = 0) ∧
      (∀ (L : Type) [Field L] [Algebra (RatFunc k₀) L] (α : L),
        α ^ p = algebraMap (RatFunc k₀) L RatFunc.X →
        Nonempty (L ≃ { q : L × L //
          q.2 ^ p = q.1 - algebraMap (RatFunc k₀) L RatFunc.X * q.1 ^ p })) := by
  sorry

end OMA.S_mo_133947
