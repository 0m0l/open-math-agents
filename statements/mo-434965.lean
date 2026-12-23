import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs

/-!
# `y² = x³ + x` mod 7: supersingular, and Frobenius does not commute with `[i]`

Source: https://mathoverflow.net/questions/434965 (no answer). In the question body the asker
takes `E : y² = x³ + x` over `ℚ(√-1)` and a prime above `7`, and states that the reduction
`Ẽ / 𝔽₄₉ : y² = x³ + x` is supersingular; asked for an endomorphism of `Ẽ` that does not come
from `End(E)`, a comment answers: Frobenius; it doesn't commute with `[i]`.
Credit: @yhay81

Conventions. Supersingularity is expressed by the trace of Frobenius over `𝔽₇`: the curve has
`N` affine points over `𝔽₇ = ZMod 7`, so `#Ẽ(𝔽₇) = N + 1` and `a₇ = 7 + 1 - #Ẽ(𝔽₇)`; the curve
is supersingular exactly when `7 ∣ a₇` (a property that does not change over `𝔽₄₉`). Here
`N = 7`, so `a₇ = 0`. On points, `[i](x, y) = (-x, i y)` with `i² = -1`, and the `7`-power
Frobenius is `(x, y) ↦ (x⁷, y⁷)`. They are compared on the points of `Ẽ` over any field `K` of
characteristic `7` that contains such an `i` (for instance `𝔽₄₉`).

Stated here: (1) `y² = x³ + x` has exactly `7` solutions in `(ZMod 7)²`, i.e. `a₇ = 0`;
(2) for every field `K` of characteristic `7` and `i ∈ K` with `i² = -1`, Frobenius and `[i]`
differ on every point `(x, y)` of `Ẽ(K)` with `y ≠ 0`, and such points exist (e.g. `(1, 3)`).

Not stated: that Frobenius is not the reduction of an endomorphism of `E` (which the comment
derives from (2) since `End(E) = ℤ[i]` is commutative), the structure of `End(Ẽ)`, and
Silverman's lemma quoted in the question.
-/

namespace OMA.S_mo_434965

/-- The number of solutions of `y² = x³ + x` in `(ZMod 7)²`. -/
noncomputable def N : ℕ := Nat.card {q : ZMod 7 × ZMod 7 // q.2 ^ 2 = q.1 ^ 3 + q.1}

/-- `[i](x, y) = (-x, i y)`. -/
def mulI {K : Type*} [Field K] (i : K) (q : K × K) : K × K := (-q.1, i * q.2)

/-- The `7`-power Frobenius on points. -/
def frob {K : Type*} [Field K] (q : K × K) : K × K := (q.1 ^ 7, q.2 ^ 7)

/-- `y² = x³ + x` has `7` affine points over `𝔽₇` (so `a₇ = 0`), and in characteristic `7`
Frobenius does not commute with `[i]` on the points with `y ≠ 0`, which exist. -/
theorem main : N = 7 ∧
    ∀ (K : Type*) [Field K] [CharP K 7] (i : K), i ^ 2 = -1 →
      (∃ q : K × K, q.2 ^ 2 = q.1 ^ 3 + q.1 ∧ q.2 ≠ 0) ∧
      ∀ q : K × K, q.2 ^ 2 = q.1 ^ 3 + q.1 → q.2 ≠ 0 → frob (mulI i q) ≠ mulI i (frob q) := by
  sorry

end OMA.S_mo_434965
