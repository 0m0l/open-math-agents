import Mathlib

/-!
# A Vandermonde identity in a proof of the hook-content formula

Source: https://mathoverflow.net/questions/168851

The question singles out the identity marked ** in a recurrence for the hook-content
formula. Its left side is the Vandermonde polynomial times the product of
(X-it) over (0 \le i \le n). Its right side sums over binary choices (j_i)
with weight (\prod_i (X-x_i)^{1-j_i} x_i^{j_i}) and evaluates the Vandermonde
polynomial at (x_i-j_i t).

Formalization notes
* `Fin (n + 1)` indexes the coordinates from zero through `n`.
* `V` uses the product of `x j - x i` over `i < j`. Reversing the sign convention
  multiplies every Vandermonde in the identity by the same sign.
* A Boolean function encodes the tuple of binary choices. Choosing true contributes
  `x i` and shifts the coordinate by `t`. Choosing false contributes `X - x i`
  and leaves the coordinate as it was.
* The formula is a polynomial identity with integer coefficients, expressed by
  evaluation in any commutative ring.
-/

namespace OMA.S_mo_168851

def V {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) : R :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (X t : R) (x : Fin (n + 1) → R),
    (∏ i : Fin (n + 1), (X - (i.val : R) * t)) * V x =
      ∑ b : Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1), (if b i then x i else X - x i)) *
          V (fun i => if b i then x i - t else x i) := by
  sorry

end OMA.S_mo_168851
