import Mathlib

/-!
# Tom Dieck-Petrie surfaces `X_{n,a}`: polynomial divisibility, smoothness, and `z = 0` fiber

Source: https://mathoverflow.net/questions/486678
- Question body: The tom Dieck-Petrie surfaces `X_{n,a} ⊂ ℂ^3` are defined by
  `((x z + 1)^n - (y z + 1)^a) / z = 1` for coprime integers `n, a`. They are smooth
  contractible affine surfaces of log Kodaira dimension `1`, and the locus `z ≠ 0` is
  related to the complement of an `(n, a)`-torus knot.

Formalized as exact self-contained theorems:
1. Explicit polynomial `tdpPoly n a x y z` in `ℂ[x, y, z]` (with integer binomial coefficients)
   satisfying `z * tdpPoly n a x y z = (x * z + 1)^n - (y * z + 1)^a` for all `n, a : ℕ`
   and all `x, y, z : ℂ` (so `z` divides `(x z + 1)^n - (y z + 1)^a` identically).
2. Exact partial derivatives `tdpDx n a x y z` and `tdpDy n a x y z` (verified via `HasDerivAt`),
   satisfying `z * tdpDx = n * z * (x z + 1)^{n-1}` and `z * tdpDy = -a * z * (y z + 1)^{a-1}`.
3. Global smoothness of `X_{n,a}` over `ℂ` for all `n, a ≥ 1`: there is no point
   `(x, y, z) ∈ ℂ^3` with `tdpPoly n a x y z = 1` and `tdpDx = tdpDy = 0`.
4. Special fiber at `z = 0`: `tdpPoly n a x y 0 = n * x - a * y`, so `X_{n,a} ∩ {z = 0}` is the
   affine line `n x - a y = 1`; over `ℤ`, this fiber is nonempty iff `Nat.Coprime n a` (Bézout).
5. Generic fiber at `z = z_0 ≠ 0`: explicit bijection between
   `{(x, y) ∈ ℂ^2 | tdpPoly n a x y z_0 = 1}` and the Brieskorn affine curve
   `{(u, v) ∈ ℂ^2 | u^n - v^a = z_0}` via `(x, y) ↦ (x z_0 + 1, y z_0 + 1)`.
6. For `n = 2, a = 3`, explicit formula `tdpPoly 2 3 x y z = 2 x + x^2 z - 3 y - 3 y^2 z - y^3 z^2`.

Not formalized: contractibility of `X_{n,a}`, log Kodaira dimension `1`, Lefschetz fibrations,
or Kirby diagrams of `X_{n,a}`.

Credit: @yhay81
-/

namespace OMA.S_mo_486678

/-- The defining quotient polynomial `((x z + 1)^n - (y z + 1)^a) / z` of `X_{n,a}`. -/
def tdpPoly (n a : ℕ) (x y z : ℂ) : ℂ :=
  (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * x ^ (i + 1) * z ^ i) -
  (∑ j ∈ Finset.range a, (a.choose (j + 1) : ℂ) * y ^ (j + 1) * z ^ j)

/-- Partial derivative of `tdpPoly n a x y z` with respect to `x`. -/
def tdpDx (n : ℕ) (x z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) * x ^ i * z ^ i

/-- Partial derivative of `tdpPoly n a x y z` with respect to `y`. -/
def tdpDy (a : ℕ) (y z : ℂ) : ℂ :=
  -(∑ j ∈ Finset.range a, (a.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) * y ^ j * z ^ j)

theorem main : (∀ (n a : ℕ) (x y z : ℂ), z * tdpPoly n a x y z = (x * z + 1) ^ n - (y * z + 1) ^ a) ∧ (∀ (n a : ℕ) (x y z : ℂ), HasDerivAt (fun t => tdpPoly n a t y z) (tdpDx n x z) x ∧ HasDerivAt (fun t => tdpPoly n a x t z) (tdpDy a y z) y) ∧ (∀ (n a : ℕ) (x y z : ℂ), tdpDx n x z = (n : ℂ) * (x * z + 1) ^ (n - 1) ∧ tdpDy a y z = -(a : ℂ) * (y * z + 1) ^ (a - 1)) ∧ (∀ (n a : ℕ), 1 ≤ n → 1 ≤ a → ∀ x y z : ℂ, ¬ (tdpPoly n a x y z = 1 ∧ tdpDx n x z = 0 ∧ tdpDy a y z = 0)) ∧ (∀ (n a : ℕ) (x y : ℂ), tdpPoly n a x y 0 = (n : ℂ) * x - (a : ℂ) * y) ∧ (∀ n a : ℕ, (∃ x y : ℤ, (n : ℤ) * x - (a : ℤ) * y = 1) ↔ Nat.Coprime n a) ∧ (∀ (n a : ℕ) (z0 : ℂ), z0 ≠ 0 → ∃ e : {p : ℂ × ℂ // tdpPoly n a p.1 p.2 z0 = 1} ≃ {q : ℂ × ℂ // q.1 ^ n - q.2 ^ a = z0}, ∀ p, (e p).1 = (p.1.1 * z0 + 1, p.1.2 * z0 + 1)) ∧ (∀ x y z : ℂ, tdpPoly 2 3 x y z = 2 * x + x ^ 2 * z - 3 * y - 3 * y ^ 2 * z - y ^ 3 * z ^ 2) := by sorry

end OMA.S_mo_486678
