import Mathlib

/-!
# Does Hermite's approach to the Bring quintic yield pairs of methods?

Source: https://mathoverflow.net/questions/482141

Section V asks why Hermite's method gives the stated quartic for the elliptic modulus,
while the analogous second method gives the stated octic.

For the same modular parameter, write (k^2=a^8). The identities in Section II give
(-b^8=1-1/(1-k^2)=k^2/(k^2-1)). Thus the squared modulus on the signed
(b) branch is (t^2=k^2/(k^2-1)).
A fourth root (alpha) of (-1) changes the sign of the linear term in the
Bring quintic when (x=alpha y) and the Hermite parameter is (alpha c).

The octic equation in (k) holds exactly when one of the two lifts (t) of the
transformed squared modulus satisfies Hermite's quartic at parameter (alpha c).
In fact the product of the quartic at (t) and at (-t), after clearing
denominators, is the octic. The modulus relation is written without division.
At (k^2=1) it has no solutions, and the octic evaluates to (16).
-/

namespace OMA.S_mo_482141

def hermiteQuartic (c k : ℂ) : ℂ :=
  4 * k ^ 4 + c ^ 2 * k ^ 3 + 8 * k ^ 2 - c ^ 2 * k + 4

def octic (c k : ℂ) : ℂ :=
  256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16

theorem main :
    ∀ α : ℂ, α ^ 4 = -1 →
      (∀ a b d k : ℂ, d ≠ 0 → k ^ 2 = a ^ 8 → a ^ 8 + d ^ 8 = 1 →
        -(b ^ 8) + 1 / d ^ 8 = 1 → -(b ^ 8) * (k ^ 2 - 1) = k ^ 2) ∧
      (∀ c y : ℂ, (α * y) ^ 5 - 5 * (α * y) - α * c = α ^ 5 * (y ^ 5 + 5 * y + c)) ∧
      (∀ c k t : ℂ, t ^ 2 * (k ^ 2 - 1) = k ^ 2 →
        octic c k = (k ^ 2 - 1) ^ 4 *
          (hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t))) ∧
      (∀ c k : ℂ, octic c k = 0 ↔
        ∃ t : ℂ, t ^ 2 * (k ^ 2 - 1) = k ^ 2 ∧ hermiteQuartic (α * c) t = 0) := by
  sorry

end OMA.S_mo_482141
