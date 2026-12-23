import Mathlib

/-!
# Third roots of unity and norms of units in `ℚ(ζ₃, ∛ℓ)`

Source: https://mathoverflow.net/questions/469155
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

Let `K = ℚ(ζ₃)`, let `ℓ ≡ 1 (mod 9)` be a prime and let `L = ℚ(∛ℓ, ζ₃)`, the Galois closure of
`ℚ(∛ℓ)`. The question records that `ζ₃` is always a norm from `L` to `K`, and asks:

* Q1. Is there a concrete way to check when `ζ₃ ∈ N_{L/K}(E_L)`, where `E_L` is the unit group of
  (the ring of integers of) `L`?
* Q2. For what proportion of the primes `ℓ ≡ 1 (mod 9)` does `ζ₃ ∈ N_{L/K}(E_L)` hold?

Q1 asks for an algorithm and is not a proposition. We state Q2 in the usual form for a
what-proportion question: the proportion exists, i.e. the relative density of the primes
`ℓ ≡ 1 (mod 9)` with `ζ₃ ∈ N_{L/K}(E_L)`, among all primes `ℓ ≡ 1 (mod 9)`, is a well-defined limit.
Status: the only answer (2024) points to the literature on Scholz's unit knot and to the analogous
question for `-1` as a norm of a unit in real quadratic fields (the negative Pell density, settled
only recently); no value or existence result for this density is known to us.
Numerics (PARI/GP `bnfinit` unit groups, GRH-conditional; not used in the statement): among the 109
primes `ℓ ≡ 1 (mod 9)` below `5000`, `ζ₃` is the norm of a unit for exactly 7, namely
`ℓ = 541, 919, 1279, 1531, 2161, 2269, 3637`; for the others all unit norms are `±1`.

Conventions:
* `K` is Mathlib's `CyclotomicField 3 ℚ`. Its primitive cube roots of unity are `ζ₃` and
  `ζ₃² = ζ₃⁻¹`, and `N(u⁻¹) = N(u)⁻¹`, so `ζ₃ ∈ N_{L/K}(E_L)` holds iff some unit of `L` has norm
  a primitive cube root of unity (`IsPrimitiveRoot _ 3`); we state it in that form, which does not
  depend on a choice of `ζ₃`.
* `L` is the splitting field of `X³ - ℓ` over `K`; it is `K(∛ℓ) = ℚ(∛ℓ, ζ₃)`, and `K ⊆ L` is the
  inclusion along which the norm `N_{L/K} = Algebra.norm K` is taken.
* A unit of the ring of integers of `L` is a nonzero `u ∈ L` such that `u` and `u⁻¹` are both
  integral over `ℤ`.
* Counting functions count primes `ℓ ≤ x`; the ratio is taken in `ℝ` (it is `0` while the
  denominator is `0`, which does not affect the limit).
-/

namespace OMA.S_mo_469155

open Polynomial Filter Topology

/-- `K = ℚ(ζ₃)`. -/
abbrev K := CyclotomicField 3 ℚ

/-- `L = K(∛ℓ) = ℚ(∛ℓ, ζ₃)`, the splitting field of `X³ - ℓ` over `K`. -/
abbrev L (ℓ : ℕ) := (X ^ 3 - C (ℓ : K)).SplittingField

/-- `ζ₃ ∈ N_{L/K}(E_L)`: some unit `u` of the ring of integers of `L` has norm `N_{L/K}(u)` a
primitive cube root of unity. -/
def ZetaIsUnitNorm (ℓ : ℕ) : Prop :=
  ∃ u : L ℓ, u ≠ 0 ∧ IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹ ∧ IsPrimitiveRoot (Algebra.norm K u) 3

open Classical in
/-- The number of primes `ℓ ≤ x` with `ℓ ≡ 1 (mod 9)` satisfying `P`. -/
noncomputable def countPrimes (P : ℕ → Prop) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ % 9 = 1 ∧ P ℓ)).card

/-- Q2: the proportion of primes `ℓ ≡ 1 (mod 9)` for which `ζ₃` is the norm of a unit of `L`
exists. -/
theorem main :
    ∃ δ : ℝ, Tendsto
      (fun x : ℕ => (countPrimes ZetaIsUnitNorm x : ℝ) / (countPrimes (fun _ => True) x : ℝ))
      atTop (𝓝 δ) := by
  sorry

end OMA.S_mo_469155
