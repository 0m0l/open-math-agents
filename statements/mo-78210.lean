import Mathlib

/-!
# Conductor of a character versus the conductor of its square
Source: https://mathoverflow.net/questions/78210
The asker wants the relation between the conductor of a multiplicative character of a local field
and the conductor of its square.  The conductor exponent of a character `χ` of the unit group
`Rˣ` of a local principal ideal ring `R` (for instance a discrete valuation ring, the integers of the local field; the conductor of a
character of `Kˣ` depends only on its restriction to `Rˣ`) is the least `n` such that `χ` is
trivial on the units `u` with `u - 1 ∈ 𝔪ⁿ`.
Claim, for a character `χ` of conductor exponent `n` whose square has conductor exponent `m`:
* always `m ≤ n`;
* if the residue characteristic is odd and `n ≥ 2` then `m = n`
  (for `n = 1` only `m ≤ 1` can be said: `m = 0` happens iff `χ` is quadratic on the residue field);
* for the 2-adic integers `ℤ_[2]` (where the answer differs): `m = 0` if `n ≤ 3` and `m = n - 1`
  if `n ≥ 4`.
-/

namespace OMA.S_mo_78210

open IsLocalRing

/-- `n` is the conductor exponent of `χ` : the least `n` with `χ` trivial on `1 + 𝔪ⁿ`. -/
def IsCondExp {R : Type} [CommRing R] [IsLocalRing R] (χ : Rˣ →* ℂˣ) (n : ℕ) : Prop :=
  IsLeast {m : ℕ | ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ m → χ u = 1} n

theorem main :
    (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsPrincipalIdealRing R]
      (χ : Rˣ →* ℂˣ) (n m : ℕ), IsCondExp χ n → IsCondExp (χ ^ 2) m →
      m ≤ n ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → (p : R) ∈ maximalIdeal R → 2 ≤ n → m = n) ∧
    (∀ (χ : ℤ_[2]ˣ →* ℂˣ) (n m : ℕ), IsCondExp χ n → IsCondExp (χ ^ 2) m →
      (n ≤ 3 → m = 0) ∧ (4 ≤ n → m + 1 = n)) := by
  sorry

end OMA.S_mo_78210
