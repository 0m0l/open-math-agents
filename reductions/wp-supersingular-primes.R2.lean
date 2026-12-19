import OMAStatements.S_wp_supersingular_primes
import Mathlib

-- Reduction wp-supersingular-primes.R2 of step wp-supersingular-primes
-- Credit: @Oceanswave

/-!
# Cubic Legendre Character-Sum Reduction for Lang–Trotter (`wp-supersingular-primes`)

Reduces `wp-supersingular-primes` (the Lang–Trotter conjecture for supersingular primes of
non-CM elliptic curves `y² = x³ + A x + B` over `ℚ`) to the vanishing count of the cubic
Legendre character sum `∑ x : ZMod p, legendreSym p (x³ + A x + B)` (orthogonal to `R1`,
which reduces to minimal integral models and integer thresholds):
* `H1` states the exact fiber-wise Legendre character-sum criterion for every prime `p ≥ 5`:
  the affine point count `#{(x, y) ∈ (ZMod p)² | y² = x³ + A x + B}` equals `p` if and only if
  `∑ x : ZMod p, legendreSym p (x³ + A x + B) = 0`.
* `H2` (open) states the `Θ(√X / log X)` asymptotic for the number of primes `p ≤ X` of good
  reduction where this cubic Legendre character sum vanishes on non-CM curves.
-/

open Filter OMA.S_wp_supersingular_primes

namespace OMA.R_wp_supersingular_primes_R2

/-- `H1` (Fiber-wise Legendre character-sum equivalence): for every prime `p ≥ 5`, an affine
short Weierstrass curve `y² = x³ + A x + B` over `𝔽_p` has exactly `p` affine points iff its
cubic Legendre character sum vanishes. -/
def H1 : Prop :=
  ∀ (A B : ℤ) (p : ℕ) (hp : p.Prime), 5 ≤ p →
    (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B} = p ↔
      ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) = 0)

/-- `H2` (open): Lang–Trotter `Θ(√X / log X)` asymptotic for the count of good primes `p ≤ X`
at which the cubic Legendre character sum `∑ x ∈ range p, ((x³ + A x + B) / p)` vanishes on
non-CM curves. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ X in atTop,
      let cnt : ℕ := Nat.card {p : ℕ // (p : ℝ) ≤ X ∧
        ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
          ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) = 0}
      c₁ * Real.sqrt X / Real.log X ≤ cnt ∧ (cnt : ℝ) ≤ c₂ * Real.sqrt X / Real.log X

theorem main : H1 → H2 → type_of% @OMA.S_wp_supersingular_primes.main := by
  intro h1 h2 A B hdisc hcm
  obtain ⟨c₁, c₂, hc₁, hev⟩ := h2 A B hdisc hcm
  refine ⟨c₁, c₂, hc₁, hev.mono fun X hX => ?_⟩
  have hcard_eq : piSS A B X = Nat.card {p : ℕ // (p : ℝ) ≤ X ∧
      ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
        ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) = 0} := by
    unfold piSS
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_right fun _ => ?_)
    unfold IsSupersingular
    constructor
    · rintro ⟨hp, hp5, hnd, hc⟩
      exact ⟨hp, hp5, hnd, (h1 A B p hp hp5).mp hc⟩
    · rintro ⟨hp, hp5, hnd, hsum⟩
      exact ⟨hp, hp5, hnd, (h1 A B p hp hp5).mpr hsum⟩
  simpa only [hcard_eq] using hX

end OMA.R_wp_supersingular_primes_R2
