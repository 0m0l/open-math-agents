import Mathlib

/-!
# Sturm bound for classical level-one modular forms modulo every integer

Source: https://mathoverflow.net/questions/501370
Question body asking about the Sturm bound for modular forms modulo primes `p`
(including the exceptional level-`1` cases `p = 2, 3`).

## Mathematical statement formalized
For every natural weight `k : ℕ` and every level-`1` classical modular form
`f : ModularForm 𝒮ℒ k`:
1. Over `ℂ`, if `(qExpansion 1 f).coeff n = 0` for all `n ≤ k / 12`, then
   `f = 0`.
2. Over `ℤ` modulo **every** natural number `m : ℕ` (in particular every prime
   `p`, including `p = 2` and `p = 3`), if every `q`-expansion coefficient of
   `f` is an integer and `m` divides every coefficient for `n ≤ k / 12`, then
   `m` divides every `q`-expansion coefficient of `f` for all `n : ℕ`.
3. For every even weight `k ≠ 2` and every `i ≤ k / 12` with `k - 12 * i ≠ 2`,
   there exists a level-`1` modular form `b : ModularForm 𝒮ℒ k` with integer
   `q`-expansion satisfying `(qExpansion 1 b).coeff j = 0` for `j < i` and
   `(qExpansion 1 b).coeff i = 1` (the Miller basis elements `Δ^i E₄^a E₆^b`).

## Conventions
- `UpperHalfPlane.qExpansion 1 f` is Mathlib's `q`-expansion at `∞` of width `1`.
- `isIntQExp f` states `∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ)`.
- `dvdQExp m f` states `∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ) ∧ (m : ℤ) ∣ z`.

## What is not formalized
We do not formalize Katz modular forms as sections of line bundles on modular
stacks in characteristic `p`, higher levels `N > 1`, or weight `k = 1`.

Credit: @yhay81
-/

open scoped ModularForm MatrixGroups

namespace OMA.S_mo_501370

def isIntQExp {k : ℤ} (f : ModularForm 𝒮ℒ k) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, (UpperHalfPlane.qExpansion 1 f).coeff n = (z : ℂ)

def dvdCoeff {k : ℤ} (m : ℕ) (f : ModularForm 𝒮ℒ k) (n : ℕ) : Prop :=
  ∃ z : ℤ, (UpperHalfPlane.qExpansion 1 f).coeff n = (z : ℂ) ∧ (m : ℤ) ∣ z

theorem main :
    (∀ (k : ℕ) (f : ModularForm 𝒮ℒ (k : ℤ)),
      (∀ n ≤ k / 12, (UpperHalfPlane.qExpansion 1 f).coeff n = 0) → f = 0) ∧
    (∀ (k : ℕ), Even k → k ≠ 2 → ∀ i ≤ k / 12, k - 12 * i ≠ 2 →
      ∃ b : ModularForm 𝒮ℒ (k : ℤ),
        isIntQExp b ∧
        (∀ j < i, (UpperHalfPlane.qExpansion 1 b).coeff j = 0) ∧
        (UpperHalfPlane.qExpansion 1 b).coeff i = 1) ∧
    (∀ (k m : ℕ) (f : ModularForm 𝒮ℒ (k : ℤ)),
      isIntQExp f →
      (∀ n ≤ k / 12, dvdCoeff m f n) →
      ∀ n : ℕ, dvdCoeff m f n) := by
  sorry

end OMA.S_mo_501370
