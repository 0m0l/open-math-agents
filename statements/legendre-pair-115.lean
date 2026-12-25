import Mathlib

/-!
# Binary Legendre pair of length 115

Source: the problem page (Legendre pairs are conjectured for every odd length; 115 is the
smallest odd length with no known pair).
Problem: https://lefttosolve.com/cs/p/legendre-pair-115
Credit: @nlhoahiep

Two sequences `A, B ∈ {−1,+1}^ℓ` form a binary Legendre pair if `PAF_A(s) + PAF_B(s) = −2` for
`s = 1..⌊ℓ/2⌋`, where `PAF_A(s) = ∑ᵢ aᵢ a_{i+s mod ℓ}`. The smallest odd length with no known pair
is `ℓ = 115`. Find a binary Legendre pair of length 115.

Conventions:
* Sequences are `Fin ℓ → ℤ` with entries `±1`; indices are taken modulo `ℓ`.
* `main` states that a binary Legendre pair of length 115 exists. Its negation answers the
  question too.
-/

namespace OMA.S_legendre_pair_115

/-- The periodic autocorrelation `PAF_a(s) = ∑ᵢ aᵢ a_{i+s mod ℓ}`. -/
def paf {ℓ : ℕ} (a : Fin ℓ → ℤ) (s : ℕ) : ℤ :=
  ∑ i : Fin ℓ, a i * a ⟨(i.val + s) % ℓ, Nat.mod_lt _ (Fin.pos i)⟩

/-- `a, b` is a binary Legendre pair of length `ℓ`. -/
def IsLegendrePair {ℓ : ℕ} (a b : Fin ℓ → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    ∀ s, 1 ≤ s → s ≤ ℓ / 2 → paf a s + paf b s = -2

/-- A binary Legendre pair of length 115 exists. -/
theorem main : ∃ a b : Fin 115 → ℤ, IsLegendrePair a b := by
  sorry

end OMA.S_legendre_pair_115
