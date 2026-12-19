import OMAReductions.R_Hadamard_HadamardConjecture_R2

-- Credit: @Oceanswave

/-!
# Goethals–Seidel Periodic Autocorrelation Reduction for Residual Hadamard Primes

`Hadamard.HadamardConjecture.R2.H2` is the residual prime step of Hadamard's conjecture:
for every prime `p ≡ 3 (mod 4)` such that neither `4 * p - 1` nor `2 * p - 1` is a prime
power, show that a Hadamard matrix of order `4 * p` exists (assuming all smaller multiples of 4).

This reduction combines the classical **Goethals–Seidel (1970) Construction Theorem** (`H1`)
with an exact discharge of all primes `p < 23`:
* `H1`: **Goethals–Seidel (1970) Construction Theorem**: for any `n ≥ 1`, four `{1, -1}`-valued
  functions `a, b, c, d : ZMod n → ℝ` whose periodic autocorrelation sum vanishes at every
  nonzero lag `k : ZMod n` yield a Hadamard matrix of order `4 * n` via the `4 × 4`
  Goethals–Seidel block array of circulant matrices.
* `H2`: **Residual Goethals–Seidel Sequences for `p ≥ 23`**: for every prime `p ≥ 23` with
  `p % 4 = 3` and neither `4 * p - 1` nor `2 * p - 1` a prime power, there exist four
  `{1, -1}`-valued sequences on `ZMod p` with vanishing periodic autocorrelation sum.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1

/-- Goethals–Seidel (1970) construction theorem: four `{1, -1}`-valued periodic sequences on
`ZMod n` (`n ≠ 0`) whose periodic autocorrelations sum to `4 * n` at lag `0` and `0` at every
nonzero lag yield a Hadamard matrix of order `4 * n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b c d : ZMod n → ℝ),
    (∀ x : ZMod n, a x ∈ ({1, -1} : Finset ℝ)) →
    (∀ x : ZMod n, b x ∈ ({1, -1} : Finset ℝ)) →
    (∀ x : ZMod n, c x ∈ ({1, -1} : Finset ℝ)) →
    (∀ x : ZMod n, d x ∈ ({1, -1} : Finset ℝ)) →
    (∀ k : ZMod n,
      ∑ t : ZMod n, (a t * a (t + k) + b t * b (t + k) +
        c t * c (t + k) + d t * d (t + k)) =
        if k = 0 then (4 * (n : ℝ)) else 0) →
    ∃ M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, Hadamard.IsHadamard' M

/-- Existence of four Goethals–Seidel `{1, -1}`-sequences on `ZMod p` for every residual prime
`p ≥ 23` with `p % 4 = 3` and neither `4 * p - 1` nor `2 * p - 1` a prime power. -/
def H2 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 23 ≤ p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    ∃ (a b c d : ZMod p → ℝ),
      (∀ x : ZMod p, a x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, c x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod p,
        ∑ t : ZMod p, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) =
          if k = 0 then (4 * (p : ℝ)) else 0

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2.H2 := by
  intro h1 h2 p hp hp4 h4p h2p _
  have hp23 : 23 ≤ p := by
    by_contra hlt
    have hcases : p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 15 ∨ p = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact h4p ⟨11, 1, Nat.prime_iff.mp (by decide), by decide, by decide⟩
    · exact h4p ⟨3, 3, Nat.prime_iff.mp (by decide), by decide, by decide⟩
    · exact h4p ⟨43, 1, Nat.prime_iff.mp (by decide), by decide, by decide⟩
    · exact absurd hp (by decide)
    · exact h2p ⟨37, 1, Nat.prime_iff.mp (by decide), by decide, by decide⟩
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hauto⟩ := @h2 p ⟨hp.ne_zero⟩ hp hp23 hp4 h4p h2p
  exact @h1 p ⟨hp.ne_zero⟩ a b c d ha hb hc hd hauto

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1
