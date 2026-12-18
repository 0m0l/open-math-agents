import Mathlib

/-!
# Unitary p-th roots of identity whose Fourier transforms are again p-th roots of identity
Source: https://mathoverflow.net/questions/327864

The asker takes a prime `p`, `ω = exp(2πi/p)`, and matrices `A_0, ..., A_{p-1}` with `A_i^p = I`,
with Fourier transform `B_j = p^(-1/2) * ∑ i, ω^(i*j) A_i`, and asks to characterize the `A_i` when
all `B_j^p = I`.  Extrapolating from `p = 2`, the asker expects that the `A_i` are always block
diagonal with blocks of size `p` (a clock matrix, a shift matrix and their products).

Claim formalized here: this expectation is false for every prime `p ≡ 1 (mod 4)` (for instance
`p = 5`), and in every dimension `n ≥ 1` (so also for `n` not divisible by `p`, where a block
decomposition into blocks of size `p` is impossible): there are unitary `n × n` complex matrices
`A_0, ..., A_{p-1}` with `A_i^p = I` such that every `B_j` satisfies `B_j^p = I`.
(The witnesses are the scalar quadratic-phase matrices `ω^(a i^2) I`, whose Fourier transform is
controlled by the quadratic Gauss sum.)
-/

namespace OMA.S_mo_327864

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, 0 < n →
    ∃ A : Fin p → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, Matrix.conjTranspose (A i) * A i = 1) ∧
      (∀ i, A i ^ p = 1) ∧
      ∀ j : Fin p,
        (((Real.sqrt p)⁻¹ : ℝ) • ∑ i : Fin p,
            (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((i : ℕ) * (j : ℕ)) • A i) ^ p = 1 := by
  sorry

end OMA.S_mo_327864
