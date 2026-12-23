import Mathlib

/-!
# The isospectral chain conjecture

Source: https://oeis.org/A335080

There is an isospectral chain of every positive length. Each spectral basis consists of the
least nonnegative representatives of the CRT coordinate idempotents for the full prime-power
factors of the modulus. In a chain `N` of length `n`, the modulus at index `i : Fin n`
has position `i.val + 1` in the source. All moduli have at least two distinct prime
factors, share their spectral basis, and satisfy the source's ratio and spectral index
equations. Maximality is a separate property of chains in the entry. The construction
uses the prime harmonic series and Dirichlet's theorem. The entry gives examples, and
Walter Kehowski's Power-spectral Numbers states the result as Conjecture 23.
-/

namespace OMA.S_oeis_a335080

noncomputable def spectralBasis (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun x =>
    ∃ p ∈ N.primeFactors, ∀ r ∈ N.primeFactors,
      Nat.ModEq (r ^ N.factorization r) x (if r = p then 1 else 0)

theorem main : ∀ n : ℕ, ∀ hn : 0 < n, ∃ N : Fin n → ℕ,
    ∀ i : Fin n,
      2 ≤ (N i).primeFactors.card ∧
      (i.val + 1) * N i = N ⟨0, hn⟩ ∧
      spectralBasis (N i) = spectralBasis (N ⟨0, hn⟩) ∧
      (∑ x ∈ spectralBasis (N i), x) = (i.val + 1) * N i + 1 := by
  sorry

end OMA.S_oeis_a335080
