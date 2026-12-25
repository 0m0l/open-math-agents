import Mathlib

/-!
# Nonvanishing of the permanent of Hadamard matrices of order greater than two

Source: E. T. H. Wang (1974); Minc, *Permanents* (1978), Problem 5
Problem page: https://lefttosolve.com/p/minc-wang-nonvanishing-hadamard-permanent
Credit: @nlhoahiep

A Hadamard matrix of order `n` is a `±1` matrix `H` with `H Hᵀ = n I`. Question: does every Hadamard matrix of order
`n > 2` have nonzero permanent `per(H) = ∑_σ ∏_i H_(i, σ(i))`?
-/

namespace OMA.S_minc_wang_nonvanishing_hadamard_permanent

/-- `H` is a Hadamard matrix. -/
def IsHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- Every Hadamard matrix of order greater than two has nonzero permanent. -/
theorem main : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ), 2 < n → IsHadamard H → H.permanent ≠ 0 := by
  sorry

end OMA.S_minc_wang_nonvanishing_hadamard_permanent
