import Mathlib

/-!
# Which tensor power of the fundamental representation of SU(N) contains the trivial one?
Source: https://mathoverflow.net/questions/377511

The asker wants the least n such that the n-fold tensor power of an irreducible representation R of a
simple Lie group G contains the trivial representation, and notes that for G = SU(N) and R the
fundamental representation it "appears" that n = N.  We prove this exactly, in fact the sharper
characterization: for n ≥ 1, the n-fold tensor power (C^N)^{⊗ n} of the fundamental representation of
SU(N) has a nonzero invariant vector if and only if N divides n.  In particular the least such n is N.

The tensor power is modelled concretely as the space of functions (Fin n → Fin N) → ℂ, i.e. tensors
with n indices, and a matrix g acts on every index simultaneously.
-/

namespace OMA.S_mo_377511

/-- The action of an `N × N` matrix `g` on the `n`-th tensor power of `ℂ^N`, tensors being
functions of `n` indices. -/
def act {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) (v : (Fin n → Fin N) → ℂ) :
    (Fin n → Fin N) → ℂ :=
  fun j => ∑ i : Fin n → Fin N, (∏ k : Fin n, g (j k) (i k)) * v i

theorem main : ∀ (N : ℕ), 0 < N → ∀ n : ℕ, 0 < n →
    ((∃ v : (Fin n → Fin N) → ℂ, v ≠ 0 ∧
        ∀ g ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, act g n v = v) ↔ N ∣ n) := by
  sorry

end OMA.S_mo_377511
