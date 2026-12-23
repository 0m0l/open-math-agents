import Mathlib

namespace OMA.S_mo_209515

/-!
MathOverflow 209515: Catalogs/numbers/constructions of non-isomorphic conference matrices
https://mathoverflow.net/questions/209515

A conference matrix of order `n` is an `n × n` integer matrix `C` with `0` on the diagonal,
`±1` off the diagonal, and `C * Cᵀ = (n - 1) • 1`.
We prove three fundamental structural and constructive facts:
1. Parity constraint: every conference matrix of order `n ≥ 2` has even order `n`.
2. Equivalence invariance: signed-permutation conjugation (`D * P * C * Pᵀ * D`, i.e.,
   `(i, j) ↦ s i * s j * C (σ i) (σ j)` with `s i ∈ {1, -1}` and `σ : Equiv.Perm (Fin n)`)
   preserves the conference matrix property.
3. Explicit constructions exist for orders `n = 2`, `n = 4`, and `n = 6`.
-/

def IsConferenceMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, C i i = 0) ∧
  (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
  (C * C.transpose = ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ))

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ C : Matrix (Fin n) (Fin n) ℤ, IsConferenceMatrix C → Even n) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ) (σ : Equiv.Perm (Fin n)),
      IsConferenceMatrix C →
      (∀ i, s i = 1 ∨ s i = -1) →
      IsConferenceMatrix (Matrix.of fun i j => s i * s j * C (σ i) (σ j))) ∧
    (∃ C : Matrix (Fin 2) (Fin 2) ℤ, IsConferenceMatrix C) ∧
    (∃ C : Matrix (Fin 4) (Fin 4) ℤ, IsConferenceMatrix C) ∧
    (∃ C : Matrix (Fin 6) (Fin 6) ℤ, IsConferenceMatrix C) := by
  sorry

end OMA.S_mo_209515
