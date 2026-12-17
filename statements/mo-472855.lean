import Mathlib

/-!
# Bent vectors for Hadamard matrices not equivalent to Sylvester matrices

Source: https://mathoverflow.net/questions/472855

The construction gives a Hadamard matrix of square order `s^2` and a sign vector `u` such
that `H u = s v` for another sign vector `v`. Row signs then give a second Hadamard
matrix `K` for which `u` is an eigenvector. A non-power-of-two order excludes equivalence
to any Sylvester matrix: row and column permutations, sign changes, and transpose preserve order.
-/

open scoped BigOperators

namespace OMA.S_mo_472855

def sign (a : ℤ) : Prop := a = 1 ∨ a = -1

instance (a : ℤ) : Decidable (sign a) := inferInstanceAs (Decidable (a = 1 ∨ a = -1))

def Hadamard {n : ℕ} (H : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, sign (H i j)) ∧
  ∀ i j, (∑ a, H i a * H j a) = if i = j then (n : ℤ) else 0

theorem main : ∃ s : ℕ, 0 < s ∧ (∀ t : ℕ, s ^ 2 ≠ 2 ^ t) ∧
    ∃ (H K : Fin (s ^ 2) → Fin (s ^ 2) → ℤ) (u v : Fin (s ^ 2) → ℤ),
      Hadamard H ∧ Hadamard K ∧ (∀ i, sign (u i) ∧ sign (v i)) ∧
      (∀ i, (∑ j, H i j * u j) = (s : ℤ) * v i) ∧
      (∀ i j, K i j = (u i * v i) * H i j) ∧
      (∀ i, (∑ j, K i j * u j) = (s : ℤ) * u i) := by
  sorry

end OMA.S_mo_472855
