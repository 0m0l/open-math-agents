import Mathlib

/-!
# `Sp(2k, ℤ/mn) ≅ Sp(2k, ℤ/m) × Sp(2k, ℤ/n)` for coprime `m` and `n`

Source: https://mathoverflow.net/questions/507723 (Survival of `Sp(4, p)` representations
under `∧⁴ H⁰(JC, 2pΘ)⁺ → ∧⁴ H⁰(C, 2pK_C)⁺` in genus 2), the question body, which uses as a
known fact that for an odd prime `p` the group `Sp(4, 2p)` (the symplectic group over `ℤ/2p`)
is `Sp(4, 2) × Sp(4, p)`. That remark is beside the question's main point (which
representations survive a map of Weil representations); this file states it, for any pair of
coprime moduli and any rank.

Conventions: `Sp(2k, R)` is Mathlib's `Matrix.symplecticGroup (Fin k) R`, the
`(Fin k ⊕ Fin k)`-square matrices `A` over `R` with `A * J * Aᵀ = J` for the standard
`J = !![0, -1; 1, 0]` in blocks (so `k = 2` gives `Sp(4)`). The isomorphism is the canonical
one: reduce every entry modulo `m` and modulo `n` (`ZMod.castHom`, applied entrywise with
`Matrix.map`). The statement, for coprime `m` and `n` and every `k`:

1. reduction modulo `m` (and modulo `n`) is multiplicative and maps `Sp(2k, ℤ/mn)` into
   `Sp(2k, ℤ/m)` (and `Sp(2k, ℤ/n)`);
2. for every `B ∈ Sp(2k, ℤ/m)` and `C ∈ Sp(2k, ℤ/n)` there is exactly one
   `A ∈ Sp(2k, ℤ/mn)` reducing to `B` modulo `m` and to `C` modulo `n`.

Together these say that `A ↦ (A mod m, A mod n)` is a group isomorphism
`Sp(2k, ℤ/mn) ≅ Sp(2k, ℤ/m) × Sp(2k, ℤ/n)`.

Credit: @yhay81

Not stated here: the Weil representations, theta functions on the Jacobian, and the
question's subject (which representations of `Sp(4, p)` survive the map).
-/

namespace OMA.S_mo_507723

/-- Reduction of a matrix over `ℤ/mn` modulo `m`, entry by entry. -/
def redL (m n k : ℕ) (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod m) :=
  A.map (ZMod.castHom (dvd_mul_right m n) (ZMod m))

/-- Reduction of a matrix over `ℤ/mn` modulo `n`, entry by entry. -/
def redR (m n k : ℕ) (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod n) :=
  A.map (ZMod.castHom (dvd_mul_left n m) (ZMod n))

/-- Reduction modulo `m` and modulo `n` is a group isomorphism
`Sp(2k, ℤ/mn) ≅ Sp(2k, ℤ/m) × Sp(2k, ℤ/n)` for coprime `m` and `n`. -/
theorem main :
    ∀ (m n k : ℕ), Nat.Coprime m n →
      (∀ A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)),
          redL m n k (A * B) = redL m n k A * redL m n k B ∧
          redR m n k (A * B) = redR m n k A * redR m n k B) ∧
      (∀ A ∈ Matrix.symplecticGroup (Fin k) (ZMod (m * n)),
          redL m n k A ∈ Matrix.symplecticGroup (Fin k) (ZMod m) ∧
          redR m n k A ∈ Matrix.symplecticGroup (Fin k) (ZMod n)) ∧
      (∀ B ∈ Matrix.symplecticGroup (Fin k) (ZMod m),
        ∀ C ∈ Matrix.symplecticGroup (Fin k) (ZMod n),
          ∃! A, A ∈ Matrix.symplecticGroup (Fin k) (ZMod (m * n)) ∧
            redL m n k A = B ∧ redR m n k A = C) := by
  sorry

end OMA.S_mo_507723
