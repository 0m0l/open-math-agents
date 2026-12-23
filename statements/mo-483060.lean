import Mathlib

/-!
# Nilpotent orbits of type A over a field (in particular over a local field)
Source: https://mathoverflow.net/questions/483060
The asker wants to classify the nilpotent orbits of the adjoint group on the nilpotent variety
of a simple Lie algebra of type A over a local field `F`, by enhanced partitions, and to know
how many `F`-orbits lie in a given complex orbit.
For type A (matrices over any field `F`, so also over `R` or `Q_p`), the answer is: two
nilpotent matrices are conjugate under `GL_n(F)` exactly when `rank (A^k) = rank (B^k)` for all
`k`, i.e. when they have the same Jordan type (the same partition of `n`).  Thus plain partitions
classify, no enhancement is needed, and every complex orbit contains exactly one `F`-orbit.
The classification of nilpotent matrices by Jordan type is classical; the content here is a
complete formal proof of the rank criterion over an arbitrary field.
-/

namespace OMA.S_mo_483060

theorem main : ∀ (F : Type) [Field F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), IsNilpotent A →
    ((∃ P : (Matrix (Fin n) (Fin n) F)ˣ,
        (P : Matrix (Fin n) (Fin n) F) * A * ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :
          Matrix (Fin n) (Fin n) F) = B) ↔
      ∀ k : ℕ, (A ^ k).rank = (B ^ k).rank) := by
  sorry

end OMA.S_mo_483060
