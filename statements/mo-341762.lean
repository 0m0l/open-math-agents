import Mathlib

/- Source: https://mathoverflow.net/questions/341762
   Choose a basis of the character lattice of the maximal torus T. The rows
   of A are the coordinates of the simple roots in I. The center of L_I
   lies in T and is the common kernel of those roots. In torus coordinates
   this is kernel A. The number of connected components is the order of
   the torsion subgroup of the character lattice modulo the row lattice. -/

namespace OMA.S_mo_341762

open scoped BigOperators

abbrev Quot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :=
  (Fin n → ℤ) ⧸ Submodule.span ℤ (Set.range (fun i : Fin m => A i))

def kernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Set (Fin n → ℂˣ) :=
  {x | ∀ i, (∏ j, (x j) ^ (A i j)) = 1}

theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      Nat.card (ConnectedComponents ↑(kernel A)) =
        Nat.card {x : Quot A // ∃ q : ℕ, 0 < q ∧ q • x = 0} := by
  sorry

end OMA.S_mo_341762
