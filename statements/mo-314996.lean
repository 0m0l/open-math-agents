import Mathlib

/-!
# A permutation group acting on subsets

Source: https://mathoverflow.net/questions/314996

The question asks for the group generated on the Cartesian product of the
layers of subsets of size 1 through n - 2, and its action on that product.
The generators act on each coordinate by a permutation of the ground set
fixing a designated point, with the action suppressed on subsets containing
that point.

The theorem identifies exactly which permutations of the Cartesian product
belong to the group. They act coordinatewise, and the vector of their
coordinate signs is either constantly positive or has entry
(-1) raised to the number of (k - 1)-subsets of an (n - 3)-element set.
The same alternative applies to all coordinates at once.

J. Darné suggested considering the permutations of individual subsets.
No answer giving the group identification was found on the question page.
-/

namespace OMA.S_mo_314996

abbrev Levels (n : ℕ) := ↥(Finset.Icc 1 (n - 2))

abbrev Layer (n : ℕ) (k : Levels n) :=
  {s : Finset (Fin n) // s.card = k.val}

abbrev Configuration (n : ℕ) := ∀ k : Levels n, Layer n k

def generators (n : ℕ) : Set (Equiv.Perm (Configuration n)) :=
  {q | ∃ (i : Fin n) (σ : Equiv.Perm (Fin n)), σ i = i ∧
    ∀ (x : Configuration n) (k : Levels n),
      (q x k).val =
        if i ∈ (x k).val then (x k).val else (x k).val.map σ.toEmbedding}

theorem main : ∀ (n : ℕ) (q : Equiv.Perm (Configuration n)),
    q ∈ Subgroup.closure (generators n) ↔
    ∃ p : ∀ k : Levels n, Equiv.Perm (Layer n k),
      Equiv.piCongrRight p = q ∧
        ((∀ k, Equiv.Perm.sign (p k) = 1) ∨
         (∀ k, Equiv.Perm.sign (p k) =
           (-1 : ℤˣ) ^ Nat.choose (n - 3) (k.val - 1))) := by
  sorry

end OMA.S_mo_314996
