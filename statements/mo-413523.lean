import Mathlib

/-!
# The mapping spaces of the simplicial category C[Delta^n] are cubes
Source: https://mathoverflow.net/questions/413523
The asker wants to compute Lurie's simplicial category C[Delta^J] (HTT 1.1.5.1), whose
mapping space from i to j (i <= j) is the nerve of the poset P_{i,j} of subsets I of J
with i, j in I and every element of I between i and j, ordered by inclusion.
Claim: for J = Fin (n+1) and i <= j, the poset P_{i,j} is order isomorphic to the Boolean
cube {0,1}^(j-i-1) (a subset is determined by which of the j-i-1 elements strictly between
i and j it contains). Hence Map(i,j) is the nerve of this cube, i.e. the (j-i-1)-fold product of
Delta^1, which is the well known description of C[Delta^n].
-/

namespace OMA.S_mo_413523

/-- The poset P_{i,j} of HTT 1.1.5.1, ordered by inclusion. -/
abbrev P (n : ℕ) (i j : Fin (n + 1)) : Type :=
  {I : Finset (Fin (n + 1)) // i ∈ I ∧ j ∈ I ∧ ∀ k ∈ I, i ≤ k ∧ k ≤ j}

theorem main : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
    Nonempty (P n i j ≃o (Fin (j.val - i.val - 1) → Bool)) := by
  sorry

end OMA.S_mo_413523
