import Mathlib

/-!
# Regular polytopes and the residues of their facet counts
Source: https://mathoverflow.net/questions/459083

The asker notes that the five Platonic solids have 4, 6, 8, 12, 20 faces, which are the five
distinct residues mod 5, and (following comments) asks the same for regular convex polytopes in
R^n: if there are k of them, is the map "number of facets mod k" a bijection onto Z_k, and when?
The comments claim this happens exactly when n is 3 or 5 modulo 6.

By the classical classification (Schlaefli, Coxeter), the convex regular polytopes in R^n for
n >= 3 are: n = 3, five solids with 4, 6, 8, 12, 20 faces; n = 4, six polytopes with
5, 8, 16, 24, 120, 600 facets; n >= 5, the simplex, the cube and the cross-polytope with
n + 1, 2 n, 2 ^ n facets.  The facet counts below are taken from that classification.

Claim: for every n >= 3, the facet-count map to Z_k is a bijection iff n % 6 = 3 or n % 6 = 5.
This settles the asker's observation for all n and shows it is an arithmetic coincidence
(period 6 coming from 2 ^ n mod 3 and n mod 3) rather than a geometric phenomenon.
-/

namespace OMA.S_mo_459083

/-- Number of convex regular polytopes in R^n (n >= 3). -/
def numPolytopes (n : ℕ) : ℕ := if n = 3 then 5 else if n = 4 then 6 else 3

/-- Facet counts of the convex regular polytopes in R^n (n >= 3), by the classification. -/
def facets (n : ℕ) : Fin (numPolytopes n) → ℕ := fun i =>
  if n = 3 then ([4, 6, 8, 12, 20] : List ℕ).getD i 0
  else if n = 4 then ([5, 8, 16, 24, 120, 600] : List ℕ).getD i 0
  else ([n + 1, 2 * n, 2 ^ n] : List ℕ).getD i 0

theorem main : ∀ n : ℕ, 3 ≤ n →
    (Function.Bijective (fun i : Fin (numPolytopes n) => ((facets n i : ℕ) : ZMod (numPolytopes n)))
      ↔ (n % 6 = 3 ∨ n % 6 = 5)) := by
  sorry

end OMA.S_mo_459083
