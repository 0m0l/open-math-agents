import OMAStatements.S_mo_411984

/-!
Source: https://mathoverflow.net/questions/411984
Credit: @Kay0k1

Regular convex subsearch: classify all polygon size and valence pairs satisfying the strict vertex angle test in dimension three. Applying the test to both facets and vertex figures still admits the spurious 4D candidate (5,3,5). No exhaustive uniform search or realization claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_411984.main := by
  refine ⟨?_, by decide⟩
  intro p q hp hq
  by_cases a : p = 3
  · subst p; omega
  by_cases b : q = 3
  · subst q; omega
  have u : 4 ≤ p := by omega
  have v : 4 ≤ q := by omega
  have w : 2*(p+q) ≤ p*q := by nlinarith [Nat.mul_le_mul_left 4 u, Nat.mul_le_mul_left 4 v, Nat.zero_le ((p-4)*(q-4)), Nat.mul_le_mul u v, Nat.mul_le_mul_left q u, Nat.mul_le_mul_left p v]
  omega
