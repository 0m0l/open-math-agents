import OMAStatements.S_mo_338883

/-!
Source: https://mathoverflow.net/questions/338883
Credit: @Kay0k1

Split residue model for degree-three duality: the two complementary degree-two residue pairings give a two-sided nondegenerate signed pairing on the direct sums. Does not establish the Galois cohomology splitting or topological duality.
-/

open OMA.S_mo_338883

theorem OMA.solution : type_of% @OMA.S_mo_338883.main := by
  intro A B C D _ _ _ _ p q pa pd qb qc P
  constructor
  · rintro ⟨a,b⟩ h
    exact Prod.ext (pa a fun d => by simpa [P] using h (0,d))
      (qb b fun c => by simpa [P] using h (c,0))
  · rintro ⟨c,d⟩ h
    exact Prod.ext (qc c fun b => by simpa [P] using h (0,b))
      (pd d fun a => by simpa [P] using h (a,0))
