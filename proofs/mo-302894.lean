import OMAStatements.S_mo_302894

/-!
Source: https://mathoverflow.net/questions/302894
Credit: @Kay0k1

Two-periodic q-difference matrix case. The trace of the two-step monodromy is invariant under arbitrary two-periodic matrix gauge changes. No moduli correspondence or hierarchy is constructed.
-/

open OMA.S_mo_302894

theorem OMA.solution : type_of% @OMA.S_mo_302894.main := by
  intro A B U V _ h P Q k
  rw [mul_assoc (U * B) Q, ← mul_assoc Q, ← mul_assoc Q, k, one_mul]
  rw [Matrix.trace_mul_comm, mul_assoc A V, ← mul_assoc V, h, one_mul, Matrix.trace_mul_comm]
