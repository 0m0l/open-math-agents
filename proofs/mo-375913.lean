import OMAStatements.S_mo_375913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375913.main := by
  intro k n _ hn hsq
  have hset : {f : Fin k → ℕ | ∏ i, f i = n} = ↑(Nat.finMulAntidiag k n) := by
    ext f
    simp [Nat.mem_finMulAntidiag, hn.ne']
  rw [hset, Set.ncard_coe_finset, Nat.card_finMulAntidiag_of_squarefree hsq,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
