import OMAStatements.S_mo_20798

/-!
Source: https://mathoverflow.net/questions/20798
Credit: @Kay0k1

Exact count on the integral slice of K = Q, where every element generates and the primitive polynomial is X - a. For integer cutoff N+1 the coefficient sup norm condition gives 2N+1 elements, with exact constant correction. Nonintegral rationals are not counted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_20798.main := by
  intro N h
  constructor
  · ext a
    simp only [Set.mem_setOf_eq, max_lt_iff, abs_lt, Set.mem_Icc]
    omega
  · rw [Int.card_Icc]
    omega
