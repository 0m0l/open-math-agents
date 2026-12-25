import OMAStatements.S_mo_391662

/-!
Source: https://mathoverflow.net/questions/391662
Credit: @Kay0k1

Exact cost crossover for the two stated terms: overhead is at most c times the square-root term iff m is at most c squared times T. No algorithmic speedup claimed.
-/

open OMA.S_mo_391662

theorem OMA.solution : type_of% @OMA.S_mo_391662.main := by
  intro m T c hm ht hc
  have e : (c * Real.sqrt (m*T))^2 = m * (c^2*T) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ m*T)]
    ring
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hm
    rw [← e, ← sq]
    exact pow_le_pow_left₀ hm.le h 2
  · intro h
    have a := mul_le_mul_of_nonneg_left h hm.le
    rw [← e, ← sq] at a
    nlinarith [show 0 ≤ c * Real.sqrt (m*T) by positivity]
