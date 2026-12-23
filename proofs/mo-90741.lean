import OMAStatements.S_mo_90741

-- Induction on n of the TP2 property S(n,i) S(n,j+1) <= S(n,i+1) S(n,j) for i <= j; after the
-- recurrence the step is a nonnegative combination of four instances of the hypothesis and (j-i) c e.
open Nat
theorem OMA.solution : type_of% @OMA.S_mo_90741.main := by
  have (n i j) (h : i ≤ j) : stirlingSecond n i * stirlingSecond n (j + 1) ≤
      stirlingSecond n (i + 1) * stirlingSecond n j := by
    induction' n with n ih generalizing i j
    · simp
    obtain _ | i := i; · simp
    obtain _ | j := j; · omega
    obtain h | h := h.eq_or_lt; · rw [h, mul_comm]
    simp only [stirlingSecond_succ_succ]
    nlinarith [ih i j (by omega), mul_le_mul_right (ih (i+1) (j+1) h.le) ((i+1)*(j+2)),
      ih i (j+1) (by omega), ih (i+1) j (by omega),
      mul_le_mul_left h.le (stirlingSecond n (i+1+1) * stirlingSecond n (j+1))]
  rintro n (_ | k) hk
  · omega
  simpa [sq] using this n k (k+1) (by omega)
