import OMAStatements.S_oeis_a248727

/-!
Proof for A248727: the second diagonal T(n,n-1) equals A052944(n) = 2^n + n - 1.
T(n,k) = Sum_i A046802(n,i) C(i,k) (coefficient of the composed polynomial), so
T(n,n-1) = A046802(n,n-1) + n A046802(n,n) = (n + E1(n,1)) + n, and E1(n,1) + n + 1 = 2^n
by induction from the Eulerian recurrence.
-/

open OMA.S_oeis_a248727 Polynomial Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a248727.main := by
  rintro (_ | m) k
  · omega
  have : eulerian m 1 + m + 1 = 2 ^ m := by induction m <;> simp [eulerian, pow_succ] at *; omega
  -- the terms below index m vanish since choose x m = 0 for x < m
  simp +contextual [T, h, sum_range_succ, coeff_X_add_one_pow, choose_eq_zero_of_lt, a052944, ← mem_range]
  simp [a046802, sum_Icc_succ_top, eulerian]
  omega
