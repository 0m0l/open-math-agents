import OMAStatements.S_oeis_a074357
open OMA.S_oeis_a074357 PowerSeries Finset
/- Let F j be the generating function of the q^j coefficients of nu 1 3 n. The recurrence
gives (1-x-3x^2) F j = 3x^2 (F 0 + ... + F (j-1) - p j) for explicit polynomials p j, checked
coefficientwise; eliminating F 0, F 1, F 2 yields the closed form for F 3. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a074357.main := by
  let F j := mk fun n => (nu 1 3 n).coeff j
  let A := C (3:ℤ)*X^2
  let d := 1-X-A
  have ⟨u,v,w,z⟩ : d*F 0 = 1 ∧ d*F 1 = A*(F 0-1) ∧ d*F 2 = A*(F 1+F 0-1-X) ∧ d*mk a = A*(F 2+F 1+F 0-1-X-C 4*X^2) := by
    and_intros <;> ext (_|_|_|_|_|n) <;> simp [-eq_intCast,F,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_X,d,A]
    all_goals try simp [a,nu.eq_3 _ _ (n+3),sum_range_succ'] <;> ring
    all_goals simp [a,nu,sum_range_succ,Polynomial.coeff_one,Polynomial.coeff_X,Polynomial.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  linear_combination (norm := (simp [d,A]; ring)) d^3*z+A*(d^2*w+d*(1-X)*v+(1-X)^2*u)
