import OMAStatements.S_oeis_a074359
open OMA.S_oeis_a074359 PowerSeries Finset
/- Let F j be the generating function of the q^j coefficients of nu 2 2 n. The recurrence
gives (1-2x-2x^2) F j = 2x^2 (F 0 + ... + F (j-1) - p j) for explicit polynomials p j, checked
coefficientwise; eliminating F 0 and F 1 yields the closed form for F 2. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a074359.main := by
  let F j := mk fun n => (nu 2 2 n).coeff j
  let A := C (2:ℤ)*X^2
  let d := 1-C 2*X-A
  have ⟨u,v,w⟩ : d*F 0 = 1 ∧ d*F 1 = A*(F 0-1) ∧ d*mk a = A*(F 1+F 0-1-C 2*X) := by
    and_intros <;> ext (_|_|_|_|n) <;> simp [-eq_intCast,F,sub_mul,mul_assoc,coeff_X_pow_mul',d,A]
    all_goals try simp [a,nu.eq_3 _ _ (n+2),sum_range_succ'] <;> ring
    all_goals simp [a,nu,sum_range_succ,Polynomial.coeff_one,Polynomial.coeff_X,Polynomial.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  linear_combination (norm := (simp [d,A]; ring)) -d^2*w-A*(d*v+(d+A)*u)
