import OMAStatements.S_oeis_a192252

-- Credit: @dreadloop (previous formal proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293381

open Polynomial OMA.S_oeis_a192252 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192252.main := by
  let Q : ℤ[X] := X^2-X-1
  let F : ℤ[X] →+ ℤ :=
    { toFun := fun z => (z %ₘ Q).coeff 0
      map_zero' := by simp
      map_add' := fun x y => by simp [add_modByMonic] }
  rintro (_ | _ | _ | k) hn <;> try omega
  -- The weighted difference of partial sums is divisible by the modulus.
  have E : p (k+3) - (k+4) • p (k+2) - ((k+3)*(k+1)) • p (k+1) +
      ((k+3)*(k+2)) • p k =
      Q * (C ((k+3).factorial : ℤ) * X^(k+1)) := by
    simp only [p, Finset.sum_range_succ, nsmul_eq_mul, Nat.factorial_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, map_mul, map_add, map_one, pow_succ, map_natCast, Q]
    ring
  have Z x : F (Q * x) = 0 := by
    change (_ %ₘ Q).coeff 0 = 0
    simp [self_mul_modByMonic (show Q.Monic by dsimp [Q]; monicity!)]
  have h := (congrArg F E).trans (Z _)
  simp only [map_add, map_sub, map_nsmul] at h
  have f n : F (p n) = a n := rfl
  simp only [nsmul_eq_mul, f] at h
  push_cast at h ⊢
  linear_combination h
