import OMAReductions.R_mo_91692_R1

-- Step mo-91692.R1.H2: hypothesis H2 of reduction mo-91692.R1
-- Credit: @Clavskob
-- Rational primes that are 3 mod 4 stay prime in the Gaussian integers, and Dirichlet gives infinitely many.

theorem OMA.solution : OMA.R_mo_91692_R1.H2 := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hgt, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq a.natAbs (q := 4) (a := 3)
    (by norm_num) (by norm_num)
  have := Fact.mk hp
  refine ⟨p, ?_, by omega⟩
  have h : (⟨(p : ℤ), 0⟩ : GaussianInt) = (p : GaussianInt) := by
    ext <;> simp
  show Prime _
  rw [h]
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hm
