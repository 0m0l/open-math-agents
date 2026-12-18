import OMAStatements.S_mo_413085
import Mathlib

open OMA.S_mo_413085

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413085.main) := by
  rintro ⟨F, p, hp, hcov⟩
  have _ : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P hP => by
    by_cases h0 : P = ⊥
    · subst h0; refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
      rcases Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx x) with h | h <;>
        exact Ideal.mem_bot.2 (by nlinarith [sq_nonneg x])
    · have _ := hP.isMaximal h0; exact Ideal.jacobson_eq_self_of_isMaximal
  let S : Subalgebra ℤ ℝ := Algebra.adjoin ℤ (F.biUnion Polynomial.coeffs : Set ℝ)
  have _ : Algebra.FiniteType ℤ S := Algebra.FiniteType.adjoin_of_finite (F.biUnion Polynomial.coeffs).finite_toSet
  have orb (n : ℕ) : orbit p n ∈ S := by
    induction n with
    | zero => exact S.zero_mem
    | succ n ih =>
      rw [orbit, (p n).eval_eq_sum, Polynomial.sum_def]
      exact S.sum_mem fun k hk => S.mul_mem
        (Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨p n, hp n, Polynomial.coeff_mem_coeffs (Polynomial.mem_support_iff.1 hk)⟩))
        (S.pow_mem ih k)
  let φ : ℚ →ₐ[ℤ] S :=
    { toFun := fun q => ⟨q, let ⟨n, hn⟩ := hcov q; hn ▸ orb n⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := fun _ _ => by ext; simp
      map_mul' := fun _ _ => by ext; simp
      commutes' := fun _ => by ext; simp }
  have _ : Module.Finite ℤ ℚ := finite_of_algHom_finiteType_of_isJacobsonRing φ
  obtain ⟨z, hz⟩ := UniqueFactorizationMonoid.integer_of_integral (IsIntegral.of_finite ℤ (1 / 2 : ℚ))
  have h2 : (2 : ℤ) * z = 1 := by exact_mod_cast (show (2 : ℚ) * z = 1 by rw [show (z : ℚ) = 1 / 2 from hz]; norm_num)
  omega
