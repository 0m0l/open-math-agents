import OMAStatements.S_mo_48705
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  have h25 : (2 : ZMod 7) = -5 := by decide
  have hcube : ∀ b : ZMod 7, b ^ 3 ≠ 5 := by decide
  have hsq : ∀ b : ZMod 7, b ^ 2 ≠ 5 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply h 0 2
  have e : (Polynomial.X ^ 6 + Polynomial.C (0 : ZMod 7) * Polynomial.X + Polynomial.C 2 :
      Polynomial (ZMod 7)) = Polynomial.X ^ (2 * 3) - Polynomial.C 5 := by
    rw [map_zero, zero_mul, add_zero, h25, map_neg, ← sub_eq_add_neg]
  rw [e]
  refine X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_three hcube) ?_
  intro E _ _ x hx
  have hint : IsIntegral (ZMod 7) x := by
    by_contra hni
    have := hx.symm.trans (dif_neg hni)
    have h3 := congr_arg Polynomial.natDegree this
    rw [Polynomial.natDegree_X_pow_sub_C] at h3
    simp at h3
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two ?_
  intro b hb
  apply hsq (Algebra.norm _ b)
  rw [← map_pow, hb, ← IntermediateField.adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  rw [IntermediateField.adjoin.powerBasis_gen hint, IntermediateField.minpoly_gen, hx,
    IntermediateField.adjoin.powerBasis_dim, hx,
    Polynomial.natDegree_X_pow_sub_C]
  simp
  ring
