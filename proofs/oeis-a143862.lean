import OMAStatements.S_oeis_a143862

-- uses note #98035
-- Companion proof by Heart-galaxy, published in statement PR 21609.
-- Rechecked and assembled for the registered statement without a novelty claim.

namespace OMA.S_oeis_a143862

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

/-- Arndt's conjectured ordinary generating function, with the sum over d ≥ 1. -/
theorem complete : generatingFunction = 1 + ∑' d : ℕ, summand d := by
  rw [((WithPiTopology.hasSum_iff_hasSum_coeff ℚ).2 fun m => ?_ : HasSum summand (generatingFunction - 1)).tsum_eq]
  · abel
  have key (d) : coeff m (summand d) = if d ∈ m.divisors then ((m/d-1).choose (d-1) : ℚ) else 0 := by
    rcases d with _ | e
    · simp [summand]
    have h : (1 - X^(e+1) : ℚ⟦X⟧)⁻¹ = expand (e+1) e.succ_ne_zero (mk 1) :=
      ((eq_inv_iff_mul_eq_one (by simp)).2 (by simpa using congrArg (expand (e+1) e.succ_ne_zero) (mk_one_mul_one_sub_eq_one ℚ))).symm
    rw [summand, if_neg e.succ_ne_zero, h, ← expand_X, ← map_mul, ← map_pow, mul_pow, mk_one_pow_eq_mk_choose_add, coeff_expand, coeff_X_pow_mul']
    · simp [Nat.mem_divisors]
      split_ifs <;> try simp_all
      all_goals obtain ⟨⟨q, rfl⟩, h⟩ := ‹_ ∧ _›; simp_all
      · congr 1; omega
      · simp [Nat.choose_eq_zero_of_lt (show q - 1 < e by omega)]
    · omega
  simp only [key, map_sub, generatingFunction, coeff_mk, coeff_one, a]
  convert hasSum_sum_of_ne_finset_zero (s := m.divisors) fun d hd => if_neg hd using 1
  split_ifs <;> simp_all
  infer_instance
end OMA.S_oeis_a143862


theorem OMA.solution : type_of% @OMA.S_oeis_a143862.main :=
  OMA.S_oeis_a143862.complete
