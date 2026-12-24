import OMAStatements.S_mo_379875

open Polynomial

namespace OMA_Helpers

lemma criterion (n : ℕ) (hn : 2 ≤ n) (t : ℂ) :
    ¬ Separable (X ^ n + C t * X + 1 : ℂ[X]) ↔
      (n - 1 : ℂ) ^ (n - 1) * t ^ n = (-(n : ℂ)) ^ n := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hp (z : ℂ) : z ^ (n - 1) * z = z ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have he (x : ℂ) :
      (((n : ℂ) - 1) * t * x) ^ n =
      ((n : ℂ) - 1) ^ (n - 1) * t ^ n * (((n : ℂ) - 1) * x ^ n) := by
    rw [mul_pow, mul_pow, ← hp ((n : ℂ) - 1)]
    ring
  unfold Separable
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  push Not
  simp only [map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, Algebra.algebraMap_self_apply,
    derivative_X_pow, derivative_mul, derivative_C, derivative_X, derivative_one,
    zero_mul, zero_add, mul_one, add_zero]
  constructor
  · rintro ⟨x, hf, hd⟩
    have hd' : (n : ℂ) * x ^ n + t * x = 0 := by
      rw [← hp x]
      linear_combination x * hd
    have hx : ((n : ℂ) - 1) * x ^ n = 1 := by linear_combination hd' - hf
    have ht : ((n : ℂ) - 1) * t * x = -(n : ℂ) := by
      linear_combination (n : ℂ) * hf - hd'
    simpa only [ht, hx, mul_one] using (he x).symm
  · intro h
    have ht : t ≠ 0 := by
      intro ht
      rw [ht, zero_pow (by omega : n ≠ 0), mul_zero] at h
      exact pow_ne_zero n (neg_ne_zero.mpr hn0) h.symm
    let x := -(n : ℂ) / (((n : ℂ) - 1) * t)
    have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn0) (mul_ne_zero ha ht)
    have hx : ((n : ℂ) - 1) * t * x = -(n : ℂ) :=
      mul_div_cancel₀ _ (mul_ne_zero ha ht)
    have hx' : ((n : ℂ) - 1) * x ^ n = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr hn0))
      simpa only [hx, h, mul_one] using (he x).symm
    refine ⟨x, ?_, ?_⟩
    · apply mul_left_cancel₀ ha
      linear_combination hx' + hx
    · apply mul_left_cancel₀ (mul_ne_zero ha hx0)
      rw [← hp x] at hx'
      linear_combination (n : ℂ) * hx' + hx

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_379875.main := by
  constructor
  · intro n hn
    refine ⟨OMA_Helpers.criterion n hn, ?_⟩
    classical
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    let a := (-(n : ℂ)) ^ n / ((n : ℂ) - 1) ^ (n - 1)
    have ha0 : a ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hn0)) (pow_ne_zero _ ha)
    refine ⟨nthRootsFinset n a, ?_, ?_⟩
    · change (X ^ n - C a).roots.toFinset.card = n
      rw [Multiset.toFinset_card_of_nodup (nodup_roots (separable_X_pow_sub_C a hn0 ha0)),
        ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
    · intro t
      rw [mem_nthRootsFinset (by omega : 0 < n), OMA_Helpers.criterion n hn]
      exact (eq_div_iff (pow_ne_zero _ ha)).trans (by rw [mul_comm])
  · intro R M _ _ _ ω h v x y
    have hv : ω y v + ω v y = 0 := by
      simpa only [map_add, LinearMap.add_apply, h, zero_add, add_zero, add_assoc] using h (v + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h]
    linear_combination ω x v * hv
