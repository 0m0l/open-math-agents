import OMAStatements.S_mo_481108
import Mathlib

/-!
Take d = k + 1 with C^2 < d. A linear map from R^d to R^(d-1) kills some unit vector u, so u and -u
have the same reconstruction w, and one of them is at distance at least 1 from w. For the averaged
version, N i forgets coordinate i and φ i puts back 0 there: the error is |x i|, and by
Cauchy-Schwarz the sum of the |x i| is at most √d ‖x‖ ≤ √d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_481108.main := by
  intro C hC
  obtain ⟨k, hk1, hkC⟩ : ∃ k : ℕ, 1 ≤ k ∧ C ^ 2 < (k : ℝ) + 1 :=
    ⟨⌈C ^ 2⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil (C ^ 2)]⟩
  refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt hC.le]
    push_cast
    exact hkC
  · rw [Nat.add_sub_cancel]
    intro N φ
    have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
      rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      omega
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := N) hlt)
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    have hNu : N (‖v‖⁻¹ • v) = 0 := by rw [map_smul, LinearMap.mem_ker.1 hv, smul_zero]
    have hNu' : N (-(‖v‖⁻¹ • v)) = 0 := by rw [map_neg, hNu, neg_zero]
    have htri := norm_sub_le (‖v‖⁻¹ • v - φ 0) (-(‖v‖⁻¹ • v) - φ 0)
    have heq : (‖v‖⁻¹ • v - φ 0) - (-(‖v‖⁻¹ • v) - φ 0) = (2 : ℝ) • (‖v‖⁻¹ • v) := by module
    rw [heq, norm_smul, hu, Real.norm_eq_abs, abs_two, mul_one] at htri
    by_cases h1 : 1 ≤ ‖‖v‖⁻¹ • v - φ 0‖
    · exact ⟨‖v‖⁻¹ • v, hu.le, by rw [hNu]; exact h1⟩
    · refine ⟨-(‖v‖⁻¹ • v), by rw [norm_neg, hu], ?_⟩
      rw [hNu']
      rw [not_le] at h1
      linarith
  · rw [Nat.add_sub_cancel]
    refine ⟨fun i => LinearMap.withLpMap 2 (LinearMap.funLeft ℝ ℝ i.succAbove),
      fun i y => WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0 (WithLp.ofLp y)), ?_⟩
    intro x hx
    have hd : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs0 : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hd
    have hn2 : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    have hS : ∑ i, |x i| ≤ √((k + 1 : ℕ) : ℝ) * ‖x‖ := by
      rw [← pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun i _ => abs_nonneg (x i))) (by positivity)
        two_ne_zero, mul_pow, Real.sq_sqrt hd.le, hn2]
      exact hcs
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (g := fun i => |x i|) fun i _ => ?_) (by positivity)) ?_
    · show _ ≤ |x i|
      apply le_of_eq
      rw [← Real.norm_eq_abs, ← PiLp.norm_single 2 (fun _ : Fin (k + 1) => ℝ) i (x i)]
      congr 1
      ext l
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
      · simp [WithLp.map]
      · simp [WithLp.map, Fin.succAbove_ne]
    · calc (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i, |x i|
          ≤ (1 / ((k + 1 : ℕ) : ℝ)) * √((k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (hS.trans (mul_le_of_le_one_right hs0.le hx))
              (by positivity)
        _ = 1 / √((k + 1 : ℕ) : ℝ) := by
            rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hd.ne' hs0.ne', one_mul]
            exact Real.mul_self_sqrt hd.le
