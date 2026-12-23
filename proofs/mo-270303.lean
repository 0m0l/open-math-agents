import OMAStatements.S_mo_270303

open OMA.S_mo_270303

namespace OMA.P_mo_270303
open Finset

lemma ratio_le (u v : ℂ) (t : ℝ) (K k : ℕ) (ht : 1 < t) (hK : ‖u‖ + t * ‖v‖ ≤ (t - 1) * K)
    (hk : K ≤ k) : ‖(u + k) / (v + k)‖ ≤ t := by
  rw [norm_div]
  rcases eq_or_ne (v + k) 0 with h | h
  · rw [h, norm_zero, div_zero]; linarith
  · have hpos : 0 < ‖v + k‖ := norm_pos_iff.mpr h
    rw [div_le_iff₀ hpos]
    have h1 : ‖u + (k : ℂ)‖ ≤ ‖u‖ + k := by
      have := norm_add_le u (k : ℂ); simpa using this
    have h2 : (k : ℝ) - ‖v‖ ≤ ‖v + (k : ℂ)‖ := by
      have := norm_sub_le (v + (k : ℂ)) v
      rw [add_sub_cancel_left, Complex.norm_natCast] at this; linarith
    have hk' : ((K : ℝ)) ≤ k := by exact_mod_cast hk
    nlinarith

lemma R_le (u v : ℂ) (t : ℝ) (K : ℕ) (ht : 1 < t) (hK : ‖u‖ + t * ‖v‖ ≤ (t - 1) * K) :
    ∀ k, ‖R u v k‖ ≤ C u v K * t ^ k := by
  have hC : ∀ j ≤ K, ‖R u v j‖ ≤ C u v K := by
    intro j hj
    unfold C
    exact single_le_sum (f := fun k => ‖R u v k‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (by omega))
  have hC0 : 0 ≤ C u v K := sum_nonneg (fun _ _ => norm_nonneg _)
  intro k
  induction k with
  | zero =>
    simpa using hC 0 (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : k + 1 ≤ K
    · calc ‖R u v (k+1)‖ ≤ C u v K := hC _ hk
        _ = C u v K * 1 := by ring
        _ ≤ C u v K * t ^ (k+1) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          exact one_le_pow₀ ht.le
    · show ‖R u v k * ((u + k) / (v + k))‖ ≤ _
      rw [norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (ratio_le u v t K k ht hK (by omega)) (norm_nonneg _)
        (mul_nonneg hC0 (pow_nonneg (by linarith) _))

end OMA.P_mo_270303

open OMA.P_mo_270303 in
theorem OMA.solution : type_of% @OMA.S_mo_270303.main := by
  intro d a b c x hc t K N ht q hq ha hb
  have hq0 : 0 ≤ q := mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  set M := C a 1 K * ∏ i, C (b i) (c i) K with hM
  have hRa := R_le a 1 t K ht (by simpa using ha)
  have hRb := fun i => R_le (b i) (c i) t K ht (hb i)
  have hM0 : 0 ≤ M := by
    apply mul_nonneg
    · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · exact Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hbound : ∀ m, ‖L a b c x m‖ ≤ M * q ^ m := by
    intro m
    unfold L
    calc ‖∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (Nat.multinomial Finset.univ k : ℂ) * R a 1 m * ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          ‖(Nat.multinomial Finset.univ k : ℂ) * R a 1 m * ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (M * t ^ m) * t ^ m * ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, ‖x i‖ ^ k i) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_piAntidiag] at hk
          rw [norm_mul, norm_mul, norm_prod]
          simp only [norm_mul, norm_pow, Complex.norm_natCast]
          have h1 : ∏ i, (‖R (b i) (c i) (k i)‖ * ‖x i‖ ^ k i)
              ≤ ∏ i, ((C (b i) (c i) K * t ^ k i) * ‖x i‖ ^ k i) := by
            apply Finset.prod_le_prod
            · intro i _; positivity
            · intro i _
              exact mul_le_mul_of_nonneg_right (hRb i (k i)) (by positivity)
          have h2 : ∏ i, ((C (b i) (c i) K * t ^ k i) * ‖x i‖ ^ k i)
              = (∏ i, C (b i) (c i) K) * t ^ m * ∏ i, ‖x i‖ ^ k i := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              hk.1]
          have hmn : (0:ℝ) ≤ (Nat.multinomial Finset.univ k : ℝ) := by positivity
          calc (Nat.multinomial Finset.univ k : ℝ) * ‖R a 1 m‖ *
                ∏ i, (‖R (b i) (c i) (k i)‖ * ‖x i‖ ^ k i)
              ≤ (Nat.multinomial Finset.univ k : ℝ) * (C a 1 K * t ^ m) *
                ∏ i, ((C (b i) (c i) K * t ^ k i) * ‖x i‖ ^ k i) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left (hRa m) hmn) h1
                  (Finset.prod_nonneg (fun _ _ => by positivity))
                exact mul_nonneg hmn (mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
                  (by positivity))
            _ = _ := by rw [h2, hM]; ring
      _ = (M * t ^ m) * t ^ m * (∑ i, ‖x i‖) ^ m := by
          rw [← Finset.mul_sum, Finset.sum_pow_eq_sum_piAntidiag]
      _ = M * q ^ m := by
          show _ = M * (t ^ 2 * ∑ i, ‖x i‖) ^ m
          rw [mul_pow, ← pow_mul]; ring
  have hgeo : Summable (fun m => M * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq).mul_left M
  have hsum : Summable (L a b c x) := Summable.of_norm_bounded hgeo hbound
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hgeoN : Summable (fun m => M * q ^ (m + N)) := by
    have := (summable_geometric_of_lt_one hq0 hq).mul_left (M * q ^ N)
    refine this.congr (fun m => by ring)
  calc ‖∑' m, L a b c x (m + N)‖ ≤ ∑' m, ‖L a b c x (m + N)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => hbound (m + N)) hgeoN)
    _ ≤ ∑' m, M * q ^ (m + N) :=
        Summable.tsum_le_tsum (fun m => hbound (m + N))
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound (m + N)) hgeoN) hgeoN
    _ = ∑' m, (M * q ^ N) * q ^ m := by congr 1; ext m; ring
    _ = (M * q ^ N) * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]
    _ = M * q ^ N / (1 - q) := by ring
