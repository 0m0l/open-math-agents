import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R2_H2_R1

open Filter Erdos270 Finset

private lemma term_ratio (i k : ℕ) :
    (∏ j ∈ Icc (i + 2) (i + 1 + k), (j : ℝ))⁻¹ =
      ((i + 1).factorial : ℝ) / (i + 1 + k).factorial := by
  have h : (i + 1).factorial * (∏ j ∈ Icc (i + 2) (i + 1 + k), j) =
      (i + 1 + k).factorial := by
    rw [← prod_Ico_id_eq_factorial, ← prod_Ico_id_eq_factorial,
      show Icc (i + 2) (i + 1 + k) = Ico (i + 2) (i + 1 + k + 1) by
        ext j; simp only [mem_Icc, mem_Ico]; omega]
    exact prod_Ico_consecutive (fun x => x) (by omega) (by omega)
  rw [← h, Nat.cast_mul, Nat.cast_prod, ← div_div]
  <;> simp [Nat.factorial_ne_zero]

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R2_H2_R1.H1 := by
  intro f hm ht
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  let a (i : ℕ) : ℝ := (∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), (j : ℝ))⁻¹
  let b (i : ℕ) : ℝ := ((i + 1).factorial : ℝ) / (i + f n).factorial
  have ha (i : ℕ) : 0 < a i := by
    unfold a
    rw [term_ratio]
    positivity
  have step (i : ℕ) (hi : n ≤ i) : a i ≤ b i - b (i + 1) := by
    unfold a b
    rw [term_ratio]
    calc
      _ ≤ ((i + 1).factorial : ℝ) / (i + 1 + f n).factorial := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast Nat.factorial_le (Nat.add_le_add_left (hm (by omega)) _)
      _ ≤ _ := by
        rw [show i + 1 + f n = i + f n + 1 by omega, Nat.factorial_succ (i + f n),
          Nat.factorial_succ (i + 1)]
        push_cast
        have hf : (2 : ℝ) ≤ f n := by exact_mod_cast hn
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hf)
          (show (0 : ℝ) ≤ (i + 1).factorial by positivity)]
  have bound (m : ℕ) : ∑ i ∈ range m, a (i + n) ≤ b n := by
    calc
      _ ≤ ∑ i ∈ range m, (b (i + n) - b (i + 1 + n)) := by
        apply sum_le_sum
        intro i _
        rw [show i + 1 + n = i + n + 1 by omega]
        exact step _ (by omega)
      _ = b n - b (m + n) := by
        simpa using sum_range_sub' (fun i => b (i + n)) m
      _ ≤ _ := sub_le_self _ (by unfold b; positivity)
  have hs : Summable (fun i => a (i + n)) :=
    summable_of_sum_range_le (fun i => (ha _).le) bound
  have he : Summable a := (summable_nat_add_iff n).mp hs
  have eq : series f - ∑ i ∈ range n, a i = ∑' i, a (i + n) := by
    change (∑' i, a i) - _ = _
    rw [← he.sum_add_tsum_nat_add n, add_sub_cancel_left]
  change 0 < ((n + f n).factorial : ℝ) * (series f - ∑ i ∈ range n, a i) ∧
    ((n + f n).factorial : ℝ) * (series f - ∑ i ∈ range n, a i) ≤ (n + 1).factorial
  rw [eq]
  constructor
  · exact mul_pos (by positivity) (hs.tsum_pos (fun i => (ha _).le) 0 (ha _))
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall bound)
