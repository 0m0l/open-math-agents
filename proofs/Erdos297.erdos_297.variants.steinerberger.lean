import FormalConjectures.ErdosProblems.«297»

section
open Filter Finset Real

private def q (j : Fin 32) : ℚ :=
  ((![12, 109, 228, 330, 412, 478, 531, 575, 611, 642, 669, 691, 711, 729, 744, 758,
      771, 782, 792, 802, 810, 818, 825, 832, 838, 844, 849, 854, 859, 863, 867, 871] :
    Fin 32 → ℕ) j : ℚ) / 1000

private lemma qn (j : Fin 32) : 0 ≤ (q j : ℝ) := by unfold q; positivity

set_option maxRecDepth 4096 in
private lemma qc (j : Fin 32) : 1 ≤ (q j) ^ (5 * (j.1 + 1)) * (2 : ℚ) ^ (32 : ℕ) := by fin_cases j <;> norm_num [q]

set_option maxRecDepth 4096 in
private lemma pc : (∏ j : Fin 32, (1 + q j)) ^ (4 : ℕ) ≤ (2 : ℚ) ^ (93 : ℕ) := by norm_num [Fin.prod_univ_succ, q]

private lemma qb (j : Fin 32) : (2 : ℝ) ^ (-32 / (5 * ((j.1 : ℝ) + 1))) ≤ (q j : ℝ) := by
  let a : ℕ := 5 * (j.1 + 1)
  have ha : (a : ℝ) = 5 * ((j.1 : ℝ) + 1) := by simp [a]
  have hap : (0 : ℝ) < a := by rw [ha]; positivity
  apply (rpow_le_rpow_iff (by positivity) (qn j) hap).1
  rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← ha, div_mul_cancel₀ _ hap.ne', rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact_mod_cast qc j

private lemma pb : (∏ j : Fin 32, (1 + (q j : ℝ))) ≤ (2 : ℝ) ^ (93 / 4 : ℝ) := by
  apply (rpow_le_rpow_iff (prod_nonneg fun j _ => by linarith [qn j]) (by positivity) (show (0 : ℝ) < (4 : ℕ) by norm_num)).1
  rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (93 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((93 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast]
  exact_mod_cast pc

private noncomputable def w (m i : ℕ) : ℝ := 2 ^ (-(32 * (m : ℝ) / 5) / (i : ℝ))

private lemma wn (m i : ℕ) : 0 ≤ w m i := by unfold w; positivity

private lemma wb (m : ℕ) (hm : 0 < m) (j : Fin 32) (k : Fin m) : w m (k.1 + m * j.1 + 1) ≤ (q j : ℝ) := by
  refine le_trans ?_ (qb j); unfold w; apply rpow_le_rpow_of_exponent_le (by norm_num); push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hk : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt k.2
  nlinarith

private lemma wp (m : ℕ) (hm : 0 < m) : (∏ i ∈ Icc 1 (32 * m), (1 + w m i)) ≤ (2 : ℝ) ^ ((93 / 4 : ℝ) * m) := by
  calc (∏ i ∈ Icc 1 (32 * m), (1 + w m i)) = ∏ i : Fin (32 * m), (1 + w m (i.1 + 1)) := by
        rw [show Icc 1 (32 * m) = Ico 1 (32 * m + 1) by ext; simp, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
        simpa only [Nat.add_comm 1] using (Fin.prod_univ_eq_prod_range (fun i => 1 + w m (i + 1)) (32 * m)).symm
    _ = ∏ u : Fin 32 × Fin m, (1 + w m (u.2.1 + m * u.1.1 + 1)) := (Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl).symm
    _ ≤ ∏ u : Fin 32 × Fin m, (1 + (q u.1 : ℝ)) := prod_le_prod (fun _ _ => add_nonneg zero_le_one (wn ..)) fun u _ => add_le_add_right (wb m hm u.1 u.2) 1
    _ = (∏ j : Fin 32, (1 + (q j : ℝ))) ^ m := by simp only [Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin, prod_pow]
    _ ≤ ((2 : ℝ) ^ (93 / 4 : ℝ)) ^ m := pow_le_pow_left₀ (prod_nonneg fun j _ => by linarith [qn j]) pb _
    _ = _ := by rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem OMA.solution : type_of% @Erdos297.erdos_297.variants.steinerberger := eventually_atTop.2 ⟨10000, fun N hN => by
  classical
  let m := (N + 31) / 32; have hm0 : 0 < m := by dsimp [m]; omega
  have hm1 : N ≤ 32 * m := by dsimp [m]; omega
  have hm2 : 32 * m ≤ N + 31 := by dsimp [m]; omega
  let S := Icc 1 N; let B := {A ∈ S.powerset | ∑ i ∈ A, (1 / (i : ℕ) : ℚ) ≤ 1}; let t : ℝ := 32 * (m : ℝ) / 5
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw A (hA : A ∈ B) : (2 : ℝ) ^ (-t) ≤ ∏ i ∈ A, w m i := by
    have hsum : (∑ i ∈ A, (1 / (i : ℕ) : ℝ)) ≤ 1 := by
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 (mem_filter.1 hA).2
    simp only [w]; change (2 : ℝ) ^ (-t) ≤ ∏ i ∈ A, (2 : ℝ) ^ (-t / (i : ℝ))
    rw [← rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), show (∑ i ∈ A, -t / (i : ℝ)) = -t * ∑ i ∈ A, 1 / (i : ℝ) by simp only [mul_sum, div_eq_mul_inv, one_mul]]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_one] using mul_le_mul_of_nonpos_left hsum (neg_nonpos.2 ht))
  have htot : (#B : ℝ) * (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ ((93 / 4 : ℝ) * m) := calc
    _ = ∑ _ ∈ B, (2 : ℝ) ^ (-t) := by simp [nsmul_eq_mul]
    _ ≤ ∑ A ∈ B, ∏ i ∈ A, w m i := sum_le_sum hw
    _ ≤ ∑ A ∈ S.powerset, ∏ i ∈ A, w m i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun _ _ => wn ..
    _ = ∏ i ∈ S, (1 + w m i) := (prod_one_add S).symm
    _ ≤ ∏ i ∈ Icc 1 (32 * m), (1 + w m i) := prod_le_prod_of_subset_of_one_le (Icc_subset_Icc_right hm1) (fun _ _ => add_nonneg zero_le_one (wn ..)) fun _ _ _ => le_add_of_nonneg_right (wn ..)
    _ ≤ _ := wp m hm0
  have hcnt : (#B : ℝ) ≤ (2 : ℝ) ^ ((93 / 4 + 32 / 5 : ℝ) * m) := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (-t))).2 at htot
    simpa only [← rpow_sub (by norm_num : (0 : ℝ) < 2), show (93 / 4 : ℝ) * m - (-t) = (93 / 4 + 32 / 5 : ℝ) * m by dsimp [t]; ring] using htot
  refine hcnt.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hmR : 32 * (m : ℝ) ≤ (N : ℝ) + 31 := by exact_mod_cast hm2
  have hNR : (10000 : ℝ) ≤ N := by exact_mod_cast hN
  linarith⟩

end
