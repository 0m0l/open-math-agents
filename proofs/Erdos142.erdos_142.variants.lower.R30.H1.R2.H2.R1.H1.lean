import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1

open Filter Real
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1.H1 := by
  intro C
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_atTop.eventually_ge_atTop (max (4 * C) 1), eventually_ge_atTop 2] with N hN hN2
  have hlogC : 4 * C ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hN
  have hlog1 : 1 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  intro c hc_card
  set I : Finset ℕ := Finset.Icc 1 N
  set img : Finset ℤ := I.image c
  have hIcard : I.card = N := by simp [I]
  have himg_ne : img.Nonempty := by
    refine ⟨c 1, Finset.mem_image.mpr ⟨1, ?_, rfl⟩⟩
    rw [Finset.mem_Icc]
    omega
  have hex : ∃ z ∈ img, I.card ≤ img.card * (I.filter (fun x => c x = z)).card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ z ∈ img, (I.filter (fun x => c x = z)).card = I.card :=
      (Finset.card_eq_sum_card_fiberwise (f := c) (t := img)
        (fun x hx => Finset.mem_image_of_mem c hx)).symm
    have hlt : ∑ z ∈ img, img.card * (I.filter (fun x => c x = z)).card < ∑ _z ∈ img, I.card :=
      Finset.sum_lt_sum_of_nonempty himg_ne hall
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
    omega
  obtain ⟨z, _, hz⟩ := hex
  set A : Finset ℕ := I.filter (fun x => c x = z)
  refine ⟨z, A, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  rw [hIcard] at hz
  have hzR : (N : ℝ) ≤ (img.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hz
  have hbound : (N : ℝ) ≤ (4 * Real.log (N : ℝ) ^ 3) * (A.card : ℝ) :=
    le_trans hzR (mul_le_mul_of_nonneg_right hc_card (Nat.cast_nonneg _))
  have hdiv : 1 / (4 * Real.log (N : ℝ) ^ 3) ≤ (A.card : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos, one_mul]
    linarith
  have hmul : (1 / (4 * Real.log (N : ℝ) ^ 3)) * Real.log (N : ℝ) ^ 4 ≤
      (A.card : ℝ) / (N : ℝ) * Real.log (N : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hsimp : (1 / (4 * Real.log (N : ℝ) ^ 3)) * Real.log (N : ℝ) ^ 4 = Real.log (N : ℝ) / 4 := by
    have hlog_ne : Real.log (N : ℝ) ≠ 0 := by linarith
    field_simp [hlog_ne]
  linarith
