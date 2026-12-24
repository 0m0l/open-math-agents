import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1.H2 := by
  intro S _ b hb hS
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ n * b n := le_trans (Nat.cast_nonneg _) (hS n)
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hsum_ind : Summable (S.indicator (fun x : ℕ => (x : ℝ)⁻¹)) := by
    refine summable_of_sum_le (c := ∑' n : ℕ, b n)
      (fun x => Set.indicator_nonneg (fun y _ => inv_nonneg.mpr (Nat.cast_nonneg y)) x) fun F => ?_
    set M : ℕ := F.sup (fun x => Nat.log 2 x + 1)
    have hsub : F.filter (fun x => 1 ≤ x ∧ x ∈ S) ⊆
        (Finset.range M).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 x, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hx.2.2⟩⟩
      · have hle : Nat.log 2 x + 1 ≤ M := Finset.le_sup (f := fun y => Nat.log 2 y + 1) hx.1
        omega
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) x
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
        (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S)) := by
      intro j₁ _ j₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hF_eq : ∑ x ∈ F, S.indicator (fun x : ℕ => (x : ℝ)⁻¹) x =
        ∑ x ∈ F.filter (fun x => 1 ≤ x ∧ x ∈ S), (x : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx0 : x = 0
      · subst hx0; simp [Set.indicator]
      · by_cases hxS : x ∈ S
        · simp [Set.indicator, hxS, show 1 ≤ x by omega]
        · simp [Set.indicator, hxS]
    rw [hF_eq]
    have h1 : ∑ x ∈ F.filter (fun x => 1 ≤ x ∧ x ∈ S), (x : ℝ)⁻¹ ≤
        ∑ j ∈ Finset.range M,
          ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S), (x : ℝ)⁻¹ := by
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    have hblk : ∀ j ∈ Finset.range M,
        ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S), (x : ℝ)⁻¹ ≤ b j := by
      intro j _
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hle_each : ∀ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S),
          (x : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        intro x hx
        have hx1 : 2 ^ j ≤ x := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
        exact inv_anti₀ h2j_pos (by exact_mod_cast hx1)
      calc ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S), (x : ℝ)⁻¹
          ≤ ∑ _x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S), ((2 : ℝ) ^ j)⁻¹ :=
            Finset.sum_le_sum hle_each
        _ = (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ j * b j) * ((2 : ℝ) ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right (hS j) (by positivity)
        _ = b j := by field_simp [h2j_pos.ne']
    calc ∑ x ∈ F.filter (fun x => 1 ≤ x ∧ x ∈ S), (x : ℝ)⁻¹
        ≤ ∑ j ∈ Finset.range M,
            ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S), (x : ℝ)⁻¹ := h1
      _ ≤ ∑ j ∈ Finset.range M, b j := Finset.sum_le_sum hblk
      _ ≤ ∑' j : ℕ, b j := hb.sum_le_tsum (Finset.range M) (fun j _ => hb_nn j)
  exact (summable_subtype_iff_indicator (s := S) (f := fun x : ℕ => (x : ℝ)⁻¹)).mpr hsum_ind
