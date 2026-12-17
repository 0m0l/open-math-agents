import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1.H2 := by
  intro A C hC
  have hC' : ∀ j : ℕ, (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card : ℝ) ≤
      C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 := by
    intro j
    rw [le_div_iff₀ (by positivity)]
    exact hC j _ (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
  have hsum_inv : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h
  refine summable_of_sum_le (c := max C 0 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2)
    (fun x => Set.indicator_nonneg (fun y _ => inv_nonneg.mpr (Nat.cast_nonneg y)) x) fun F => ?_
  set M : ℕ := F.sup (fun x => Nat.log 2 x + 1)
  have hsub : F.filter (fun x => 1 ≤ x ∧ x ∈ A) ⊆
      (Finset.range M).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 x, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hx.2.2⟩⟩
    · have hle : Nat.log 2 x + 1 ≤ M := Finset.le_sup (f := fun y => Nat.log 2 y + 1) hx.1
      omega
    · exact Nat.pow_log_le_self 2 (by omega)
    · exact Nat.lt_pow_succ_log_self (by norm_num) x
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)) := by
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
  have hF_eq : ∑ x ∈ F, A.indicator (fun x : ℕ => (x : ℝ)⁻¹) x =
      ∑ x ∈ F.filter (fun x => 1 ≤ x ∧ x ∈ A), (x : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx0 : x = 0
    · subst hx0; simp [Set.indicator]
    · by_cases hxA : x ∈ A
      · simp [Set.indicator, hxA, show 1 ≤ x by omega]
      · simp [Set.indicator, hxA]
  rw [hF_eq]
  have h1 : ∑ x ∈ F.filter (fun x => 1 ≤ x ∧ x ∈ A), (x : ℝ)⁻¹ ≤
      ∑ j ∈ Finset.range M,
        ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A), (x : ℝ)⁻¹ := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have hblk : ∀ j ∈ Finset.range M,
      ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A), (x : ℝ)⁻¹ ≤
        max C 0 * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j _
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hle_each : ∀ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A),
        (x : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
      intro x hx
      have hx1 : 2 ^ j ≤ x := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
      exact inv_anti₀ h2j_pos (by exact_mod_cast hx1)
    calc ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A), (x : ℝ)⁻¹
        ≤ ∑ _x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A), ((2 : ℝ) ^ j)⁻¹ :=
          Finset.sum_le_sum hle_each
      _ = (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ j)⁻¹ :=
          mul_le_mul_of_nonneg_right (hC' j) (by positivity)
      _ = C * (1 / ((j : ℝ) + 1) ^ 2) := by
          field_simp [h2j_pos.ne']
      _ ≤ max C 0 * (1 / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  calc ∑ x ∈ F.filter (fun x => 1 ≤ x ∧ x ∈ A), (x : ℝ)⁻¹
      ≤ ∑ j ∈ Finset.range M,
          ∑ x ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A), (x : ℝ)⁻¹ := h1
    _ ≤ ∑ j ∈ Finset.range M, max C 0 * (1 / ((j : ℝ) + 1) ^ 2) := Finset.sum_le_sum hblk
    _ = max C 0 * ∑ j ∈ Finset.range M, 1 / ((j : ℝ) + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ max C 0 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsum_inv.sum_le_tsum (Finset.range M) (fun _ _ => by positivity))
          (le_max_right C 0)
