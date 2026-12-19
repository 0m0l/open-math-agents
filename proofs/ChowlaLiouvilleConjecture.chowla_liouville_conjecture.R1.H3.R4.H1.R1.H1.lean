import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H1.R1.H1`

Proves the quadratic-scale Cesàro criterion: if `|f n| ≤ 1` for all `n` and the Cesàro averages of
`f` converge to `0` along `N = m ^ 2`, then they converge to `0` along all `N → ∞`. For any large
`N`, setting `m = Nat.sqrt N` gives `m ^ 2 ≤ N < (m + 1) ^ 2`, so the remainder block
`(m ^ 2, N]` has at most `2 * m` terms, contributing at most `2 * m / N ≤ 2 / m → 0`.
-/

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1.H1 := by
  intro f hf hsq
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hsq (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (6 / ε)
  refine ⟨(max (max M₁ M₂) 1) ^ 2, fun N hN => ?_⟩
  set M : ℕ := max (max M₁ M₂) 1
  set m : ℕ := Nat.sqrt N
  have hM_ge_M₁ : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_ge_M₂ : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_ge_1 : 1 ≤ M := le_max_right _ _
  have hm_ge_M : M ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ M := by omega
    have hltN : N < (m + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have hpow : (m + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hm_ge_M₁ : M₁ ≤ m := le_trans hM_ge_M₁ hm_ge_M
  have hm_ge_M₂ : M₂ ≤ m := le_trans hM_ge_M₂ hm_ge_M
  have hm_ge_1 : 1 ≤ m := le_trans hM_ge_1 hm_ge_M
  have hsq_le : m ^ 2 ≤ N := Nat.sqrt_le' N
  have hlt_succ : N < (m + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by
    have : 0 < m ^ 2 := by nlinarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by nlinarith
    exact_mod_cast this
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (m ^ 2) ∪ Finset.Icc (m ^ 2 + 1) N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (m ^ 2)) (Finset.Icc (m ^ 2 + 1) N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hsum_split : ∑ n ∈ Finset.Icc 1 N, f n =
      (∑ n ∈ Finset.Icc 1 (m ^ 2), f n) + (∑ n ∈ Finset.Icc (m ^ 2 + 1) N, f n) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hmain_div : |(∑ n ∈ Finset.Icc 1 (m ^ 2), f n) / ((m ^ 2 : ℕ) : ℝ)| < ε / 2 := by
    have h := hM₁ m hm_ge_M₁
    rwa [Real.dist_eq, sub_zero] at h
  have hmain_abs : |∑ n ∈ Finset.Icc 1 (m ^ 2), f n| < (ε / 2) * ((m ^ 2 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos hm2_pos, div_lt_iff₀ hm2_pos] at hmain_div
    exact hmain_div
  have htail_abs : |∑ n ∈ Finset.Icc (m ^ 2 + 1) N, f n| ≤ 2 * (m : ℝ) := by
    calc |∑ n ∈ Finset.Icc (m ^ 2 + 1) N, f n|
        ≤ ∑ n ∈ Finset.Icc (m ^ 2 + 1) N, |f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc (m ^ 2 + 1) N, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hf n)
      _ = ((Finset.Icc (m ^ 2 + 1) N).card : ℝ) := by simp
      _ ≤ 2 * (m : ℝ) := by
        rw [Nat.card_Icc]
        have hlt : N ≤ m ^ 2 + 2 * m := by nlinarith
        have hnat : N + 1 - (m ^ 2 + 1) ≤ 2 * m := by omega
        exact_mod_cast hnat
  have hm_gt : 6 / ε < (m : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast hm_ge_M₂)
  have h6_lt : 6 < ε * (m : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have hm_real_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_1
  have hm2_le_N : ((m ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq_le
  have htail_lt : 2 * (m : ℝ) < (ε / 2) * (N : ℝ) := by
    have h1 : 2 * (m : ℝ) < (ε / 2) * (m : ℝ) ^ 2 := by nlinarith
    have h2 : (m : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
      linarith
    nlinarith
  have hmain_lt : |∑ n ∈ Finset.Icc 1 (m ^ 2), f n| < (ε / 2) * (N : ℝ) := by
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos, hsum_split]
  calc |(∑ n ∈ Finset.Icc 1 (m ^ 2), f n) + (∑ n ∈ Finset.Icc (m ^ 2 + 1) N, f n)|
      ≤ |∑ n ∈ Finset.Icc 1 (m ^ 2), f n| + |∑ n ∈ Finset.Icc (m ^ 2 + 1) N, f n| :=
        abs_add_le _ _
    _ < (ε / 2) * (N : ℝ) + (ε / 2) * (N : ℝ) := by linarith
    _ = ε * (N : ℝ) := by ring
