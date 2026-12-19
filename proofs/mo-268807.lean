import OMAStatements.S_mo_268807
import Mathlib

/-!
For large k let Alice take all k-element subsets of {0, ..., k}; there are m = k + 1 of them.
If some set S of the family meets B in a single point, then B has at most two points inside
{0, ..., k}, because only one point of {0, ..., k} lies outside S, and every singleton lies in
that part of B. So Bob never gets more than 2 singletons, while c k m^(1/k) is at least c k,
which exceeds 2 for large k.
-/

open OMA.S_mo_268807 in
theorem OMA.solution : type_of% @OMA.S_mo_268807.main := by
  rintro ⟨c, hc, N, h⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / c)
  have hk : N ≤ max N (K + 1) := le_max_left _ _
  have hkK : K + 1 ≤ max N (K + 1) := le_max_right _ _
  generalize max N (K + 1) = k at hk hkK
  have hcard : ((Finset.range (k + 1)).powersetCard k).card = k + 1 := by
    rw [Finset.card_powersetCard, Finset.card_range, Nat.choose_succ_self_right]
  obtain ⟨B, hB⟩ := h (k + 1) k (by omega) hk (by omega)
    ((Finset.range (k + 1)).powersetCard k) hcard
    (fun S hS => (Finset.mem_powersetCard.mp hS).2)
  have hle2 : (singletons ((Finset.range (k + 1)).powersetCard k) B).card ≤ 2 := by
    by_cases hemp : singletons ((Finset.range (k + 1)).powersetCard k) B = ∅
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le 2
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub : singletons ((Finset.range (k + 1)).powersetCard k) B ⊆
          B ∩ Finset.range (k + 1) := by
        intro y hy
        unfold singletons at hy
        rw [Finset.mem_filter] at hy
        obtain ⟨hyB, T, hT, hTB⟩ := hy
        have hyT : y ∈ T ∩ B := by
          rw [hTB]
          exact Finset.mem_singleton_self y
        exact Finset.mem_inter.mpr
          ⟨hyB, (Finset.mem_powersetCard.mp hT).1 (Finset.mem_inter.mp hyT).1⟩
      unfold singletons at hx
      rw [Finset.mem_filter] at hx
      obtain ⟨_, S, hS, hSB⟩ := hx
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hsub2 : B ∩ Finset.range (k + 1) ⊆ (S ∩ B) ∪ (Finset.range (k + 1) \ S) := by
        intro y hy
        obtain ⟨hyB, hyR⟩ := Finset.mem_inter.mp hy
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyS, hyB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyR, hyS⟩)
      have hc1 : (S ∩ B).card = 1 := by
        rw [hSB]
        exact Finset.card_singleton x
      have hc2 : (Finset.range (k + 1) \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSsub, Finset.card_range, hScard]
        omega
      have hc3 := Finset.card_le_card hsub
      have hc4 := Finset.card_le_card hsub2
      have hc5 := Finset.card_union_le (S ∩ B) (Finset.range (k + 1) \ S)
      omega
  have hkR : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkK
  have h2 : 2 < (K : ℝ) * c := (div_lt_iff₀ hc).mp hK
  have hck : 2 < c * (k : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hkR hc.le]
  have hpw : 1 ≤ ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.succ_pos k)) (by positivity)
  have hcardR : ((singletons ((Finset.range (k + 1)).powersetCard k) B).card : ℝ) ≤ 2 := by
    exact_mod_cast hle2
  have hmul : c * (k : ℝ) ≤ c * (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    le_mul_of_one_le_right (mul_nonneg hc.le (Nat.cast_nonneg k)) hpw
  linarith
