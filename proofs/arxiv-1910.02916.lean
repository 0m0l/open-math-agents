import OMAStatements.S_arxiv_1910_02916
import Mathlib

open OMA.S_arxiv_1910_02916

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hsq9 : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have hsq9_gt : 3 < Real.sqrt (9 + 3 * δ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have h1_feas : δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 := by
    unfold gain
    have : 6 * ((Real.sqrt (9 + 3 * δ) - 3) / 3) + 3 * ((Real.sqrt (9 + 3 * δ) - 3) / 3) ^ 2 +
        4 * 0 ^ 3 + 3 * 0 ^ 4 + 0 ^ 6 = (Real.sqrt (9 + 3 * δ) ^ 2 - 9) / 3 := by ring
    rw [this, hsq9]
    linarith
  have h1_vol : vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
    unfold vol; ring
  have h2_pow6 : (δ ^ ((1 : ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  have h2_pow3 : (δ ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]
    norm_num
  have h2_feas : δ ≤ gain 0 0 (δ ^ ((1 : ℝ) / 6)) := by
    unfold gain
    rw [h2_pow6]
    norm_num
  have h2_vol : vol 0 0 (δ ^ ((1 : ℝ) / 6)) = Real.sqrt δ := by
    unfold vol
    rw [h2_pow3]
    ring
  have hmem1 : Real.sqrt (9 + 3 * δ) - 3 ∈ feasibleVols δ :=
    ⟨(Real.sqrt (9 + 3 * δ) - 3) / 3, 0, 0, by linarith, le_rfl, le_rfl, h1_feas, h1_vol.symm⟩
  have hmem2 : Real.sqrt δ ∈ feasibleVols δ :=
    ⟨0, 0, δ ^ ((1 : ℝ) / 6), le_rfl, le_rfl, Real.rpow_nonneg hδ.le _, h2_feas, h2_vol.symm⟩
  have hlb : ∀ v ∈ feasibleVols δ, min (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) ≤ v := by
    rintro v ⟨c1, c2, c3, hc1, hc2, hc3, hgain, rfl⟩
    set x : ℝ := 3 * c1
    set y : ℝ := 3 * c2 ^ 2
    set z : ℝ := c3 ^ 3
    have hx : 0 ≤ x := by positivity
    have hy : 0 ≤ y := by positivity
    have hz : 0 ≤ z := by positivity
    set V : ℝ := vol c1 c2 c3
    have hV_eq : V = x + y + z := rfl
    have hgain_eq : gain c1 c2 c3 = 2 * x + x ^ 2 / 3 + 4 * c2 ^ 3 + y ^ 2 / 3 + z ^ 2 := by
      unfold gain; dsimp [x, y, z]; ring
    by_cases hV3 : V ≤ 3
    · have hc2_le1 : c2 ≤ 1 := by
        have hy3 : 3 * c2 ^ 2 ≤ 3 := by linarith
        nlinarith
      have h4c2 : 4 * c2 ^ 3 ≤ 2 * y := by
        dsimp [y]; nlinarith [sq_nonneg c2]
      have hz3 : z ≤ 3 := by linarith
      have hz_bound : z ^ 2 ≤ 2 * z + z ^ 2 / 3 := by nlinarith
      have hbound : gain c1 c2 c3 ≤ 2 * V + V ^ 2 / 3 := by
        rw [hgain_eq, hV_eq]
        have hcross : 0 ≤ 2 * x * y + 2 * x * z + 2 * y * z := by positivity
        linarith [show 2 * (x + y + z) + (x + y + z) ^ 2 / 3 =
          2 * x + x ^ 2 / 3 + 2 * y + y ^ 2 / 3 + (2 * z + z ^ 2 / 3) +
            (2 * x * y + 2 * x * z + 2 * y * z) / 3 by ring]
      have hsq : Real.sqrt (9 + 3 * δ) ≤ V + 3 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, ?_⟩
        nlinarith
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at hV3
      have hV_ge_3c2 : 3 * c2 ≤ V := by
        by_cases hc21 : c2 ≤ 1
        · linarith
        · have : 3 * c2 ≤ 3 * c2 ^ 2 := by nlinarith
          linarith
      have h2x : 2 * x ≤ 2 / 3 * x * V := by nlinarith
      have h4c2 : 4 * c2 ^ 3 ≤ 2 / 3 * y * V := by
        have h1 : 6 * c2 ^ 3 ≤ 2 * c2 ^ 2 * V := by nlinarith [sq_nonneg c2]
        have h2 : 2 / 3 * y * V = 2 * c2 ^ 2 * V := by dsimp [y]; ring
        have h3 : 0 ≤ c2 ^ 3 := by positivity
        linarith
      have hbound : gain c1 c2 c3 ≤ V ^ 2 := by
        rw [hgain_eq, hV_eq]
        have hxy : 2 * x + 4 * c2 ^ 3 ≤ 2 / 3 * (x + y) * (x + y + z) := by
          rw [← hV_eq]; linarith
        have hrem : 0 ≤ 2 / 3 * x * y + 4 / 3 * x * z + 4 / 3 * y * z := by positivity
        linarith [show (x + y + z) ^ 2 - (x ^ 2 / 3 + y ^ 2 / 3 + z ^ 2) =
          2 / 3 * (x + y) * (x + y + z) + (2 / 3 * x * y + 4 / 3 * x * z + 4 / 3 * y * z) by ring]
      have hsq : Real.sqrt δ ≤ V := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, by nlinarith⟩
      exact le_trans (min_le_right _ _) hsq
  refine ⟨?_, ⟨h1_feas, h1_vol⟩, ⟨h2_feas, h2_vol⟩⟩
  have hne : (feasibleVols δ).Nonempty := ⟨_, hmem1⟩
  have hbdd : BddBelow (feasibleVols δ) := ⟨_, hlb⟩
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨csInf_le hbdd hmem1, csInf_le hbdd hmem2⟩
  · exact le_csInf hne hlb
