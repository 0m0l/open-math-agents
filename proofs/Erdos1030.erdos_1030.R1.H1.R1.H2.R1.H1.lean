import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1

/-!
Integer precision implies the real off-diagonal Ramsey ratio inequality.
The exact reduction is by @Oceanswave, PR138861. Positivity uses
le_classicalRamsey_diag from the ancestor reduction by @Saschadss.
Source context: https://www.erdosproblems.com/1030.
Only this conversion is proved; the asymptotic Ramsey claim remains an input.
-/

namespace RamseyRatioPrecision

lemma ratio_le (a b c d q δ : ℝ) (hb : 0 < b) (hd : 0 < d)
    (hq : 0 < q) (hδ : 1 ≤ δ * q)
    (h : q * (a * b) ≤ q * (c * d) + d * b) :
    a / d ≤ c / b + δ := by
  have hcross : a * b ≤ c * d + δ * d * b := by
    apply le_of_mul_le_mul_left (a := q) ?_ hq
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (mul_nonneg hd.le hb.le)]
  calc
    a / d ≤ (c + δ * b) / b :=
      (div_le_div_iff₀ hd hb).mpr (by nlinarith [hcross])
    _ = c / b + δ := by rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hb)]

end RamseyRatioPrecision

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (1 / δ))
  have hq1R : (1 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hq1 : 1 ≤ q := by exact_mod_cast hq1R.le
  have hqpos : (0 : ℝ) < q := lt_trans zero_lt_one hq1R
  have hprecision : 1 ≤ δ * (q : ℝ) := by
    have := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hq)
    nlinarith
  obtain ⟨K, hK⟩ := h q hq1
  refine ⟨max K 1, ?_⟩
  intro k m hk hkm
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hm1 : 1 ≤ m := hk1.trans hkm
  have hkpos : (0 : ℝ) < SimpleGraph.classicalRamsey k k := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < k)
      (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hk1)
  have hmpos : (0 : ℝ) < SimpleGraph.classicalRamsey m m := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < m)
      (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hm1)
  apply RamseyRatioPrecision.ratio_le _ _ _ _ _ _ hkpos hmpos hqpos hprecision
  exact_mod_cast hK k m (le_trans (le_max_left _ _) hk) hkm
