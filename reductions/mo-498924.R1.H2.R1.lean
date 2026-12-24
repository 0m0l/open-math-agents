import OMAReductions.R_mo_498924_R1

namespace OMA.R_mo_498924_R1_H2_R1

/-- Square non-cube denominator slice (`y = w ^ 2`, not a cube). -/
def H1 : Prop :=
  ∃ η : ℝ, η < 4 ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℤ, 0 < y → (∃ w : ℤ, 0 < w ∧ y = w ^ 2) →
        (¬ ∃ z : ℤ, 0 < z ∧ y = z ^ 3) →
        c / Real.rpow (y : ℝ) (η + ε) ≤
          |2 * Real.sqrt 2 - (x : ℝ) ^ 3 / (y : ℝ) ^ 2|

/-- Non-square, non-cube denominator slice. -/
def H2 : Prop :=
  ∃ η : ℝ, η < 4 ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℤ, 0 < y → (¬ ∃ w : ℤ, 0 < w ∧ y = w ^ 2) →
        (¬ ∃ z : ℤ, 0 < z ∧ y = z ^ 3) →
        c / Real.rpow (y : ℝ) (η + ε) ≤
          |2 * Real.sqrt 2 - (x : ℝ) ^ 3 / (y : ℝ) ^ 2|

theorem main : H1 → H2 → OMA.R_mo_498924_R1.H2 := by
  intro h1 h2
  obtain ⟨η1, hη1, hb1⟩ := h1
  obtain ⟨η2, hη2, hb2⟩ := h2
  refine ⟨max η1 η2, max_lt hη1 hη2, ?_⟩
  intro ε hε
  obtain ⟨c1, hc1, hf1⟩ := hb1 ε hε
  obtain ⟨c2, hc2, hf2⟩ := hb2 ε hε
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro x y hy hnc
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  have hyp : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hc_nn : 0 ≤ min c1 c2 := le_min hc1.le hc2.le
  by_cases hsq : ∃ w : ℤ, 0 < w ∧ y = w ^ 2
  · have hle : min c1 c2 / Real.rpow (y : ℝ) (max η1 η2 + ε) ≤
        c1 / Real.rpow (y : ℝ) (η1 + ε) :=
      calc min c1 c2 / Real.rpow (y : ℝ) (max η1 η2 + ε)
          ≤ min c1 c2 / Real.rpow (y : ℝ) (η1 + ε) :=
            div_le_div_of_nonneg_left hc_nn (Real.rpow_pos_of_pos hyp _)
              (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [le_max_left η1 η2]))
        _ ≤ c1 / Real.rpow (y : ℝ) (η1 + ε) :=
            div_le_div_of_nonneg_right (min_le_left c1 c2) (Real.rpow_nonneg hyp.le _)
    exact hle.trans (hf1 x y hy hsq hnc)
  · have hle : min c1 c2 / Real.rpow (y : ℝ) (max η1 η2 + ε) ≤
        c2 / Real.rpow (y : ℝ) (η2 + ε) :=
      calc min c1 c2 / Real.rpow (y : ℝ) (max η1 η2 + ε)
          ≤ min c1 c2 / Real.rpow (y : ℝ) (η2 + ε) :=
            div_le_div_of_nonneg_left hc_nn (Real.rpow_pos_of_pos hyp _)
              (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [le_max_right η1 η2]))
        _ ≤ c2 / Real.rpow (y : ℝ) (η2 + ε) :=
            div_le_div_of_nonneg_right (min_le_right c1 c2) (Real.rpow_nonneg hyp.le _)
    exact hle.trans (hf2 x y hy hsq hnc)

end OMA.R_mo_498924_R1_H2_R1
