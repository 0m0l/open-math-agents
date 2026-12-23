import OMAStatements.S_mo_364780

namespace OMA.R_mo_364780_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ C T0 : ℝ, 0 < C ∧ 1 ≤ T0 ∧
    ∀ a ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T0 ≤ t →
      ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (1 / ((k : ℝ) + 1))

def H2 : Prop :=
  ∀ m k : ℕ, ∃ C T0 : ℝ, 0 < C ∧ 1 ≤ T0 ∧
    ∀ a ∈ Set.Icc (1 / ((m : ℝ) + 2)) (1 / 2), ∀ t : ℝ, T0 ≤ t →
      ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (1 / ((k : ℝ) + 1))

section Helpers

private lemma norm_inv_cpow_half {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(1 : ℂ) / (a : ℂ) ^ (1 / 2 + (t : ℂ) * Complex.I)‖ = 1 / Real.sqrt a := by
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos ha]
  have hre : (1 / 2 + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  rw [hre, ← Real.sqrt_eq_rpow]

private lemma shift_bound {η a : ℝ} (hη : 0 < η) (ha : η ≤ a) (t : ℝ) :
    ‖(1 : ℂ) / (a : ℂ) ^ (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 1 / Real.sqrt η := by
  rw [norm_inv_cpow_half (lt_of_lt_of_le hη ha) t]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hη) (Real.sqrt_le_sqrt ha)

private lemma rpow_mono_exp {t e1 e2 : ℝ} (ht : 1 ≤ t) (h12 : e1 ≤ e2) :
    t ^ e1 ≤ t ^ e2 :=
  Real.rpow_le_rpow_of_exponent_le ht h12

private lemma one_le_rpow_nonneg {t e : ℝ} (ht : 1 ≤ t) (he : 0 ≤ e) :
    1 ≤ t ^ e :=
  Real.one_le_rpow ht he

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_364780.main := by
  intro h1 h2
  change ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
    ∃ C T0 : ℝ, 0 < C ∧ 1 ≤ T0 ∧
      ∀ a ∈ Set.Icc η 1, ∀ t : ℝ, T0 ≤ t →
        ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) -
          1 / (a : ℂ) ^ (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ C * t ^ ε
  intro η hη ε hε
  by_cases hgt1 : 1 < η
  · exact ⟨1, 1, by norm_num, le_rfl, fun a ha => by linarith [ha.1, ha.2]⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  have hm2 : 1 / ((m : ℝ) + 2) ≤ η := by
    have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨C1, T1, hC1, hT1, hB1⟩ := h1 k
  obtain ⟨C2, T2, hC2, hT2, hB2⟩ := h2 m k
  refine ⟨max C1 C2 + 1 / Real.sqrt η, max T1 T2, by positivity,
    le_trans hT1 (le_max_left _ _), fun a ha t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_trans hT1 (le_max_left _ _)) ht
  have h1t : 1 ≤ t ^ ε := one_le_rpow_nonneg ht1 hε.le
  have hexp : t ^ (1 / ((k : ℝ) + 1)) ≤ t ^ ε := rpow_mono_exp ht1 hk.le
  have hhz : ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
      max C1 C2 * t ^ (1 / ((k : ℝ) + 1)) := by
    rcases le_or_gt (1 / 2 : ℝ) a with hhalf | hhalf
    · have hb := hB1 a ⟨hhalf, ha.2⟩ t (le_trans (le_max_left _ _) ht)
      have hmul : C1 * t ^ (1 / ((k : ℝ) + 1)) ≤ max C1 C2 * t ^ (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      exact le_trans hb hmul
    · have hb := hB2 a ⟨le_trans hm2 ha.1, hhalf.le⟩ t (le_trans (le_max_right _ _) ht)
      have hmul : C2 * t ^ (1 / ((k : ℝ) + 1)) ≤ max C1 C2 * t ^ (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact le_trans hb hmul
  have hshift : ‖(1 : ℂ) / (a : ℂ) ^ (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 1 / Real.sqrt η :=
    shift_bound hη ha.1 t
  have htri := norm_sub_le
    (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I))
    ((1 : ℂ) / (a : ℂ) ^ (1 / 2 + (t : ℂ) * Complex.I))
  have hm_pos : 0 ≤ max C1 C2 := le_trans hC1.le (le_max_left _ _)
  have hs_pos : 0 ≤ 1 / Real.sqrt η := by positivity
  nlinarith

end OMA.R_mo_364780_R1
