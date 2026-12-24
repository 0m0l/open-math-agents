import OMAStatements.S_mo_319845
import Mathlib

/-!
Choose half the collar width at the maximal allowed length.
Complete a square on each circle and integrate twice to bound length squared by area.
-/

open OMA.S_mo_319845 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_319845.main := by
  intro B hB
  have hp : 0 < width B := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
  let w := width B / 2
  have hw : 0 < w := half_pos hp
  let M := B * Real.cosh w
  have hm : 0 < M := mul_pos hB (Real.cosh_pos _)
  refine ⟨M / w, div_pos hm hw, ?_⟩
  intro C P _ μ _ pants l len area hn hl ha hlen h
  obtain ⟨a,ha'⟩ := hn
  obtain ⟨hpos,hB'⟩ := hl a ha'
  have hw' : w < width (l a) := by
    refine (half_lt_self hp).trans_le (Real.arsinh_strictMono.monotone ?_)
    exact one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (by positivity))
      (Real.sinh_le_sinh.mpr (by linarith))
  refine ⟨a,ha',csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨ρ,hr,hi,harea⟩ := h a ha' w hw hw' p
  let L := len p a
  let E := fun t => ∫ z, (ρ t z)^2 * circ (l a) w t ∂μ
  have hb : ∀ᵐ t ∂μ, L^2 ≤ M * E t := by
    filter_upwards [hr] with t ht
    let c := circ (l a) w t
    have hc : 0 ≤ c := (mul_pos hpos (Real.cosh_pos _)).le
    have hc' : c ≤ M := by
      apply mul_le_mul hB' _ (Real.cosh_pos _).le hB.le
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hw.le t.property.1), abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le t.property.2
    obtain ⟨h₁,h₂,h₃⟩ := ht
    have hpt (z : I) : 2*L*(ρ t z*c) ≤ L^2 + M*((ρ t z)^2*c) := by
      nlinarith [sq_nonneg (L - ρ t z*c),
        mul_nonneg (sq_nonneg (ρ t z)) (mul_nonneg hc (sub_nonneg.mpr hc'))]
    have hj := integral_mono (h₁.const_mul (2*L))
      ((integrable_const (L^2)).add (h₂.const_mul M)) hpt
    simp only [Pi.add_apply] at hj
    rw [integral_const_mul, integral_add (integrable_const _) (h₂.const_mul M),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hj
    change 2*L*_ ≤ L^2 + M*E t at hj
    change L ≤ _ at h₃
    nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ L from hlen p a)]
  have hj := integral_mono_ae (integrable_const (L^2)) (hi.const_mul M) hb
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at hj
  rw [div_le_div_iff₀ (ha p) hw]
  exact (mul_le_mul_of_nonneg_right hj hw.le).trans (by
    rw [mul_assoc, mul_comm _ w]
    exact mul_le_mul_of_nonneg_left harea hm.le)
