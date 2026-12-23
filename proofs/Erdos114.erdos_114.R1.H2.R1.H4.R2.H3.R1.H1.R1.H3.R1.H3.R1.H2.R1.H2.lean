import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1
-- Credit: @para1lel

/- The short arc observation in Zhang, arXiv:2611.12830, §3.6.
   We use the vanishing Gram determinant in place of angular coordinates. -/

private noncomputable def proj (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

private lemma unit_proj {a : ℂ} (ha : ‖a‖ = 1) : proj a a = 1 := by
  rw [proj, ← Complex.normSq_apply, ← Complex.sq_norm, ha, one_pow]

private lemma chord_sq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - b‖ ^ 2 = 2 - 2 * proj a b := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have ha' := unit_proj ha
  have hb' := unit_proj hb
  unfold proj at *
  linear_combination ha' + hb'

private lemma gram {v w z : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    proj z v ^ 2 + proj z w ^ 2 - 2 * proj v w * proj z v * proj z w = 1 - proj v w ^ 2 := by
  have h : proj w w * proj z v ^ 2 + proj v v * proj z w ^ 2 -
      2 * proj v w * proj z v * proj z w =
      proj z z * (proj v v * proj w w - proj v w ^ 2) := by
    unfold proj
    ring
  simpa only [unit_proj hv, unit_proj hw, unit_proj hz, one_mul] using h

-- The extra factor is positive exactly where the long arc can be excluded.
private lemma short_arc {c x y : ℝ} (hc : -1 / 2 < c) (hc' : c < 1)
    (hx : c ≤ x) (hy : c ≤ y) (hg : x ^ 2 + y ^ 2 - 2 * c * x * y = 1 - c ^ 2) :
    1 + c ≤ x + y := by
  have hp : 0 < x + y + 1 - c - 2 * c ^ 2 := by
    linarith [mul_pos (show 0 < 1 + 2 * c by linarith) (sub_pos.mpr hc')]
  have he : (x + y + 1 - c - 2 * c ^ 2) * (x + y - (1 + c)) =
      2 * (1 + c) * (x - c) * (y - c) := by
    linear_combination hg
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [he]
  exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro δ hδ hbound v w z hv hw hz hvw hzv hzw
  have hchord : proj v w = 1 - 2 * δ ^ 2 := by
    have h := chord_sq hv hw
    rw [hvw] at h
    linarith
  have hc : -1 / 2 < proj v w := by
    nlinarith [sq_le_sq₀ hδ.le (by norm_num : (0 : ℝ) ≤ 173 / 200) |>.mpr hbound]
  have hc' : proj v w < 1 := by linarith [sq_pos_of_pos hδ]
  have hproj : ∀ u : ℂ, ‖u‖ = 1 → ‖z - u‖ ≤ 2 * δ → proj v w ≤ proj z u := by
    intro u hu hzu
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hzu
    rw [chord_sq hz hu] at h
    linarith
  have hs := short_arc hc hc' (hproj v hv hzv) (hproj w hw hzw) (gram hv hw hz)
  have hm : ‖(v + w) / 2‖ ^ 2 = 1 - δ ^ 2 := by
    have h₁ := unit_proj hv
    have h₂ := unit_proj hw
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    unfold proj at h₁ h₂ hchord
    linear_combination h₁ / 4 + h₂ / 4 + hchord / 2
  refine ⟨by rw [← hm, Real.sqrt_sq (norm_nonneg _)], ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hδ.le).mp
  have h₃ := unit_proj hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at hm ⊢
  unfold proj at h₃ hchord hs
  linarith only [hm, h₃, hchord, hs]

