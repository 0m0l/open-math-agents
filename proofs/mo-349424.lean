import OMAStatements.S_mo_349424

-- Credit: @idontlikefruit
open MeasureTheory Set
open OMA.S_mo_349424

private def coeff (n : Fin 2) : ℂ := if n = 0 then -1 else 1

private theorem short_lower {δ : ℝ} (hδ : 0 < δ) (hL : 1 ≤ (2 * δ)⁻¹) :
    δ ^ 2 ≤ shortMean 2 coeff δ := by
  let L := (2 * δ)⁻¹
  let A := Icc (-L) 0
  let B := Icc (1 - L) 1
  let S := (A \ B) ∪ (B \ A)
  have hm : MeasurableSet S :=
    (measurableSet_Icc.diff measurableSet_Icc).union (measurableSet_Icc.diff measurableSet_Icc)
  have hshort : shortMean 2 coeff δ = ∫ x, S.indicator (fun _ => δ ^ 2) x := by
    unfold shortMean
    apply integral_congr_ae
    filter_upwards with x
    have h0 : (x ≤ 0 ∧ 0 ≤ x + (2 * δ)⁻¹) ↔ x ∈ A := by
      change _ ↔ -L ≤ x ∧ x ≤ 0
      dsimp [L]
      constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    have h1 : (x ≤ 1 ∧ 1 ≤ x + (2 * δ)⁻¹) ↔ x ∈ B := by
      change _ ↔ 1 - L ≤ x ∧ x ≤ 1
      dsimp [L]
      constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    simp only [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    simp only [h0, h1]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [S, Set.indicator, ha, hb, coeff, abs_of_pos hδ]
  rw [hshort, integral_indicator_const _ hm, smul_eq_mul]
  have hinc : Ioc (0 : ℝ) 1 ⊆ S := by
    intro x hx
    exact Or.inr ⟨⟨by dsimp [L]; linarith [hx.1], hx.2⟩, fun ha => (not_lt_of_ge ha.2) hx.1⟩
  have hbd : S ⊆ Icc (-L) 1 := by
    rintro x (hx | hx)
    · exact ⟨hx.1.1, hx.1.2.trans zero_le_one⟩
    · exact ⟨by linarith [hx.1.1], hx.1.2⟩
  have hvol := measureReal_mono (μ := volume) hinc
    (ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hbd))
  rw [Real.volume_real_Ioc_of_le zero_le_one, sub_zero] at hvol
  nlinarith [mul_nonneg (sub_nonneg.mpr hvol) (sq_nonneg δ)]

private theorem arc_upper {δ : ℝ} (hδ : 0 < δ) :
    arcMean 2 coeff δ ≤ 2 * δ * (2 * Real.pi * δ) ^ 2 := by
  let f := fun θ : ℝ => ‖Complex.exp (Complex.I * ↑(2 * Real.pi * θ)) - 1‖ ^ 2
  have heq : arcMean 2 coeff δ = ∫ θ in -δ..δ, f θ := by
    unfold arcMean
    apply intervalIntegral.integral_congr
    intro θ _
    simp [Fin.sum_univ_two, coeff, f, sub_eq_neg_add]
  rw [heq]
  calc
    _ ≤ ∫ _ in -δ..δ, (2 * Real.pi * δ) ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith) _ intervalIntegrable_const
      · intro θ hθ
        have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * θ)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
        have hθ' : |θ| ≤ δ := abs_le.mpr hθ
        exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul_of_nonneg_left hθ' (by positivity))) _
      · apply Continuous.intervalIntegrable
        dsimp [f]
        fun_prop
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_349424.main := by
  rintro ⟨C, hC, H⟩
  let K := 2 * C * (2 * Real.pi) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ := (K + 2)⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hprod : δ * (K + 2) = 1 := inv_mul_cancel₀ (by linarith)
  have hsmall : 2 * δ ≤ 1 := by nlinarith [mul_nonneg hd.le hK]
  have hL : 1 ≤ (2 * δ)⁻¹ := (one_le_inv₀ (by positivity)).mpr hsmall
  have h := (short_lower hd hL).trans ((H 2 coeff δ hd).trans
    (mul_le_mul_of_nonneg_left (arc_upper hd) hC))
  have h' : δ ^ 2 ≤ δ ^ 2 * (δ * K) := by dsimp [K]; linarith only [h]
  have bad : 1 ≤ δ * K := (le_of_mul_le_mul_left (a := δ ^ 2) (by simpa using h') (by positivity))
  linarith
