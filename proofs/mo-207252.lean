import OMAStatements.S_mo_207252

open OMA.S_mo_207252

theorem OMA.solution : type_of% @OMA.S_mo_207252.main := by
  intro a₀ a₁ a₂ a₃ hreg z
  constructor
  · rintro ⟨t, ht, s, hs, hz⟩
    refine ⟨t, ht, ?_, ?_⟩
    · set v := cubicDeriv a₁ a₂ a₃ t
      have hv : v ≠ 0 := hreg t ht
      have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsub : z - cubic a₀ a₁ a₂ a₃ t = (s : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) := by
        rw [hz]; simp [outwardNormal, v]
      rw [hsub]
      have hmul : (s : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) * starRingEnd ℂ v =
          -Complex.I * ((s * ‖v‖ : ℝ) : ℂ) := by
        have hvv : v * starRingEnd ℂ v = (‖v‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hnormC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm)
        calc
          (s : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) * starRingEnd ℂ v
              = -Complex.I * ((s : ℂ) * ((v * starRingEnd ℂ v) / (‖v‖ : ℂ))) := by ring
          _ = -Complex.I * ((s : ℂ) * ((‖v‖ : ℂ) ^ 2 / (‖v‖ : ℂ))) := by rw [hvv]
          _ = -Complex.I * ((s : ℂ) * (‖v‖ : ℂ)) := by field_simp [hnormC]
          _ = -Complex.I * ((s * ‖v‖ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      rw [hmul]
      simp
    · set v := cubicDeriv a₁ a₂ a₃ t
      have hv : v ≠ 0 := hreg t ht
      have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsub : z - cubic a₀ a₁ a₂ a₃ t = (s : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) := by
        rw [hz]; simp [outwardNormal, v]
      rw [hsub]
      have hmul : (s : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) * starRingEnd ℂ v =
          -Complex.I * ((s * ‖v‖ : ℝ) : ℂ) := by
        have hvv : v * starRingEnd ℂ v = (‖v‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hnormC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm)
        calc
          (s : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) * starRingEnd ℂ v
              = -Complex.I * ((s : ℂ) * ((v * starRingEnd ℂ v) / (‖v‖ : ℂ))) := by ring
          _ = -Complex.I * ((s : ℂ) * ((‖v‖ : ℂ) ^ 2 / (‖v‖ : ℂ))) := by rw [hvv]
          _ = -Complex.I * ((s : ℂ) * (‖v‖ : ℂ)) := by field_simp [hnormC]
          _ = -Complex.I * ((s * ‖v‖ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      rw [hmul]
      simp [mul_pos hs hnorm]
  · rintro ⟨t, ht, hre, him⟩
    set v := cubicDeriv a₁ a₂ a₃ t
    set w := (z - cubic a₀ a₁ a₂ a₃ t) * starRingEnd ℂ v
    have hv : v ≠ 0 := hreg t ht
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnormC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm)
    have hconj : starRingEnd ℂ v ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hv
    refine ⟨t, ht, -w.im / ‖v‖, div_pos (neg_pos.mpr him) hnorm, ?_⟩
    have hw : w = Complex.I * (w.im : ℂ) := by
      apply Complex.ext
      · simp [hre]
      · simp
    have hvv : v * starRingEnd ℂ v = (‖v‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hdiff : z - cubic a₀ a₁ a₂ a₃ t = ((-w.im / ‖v‖ : ℝ) : ℂ) * outwardNormal a₁ a₂ a₃ t := by
      apply mul_right_cancel₀ hconj
      change w = ((-w.im / ‖v‖ : ℝ) : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) * starRingEnd ℂ v
      rw [Complex.ofReal_div, Complex.ofReal_neg]
      calc
        w = Complex.I * (w.im : ℂ) := hw
        _ = Complex.I * (w.im : ℂ) * ((‖v‖ : ℂ) ^ 2 / (‖v‖ : ℂ) ^ 2) := by
                field_simp [hnormC]
        _ = Complex.I * (w.im : ℂ) * ((v * starRingEnd ℂ v) / (‖v‖ : ℂ) ^ 2) := by
                rw [hvv]
        _ = -(w.im : ℂ) / (‖v‖ : ℂ) * (-Complex.I * (v / (‖v‖ : ℂ))) * starRingEnd ℂ v := by
                ring
    rw [add_comm]
    exact eq_add_of_sub_eq hdiff
