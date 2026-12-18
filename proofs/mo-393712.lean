import OMAStatements.S_mo_393712

open OMA.S_mo_393712

theorem OMA.solution : type_of% @OMA.S_mo_393712.main := by
  intro G _ _ v hv k ξ η
  have hterm : ∀ l : G,
      star (twistedLeftReg v k ξ l) * twistedLeftReg v k η l =
        star (ξ (k⁻¹ * l)) * η (k⁻¹ * l) := by
    intro l
    simp only [twistedLeftReg, star_mul']
    have h1 : star (v (l⁻¹, k)) * v (l⁻¹, k) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hv, Complex.ofReal_one, one_pow]
    calc
      star (v (l⁻¹, k)) * star (ξ (k⁻¹ * l)) * (v (l⁻¹, k) * η (k⁻¹ * l))
          = (star (v (l⁻¹, k)) * v (l⁻¹, k)) * (star (ξ (k⁻¹ * l)) * η (k⁻¹ * l)) := by
            simp only [mul_left_comm, mul_assoc]
      _ = star (ξ (k⁻¹ * l)) * η (k⁻¹ * l) := by rw [h1, one_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ (fun _ => rfl)
