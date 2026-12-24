import OMAStatements.S_mo_333071

namespace OMA.S_mo_333071_helper

private lemma diracEig_eq_zero_iff (α β : ℝ) (m n : ℤ) :
    OMA.S_mo_333071.diracEig α β m n = 0 ↔ (m : ℝ) + α = 0 ∧ (n : ℝ) + β = 0 := by
  unfold OMA.S_mo_333071.diracEig
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpre : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [hpi, Complex.I_ne_zero]
  rw [mul_eq_zero, or_iff_right hpre, Complex.ext_iff]
  simp

private lemma int_add_half_ne_zero (m : ℤ) : (m : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  norm_cast at h2
  omega

end OMA.S_mo_333071_helper

theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  intro α β hα hβ
  constructor
  · constructor
    · rintro ⟨m, n, h⟩
      rw [OMA.S_mo_333071_helper.diracEig_eq_zero_iff] at h
      rcases h with ⟨hm, hn⟩
      rcases hα with rfl | rfl
      · rcases hβ with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact absurd hn (OMA.S_mo_333071_helper.int_add_half_ne_zero n)
      · exact absurd hm (OMA.S_mo_333071_helper.int_add_half_ne_zero m)
    · rintro ⟨rfl, rfl⟩
      refine ⟨0, 0, ?_⟩
      simp [OMA.S_mo_333071_helper.diracEig_eq_zero_iff]
  · intro m n
    rw [OMA.S_mo_333071_helper.diracEig_eq_zero_iff]
    simp
