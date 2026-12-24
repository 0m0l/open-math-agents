import OMAStatements.S_mo_374386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374386.main := by
  intro n r hr
  refine ⟨fun L => ?_, fun z w hz hw hzr hwr => ?_, fun z u v hzr hu hv => ?_⟩
  · set w := L.rep with hw
    have hw0 : w ≠ 0 := L.rep_nonzero
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set c : ℂ := ((r / ‖w‖ : ℝ) : ℂ) with hc
    have hc0 : c ≠ 0 := by
      rw [hc]; exact_mod_cast (div_pos hr hwn).ne'
    refine ⟨c • w, smul_ne_zero hc0 hw0, ?_, ?_⟩
    · rw [norm_smul, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hwn)]
      field_simp
    · rw [← L.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, rfl⟩
  · rw [Projectivization.mk_eq_mk_iff' ℂ _ _ hz hw]
    constructor
    · rintro ⟨a, ha⟩
      have hnorm : ‖a‖ = 1 := by
        have := congrArg norm ha
        rw [norm_smul, hzr, hwr] at this
        have h2 : ‖a‖ * r = 1 * r := by linarith
        exact mul_right_cancel₀ hr.ne' h2
      refine ⟨Complex.arg a, ?_⟩
      rw [← ha]
      congr 1
      have := Complex.norm_mul_exp_arg_mul_I a
      rw [hnorm, Complex.ofReal_one, one_mul] at this
      exact this
    · rintro ⟨t, ht⟩
      exact ⟨_, ht⟩
  · have hz2 : ((‖z‖ : ℂ)) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by rw [hzr]; push_cast; ring
    have hz4 : ((‖z‖ : ℂ)) ^ 4 = ((r ^ 4 : ℝ) : ℂ) := by rw [hzr]; push_cast; ring
    have hconj : inner ℂ u z = (starRingEnd ℂ) (inner ℂ z u) := (inner_conj_symm u z).symm
    have him : (inner ℂ u z * inner ℂ z v).im = 0 := by
      rw [hconj, Complex.mul_im, Complex.conj_re, Complex.conj_im, hu, hv]
      ring
    unfold OMA.S_mo_374386.fs
    rw [hz2, hz4, Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im, him]
    field_simp
    ring
