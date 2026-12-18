import OMAStatements.S_mo_374386
import Mathlib

open OMA.S_mo_374386 in
theorem OMA.solution : type_of% @OMA.S_mo_374386.main := by
  intro n r hr
  refine ⟨?_, ?_, ?_⟩
  · intro L
    have h0 : L.rep ≠ 0 := L.rep_nonzero
    have hn : ‖L.rep‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hc : ((r / ‖L.rep‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_ne_zero hr.ne' hn)
    refine ⟨((r / ‖L.rep‖ : ℝ) : ℂ) • L.rep, smul_ne_zero hc h0, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr (norm_pos_iff.mpr h0))]
      field_simp
    · conv_rhs => rw [← Projectivization.mk_rep L]
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 _ hc, rfl⟩
  · intro z w hz hw hzr hwr
    rw [Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨a, ha⟩
      have h1 : ‖(a : ℂ)‖ = 1 := by
        have := congrArg norm ha
        rw [Units.smul_def, norm_smul, hzr, hwr] at this
        have := mul_right_cancel₀ hr.ne' (this.trans (one_mul r).symm)
        exact this
      refine ⟨Complex.arg a, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I (a : ℂ)
      rw [h1] at this
      simp only [Complex.ofReal_one, one_mul] at this
      rw [this, ← ha, Units.smul_def]
    · rintro ⟨t, ht⟩
      exact ⟨Units.mk0 _ (Complex.exp_ne_zero _), by simpa using ht⟩
  · intro z u v hzr hu hv
    unfold fs
    have hconj : inner ℂ u z = (starRingEnd ℂ) (inner ℂ z u) := (inner_conj_symm u z).symm
    rw [hconj, hzr]
    set A := inner ℂ z u
    set B := inner ℂ z v
    set C := inner ℂ u v
    have hr2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e1 : C / (r:ℂ)^2 = C / ((r^2 : ℝ) : ℂ) := by push_cast; ring
    have e2 : (starRingEnd ℂ) A * B / (r:ℂ)^4 = ((starRingEnd ℂ) A * B) / ((r^4 : ℝ) : ℂ) := by push_cast; ring
    rw [sub_eq_add_neg, e1, e2, Complex.add_im, Complex.neg_im, Complex.div_ofReal_im, Complex.div_ofReal_im]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hu, hv]
    field_simp
    ring
