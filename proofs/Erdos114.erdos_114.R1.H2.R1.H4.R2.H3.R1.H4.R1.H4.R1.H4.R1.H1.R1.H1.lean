import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1
-- Credit: @saphitv

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro F hm hd hc
  let a := (F.coeff 5).arg
  let δ := 2 * Real.pi / 7
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < δ by unfold δ; positivity) a 0
  let θ : ℝ := k * Real.pi / 7
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  -- The leading coefficient is a sign, so the real interval is unchanged.
  have hs : (u ^ 7) ^ 2 = 1 := by
    unfold u θ
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    ring
  let Q := C (u ^ 7) * F.comp (C u * X)
  have cq (j : ℕ) : Q.coeff j = u ^ 7 * (F.coeff j * u ^ j) := by
    simp only [Q, coeff_C_mul, comp_C_mul_X_coeff]
  have lead : Q.coeff 7 = 1 := by
    rw [cq, ← hd, hm.coeff_natDegree, hd, one_mul, ← sq, hs]
  have deg : Q.natDegree = 7 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [cq, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj), zero_mul, mul_zero]
    · exact le_natDegree_of_ne_zero (by rw [lead]; exact one_ne_zero)
  have norms (j : ℕ) : ‖Q.coeff j‖ = ‖F.coeff j‖ := by
    simp [cq, norm_mul, norm_pow, hu]
  refine ⟨Q, show Q.coeff Q.natDegree = 1 by rw [deg, lead], deg, by simp [cq, hc], ?_,
    fun j _ => norms j, a - k • δ, ?_, ?_⟩
  · have iso : Isometry (fun z : ℂ => u * z) := by
      apply Isometry.of_dist_eq
      intro x y
      simp only [dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul]
    have sur : Function.Surjective (fun z : ℂ => u * z) :=
      fun z => ⟨z / u, mul_div_cancel₀ z hu0⟩
    apply congrArg (limUnder atTop)
    funext R
    let S := Complex.ofReal '' Icc (-(R^7)) (R^7)
    have negmem (z : ℂ) : -z ∈ S ↔ z ∈ S := by
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by rw [ofReal_neg, he, neg_neg]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ofReal_neg _⟩
    have pre : Q.eval ⁻¹' S = (fun z : ℂ => u * z) ⁻¹' (F.eval ⁻¹' S) := by
      ext z
      change Q.eval z ∈ S ↔ F.eval (u * z) ∈ S
      simp only [Q, eval_mul, eval_C, eval_comp, eval_X]
      rcases sq_eq_one_iff.mp hs with e | e
      · rw [e, one_mul]
      · rw [e, neg_one_mul, negmem]
    rw [pre, iso.hausdorffMeasure_preimage (Or.inr sur), sur.range_eq, inter_univ]
  · exact ⟨hk.1, by simpa [δ] using hk.2.le⟩
  · rw [norms, cq]
    have phase : Complex.exp (((a - k • δ : ℝ) : ℂ) * I) * u ^ 2 =
        Complex.exp ((a : ℂ) * I) := by
      unfold u θ δ
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, zsmul_eq_mul]
      push_cast
      congr 1
      ring
    apply mul_right_cancel₀ (pow_ne_zero 2 hu0)
    calc
      _ = F.coeff 5 * (u ^ 7) ^ 2 := by ring
      _ = F.coeff 5 := by rw [hs, mul_one]
      _ = _ := by rw [mul_assoc, phase]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
