import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1

-- Step opg-unsolvability-of-word-problem-for-2-knot-complements.R1.H2.R1.H1
-- Credit: @derek1403

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H1

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
open scoped Manifold ContDiff

noncomputable section

private def embedLin : E3 →ₗ[ℝ] E4 where
  toFun v := WithLp.toLp 2 ![v 0, v 1, v 2, 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

private def embedCLM : E3 →L[ℝ] E4 := embedLin.toContinuousLinearMap

private lemma embedCLM_apply_castSucc (v : E3) (j : Fin 3) :
    embedCLM v j.castSucc = v j := by
  fin_cases j <;> rfl

private lemma embedCLM_apply_last (v : E3) :
    embedCLM v (Fin.last 3) = 0 := rfl

private lemma embedCLM_injective : Function.Injective embedCLM := by
  intro u v huv
  ext j
  have h := congrArg (fun w : E4 => w j.castSucc) huv
  simpa [embedCLM_apply_castSucc] using h

private def eqEmbed : S2 → E4 := fun x => embedCLM x.val

private lemma eqEmbed_isSmoothEmbedding : IsSmoothEmbedding eqEmbed := by
  refine ⟨embedCLM_injective.comp Subtype.val_injective, ?_, ?_⟩
  · exact (embedCLM.contDiff.contMDiff).comp contMDiff_coe_sphere
  · intro x
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E4) eqEmbed x =
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E4) embedCLM x.val).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x) :=
      mfderiv_comp x ((embedCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
    have hL : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E4) embedCLM x.val = embedCLM := by
      rw [mfderiv_eq_fderiv]
      exact embedCLM.fderiv
    rw [hcomp, hL]
    exact embedCLM_injective.comp (mfderiv_coe_sphere_injective x)

private abbrev Comp := ↥(Set.range eqEmbed)ᶜ

private def iotaFun (z : Circle) : E4 :=
  WithLp.toLp 2 ![1 + (1 / 2 : ℝ) * (z : ℂ).re, 0, 0, (1 / 2 : ℝ) * (z : ℂ).im]

private lemma iotaFun_mem (z : Circle) : iotaFun z ∈ (Set.range eqEmbed)ᶜ := by
  rintro ⟨v, hv⟩
  have h3 : (0 : ℝ) = (1 / 2 : ℝ) * (z : ℂ).im := by
    have h := congrArg (fun w : E4 => w (Fin.last 3)) hv
    rw [eqEmbed, embedCLM_apply_last] at h
    simpa [iotaFun] using h
  have him : (z : ℂ).im = 0 := by linarith
  have hznorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z : ℂ).re ^ 2 = 1 := by
    rw [him] at hznorm
    linarith
  have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := sq_eq_one_iff.mp hsq
  have hv0 : v.val 0 = 1 + (1 / 2 : ℝ) * (z : ℂ).re := by
    have h := congrArg (fun w : E4 => w (0 : Fin 3).castSucc) hv
    rw [eqEmbed, embedCLM_apply_castSucc] at h
    simpa [iotaFun] using h
  have hv1 : v.val 1 = 0 := by
    have h := congrArg (fun w : E4 => w (1 : Fin 3).castSucc) hv
    rw [eqEmbed, embedCLM_apply_castSucc] at h
    simpa [iotaFun] using h
  have hv2 : v.val 2 = 0 := by
    have h := congrArg (fun w : E4 => w (2 : Fin 3).castSucc) hv
    rw [eqEmbed, embedCLM_apply_castSucc] at h
    simpa [iotaFun] using h
  have hvnorm : ‖v.val‖ ^ 2 = 1 := by
    have h : ‖v.val‖ = 1 := by
      have hv' := v.property
      rwa [Metric.mem_sphere, dist_zero_right] at hv'
    rw [h]
    norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hvnorm
  simp only [Real.norm_eq_abs, sq_abs, hv0, hv1, hv2] at hvnorm
  rcases hre with h | h <;> rw [h] at hvnorm <;> norm_num at hvnorm

private def iota : C(Circle, Comp) where
  toFun z := ⟨iotaFun z, iotaFun_mem z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold iotaFun
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)

private def retrComplex (u : Comp) : ℂ :=
  ((Real.sqrt ((u.val 0) ^ 2 + (u.val 1) ^ 2 + (u.val 2) ^ 2) - 1 : ℝ) : ℂ) +
    ((u.val 3 : ℝ) : ℂ) * Complex.I

private lemma retrComplex_re (u : Comp) :
    (retrComplex u).re = Real.sqrt ((u.val 0) ^ 2 + (u.val 1) ^ 2 + (u.val 2) ^ 2) - 1 := by
  simp [retrComplex]

private lemma retrComplex_im (u : Comp) :
    (retrComplex u).im = u.val 3 := by
  simp [retrComplex]

private lemma retrComplex_ne_zero (u : Comp) : retrComplex u ≠ 0 := by
  intro h0
  have hre : Real.sqrt ((u.val 0) ^ 2 + (u.val 1) ^ 2 + (u.val 2) ^ 2) = 1 := by
    have h := congrArg Complex.re h0
    rw [retrComplex_re, Complex.zero_re] at h
    linarith
  have him : u.val 3 = 0 := by
    have h := congrArg Complex.im h0
    rw [retrComplex_im, Complex.zero_im] at h
    exact h
  have hsq : (u.val 0) ^ 2 + (u.val 1) ^ 2 + (u.val 2) ^ 2 = 1 := by
    have hnn : 0 ≤ (u.val 0) ^ 2 + (u.val 1) ^ 2 + (u.val 2) ^ 2 := by positivity
    have := congrArg (fun t => t ^ 2) hre
    rw [Real.sq_sqrt hnn] at this
    linarith
  let v : E3 := WithLp.toLp 2 ![u.val 0, u.val 1, u.val 2]
  have hv_mem : v ∈ Metric.sphere (0 : E3) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    nlinarith [norm_nonneg v]
  apply u.property
  refine ⟨⟨v, hv_mem⟩, ?_⟩
  ext i
  fin_cases i
  · change embedCLM v (0 : Fin 3).castSucc = u.val 0
    rw [embedCLM_apply_castSucc]; rfl
  · change embedCLM v (1 : Fin 3).castSucc = u.val 1
    rw [embedCLM_apply_castSucc]; rfl
  · change embedCLM v (2 : Fin 3).castSucc = u.val 2
    rw [embedCLM_apply_castSucc]; rfl
  · change embedCLM v (Fin.last 3) = u.val 3
    rw [embedCLM_apply_last, him]

private lemma continuous_retrComplex : Continuous retrComplex := by
  unfold retrComplex
  have hcoord : ∀ i : Fin 4, Continuous (fun u : Comp => u.val i) := fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val)
  have hre : Continuous (fun u : Comp =>
      Real.sqrt ((u.val 0) ^ 2 + (u.val 1) ^ 2 + (u.val 2) ^ 2) - 1) :=
    (Real.continuous_sqrt.comp
      ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2))).sub continuous_const
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp (hcoord 3)).mul continuous_const)

private def retr : C(Comp, Circle) where
  toFun u :=
    ⟨retrComplex u / (‖retrComplex u‖ : ℂ), by
      change retrComplex u / (‖retrComplex u‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr (retrComplex_ne_zero u))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_retrComplex.div
      (Complex.continuous_ofReal.comp continuous_retrComplex.norm)
      (fun u => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (retrComplex_ne_zero u)))

private lemma retr_iota (z : Circle) : retr (iota z) = z := by
  have hre_ge : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * (z : ℂ).re := by
    have habs : |(z : ℂ).re| ≤ 1 := by
      calc |(z : ℂ).re| ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm (z : ℂ)
        _ = 1 := Circle.norm_coe z
    linarith [(abs_le.mp habs).1]
  have hrc : retrComplex (iota z) = ((1 / 2 : ℝ) : ℂ) * (z : ℂ) := by
    apply Complex.ext
    · rw [retrComplex_re]
      simp only [iota, ContinuousMap.coe_mk, iotaFun, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq (by linarith)]
      ring
    · rw [retrComplex_im]
      simp only [iota, ContinuousMap.coe_mk, iotaFun, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        WithLp.ofLp_toLp, Matrix.cons_val]
  apply Subtype.ext
  change retrComplex (iota z) / (‖retrComplex (iota z)‖ : ℂ) = (z : ℂ)
  rw [hrc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Circle.norm_coe, mul_one]
  exact mul_div_cancel_left₀ (z : ℂ) (by norm_num)

private lemma map_iota_injective :
    Function.Injective (FundamentalGroup.map iota 1) := by
  let fI := FundamentalGroup.map iota 1
  let fR := FundamentalGroup.mapOfEq retr (retr_iota 1)
  have hleft : Function.LeftInverse fR fI := by
    intro γ
    refine Quotient.inductionOn γ fun p => ?_
    change fR (fI (Quotient.mk _ p)) = Quotient.mk _ p
    rw [FundamentalGroup.mapOfEq_apply]
    change Quotient.mk _ (((p.map iota.continuous).map retr.continuous).cast
      (retr_iota 1).symm (retr_iota 1).symm) = Quotient.mk _ p
    congr 1
    apply Path.ext
    funext t
    exact retr_iota (p t)
  exact hleft.injective

private def freeGroupFin1ToInt : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

private lemma freeGroupFin1ToInt_injective : Function.Injective freeGroupFin1ToInt := by
  let inv : Multiplicative ℤ → FreeGroup (Fin 1) :=
    fun n => FreeGroup.of (0 : Fin 1) ^ (Multiplicative.toAdd n)
  have hleft : Function.LeftInverse inv freeGroupFin1ToInt := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => simp [inv, freeGroupFin1ToInt]
    | of i =>
      fin_cases i
      simp [inv, freeGroupFin1ToInt]
    | inv_of i =>
      fin_cases i
      simp [inv, freeGroupFin1ToInt]
    | mul a b ha hb =>
      simp only [inv, map_mul, toAdd_mul, zpow_add] at ha hb ⊢
      rw [ha, hb]
  exact hleft.injective

private def intToZMultiplesOp :
    Multiplicative ℤ →* (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ where
  toFun n := MulOpposite.op (Multiplicative.ofAdd ⟨(Multiplicative.toAdd n) • (2 * Real.pi),
    Multiplicative.toAdd n, rfl⟩)
  map_one' := by
    apply MulOpposite.unop_injective
    simp
  map_mul' a b := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, toAdd_mul]
    rw [← ofAdd_add]
    congr 1
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, zsmul_eq_mul, Int.cast_add]
    ring

private lemma intToZMultiplesOp_injective : Function.Injective intToZMultiplesOp := by
  intro a b hab
  have h1 := congrArg (fun x => (Multiplicative.toAdd x.unop).val) hab
  simp only [intToZMultiplesOp, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op,
    toAdd_ofAdd, zsmul_eq_mul] at h1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2 : ((Multiplicative.toAdd a : ℤ) : ℝ) = ((Multiplicative.toAdd b : ℤ) : ℝ) :=
    mul_right_cancel₀ hpi h1
  have h3 : (Multiplicative.toAdd a : ℤ) = (Multiplicative.toAdd b : ℤ) := by exact_mod_cast h2
  exact Multiplicative.toAdd.injective h3

end

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1.H1 := by
  open OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H1 in
  refine ⟨eqEmbed, iota 1, eqEmbed_isSmoothEmbedding, ?_⟩
  let eCircle : FundamentalGroup Circle (1 : Circle) ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩
  let h : FreeGroup (Fin 1) →* FundamentalGroup Comp (iota 1) :=
    (FundamentalGroup.map iota 1).comp
      (eCircle.symm.toMonoidHom.comp (intToZMultiplesOp.comp freeGroupFin1ToInt))
  exact ⟨h, map_iota_injective.comp
    (eCircle.symm.injective.comp (intToZMultiplesOp_injective.comp freeGroupFin1ToInt_injective))⟩
