import OMAStatements.S_mo_207945

open OMA.S_mo_207945
open scoped BigOperators InnerProductSpace

namespace OMA.P_mo_207945

lemma generator_positive (a t : ℝ) (ha : 0 < a) :
    IsPositiveDefinite (generator a t) := by
  constructor
  · intro x y
    simp only [generator, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  · intro x hx
    simp only [generator, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]
    change 0 < a * RCLike.re (⟪x, x⟫_ℂ)
    rw [inner_self_eq_norm_sq]
    exact mul_pos ha (pow_pos (norm_pos_iff.mpr hx) 2)

lemma evolution_derivative (a t : ℝ) :
    HasDerivAt (evolution a) (-((generator a t).comp (evolution a t))) t := by
  have h : -((generator a t).comp (evolution a t)) =
      (Real.exp (-a * t) * -a) • ContinuousLinearMap.id ℂ CircleL2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [generator, evolution, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_neg, mul_comm (Real.exp (-a * t)) a, neg_smul]
  rw [h]
  exact ((hasDerivAt_const_mul (x := t) (-a)).exp).smul_const
    (ContinuousLinearMap.id ℂ CircleL2)

lemma scalar_not_trace_class (r : ℝ) (hr : 0 < r) :
    ¬ IsTraceClass (r • ContinuousLinearMap.id ℂ CircleL2) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C / r)
  let b : HilbertBasis ℤ ℂ CircleL2 := @fourierBasis 1 ⟨by norm_num⟩
  let k : Fin n → ℤ := fun i => (i.val : ℤ)
  have hk : Function.Injective k := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℤ) = (j.val : ℤ) at hij
    exact_mod_cast hij
  let e : Fin n → CircleL2 := b ∘ k
  have he : Orthonormal ℂ e := b.orthonormal.comp k hk
  have hterm (i : Fin n) :
      ‖⟪e i, (r • ContinuousLinearMap.id ℂ CircleL2) (e i)⟫_ℂ‖ = r := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right_eq_smul,
      inner_self_eq_one_of_norm_eq_one (he.norm_eq_one i), norm_smul, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  have hle := hC n e e he he
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact (not_le_of_gt ((div_lt_iff₀ hr).mp hn)) hle

end OMA.P_mo_207945

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro a ha
  refine ⟨contDiff_const, fun t => ⟨OMA.P_mo_207945.generator_positive a t ha, ?_⟩,
    ?_, OMA.P_mo_207945.evolution_derivative a, ?_⟩
  · exact hasDerivAt_const t _
  · simp [evolution]
  · intro t _
    exact OMA.P_mo_207945.scalar_not_trace_class _ (Real.exp_pos _)
