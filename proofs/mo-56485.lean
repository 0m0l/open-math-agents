import OMAStatements.S_mo_56485

open OMA.S_mo_56485
open Set Metric unitInterval

namespace OMA.P_mo_56485

abbrev J := Set.Ioo (0 : ℝ) 1

noncomputable def polar (r : ℝ) (hr : 1 < r) : Ann r ≃ₜ Circle × J where
  toFun z :=
    (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by
      have hz : 0 < ‖(z : ℂ)‖ := lt_trans zero_lt_one z.property.1
      change ‖(z : ℂ)‖⁻¹ • (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']⟩,
    ⟨(‖(z : ℂ)‖ - 1) / (r - 1), by
      have hz := z.property
      change 0 < (‖(z : ℂ)‖ - 1) / (r - 1) ∧ (‖(z : ℂ)‖ - 1) / (r - 1) < 1
      exact ⟨div_pos (sub_pos.mpr hz.1) (sub_pos.mpr hr),
        (div_lt_iff₀ (sub_pos.mpr hr)).2 (by linarith [hz.2])⟩⟩)
  invFun p :=
    ⟨(1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ), by
      have hp : 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := p.2.property
      have hpos : 0 < (r - 1) * (p.2 : ℝ) := mul_pos (sub_pos.mpr hr) hp.1
      have hlt := mul_lt_mul_of_pos_left hp.2 (sub_pos.mpr hr)
      change 1 < ‖(1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ)‖ ∧
        ‖(1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ)‖ < r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + (r - 1) * (p.2 : ℝ)),
        Circle.norm_coe, mul_one]
      constructor <;> linarith⟩
  left_inv z := by
    apply Subtype.ext
    change (1 + (r - 1) * ((‖(z : ℂ)‖ - 1) / (r - 1))) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = (z : ℂ)
    have hz : 0 < ‖(z : ℂ)‖ := lt_trans zero_lt_one z.property.1
    rw [smul_smul, show 1 + (r - 1) * ((‖(z : ℂ)‖ - 1) / (r - 1)) = ‖(z : ℂ)‖ by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt hr))]
      ring]
    rw [mul_inv_cancel₀ hz.ne', one_smul]
  right_inv p := by
    have hp : 0 < (p.2 : ℝ) := p.2.property.1
    have hpos : 0 < 1 + (r - 1) * (p.2 : ℝ) := by
      linarith [mul_pos (sub_pos.mpr hr) hp]
    have hn : ‖(1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ)‖ =
        1 + (r - 1) * (p.2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one]
    apply Prod.ext
    · apply Circle.ext
      change ‖(1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ)‖⁻¹ •
        ((1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ)) = (p.1 : ℂ)
      rw [hn, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    · apply Subtype.ext
      change (‖(1 + (r - 1) * (p.2 : ℝ)) • (p.1 : ℂ)‖ - 1) / (r - 1) = (p.2 : ℝ)
      rw [hn]
      apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hr))).2
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hc : Continuous (fun z : Ann r => ‖(z : ℂ)‖⁻¹) :=
        (continuous_norm.comp continuous_subtype_val).inv₀
          (fun z => ne_of_gt (lt_trans zero_lt_one z.property.1))
      exact hc.smul continuous_subtype_val
    · apply Continuous.subtype_mk
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

lemma noCircleHom (H : C(I × Circle, Circle))
    (hzero : ∀ z, H (0,z) = z) (hone : ∀ z, H (1,z) = z⁻¹) : False := by
  let K : C(I × ℝ, Circle) := ⟨fun p => H (p.1, Circle.exp p.2), by fun_prop⟩
  have hk₀ (x : ℝ) : K (0,x) = Circle.exp ((ContinuousMap.id ℝ) x) := hzero _
  let F := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.id ℝ) hk₀
  have hF (t : I) (x : ℝ) : Circle.exp (F (t,x)) = H (t, Circle.exp x) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K (ContinuousMap.id ℝ) hk₀) (t,x)
  have hf₀ (x : ℝ) : F (0,x) = x :=
    Circle.isCoveringMap_exp.liftHomotopy_zero K (ContinuousMap.id ℝ) hk₀ x
  have hdiff : F (1,2 * Real.pi) - F (1,0) = F (0,2 * Real.pi) - F (0,0) := by
    apply Circle.isCoveringMap_exp.const_of_comp
      (g := fun t : I => F (t,2 * Real.pi) - F (t,0)) (by fun_prop)
    intro a b
    have he (t : I) : Circle.exp (F (t,2 * Real.pi) - F (t,0)) = 1 := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hF, hF, Circle.exp_two_pi, Circle.exp_zero, mul_inv_cancel]
    rw [he, he]
  have hsum : F (1,2 * Real.pi) + 2 * Real.pi = F (1,0) + 0 := by
    apply Circle.isCoveringMap_exp.const_of_comp
      (g := fun x : ℝ => F (1,x) + x) (by fun_prop)
    intro a b
    simp only [Circle.exp_add, hF, hone, inv_mul_cancel]
  rw [hf₀, hf₀] at hdiff
  linarith [Real.pi_pos]

end OMA.P_mo_56485

open OMA.P_mo_56485

theorem OMA.solution : type_of% @OMA.S_mo_56485.main := by
  intro r₁ r₂ h₁ h₂
  let p := polar r₁ h₁
  let q := polar r₂ h₂
  let v : Circle × J ≃ₜ Circle × J := (Homeomorph.inv Circle).prodCongr (Homeomorph.refl J)
  let f := p.trans q.symm
  let g := (p.trans v).trans q.symm
  refine ⟨f,g,?_⟩
  rintro ⟨H⟩
  let j : J := ⟨1/2, by constructor <;> norm_num⟩
  let k : C(I × Circle, Circle) :=
    ⟨fun x => (q (H (x.1, p.symm (x.2,j)))).1, by fun_prop⟩
  apply noCircleHom k
  · intro z
    change (q (H (0, p.symm (z,j)))).1 = z
    rw [H.apply_zero]
    change (q (q.symm (p (p.symm (z,j))))).1 = z
    simp
  · intro z
    change (q (H (1, p.symm (z,j)))).1 = z⁻¹
    rw [H.apply_one]
    change (q (q.symm (v (p (p.symm (z,j)))))).1 = z⁻¹
    simp only [Homeomorph.apply_symm_apply]
    rfl
