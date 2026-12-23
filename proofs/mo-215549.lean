import OMAStatements.S_mo_215549

open OMA.S_mo_215549
open scoped Quaternion Manifold ContDiff
open NormedSpace Metric

namespace OMA.P_mo_215549

lemma qnorm (q : U) : ‖(q : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2

lemma qne (q : U) : (q : ℍ) ≠ 0 := by
  intro h
  simpa [h] using qnorm q

lemma lie : LieGroup (𝓡 3) ω U := by
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply ContMDiff.codRestrict_sphere
    let c : U → ℍ := (↑)
    have h : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓘(ℝ, ℍ)).prod (𝓘(ℝ, ℍ))) ω (Prod.map c c) :=
      ContMDiff.prodMap contMDiff_coe_sphere contMDiff_coe_sphere
    have h₂ : ContMDiff ((𝓘(ℝ, ℍ)).prod (𝓘(ℝ, ℍ))) (𝓘(ℝ, ℍ)) ω (fun z : ℍ × ℍ => z.1 * z.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩
    exact h₂.comp h
  · apply ContMDiff.codRestrict_sphere
    have he : (fun q : U => (q : ℍ)⁻¹) = fun q : U => star (q : ℍ) := by
      funext q
      change (q : ℍ)⁻¹ = star (q : ℍ)
      have h : Quaternion.normSq (q : ℍ) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, qnorm, mul_one]
      apply inv_eq_of_mul_eq_one_right
      rw [Quaternion.self_mul_star, h, Quaternion.coe_one]
    rw [he]
    letI : StarModule ℝ ℍ := ⟨fun r a => by rw [Quaternion.star_smul, star_trivial r]⟩
    exact (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.contMDiff.comp contMDiff_coe_sphere

noncomputable def qi : ℍ := ⟨0, 1, 0, 0⟩
noncomputable def qj : ℍ := ⟨0, 0, 1, 0⟩

lemma qi_norm : ‖qi‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self qi
  have h0 : Quaternion.normSq qi = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [qi]
  rw [h0] at h
  nlinarith [norm_nonneg qi]

lemma qj_norm : ‖qj‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self qj
  have h0 : Quaternion.normSq qj = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [qj]
  rw [h0] at h
  nlinarith [norm_nonneg qj]

lemma exp_surj (q : U) : ∃ x : ℍ, OMA.S_mo_215549.pure x ∧ exp x = (q : ℍ) := by
  let a : ℍ := q
  have hn : Quaternion.normSq a = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, qnorm q, mul_one]
  have him : ‖a.im‖ ^ 2 = 1 - a.re ^ 2 := by
    have hh := Quaternion.normSq_eq_norm_mul_self a.im
    rw [Quaternion.normSq_def'] at hn hh
    simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at hh
    nlinarith
  have hle : a.re ≤ 1 := by nlinarith [sq_nonneg ‖a.im‖]
  have hge : -1 ≤ a.re := by nlinarith [sq_nonneg ‖a.im‖]
  let t := Real.arccos a.re
  have ht : 0 ≤ t := Real.arccos_nonneg _
  have hc : Real.cos t = a.re := Real.cos_arccos hge hle
  have hs : Real.sin t = ‖a.im‖ := by
    rw [Real.sin_arccos, ← him, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨v, hv, hvn, hvi⟩ : ∃ v : ℍ, OMA.S_mo_215549.pure v ∧ ‖v‖ = 1 ∧ Real.sin t • v = a.im := by
    by_cases h : a.im = 0
    · exact ⟨qi, rfl, qi_norm, by simp [hs, h]⟩
    · have hz : ‖a.im‖ ≠ 0 := norm_ne_zero_iff.mpr h
      refine ⟨‖a.im‖⁻¹ • a.im, by simp [OMA.S_mo_215549.pure], ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz]
      · rw [hs, smul_smul, mul_inv_cancel₀ hz, one_smul]
  change v.re = 0 at hv
  have htv : (t • v).re = 0 := by simp [hv]
  refine ⟨t • v, htv, ?_⟩
  have hnorm : ‖t • v‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hvn, mul_one]
  rw [Quaternion.exp_of_re_eq_zero _ htv, hnorm, hc, smul_smul]
  have hcoef : Real.sin t / t * t = Real.sin t := by
    by_cases h : t = 0
    · simp [h]
    · exact div_mul_cancel₀ _ h
  rw [hcoef, hvi, Quaternion.re_add_im]

lemma graph : exponentialImage = Set.range (fun q : U => (((slice q).1 : ℍ), (q : ℍ))) := by
  letI : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x.re = 0 at hx
    have hn : ‖exp x‖ = 1 := by simp [Quaternion.norm_exp, hx]
    refine ⟨⟨exp x, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
    change (exp x * exp x, exp x) = (exp (x + x), exp x)
    rw [exp_add_of_commute (Commute.refl x)]
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hx, he⟩ := exp_surj q
    refine ⟨x, hx, ?_⟩
    change ((q : ℍ) * (q : ℍ), (q : ℍ)) = (exp (x + x), exp x)
    rw [exp_add_of_commute (Commute.refl x), he]

end OMA.P_mo_215549

open OMA.P_mo_215549

theorem OMA.solution : type_of% @OMA.S_mo_215549.main := by
  letI := lie
  refine ⟨lie, inferInstance, ?_, ?_, ?_, ?_, graph, ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_eq continuous_fst continuous_snd
  · intro x
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [OMA.S_mo_215549.pure, Quaternion.inner_def, Metric.unitSphere.coe_one]
  · intro a b ha hb
    change a.re = 0 at ha
    change b.re = 0 at hb
    refine ⟨(a - b, b - (a - b)), ⟨by simp [OMA.S_mo_215549.pure, ha, hb], by simp [OMA.S_mo_215549.pure, ha, hb], ?_⟩, ?_⟩
    · ext <;> simp [horizontal, isotropy] <;> abel
    · rintro ⟨u,v⟩ ⟨_, _, h⟩
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change u + u + v = a at h₁
      change u + v = b at h₂
      have hu : u = a - b := by rw [← h₁, ← h₂]; abel
      have hv : v = b - (a - b) := by rw [← hu, ← h₂]; abel
      exact Prod.ext hu hv
  · intro q x hx
    have hcomm (a b : ℍ) : (a*b).re = (b*a).re := by simp [Quaternion.re_mul]; ring
    constructor
    · unfold OMA.S_mo_215549.pure adjoint
      rw [hcomm, ← mul_assoc, Metric.unitSphere.coe_inv, inv_mul_cancel₀ (qne q), one_mul]
      exact hx
    · simp [horizontal, adjoint, mul_add, add_mul]
  · exact (contMDiff_id.mul contMDiff_id).prodMk contMDiff_id
  · exact contMDiff_id.prodMk contMDiff_id
  · refine ⟨{ toEquiv := {
                toFun := factor
                invFun := fun p => (p.1 * p.2⁻¹, (p.1 * p.2⁻¹)⁻¹ * p.2)
                left_inv := ?_
                right_inv := ?_ }
              contMDiff_toFun := ?_
              contMDiff_invFun := ?_ }, fun _ => rfl⟩
    · rintro ⟨a,b⟩
      simp [factor, slice, mul_assoc]
    · rintro ⟨a,b⟩
      simp [factor, slice, mul_assoc]
    · exact ((contMDiff_fst.mul contMDiff_fst).mul contMDiff_snd).prodMk (contMDiff_fst.mul contMDiff_snd)
    · exact (contMDiff_fst.mul contMDiff_snd.inv).prodMk ((contMDiff_fst.mul contMDiff_snd.inv).inv.mul contMDiff_snd)
  · refine ⟨qi, qj, rfl, rfl, ?_⟩
    intro h
    have hk := congrArg (fun z : ℍ => z.imK) h
    simp only [curvature, productBracket, horizontal, bracket, Quaternion.imK_sub,
      Quaternion.imK_add, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_zero] at hk
    norm_num [qi, qj] at hk
  · rw [graph]
    let i : U := ⟨qi, mem_sphere_zero_iff_norm.mpr qi_norm⟩
    let j : U := ⟨qj, mem_sphere_zero_iff_norm.mpr qj_norm⟩
    refine ⟨(qi * qi, qi), (qj * qj, qj), ⟨i,rfl⟩, ⟨j,rfl⟩, ?_⟩
    rintro ⟨q, h⟩
    have h₁ : (q : ℍ) * (q : ℍ) = (qi * qi) * (qj * qj) := congrArg Prod.fst h
    have h₂ : (q : ℍ) = qi * qj := congrArg Prod.snd h
    rw [h₂] at h₁
    have hr := congrArg (fun z : ℍ => z.re) h₁
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at hr
    norm_num [qi, qj] at hr
