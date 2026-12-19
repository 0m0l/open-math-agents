import OMAStatements.S_mo_215549

namespace OMA.S_mo_215549

open scoped Quaternion Manifold ContDiff
open NormedSpace

noncomputable section

private theorem normU (q : U) : ‖(q : ℍ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp q.property

private theorem sqNormU (q : U) : Quaternion.normSq (q : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, normU, mul_one]

private theorem inv_eq_star (q : U) : (↑q⁻¹ : ℍ) = star (q : ℍ) := by
  have h : (q : ℍ) * star (q : ℍ) = 1 := by
    rw [Quaternion.self_mul_star, sqNormU]
    rfl
  have hn : (q : ℍ) ≠ 0 := by
    intro hq
    simp [hq] at h
  change (q : ℍ)⁻¹ = star (q : ℍ)
  exact inv_eq_of_mul_eq_one_right h

private instance lieUnit : LieGroup (𝓡 3) ω U where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ω ((↑) : U → ℍ) :=
      contMDiff_coe_sphere
    have hm : ContMDiff (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) 𝓘(ℝ, ℍ) ω
        (fun z : ℍ × ℍ => z.1 * z.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    exact hm.comp (hc.prodMap hc)
  contMDiff_inv := by
    refine ContMDiff.codRestrict_sphere (f := fun q : U => (↑q⁻¹ : ℍ)) ?_ _
    let C : ℍ →ₗ[ℝ] ℍ :=
      { toFun := star
        map_add' := star_add
        map_smul' := Quaternion.star_smul }
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ω (fun q : U => star (q : ℍ)) :=
      C.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere
    simpa only [inv_eq_star] using hc

private theorem closedDiagonal : IsClosed (diagonal : Set (U × U)) :=
  isClosed_eq continuous_fst continuous_snd

private theorem tangentSphere (x : ℍ) :
    x ∈ (mvfderiv (𝓡 3) ((↑) : U → ℍ) (1 : U)).range ↔ pure x := by
  rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_left]
  change (x * star (1 : ℍ)).re = 0 ↔ x.re = 0
  simp

private def inverseFactor (p : U × U) : U × U :=
  (p.1 * p.2⁻¹, (p.1 * p.2⁻¹)⁻¹ * p.2)

private def decomposition :
    (U × U) ≃ₘ^ω⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯ (U × U) where
  toFun := factor
  invFun := inverseFactor
  left_inv := by
    intro p
    change ((p.1 * p.1 * p.2) * (p.1 * p.2)⁻¹,
      ((p.1 * p.1 * p.2) * (p.1 * p.2)⁻¹)⁻¹ * (p.1 * p.2)) = (p.1, p.2)
    congr 1 <;> group
  right_inv := by
    intro p
    change ((p.1 * p.2⁻¹) * (p.1 * p.2⁻¹) * ((p.1 * p.2⁻¹)⁻¹ * p.2),
      (p.1 * p.2⁻¹) * ((p.1 * p.2⁻¹)⁻¹ * p.2)) = (p.1, p.2)
    congr 1 <;> group
  contMDiff_toFun := by
    change ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ω (fun p : U × U => (p.1 * p.1 * p.2, p.1 * p.2))
    exact ((contMDiff_fst.mul contMDiff_fst).mul contMDiff_snd).prodMk
      (contMDiff_fst.mul contMDiff_snd)
  contMDiff_invFun := by
    change ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ω inverseFactor
    have hp : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ω (fun p : U × U => p.1 * p.2⁻¹) :=
      contMDiff_fst.mul contMDiff_snd.inv
    exact hp.prodMk (hp.inv.mul contMDiff_snd)

private theorem tangentComplement (a b : ℍ) (ha : pure a) (hb : pure b) :
    ∃! p : ℍ × ℍ, pure p.1 ∧ pure p.2 ∧ horizontal p.1 + isotropy p.2 = (a, b) := by
  refine ⟨(a - b, b + b - a), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change a.re = 0 at ha
      change b.re = 0 at hb
      simp [pure, ha, hb]
    · change a.re = 0 at ha
      change b.re = 0 at hb
      simp [pure, ha, hb]
    · apply Prod.ext <;> simp only [horizontal, isotropy, Prod.fst_add, Prod.snd_add] <;> abel
  · intro p hp
    have h₁ : p.1 + p.1 + p.2 = a := congrArg Prod.fst hp.2.2
    have h₂ : p.1 + p.2 = b := congrArg Prod.snd hp.2.2
    apply Prod.ext
    · change p.1 = a - b
      rw [← h₁, ← h₂]
      abel
    · change p.2 = b + b - a
      rw [← h₁, ← h₂]
      abel

private theorem re_mul_swap (x y : ℍ) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem reductive (q : U) (x : ℍ) (hx : pure x) :
    pure (adjoint q x) ∧
      horizontal (adjoint q x) = (adjoint q (horizontal x).1, adjoint q (horizontal x).2) := by
  refine ⟨?_, ?_⟩
  · have h : (↑q⁻¹ : ℍ) * (q : ℍ) = 1 :=
      congrArg (fun u : U => (u : ℍ)) (inv_mul_cancel q)
    change ((q : ℍ) * x * (↑q⁻¹ : ℍ)).re = 0
    rw [re_mul_swap ((q : ℍ) * x) _, ← mul_assoc, h, one_mul]
    exact hx
  · simp [horizontal, adjoint, mul_add, add_mul]

private def qi : ℍ := ⟨0, 1, 0, 0⟩

private def qj : ℍ := ⟨0, 0, 1, 0⟩

private theorem norm_qi : ‖qi‖ = 1 := by
  have h : Quaternion.normSq qi = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [qi]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg qi]

private theorem norm_qj : ‖qj‖ = 1 := by
  have h : Quaternion.normSq qj = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [qj]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg qj]

private theorem exp_polar (u : ℍ) (hu : pure u) (hn : ‖u‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    exp (t • u) = (Real.cos t : ℍ) + Real.sin t • u := by
  have hp : (t • u).re = 0 := by simp [Quaternion.re_smul, show u.re = 0 from hu]
  have hnorm : ‖t • u‖ = t := by simp [norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [Quaternion.exp_of_re_eq_zero _ hp, hnorm, smul_smul]
  by_cases hz : t = 0
  · simp [hz]
  · rw [div_mul_cancel₀ _ hz]

private theorem exp_surj (q : U) : ∃ x : ℍ, pure x ∧ exp x = (q : ℍ) := by
  classical
  let a := (q : ℍ)
  let r := Real.arccos a.re
  have hnorm : ‖a.im‖ ^ 2 + a.re ^ 2 = 1 := by
    have hn := sqNormU q
    change Quaternion.normSq a = 1 at hn
    rw [sq ‖a.im‖, ← Quaternion.normSq_eq_norm_mul_self]
    simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im,
      Quaternion.imJ_im, Quaternion.imK_im, zero_pow (by decide : 2 ≠ 0), zero_add] at hn ⊢
    linarith
  have hc : Real.cos r = a.re := by
    apply Real.cos_arccos <;> nlinarith [sq_nonneg ‖a.im‖]
  have hs : Real.sin r = ‖a.im‖ := by
    rw [Real.sin_arccos, show 1 - a.re ^ 2 = ‖a.im‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  let u : ℍ := if a.im = 0 then qi else ‖a.im‖⁻¹ • a.im
  have hu : pure u := by
    by_cases hh : a.im = 0 <;> simp [u, pure, hh, qi, Quaternion.re_smul]
  have hun : ‖u‖ = 1 := by
    by_cases hh : a.im = 0
    · simp [u, hh, norm_qi]
    · simp [u, hh, norm_smul, norm_inv]
  have huim : Real.sin r • u = a.im := by
    rw [hs]
    by_cases hh : a.im = 0
    · simp [u, hh]
    · simp [u, hh, smul_smul]
  refine ⟨r • u, ?_, ?_⟩
  · simp [pure, Quaternion.re_smul, show u.re = 0 from hu]
  · rw [exp_polar u hu hun r (Real.arccos_nonneg _), hc, huim]
    exact Quaternion.re_add_im a

private theorem exponential_slice :
    exponentialImage = Set.range (fun q : U => (((slice q).1 : ℍ), (q : ℍ))) := by
  let : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hn : ‖exp x‖ = 1 := by simp [Quaternion.norm_exp, show x.re = 0 from hx]
    let q : U := ⟨exp x, mem_sphere_zero_iff_norm.mpr hn⟩
    exact ⟨q, Prod.ext (exp_add_of_commute (Commute.refl x)).symm rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hx, he⟩ := exp_surj q
    refine ⟨x, hx, Prod.ext ?_ he.symm⟩
    change (q : ℍ) * (q : ℍ) = exp (x + x)
    rw [exp_add_of_commute (Commute.refl x), he]

private theorem nonzeroCurvature :
    ∃ x y : ℍ, pure x ∧ pure y ∧ curvature x y ≠ 0 := by
  refine ⟨qi, qj, rfl, rfl, ?_⟩
  intro h
  have hk := congrArg (fun a : ℍ => a.imK) h
  simp only [curvature, productBracket, horizontal, bracket, Quaternion.imK_sub,
    Quaternion.imK_add, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add] at hk
  norm_num [qi, qj] at hk

private theorem slice_not_closed :
    ∃ p q : ℍ × ℍ, p ∈ exponentialImage ∧ q ∈ exponentialImage ∧
      p * q ∉ exponentialImage := by
  rw [exponential_slice]
  let i : U := ⟨qi, mem_sphere_zero_iff_norm.mpr norm_qi⟩
  let j : U := ⟨qj, mem_sphere_zero_iff_norm.mpr norm_qj⟩
  refine ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, ?_⟩
  rintro ⟨q, he⟩
  have h₂ : (q : ℍ) = qi * qj := congrArg Prod.snd he
  have h₁ : (q : ℍ) * (q : ℍ) = (qi * qi) * (qj * qj) := congrArg Prod.fst he
  rw [h₂] at h₁
  have hr := congrArg (fun a : ℍ => a.re) h₁
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] at hr
  norm_num [qi, qj] at hr

end

end OMA.S_mo_215549

open scoped Manifold ContDiff in
open OMA.S_mo_215549 in
theorem OMA.solution : type_of% @OMA.S_mo_215549.main := by
  have smoothId : ContMDiff (𝓡 3) (𝓡 3) ω (id : U → U) := contMDiff_id
  exact ⟨lieUnit, inferInstance, closedDiagonal, tangentSphere, tangentComplement,
    reductive, exponential_slice, (smoothId.mul smoothId).prodMk smoothId,
    smoothId.prodMk smoothId, ⟨decomposition, fun _ => rfl⟩, nonzeroCurvature,
    slice_not_closed⟩
