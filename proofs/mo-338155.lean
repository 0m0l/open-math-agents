import OMAStatements.S_mo_338155

open EuclideanSpace ContinuousLinearMap

namespace OMA.P_mo_338155

private abbrev H := EuclideanSpace ℂ (Fin 3)

private def idx (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

private def α : Fin 2 ≃ₜ Fin 2 where
  toEquiv := Equiv.swap (0 : Fin 2) 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private noncomputable def diagLin (f : C(Fin 2, ℂ)) : H →ₗ[ℂ] H where
  toFun v := WithLp.toLp 2 (fun i : Fin 3 => f (idx i) * v.ofLp i)
  map_add' u v := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp [mul_left_comm]

private noncomputable def diagOp (f : C(Fin 2, ℂ)) : H →L[ℂ] H :=
  (diagLin f).toContinuousLinearMap

private lemma diagOp_apply (f : C(Fin 2, ℂ)) (v : H) (i : Fin 3) :
    (diagOp f v).ofLp i = f (idx i) * v.ofLp i := rfl

private noncomputable def π : C(Fin 2, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := diagOp
  map_one' := by
    ext v i
    simp [diagOp_apply]
  map_mul' f g := by
    ext v i
    simp [diagOp_apply, mul_assoc]
  map_zero' := by
    ext v i
    simp [diagOp_apply]
  map_add' f g := by
    ext v i
    simp [diagOp_apply, add_mul]
  commutes' c := by
    ext v i
    simp [diagOp_apply, Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro w
    rw [star_eq_adjoint, adjoint_inner_left]
    simp only [inner_eq_star_dotProduct, dotProduct, Pi.star_apply, diagOp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_left_comm, mul_comm]

private lemma norm_diagOp_eq (f : C(Fin 2, ℂ)) : ‖π f‖ = ‖f‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg f) fun v => ?_
    have hsq : ‖π f v‖ ^ 2 ≤ (‖f‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, norm_sq_eq, norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖f (idx i) * v.ofLp i‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖v.ofLp i‖ ^ 2
      rw [norm_mul, mul_pow]
      have hle := ContinuousMap.norm_coe_le_norm f (idx i)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)
    nlinarith [norm_nonneg (π f v), mul_nonneg (norm_nonneg f) (norm_nonneg v)]
  · rw [ContinuousMap.norm_le _ (norm_nonneg (π f))]
    intro x
    fin_cases x
    · let e₀ : H := single (0 : Fin 3) (1 : ℂ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hle := le_opNorm (π f) e₀
      rw [he₀, mul_one] at hle
      have hnorm : ‖π f e₀‖ = ‖f 0‖ := by
        have hsq : ‖π f e₀‖ ^ 2 = ‖f 0‖ ^ 2 := by
          rw [norm_sq_eq]
          simp [Fin.sum_univ_three, π, diagOp_apply, e₀, idx]
        nlinarith [norm_nonneg (π f e₀), norm_nonneg (f 0)]
      rwa [hnorm] at hle
    · let e₁ : H := single (1 : Fin 3) (1 : ℂ)
      have he₁ : ‖e₁‖ = 1 := by simp [e₁]
      have hle := le_opNorm (π f) e₁
      rw [he₁, mul_one] at hle
      have hnorm : ‖π f e₁‖ = ‖f 1‖ := by
        have hsq : ‖π f e₁‖ ^ 2 = ‖f 1‖ ^ 2 := by
          rw [norm_sq_eq]
          simp [Fin.sum_univ_three, π, diagOp_apply, e₁, idx]
        nlinarith [norm_nonneg (π f e₁), norm_nonneg (f 1)]
      rwa [hnorm] at hle

private lemma isometry_π : Isometry π := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_diagOp_eq]

end OMA.P_mo_338155

theorem OMA.solution : type_of% @OMA.S_mo_338155.main := by
  intro hall
  obtain ⟨T, hT⟩ :=
    hall OMA.P_mo_338155.H (Fin 2) OMA.P_mo_338155.α OMA.P_mo_338155.π OMA.P_mo_338155.isometry_π
  let f₀ : C(Fin 2, ℂ) := ⟨fun x => if x = 0 then 1 else 0, continuous_of_discreteTopology⟩
  have hf₀_eq := hT f₀
  let e₀ : OMA.P_mo_338155.H := single (0 : Fin 3) (1 : ℂ)
  let e₁ : OMA.P_mo_338155.H := single (1 : Fin 3) (1 : ℂ)
  let e₂ : OMA.P_mo_338155.H := single (2 : Fin 3) (1 : ℂ)
  have hpi_rank1 : ∀ u : OMA.P_mo_338155.H,
      OMA.P_mo_338155.π f₀ u = (u.ofLp 0) • e₀ := by
    intro u
    ext i
    fin_cases i <;> simp [OMA.P_mo_338155.π, OMA.P_mo_338155.diagOp_apply, OMA.P_mo_338155.idx, f₀, e₀]
  have hfix₁ : OMA.P_mo_338155.π (f₀.comp (OMA.P_mo_338155.α.symm : C(Fin 2, Fin 2))) e₁ = e₁ := by
    ext i
    fin_cases i <;> simp [OMA.P_mo_338155.π, OMA.P_mo_338155.diagOp_apply, OMA.P_mo_338155.idx,
      OMA.P_mo_338155.α, f₀, e₁]
  have hfix₂ : OMA.P_mo_338155.π (f₀.comp (OMA.P_mo_338155.α.symm : C(Fin 2, Fin 2))) e₂ = e₂ := by
    ext i
    fin_cases i <;> simp [OMA.P_mo_338155.π, OMA.P_mo_338155.diagOp_apply, OMA.P_mo_338155.idx,
      OMA.P_mo_338155.α, f₀, e₂]
  let c₁ : ℂ := (T.symm e₁).ofLp 0
  let c₂ : ℂ := (T.symm e₂).ofLp 0
  have he₁_eq : e₁ = c₁ • T e₀ := by
    have h1 := congrArg (fun A : OMA.P_mo_338155.H →L[ℂ] OMA.P_mo_338155.H => A e₁) hf₀_eq
    rw [hfix₁] at h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    rw [hpi_rank1, map_smul] at h1
    exact h1.symm
  have he₂_eq : e₂ = c₂ • T e₀ := by
    have h2 := congrArg (fun A : OMA.P_mo_338155.H →L[ℂ] OMA.P_mo_338155.H => A e₂) hf₀_eq
    rw [hfix₂] at h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h2
    rw [hpi_rank1, map_smul] at h2
    exact h2.symm
  have hlin : c₂ • e₁ - c₁ • e₂ = 0 := by
    rw [he₁_eq, he₂_eq, smul_smul, smul_smul, mul_comm c₂ c₁, sub_self]
  have hc₂ : c₂ = 0 := by
    have hcoord := congrArg (fun v : OMA.P_mo_338155.H => v.ofLp 1) hlin
    simpa [e₁, e₂] using hcoord
  have he₂_zero : e₂ = 0 := by
    rw [he₂_eq, hc₂, zero_smul]
  have hcoord := congrArg (fun v : OMA.P_mo_338155.H => v.ofLp 2) he₂_zero
  simp [e₂] at hcoord
