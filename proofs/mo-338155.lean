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
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    have := le_opNorm (π f) (single x.castSucc 1)
    have e : ∀ i, π f (single i 1) = single i (f (idx i)) := fun i => by
      ext j; by_cases h : j = i <;> simp [π, diagOp_apply, h]
    fin_cases x <;> simpa [e, idx] using this

private lemma isometry_π : Isometry π := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_diagOp_eq]

end OMA.P_mo_338155

open OMA.P_mo_338155 in
theorem OMA.solution : type_of% @OMA.S_mo_338155.main := by
  intro hall
  obtain ⟨T, hT⟩ := hall H (Fin 2) α π isometry_π
  let f₀ : C(Fin 2, ℂ) := ⟨fun x => if x = 0 then 1 else 0, continuous_of_discreteTopology⟩
  have h (i : Fin 3) (hi : i ≠ 0) : single i 1 = (T.symm (single i 1)).ofLp 0 • T (single 0 1) := by
    have e : ∀ u : H, π f₀ u = u.ofLp 0 • single 0 1 := fun u => by
      ext j; fin_cases j <;> simp [π, diagOp_apply, idx, f₀]
    have : π (f₀.comp (α.symm : C(Fin 2, Fin 2))) (single i 1) = single i 1 := by
      ext j; fin_cases i <;> fin_cases j <;> simp_all [π, diagOp_apply, idx, α, f₀]
    rw [← this, ← hT]
    simp [e]
  have a := congrArg (·.ofLp 1) (h 1 (by decide))
  have b := congrArg (·.ofLp 1) (h 2 (by decide))
  have c := congrArg (·.ofLp 2) (h 2 (by decide))
  simp at a b c
  rcases b with b | b <;> simp [b] at a c
