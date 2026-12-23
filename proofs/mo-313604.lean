import OMAStatements.S_mo_313604

namespace OMA_Helpers

open Submodule

lemma proj_add_proj_orth {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (K.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) +
      (Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) = x := by
  have h := Submodule.starProjection_orthogonal_val (K := K) x
  change (K.starProjection x) + (Kᗮ.starProjection x) = x
  rw [h, add_sub_cancel]

lemma exists_isometry_map_eq {n : ℕ} (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ Q) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Submodule.map U.toLinearMap P = Q := by
  have hdim_orth : Module.finrank ℝ Pᗮ = Module.finrank ℝ Qᗮ := by
    have hP := Submodule.finrank_add_finrank_orthogonal P
    have hQ := Submodule.finrank_add_finrank_orthogonal Q
    omega
  let bP := stdOrthonormalBasis ℝ P
  let bQ := stdOrthonormalBasis ℝ Q
  let bP' := stdOrthonormalBasis ℝ Pᗮ
  let bQ' := stdOrthonormalBasis ℝ Qᗮ
  let e1 : P ≃ₗᵢ[ℝ] Q := bP.equiv bQ (finCongr hdim)
  let e2 : Pᗮ ≃ₗᵢ[ℝ] Qᗮ := bP'.equiv bQ' (finCongr hdim_orth)
  let toFunL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.subtype.comp (e1.toLinearMap.comp P.orthogonalProjectionOnto.toLinearMap) +
    Qᗮ.subtype.comp (e2.toLinearMap.comp Pᗮ.orthogonalProjectionOnto.toLinearMap)
  let invFunL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    P.subtype.comp (e1.symm.toLinearMap.comp Q.orthogonalProjectionOnto.toLinearMap) +
    Pᗮ.subtype.comp (e2.symm.toLinearMap.comp Qᗮ.orthogonalProjectionOnto.toLinearMap)
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n), ‖toFunL x‖ = ‖x‖ := by
    intro x
    have horth1 : inner ℝ ((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n))
        ((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n)) = 0 :=
      (e2 (Pᗮ.orthogonalProjectionOnto x)).2 _ (e1 (P.orthogonalProjectionOnto x)).2
    have horth2 : inner ℝ ((P.orthogonalProjectionOnto x : P) : EuclideanSpace ℝ (Fin n))
        ((Pᗮ.orthogonalProjectionOnto x : Pᗮ) : EuclideanSpace ℝ (Fin n)) = 0 :=
      (Pᗮ.orthogonalProjectionOnto x).2 _ (P.orthogonalProjectionOnto x).2
    have hsq1 : ‖toFunL x‖ ^ 2 =
        ‖((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ‖((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      change ‖((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n)) +
        ((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = _
      rw [norm_add_sq_real, horth1]
      ring
    have hsq2 : ‖x‖ ^ 2 =
        ‖((P.orthogonalProjectionOnto x : P) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ‖((Pᗮ.orthogonalProjectionOnto x : Pᗮ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      conv_lhs => rw [← proj_add_proj_orth P x]
      rw [norm_add_sq_real, horth2]
      ring
    have hnorm_e1 : ‖((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n))‖ =
        ‖((P.orthogonalProjectionOnto x : P) : EuclideanSpace ℝ (Fin n))‖ := e1.norm_map _
    have hnorm_e2 : ‖((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n))‖ =
        ‖((Pᗮ.orthogonalProjectionOnto x : Pᗮ) : EuclideanSpace ℝ (Fin n))‖ := e2.norm_map _
    have hsq : ‖toFunL x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hsq1, hsq2, hnorm_e1, hnorm_e2]
    nlinarith [norm_nonneg (toFunL x), norm_nonneg x]
  have hleft : ∀ x : EuclideanSpace ℝ (Fin n), invFunL (toFunL x) = x := by
    intro x
    have hQ1 : Q.orthogonalProjectionOnto (toFunL x) = e1 (P.orthogonalProjectionOnto x) := by
      change Q.orthogonalProjectionOnto (((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n)) +
        ((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n))) = _
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (e2 (Pᗮ.orthogonalProjectionOnto x)).2, add_zero]
    have hQ2 : Qᗮ.orthogonalProjectionOnto (toFunL x) = e2 (Pᗮ.orthogonalProjectionOnto x) := by
      change Qᗮ.orthogonalProjectionOnto (((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n)) +
        ((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n))) = _
      have h1mem : ((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n)) ∈ Qᗮᗮ :=
        Submodule.le_orthogonal_orthogonal Q (e1 (P.orthogonalProjectionOnto x)).2
      rw [map_add,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h1mem,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
    change ((e1.symm (Q.orthogonalProjectionOnto (toFunL x)) : P) : EuclideanSpace ℝ (Fin n)) +
      ((e2.symm (Qᗮ.orthogonalProjectionOnto (toFunL x)) : Pᗮ) : EuclideanSpace ℝ (Fin n)) = x
    rw [hQ1, hQ2, e1.symm_apply_apply, e2.symm_apply_apply]
    exact proj_add_proj_orth P x
  have hright : ∀ y : EuclideanSpace ℝ (Fin n), toFunL (invFunL y) = y := by
    intro y
    have hP1 : P.orthogonalProjectionOnto (invFunL y) = e1.symm (Q.orthogonalProjectionOnto y) := by
      change P.orthogonalProjectionOnto (((e1.symm (Q.orthogonalProjectionOnto y) : P) : EuclideanSpace ℝ (Fin n)) +
        ((e2.symm (Qᗮ.orthogonalProjectionOnto y) : Pᗮ) : EuclideanSpace ℝ (Fin n))) = _
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (e2.symm (Qᗮ.orthogonalProjectionOnto y)).2, add_zero]
    have hP2 : Pᗮ.orthogonalProjectionOnto (invFunL y) = e2.symm (Qᗮ.orthogonalProjectionOnto y) := by
      change Pᗮ.orthogonalProjectionOnto (((e1.symm (Q.orthogonalProjectionOnto y) : P) : EuclideanSpace ℝ (Fin n)) +
        ((e2.symm (Qᗮ.orthogonalProjectionOnto y) : Pᗮ) : EuclideanSpace ℝ (Fin n))) = _
      have h1mem : ((e1.symm (Q.orthogonalProjectionOnto y) : P) : EuclideanSpace ℝ (Fin n)) ∈ Pᗮᗮ :=
        Submodule.le_orthogonal_orthogonal P (e1.symm (Q.orthogonalProjectionOnto y)).2
      rw [map_add,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h1mem,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
    change ((e1 (P.orthogonalProjectionOnto (invFunL y)) : Q) : EuclideanSpace ℝ (Fin n)) +
      ((e2 (Pᗮ.orthogonalProjectionOnto (invFunL y)) : Qᗮ) : EuclideanSpace ℝ (Fin n)) = y
    rw [hP1, hP2, e1.apply_symm_apply, e2.apply_symm_apply]
    exact proj_add_proj_orth Q y
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := toFunL
      invFun := invFunL
      left_inv := hleft
      right_inv := hright
      norm_map' := hnorm }
  refine ⟨U, ?_⟩
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hxP, rfl⟩
    change ((e1 (P.orthogonalProjectionOnto x) : Q) : EuclideanSpace ℝ (Fin n)) +
      ((e2 (Pᗮ.orthogonalProjectionOnto x) : Qᗮ) : EuclideanSpace ℝ (Fin n)) ∈ Q
    have h0 : Pᗮ.orthogonalProjectionOnto x = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.le_orthogonal_orthogonal P hxP)
    rw [h0, map_zero, Submodule.coe_zero, add_zero]
    exact (e1 (P.orthogonalProjectionOnto x)).2
  · intro hyQ
    refine ⟨((e1.symm ⟨y, hyQ⟩ : P) : EuclideanSpace ℝ (Fin n)), (e1.symm ⟨y, hyQ⟩).2, ?_⟩
    change ((e1 (P.orthogonalProjectionOnto ((e1.symm ⟨y, hyQ⟩ : P) : EuclideanSpace ℝ (Fin n))) : Q) : EuclideanSpace ℝ (Fin n)) +
      ((e2 (Pᗮ.orthogonalProjectionOnto ((e1.symm ⟨y, hyQ⟩ : P) : EuclideanSpace ℝ (Fin n))) : Qᗮ) : EuclideanSpace ℝ (Fin n)) = y
    have h0 : Pᗮ.orthogonalProjectionOnto ((e1.symm ⟨y, hyQ⟩ : P) : EuclideanSpace ℝ (Fin n)) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.le_orthogonal_orthogonal P (e1.symm ⟨y, hyQ⟩).2)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, h0, map_zero,
      Submodule.coe_zero, add_zero, e1.apply_symm_apply]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_313604.main := by
  refine ⟨fun n P Q hdim => exists_isometry_map_eq P Q hdim, ?_⟩
  intro n K hInv P Q
  obtain ⟨U, hU⟩ := exists_isometry_map_eq P.1 Q.1 (P.2.trans Q.2.symm)
  exact hInv U P Q hU
