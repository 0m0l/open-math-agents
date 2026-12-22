import OMAStatements.S_mo_108188

/-
Crux (Dvoretzky–Rogers finite ellipsoid estimate).
For every complex normed space X with ¬ FiniteDimensional ℂ X and every n : ℕ,
there exists φ : Fin n → (X →L[ℂ] ℂ) such that
(∀ j : Fin n, (1/3 : ℝ) ≤ ‖φ j‖) and
(∀ x : X, (∑ j : Fin n, ‖φ j x‖ ^ 2) ≤ ‖x‖ ^ 2).
-/

open scoped BigOperators TensorProduct InnerProductSpace
open Module Submodule OMA.S_mo_108188

private theorem detStretch {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] (V : Submodule ℂ D)
    (hV : finrank ℂ V < finrank ℂ Vᗮ) :
    1 < ‖LinearMap.det (((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ D +
      (3 / 2 : ℂ) • Vᗮ.starProjection).toLinearMap)‖ := by
  let e := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal
  let S := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ D + (3 / 2 : ℂ) • Vᗮ.starProjection
  have he (x : V × Vᗮ) : e x = (x.1 : D) + (x.2 : D) := rfl
  have hzero (x : V) : Vᗮ.starProjection (x : D) = 0 := by
    exact (Vᗮ.starProjection_apply_eq_zero_iff).2 (V.le_orthogonal_orthogonal x.property)
  have hself (x : Vᗮ) : Vᗮ.starProjection (x : D) = x :=
    Vᗮ.starProjection_eq_self_iff.mpr x.property
  let F : (V × Vᗮ) →ₗ[ℂ] V × Vᗮ :=
    LinearMap.prodMap ((1/2 : ℂ) • LinearMap.id) ((2 : ℂ) • LinearMap.id)
  have hS : S.toLinearMap = (e : _ →ₗ[ℂ] _) ∘ₗ F ∘ₗ (e.symm : _ →ₗ[ℂ] _) := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [he, he]
    simp only [S, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_add, hzero, hself, zero_add, F, LinearMap.prodMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, smul_add]
    rw [add_assoc, ← add_smul]
    norm_num
  change 1 < ‖LinearMap.det S.toLinearMap‖
  rw [hS, LinearMap.det_conj, LinearMap.det_prodMap]
  simp only [LinearMap.det_smul, LinearMap.det_id, mul_one, norm_mul, norm_pow, norm_div,
    norm_one, Complex.norm_two]
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
  simpa using (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hV)

private theorem largeOnComplement {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : D →L[ℂ] E) (L : D →L[ℂ] D)
    (hL : ‖J.comp L‖ ≤ 1) (hdet : 0 < ‖LinearMap.det L.toLinearMap‖)
    (hmax : ∀ M : D →L[ℂ] D, ‖J.comp M‖ ≤ 1 →
      ‖LinearMap.det M.toLinearMap‖ ≤ ‖LinearMap.det L.toLinearMap‖)
    (V : Submodule ℂ D) (hV : finrank ℂ V < finrank ℂ Vᗮ) :
    ∃ x ∈ Vᗮ, ‖x‖ = 1 ∧ (1/3 : ℝ) ≤ ‖J (L x)‖ := by
  by_contra! h
  let G := J.comp L
  have hR : ‖G.comp Vᗮ.subtypeL‖ ≤ (1/3 : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
    intro x hx
    exact (h x x.property hx).le
  let S := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ D + (3 / 2 : ℂ) • Vᗮ.starProjection
  have hcomp : ‖J.comp (L.comp S)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖G (S x)‖ ≤ 1 * ‖x‖
    have h₁ := G.le_of_opNorm_le hL x
    have h₂ := (G.comp Vᗮ.subtypeL).le_of_opNorm_le hR (Vᗮ.orthogonalProjectionOnto x)
    have h₃ := Vᗮ.norm_orthogonalProjectionOnto_apply_le x
    change ‖G (Vᗮ.starProjection x)‖ ≤ 1 / 3 * ‖Vᗮ.orthogonalProjectionOnto x‖ at h₂
    simp only [S, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_div, norm_one, Complex.norm_two, Complex.norm_ofNat]
    linarith
  have hb := hmax (L.comp S) hcomp
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, norm_mul] at hb
  have hc := detStretch V hV
  exact (not_lt_of_ge hb) (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hc hdet)

private theorem maxDetContraction {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : D →L[ℂ] E) (hJ : Function.Injective J) :
    ∃ L : D →L[ℂ] D, ‖J.comp L‖ ≤ 1 ∧ 0 < ‖LinearMap.det L.toLinearMap‖ ∧
      ∀ M : D →L[ℂ] D, ‖J.comp M‖ ≤ 1 →
        ‖LinearMap.det M.toLinearMap‖ ≤ ‖LinearMap.det L.toLinearMap‖ := by
  obtain ⟨K, -, hK⟩ := J.toLinearMap.injective_iff_antilipschitz.mp hJ
  let S : Set (D →L[ℂ] D) := {L | ‖J.comp L‖ ≤ 1}
  have hclosed : IsClosed S := by
    apply isClosed_le _ continuous_const
    exact ((ContinuousLinearMap.compL ℂ D D E J).continuous).norm
  have hsubset : S ⊆ Metric.closedBall 0 (K : ℝ) := by
    intro M hM
    change ‖J.comp M‖ ≤ 1 at hM
    rw [mem_closedBall_zero_iff]
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro x
    have h := hK.le_mul_dist (M x) 0
    simp only [dist_zero_right, LinearMap.map_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simpa using (J.comp M).le_of_opNorm_le hM x
  letI := FiniteDimensional.proper_rclike ℂ (D →L[ℂ] D)
  have hcompact := (isCompact_closedBall (0 : D →L[ℂ] D) (K : ℝ)).of_isClosed_subset hclosed hsubset
  let c : ℝ := (‖J‖ + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let M : D →L[ℂ] D := (c : ℂ) • ContinuousLinearMap.id ℂ D
  have hM : M ∈ S := by
    change ‖J.comp M‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc]
    have hb : c * ‖J‖ ≤ 1 := by
      dsimp [c]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    calc
      c * ‖J x‖ ≤ c * (‖J‖ * ‖x‖) := mul_le_mul_of_nonneg_left (J.le_opNorm x) hc.le
      _ ≤ 1 * ‖x‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  obtain ⟨L, hL, hmax⟩ := hcompact.exists_isMaxOn ⟨M, hM⟩
    (ContinuousLinearMap.continuous_det.norm.continuousOn)
  refine ⟨L, hL, ?_, fun N hN => hmax hN⟩
  apply lt_of_lt_of_le _ (hmax hM)
  change 0 < ‖LinearMap.det M.toLinearMap‖
  simp only [M, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul, LinearMap.det_id, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc]
  positivity

private theorem orthonormalLarge {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : D →L[ℂ] E) (L : D →L[ℂ] D)
    (hL : ‖J.comp L‖ ≤ 1) (hdet : 0 < ‖LinearMap.det L.toLinearMap‖)
    (hmax : ∀ M : D →L[ℂ] D, ‖J.comp M‖ ≤ 1 →
      ‖LinearMap.det M.toLinearMap‖ ≤ ‖LinearMap.det L.toLinearMap‖)
    (k : ℕ) (hk : 2*k ≤ finrank ℂ D) :
    ∃ v : Fin k → D, Orthonormal ℂ v ∧ ∀ i, (1/3 : ℝ) ≤ ‖J (L (v i))‖ := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun {i} => i.elim0⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨v, hv, hgood⟩ := ih (by omega)
    let V := Submodule.span ℂ (Set.range v)
    have hd : finrank ℂ V = k := by
      simpa [V] using finrank_span_eq_card hv.linearIndependent
    have hsum := V.finrank_add_finrank_orthogonal
    obtain ⟨x, hx, hnorm, hgoodx⟩ := largeOnComplement J L hL hdet hmax V (by omega)
    have hortho (i : Fin k) : ⟪v i, x⟫_ℂ = 0 := hx _ (subset_span (Set.mem_range_self i))
    refine ⟨Fin.cons x v, ?_, ?_⟩
    · rw [orthonormal_iff_ite] at hv ⊢
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [inner_self_eq_norm_sq_to_K, hnorm]
        · simpa [Ne.symm (Fin.succ_ne_zero j')] using (inner_eq_zero_symm.mp (hortho j'))
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [Fin.succ_ne_zero] using hortho i'
        · simpa using hv i' j'
    · intro i
      exact Fin.cases hgoodx hgood i

private theorem dualFamilies (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (n : ℕ) :
    ∃ φ : Fin n → (X →L[ℂ] ℂ), (∀ j, (1/3 : ℝ) ≤ ‖φ j‖) ∧
      ∀ x : X, (∑ j, ‖φ j x‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  classical
  have hinf : ¬ FiniteDimensional ℂ (X →L[ℂ] ℂ) := by
    intro hh
    let e : (StrongDual ℂ (StrongDual ℂ X)) →ₗ[ℂ] Module.Dual ℂ (StrongDual ℂ X) :=
      ContinuousLinearMap.coeLM ℂ
    have he : Function.Injective e := fun f g h => ContinuousLinearMap.ext
      (fun x => LinearMap.congr_fun h x)
    exact hX (FiniteDimensional.of_injective
      (e.comp (NormedSpace.inclusionInDoubleDual ℂ X).toLinearMap)
      (he.comp (NormedSpace.inclusionInDoubleDualLi (E := X) ℂ).injective))
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ (X →L[ℂ] ℂ) :=
    not_lt.mp (fun h => hinf (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_lt_aleph0 (n := 2*n)).le.trans hrank)
  let D := EuclideanSpace ℂ (Fin (2*n))
  let b := (EuclideanSpace.basisFun (Fin (2*n)) ℂ).toBasis
  let J : D →L[ℂ] (X →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap (b.constr ℂ w)
  have hJ : Function.Injective J := b.injective_constr_of_linearIndependent hw
  obtain ⟨L, hL, hdet, hmax⟩ := maxDetContraction J hJ
  obtain ⟨v, hv, hgood⟩ := orthonormalLarge J L hL hdet hmax n
    (by simp [D, finrank_euclideanSpace_fin])
  refine ⟨fun j => J (L (v j)), hgood, ?_⟩
  intro x
  let g : D →L[ℂ] ℂ := (NormedSpace.inclusionInDoubleDual ℂ X x).comp (J.comp L)
  have hg : ‖g‖ ≤ ‖x‖ := calc
    ‖g‖ ≤ ‖NormedSpace.inclusionInDoubleDual ℂ X x‖ * ‖J.comp L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖x‖ := by
      calc
        _ ≤ ‖NormedSpace.inclusionInDoubleDual ℂ X x‖ * 1 :=
          mul_le_mul_of_nonneg_left hL (norm_nonneg (NormedSpace.inclusionInDoubleDual ℂ X x))
        _ ≤ ‖x‖ := by simpa using NormedSpace.double_dual_bound ℂ X x
  let y := (InnerProductSpace.toDual ℂ D).symm g
  have hy : ‖y‖ ≤ ‖x‖ := ((InnerProductSpace.toDual ℂ D).symm.norm_map g).le.trans hg
  calc
    (∑ j, ‖J (L (v j)) x‖ ^ 2) = ∑ j, ‖⟪v j, y⟫_ℂ‖ ^ 2 := by
      congr 1
      ext j
      rw [← norm_inner_symm]
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    _ ≤ ‖y‖ ^ 2 := hv.sum_inner_products_le y
    _ ≤ ‖x‖ ^ 2 := by gcongr

section
variable {A B Z : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem projectivePure (a : A) (b : B) :
    projectiveNorm (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖ := by
  apply csInf_le
  · use 0
    rintro r ⟨n, x, y, -, rfl⟩
    positivity
  · exact ⟨1, fun _ => a, fun _ => b, by simp, by simp⟩

private noncomputable def tensorFunctional (p : A →L[ℂ] ℂ) (q : B →L[ℂ] ℂ) :
    (A ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (p.toLinearMap.smulRight q.toLinearMap)

private theorem tensorFunctional_apply (p : A →L[ℂ] ℂ) (q : B →L[ℂ] ℂ) (a : A) (b : B) :
    tensorFunctional p q (a ⊗ₜ[ℂ] b) = p a * q b := by
  rfl

private theorem tensorWeightedBound {n : ℕ}
    (p : Fin n → A →L[ℂ] ℂ) (q : Fin n → B →L[ℂ] ℂ)
    (hp : ∀ a, (∑ j, ‖p j a‖ ^ 2) ≤ ‖a‖ ^ 2)
    (hq : ∀ b, (∑ j, ‖q j b‖ ^ 2) ≤ ‖b‖ ^ 2)
    (c : Fin n → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) (t : A ⊗[ℂ] B) :
    ‖(∑ j, c j • tensorFunctional (p j) (q j)) t‖ ≤ projectiveNorm t := by
  let g : (A ⊗[ℂ] B) →ₗ[ℂ] ℂ := ∑ j, c j • tensorFunctional (p j) (q j)
  have hpure (a : A) (b : B) : ‖g (a ⊗ₜ[ℂ] b)‖ ≤ ‖a‖ * ‖b‖ := by
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, tensorFunctional_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ ∑ j, ‖p j a‖ * ‖q j b‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa using mul_le_mul_of_nonneg_right (hc j)
          (mul_nonneg (norm_nonneg (p j a)) (norm_nonneg (q j b)))
      _ ≤ √(∑ j, ‖p j a‖ ^ 2) * √(∑ j, ‖q j b‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ ‖a‖ * ‖b‖ := by
        gcongr
        · simpa using Real.sqrt_le_sqrt (hp a)
        · simpa using Real.sqrt_le_sqrt (hq b)
  change ‖g t‖ ≤ projectiveNorm t
  apply le_csInf
  · obtain ⟨m, a, b, ht⟩ := TensorProduct.exists_sum_tmul_eq t
    exact ⟨_, m, a, b, ht.symm, rfl⟩
  · rintro r ⟨m, a, b, rfl, rfl⟩
    rw [map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpure _ _)

private theorem exists_unit_apply_gt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (p : D →L[ℂ] ℂ) (c : ℝ) (hc : 0 ≤ c) (hp : c < ‖p‖) :
    ∃ x, ‖x‖ = 1 ∧ c < ‖p x‖ := by
  by_contra! h
  exact hp.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm hc h)

private theorem transferredFamilies {n : ℕ}
    (f : (A ⊗[ℂ] B) →ₗ[ℂ] Z) (hd : DenseRange f) (C : ℝ) (hC : 0 < C)
    (hf : ∀ t, projectiveNorm t ≤ C * ‖f t‖ ∧ ‖f t‖ ≤ C * projectiveNorm t)
    (p : Fin n → A →L[ℂ] ℂ) (q : Fin n → B →L[ℂ] ℂ)
    (hp : ∀ a, (∑ j, ‖p j a‖ ^ 2) ≤ ‖a‖ ^ 2)
    (hq : ∀ b, (∑ j, ‖q j b‖ ^ 2) ≤ ‖b‖ ^ 2)
    (hp' : ∀ j, (1/3 : ℝ) ≤ ‖p j‖) (hq' : ∀ j, (1/3 : ℝ) ≤ ‖q j‖) :
    ∃ G : Fin n → Z →L[ℂ] ℂ, (∀ j, 1 / (16*C) ≤ ‖G j‖) ∧
      ∀ c : Fin n → ℂ, (∀ j, ‖c j‖ ≤ 1) → ‖∑ j, c j • G j‖ ≤ C := by
  classical
  let g : Fin n → (A ⊗[ℂ] B) →ₗ[ℂ] ℂ := fun j => tensorFunctional (p j) (q j)
  have hg j (t : A ⊗[ℂ] B) : ‖g j t‖ ≤ C * ‖f t‖ := by
    have hb := tensorWeightedBound p q hp hq (fun i => if i = j then 1 else 0)
      (fun i => by split <;> simp) t
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hb
    exact hb.trans (hf t).1
  let G : Fin n → Z →L[ℂ] ℂ := fun j => (g j).extendOfNorm f
  have hG j (t : A ⊗[ℂ] B) : G j (f t) = g j t :=
    LinearMap.extendOfNorm_eq hd ⟨C, hg j⟩ t
  refine ⟨G, ?_, ?_⟩
  · intro j
    obtain ⟨a, ha, hap⟩ := exists_unit_apply_gt (p j) (1/4) (by norm_num)
      ((by norm_num : (1/4 : ℝ) < 1/3).trans_le (hp' j))
    obtain ⟨b, hb, hbq⟩ := exists_unit_apply_gt (q j) (1/4) (by norm_num)
      ((by norm_num : (1/4 : ℝ) < 1/3).trans_le (hq' j))
    have hfab : ‖f (a ⊗ₜ[ℂ] b)‖ ≤ C := by
      refine (hf _).2.trans ?_
      have h := mul_le_mul_of_nonneg_left (projectivePure a b) hC.le
      simpa [ha, hb] using h
    have hlow : (1/16 : ℝ) ≤ ‖G j (f (a ⊗ₜ[ℂ] b))‖ := by
      rw [hG, show g j (a ⊗ₜ[ℂ] b) = p j a * q j b from tensorFunctional_apply .., norm_mul]
      calc
        (1/16 : ℝ) = (1/4) * (1/4) := by norm_num
        _ ≤ ‖p j a‖ * ‖q j b‖ := by gcongr
    have hhigh := (G j).le_opNorm (f (a ⊗ₜ[ℂ] b))
    have h := hlow.trans (hhigh.trans (mul_le_mul_of_nonneg_left hfab (norm_nonneg _)))
    apply (div_le_iff₀ (by positivity : 0 < 16 * C)).2
    nlinarith
  · intro c hc
    let F : Z →L[ℂ] ℂ := ∑ j, c j • G j
    apply F.opNorm_le_bound hC.le
    intro z
    refine hd.induction_on (p := fun y => ‖F y‖ ≤ C * ‖y‖) z
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro t
    calc
      ‖F (f t)‖ = ‖(∑ j, c j • g j) t‖ := by
        simp only [F, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hG,
          LinearMap.sum_apply, LinearMap.smul_apply]
      _ ≤ projectiveNorm t := tensorWeightedBound p q hp hq c hc t
      _ ≤ C * ‖f t‖ := (hf t).1
end


private def signScalar (b : Bool) : ℂ := if b then 1 else -1

private theorem signScalar_true : signScalar true = 1 := rfl
private theorem signScalar_false : signScalar false = -1 := rfl

private theorem signNorm (b : Bool) : ‖signScalar b‖ = 1 := by cases b <;> simp [signScalar]

section
variable {Z : Type*} [NormedRing Z] [NormedAlgebra ℂ Z]

private noncomputable def signedProduct :
    {n : ℕ} → (Fin n → Z) → (Fin n → Bool) → Z
  | 0, _, _ => 1
  | _ + 1, X, s => (1 + signScalar (s 0) • X 0) * signedProduct (Fin.tail X) (Fin.tail s)

private theorem sumSigns {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : (Fin (n+1) → Bool) → M) :
    (∑ s, F s) = ∑ s : Fin n → Bool, (F (Fin.cons true s) + F (Fin.cons false s)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F,
    Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool]
  rfl

private theorem sumHead (x y : Z) :
    (1 + x) * y + (1 + (-1 : ℂ) • x) * y = (2 : ℂ) • y := by
  simp only [add_mul, one_mul, neg_one_smul, neg_mul]
  module

private theorem signedSumHead (x y : Z) :
    (1 + x) * y - (1 - x) * y = (2 : ℂ) • (x * y) := by
  simp only [add_mul, sub_mul, one_mul]
  module

private theorem signedAverage {n : ℕ} (X : Fin n → Z) :
    (∑ s : Fin n → Bool, signedProduct X s) = (2 : ℂ)^n • (1 : Z) ∧
    ∀ j : Fin n, (∑ s : Fin n → Bool, signScalar (s j) • signedProduct X s) =
      (2 : ℂ)^n • X j := by
  induction n with
  | zero =>
    constructor
    · simp [signedProduct]
    · intro j
      exact j.elim0
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := ih (Fin.tail X)
    constructor
    · rw [sumSigns]
      simp only [signedProduct, Fin.cons_zero, Fin.tail_cons, signScalar, if_true, if_false,
        Bool.false_eq_true, one_smul, sumHead]
      rw [← Finset.smul_sum, h₀, smul_smul, pow_succ', mul_comm (2 : ℂ)]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [sumSigns]
        simp only [signedProduct, Fin.cons_zero, Fin.tail_cons, signScalar_true, signScalar_false,
          one_smul, neg_one_smul, ← sub_eq_add_neg, signedSumHead]
        rw [← Finset.smul_sum, ← Finset.mul_sum, h₀, mul_smul_comm, mul_one,
          smul_smul, pow_succ']
      · rw [sumSigns]
        simp only [signedProduct, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, signScalar_true,
          signScalar_false, one_smul, ← smul_add, sumHead]
        simp_rw [smul_comm (signScalar (_ : Bool)) (2 : ℂ)]
        rw [← Finset.smul_sum, h₁, smul_smul, pow_succ']
        rfl
end

section
variable {Z : Type*} [NormedRing Z] [NormedAlgebra ℂ Z] [StarRing Z] [CStarRing Z]
  [StarModule ℂ Z] [NormOneClass Z]

private theorem oneAddSkewBound (Y : Z) (hY : star Y = -Y)
    (r : ℝ) (hr : ‖Y‖ ≤ |r|) : ‖1 + Y‖ ≤ 1 + r^2 := by
  have hprod : star (1 + Y) * (1 + Y) = 1 - Y * Y := by
    rw [star_add, star_one, hY]
    noncomm_ring
  have hsq : ‖1 + Y‖ * ‖1 + Y‖ ≤ 1 + r^2 := calc
    _ = ‖star (1 + Y) * (1 + Y)‖ := CStarRing.norm_star_mul_self.symm
    _ ≤ 1 + ‖Y‖ * ‖Y‖ := by
      rw [hprod]
      calc
        ‖1 - Y * Y‖ ≤ ‖(1 : Z)‖ + ‖Y * Y‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_one]; exact add_le_add_right (norm_mul_le Y Y) _
    _ ≤ 1 + r^2 := by
      nlinarith [mul_le_mul hr hr (norm_nonneg Y) (abs_nonneg r), sq_abs r]
  by_contra! h
  have hge : 1 ≤ ‖1 + Y‖ := by nlinarith [sq_nonneg r]
  have := mul_le_mul_of_nonneg_left hge (norm_nonneg (1 + Y))
  nlinarith

private theorem signedProductBound {n : ℕ} (T : Fin n → Z)
    (hT : ∀ i, IsSelfAdjoint (T i)) (hTn : ∀ i, ‖T i‖ ≤ 1)
    (r : ℝ) (s : Fin n → Bool) :
    ‖signedProduct (fun j => ((r : ℂ) * Complex.I) • T j) s‖ ≤ (1+r^2)^n := by
  induction n with
  | zero => simp [signedProduct]
  | succ n ih =>
    change ‖(1 + signScalar (s 0) • (((r : ℂ) * Complex.I) • T 0)) *
      signedProduct (fun j => ((r : ℂ) * Complex.I) • T j.succ) (Fin.tail s)‖ ≤ _
    rw [pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · refine oneAddSkewBound _ ?_ r ?_
      · cases hs : s 0 <;>
          simp [hs, signScalar, smul_smul, star_smul, (hT 0).star_eq, Complex.star_def,
            Complex.conj_I, mul_neg, neg_mul, neg_smul]
      · simp only [norm_smul, norm_mul, signNorm, Complex.norm_I, mul_one, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_left (hTn 0) (abs_nonneg r)
    · exact ih (Fin.tail T) (fun j => hT j.succ) (fun j => hTn j.succ) (Fin.tail s)

private theorem existsSelfAdjointWitness (F : Z →L[ℂ] ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hF : 2*ε < ‖F‖) :
    ∃ T : Z, IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧ ε ≤ ‖F T‖ := by
  have hx : ∃ x, ‖x‖ = 1 ∧ 2*ε < ‖F x‖ := by
    by_contra! h
    exact hF.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) h)
  obtain ⟨x, hxn, hxf⟩ := hx
  by_cases h : ε ≤ ‖F (realPart x : Z)‖
  · exact ⟨realPart x, (realPart x).prop, (realPart.norm_le x).trans hxn.le, h⟩
  · refine ⟨imaginaryPart x, (imaginaryPart x).prop, (imaginaryPart.norm_le x).trans hxn.le, ?_⟩
    have hdecomp : ‖F x‖ ≤ ‖F (realPart x : Z)‖ + ‖F (imaginaryPart x : Z)‖ := by
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
      simpa only [map_add, map_smul, norm_smul, Complex.norm_I, one_mul] using
        norm_add_le (F (realPart x)) (Complex.I • F (imaginaryPart x))
    linarith
end


private theorem existsPhase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c*z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private theorem walshBound {Z : Type*} [NormedRing Z] [NormedAlgebra ℂ Z] [StarRing Z]
    [CStarRing Z] [StarModule ℂ Z] [NormOneClass Z] {n : ℕ} (G : Fin n → Z →L[ℂ] ℂ)
    (C : ℝ) (hG : ∀ c : Fin n → ℂ, (∀ j, ‖c j‖ ≤ 1) → ‖∑ j, c j • G j‖ ≤ C)
    (T : Fin n → Z) (hT : ∀ j, IsSelfAdjoint (T j)) (hTn : ∀ j, ‖T j‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) :
    r * (∑ j, ‖G j (T j)‖) ≤ C * (1+r^2)^n := by
  classical
  choose c hc hphase using fun j => existsPhase (G j (T j))
  let X : Fin n → Z := fun j => ((r : ℂ) * Complex.I) • T j
  let P : (Fin n → Bool) → Z := signedProduct X
  let W (s : Fin n → Bool) : ℂ :=
    ∑ j, (c j * signScalar (s j)) * G j (P s)
  have hW (s : Fin n → Bool) : ‖W s‖ ≤ C * (1+r^2)^n := by
    let F : Z →L[ℂ] ℂ := ∑ j, (c j * signScalar (s j)) • G j
    have hF : ‖F‖ ≤ C := hG _ (fun j => by simpa [norm_mul, signNorm] using hc j)
    have hC : 0 ≤ C := (norm_nonneg F).trans hF
    have hFW : F (P s) = W s := by
      simp only [F, W, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← hFW]
    exact (F.le_of_opNorm_le hF (P s)).trans
      (mul_le_mul_of_nonneg_left (signedProductBound T hT hTn r s) hC)
  have hsum : ‖∑ s, W s‖ ≤ (2 : ℝ)^n * (C * (1+r^2)^n) := calc
    _ ≤ ∑ s, ‖W s‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → Bool, C * (1+r^2)^n := Finset.sum_le_sum fun s _ => hW s
    _ = _ := by simp [Fintype.card_pi_const, nsmul_eq_mul]
  have hX (j : Fin n) : (∑ s : Fin n → Bool, signScalar (s j) • P s) = (2 : ℂ)^n • X j := by
    exact (signedAverage X).2 j
  have hexact : (∑ s, W s) = (2 : ℂ)^n * (((r : ℂ) * Complex.I) *
      ∑ j, (‖G j (T j)‖ : ℂ)) := calc
    _ = ∑ j, c j * G j (∑ s : Fin n → Bool, signScalar (s j) • P s) := by
      unfold W
      rw [Finset.sum_comm]
      simp_rw [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [hX, X, map_smul, smul_eq_mul, Finset.mul_sum]
      congr 1
      ext j
      rw [← hphase]
      ring
  have hn : 0 ≤ ∑ j, ‖G j (T j)‖ := by positivity
  have heq : ‖∑ s, W s‖ = (2 : ℝ)^n * (r * ∑ j, ‖G j (T j)‖) := by
    rw [hexact, ← Complex.ofReal_sum]
    simp only [norm_mul, norm_pow, Complex.norm_two, Complex.norm_of_nonneg hr,
      Complex.norm_of_nonneg hn, Complex.norm_I, mul_one]
  rw [heq] at hsum
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < (2 : ℝ)^n)).mp hsum


private theorem tensorObstruction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (A B : ComplexBanachAlgebra)
    (hA : ¬ FiniteDimensional ℂ A.Carrier) (hB : ¬ FiniteDimensional ℂ B.Carrier)
    (f : (A.Carrier ⊗[ℂ] B.Carrier) →ₗ[ℂ] (H →L[ℂ] H))
    (hd : DenseRange f) (C : ℝ) (hC : 0 < C)
    (hf : ∀ t, projectiveNorm t ≤ C * ‖f t‖ ∧ ‖f t‖ ≤ C * projectiveNorm t) :
    False := by
  classical
  let ε : ℝ := 1 / (64 * C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (C * Real.exp 1 / ε))
  have hm₁ : 0 < (m : ℝ) := zero_lt_one.trans (lt_of_le_of_lt (le_max_left ..) hm)
  have hm₂ : C * Real.exp 1 < (m : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right ..) hm)
  let n := m^2
  let r : ℝ := (m : ℝ)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr hm₁.le
  obtain ⟨p, hp', hp⟩ := dualFamilies A.Carrier hA n
  obtain ⟨q, hq', hq⟩ := dualFamilies B.Carrier hB n
  obtain ⟨G, hG', hG⟩ := transferredFamilies f hd C hC hf p q hp hq hp' hq'
  have hlarge (j : Fin n) : 2 * ε < ‖G j‖ := by
    refine lt_of_lt_of_le ?_ (hG' j)
    dsimp [ε]
    have h₁ : 0 < 64 * C := by positivity
    have h₂ : 0 < 16 * C := by positivity
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ h₁ h₂).2
    linarith
  choose T hT hTn hTG using fun j => existsSelfAdjointWitness (G j) ε hε.le (hlarge j)
  have hbound := walshBound G C hG T hT hTn r hr
  have hsum : (n : ℝ) * ε ≤ ∑ j, ‖G j (T j)‖ := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun (j : Fin n) _ => hTG j)
  have hp : (1 + r^2)^n ≤ Real.exp 1 := calc
    _ ≤ (Real.exp (r^2))^n := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp (r^2)
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [n, r, Nat.cast_pow]
      field_simp
  have heq : r * ((n : ℝ) * ε) = (m : ℝ) * ε := by
    simp only [n, r, Nat.cast_pow]
    field_simp
  exact hm₂.not_ge (by
    rw [← heq]
    exact (mul_le_mul_of_nonneg_left hsum hr).trans
      (hbound.trans (mul_le_mul_of_nonneg_left hp hC.le)))


private theorem noDecomposition
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    ¬ ∃ (A B : ComplexBanachAlgebra),
      ¬ FiniteDimensional ℂ A.Carrier ∧ ¬ FiniteDimensional ℂ B.Carrier ∧
      ∃ f : (A.Carrier ⊗[ℂ] B.Carrier) →ₙₐ[ℂ] (H →L[ℂ] H),
        DenseRange f ∧ ∃ C : ℝ, 0 < C ∧ ∀ t,
          projectiveNorm t ≤ C * ‖f t‖ ∧ ‖f t‖ ≤ C * projectiveNorm t := by
  letI : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with h | h
    · exact (hH inferInstance).elim
    · exact h
  rintro ⟨A, B, hA, hB, f, hd, C, hC, hf⟩
  let g : (A.Carrier ⊗[ℂ] B.Carrier) →ₗ[ℂ] (H →L[ℂ] H) := f
  exact tensorObstruction A B hA hB g hd C hC hf

private theorem lpInfinite (ι : Type*) [Infinite ι] :
    ¬ FiniteDimensional ℂ (lp (fun _ : ι => ℂ) 2) := by
  intro h
  letI := h
  let b : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) := default
  exact (Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (b : ι → _))
    b.orthonormal.linearIndependent

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108188.main) := by
  intro proposed
  let ι := ULift ℕ
  have hH := lpInfinite ι
  exact noDecomposition hH (proposed _ hH)
