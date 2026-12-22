import OMAStatements.S_mo_239440

open OMA.S_mo_239440 MeasureTheory
open scoped BigOperators ENNReal

namespace OMA

lemma extendFunctional {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A →ₗ[ℝ] B) (L : A →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, ‖L a‖ ≤ c * ‖T a‖) :
    ∃ F : B →L[ℝ] ℝ, ‖F‖ ≤ c ∧ ∀ a, F (T a) = L a := by
  have hk : T.ker ≤ L.ker := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    simpa [ha] using h a
  let f := ((T.ker.liftQ L hk).comp T.quotKerEquivRange.symm.toLinearMap)
  have hf (a : A) : f (T.rangeRestrict a) = L a := by
    change T.ker.liftQ L hk (T.quotKerEquivRange.symm (T.rangeRestrict a)) = L a
    rw [show T.quotKerEquivRange.symm (T.rangeRestrict a) = T.ker.mkQ a by
      apply T.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl]
    simp
  have hb (b : T.range) : ‖f b‖ ≤ c * ‖b‖ := by
    rcases b with ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hb
    change ‖f (T.rangeRestrict a)‖ ≤ c * ‖T a‖
    rw [hf]
    exact h a
  obtain ⟨F, hExt, hNorm⟩ := exists_extension_norm_eq T.range (f.mkContinuous c hb)
  refine ⟨F, hNorm.le.trans (LinearMap.mkContinuous_norm_le _ hc _), fun a => ?_⟩
  exact (hExt (T.rangeRestrict a)).trans (hf a)

lemma finiteRepresentation {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (ν : Measure α) [IsFiniteMeasure ν]
    (F : Lp G 1 ν →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) (hF : ‖F‖ ≤ c) :
    ∃ H : α → G, AEStronglyMeasurable H ν ∧ (∀ᵐ x ∂ν, ‖H x‖ ≤ c) ∧
      ∀ (f : α → G) (hf : Integrable f ν), F (hf.toL1 f) = ∫ x, inner ℝ (f x) (H x) ∂ν := by
  classical
  let one : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  let J : Lp G 2 ν →L[ℝ] Lp G 1 ν :=
    ContinuousLinearMap.holderL ν 2 2 1 (ContinuousLinearMap.lsmul ℝ ℝ (E := G)) one
  let H : Lp G 2 ν := (InnerProductSpace.toDual ℝ (Lp G 2 ν)).symm (F.comp J)
  have rep (f : α → G) (hf : MemLp f 2 ν) :
      F ((hf.integrable (by norm_num)).toL1 f) = ∫ x, inner ℝ (f x) (H x) ∂ν := by
    have hh := (InnerProductSpace.toDual ℝ (Lp G 2 ν)).apply_symm_apply (F.comp J)
    have hh' := DFunLike.congr_fun hh (hf.toLp f)
    rw [InnerProductSpace.toDual_apply_apply] at hh'
    have hj : J (hf.toLp f) = (hf.integrable (by norm_num)).toL1 f := by
      apply Lp.ext
      have ht := Lp.coeFn_lpSMul (r := 1) one (hf.toLp f)
      filter_upwards [hf.coeFn_toLp, (memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp, ht,
        (hf.integrable (by norm_num)).coeFn_toL1] with x hx h1 h2 h3
      change one x = 1 at h1
      change J (hf.toLp f) x = one x • (hf.toLp f) x at h2
      rw [h2, h1, hx, h3, one_smul]
    rw [← hj, ← ContinuousLinearMap.comp_apply, ← hh', L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  let h := (Lp.aestronglyMeasurable H).mk H
  have hsm : StronglyMeasurable h := (Lp.aestronglyMeasurable H).stronglyMeasurable_mk
  have heq : (H : α → G) =ᵐ[ν] h := (Lp.aestronglyMeasurable H).ae_eq_mk
  have hm : MemLp h 2 ν := (Lp.memLp H).ae_eq heq
  have hr (f : α → G) (hf : MemLp f 2 ν) :
      F ((hf.integrable (by norm_num)).toL1 f) = ∫ x, inner ℝ (f x) (h x) ∂ν := by
    rw [rep f hf]
    exact integral_congr_ae (heq.mono fun x hx => congrArg (inner ℝ (f x)) hx)
  let s : Set α := {x | c < ‖h x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hsm.norm.measurable
  let f := s.indicator h
  have hf : MemLp f 2 ν := hm.indicator hs
  have hf1 : Integrable f ν := hf.integrable (by norm_num)
  have hb : (∫ x, inner ℝ (f x) (h x) ∂ν) ≤ c * ∫ x, ‖f x‖ ∂ν := by
    rw [← hr f hf, ← L1.norm_of_fun_eq_integral_norm hf1]
    exact (le_abs_self _).trans ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _)))
  have hpos (x : α) : 0 ≤ inner ℝ (f x) (h x) - c * ‖f x‖ := by
    by_cases hx : x ∈ s
    · have hhx : c < ‖h x‖ := hx
      simp [f, Set.indicator_of_mem hx]
      nlinarith [mul_nonneg (norm_nonneg (h x)) (sub_nonneg.mpr hhx.le)]
    · simp [f, Set.indicator_of_notMem hx]
  have hi : Integrable (fun x => inner ℝ (f x) (h x)) ν := by
    refine (L2.integrable_inner (hf.toLp f) (hm.toLp h)).congr ?_
    filter_upwards [hf.coeFn_toLp, hm.coeFn_toLp] with x hx hy
    simp only [hx, hy]
  have hz : ∀ᵐ x ∂ν, inner ℝ (f x) (h x) - c * ‖f x‖ = 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hpos) (hi.sub (hf1.norm.const_mul c))).mp
    apply le_antisymm _ (integral_nonneg hpos)
    rw [integral_sub hi (hf1.norm.const_mul c), integral_const_mul]
    exact sub_nonpos.mpr hb
  have hbound : ∀ᵐ x ∂ν, ‖h x‖ ≤ c := by
    filter_upwards [hz] with x hx
    by_contra! hgt
    have hxs : x ∈ s := hgt
    simp [f, Set.indicator_of_mem hxs] at hx
    nlinarith [mul_pos (lt_of_le_of_lt hc hgt) (sub_pos.mpr hgt)]
  refine ⟨h, hsm.aestronglyMeasurable, hbound, ?_⟩
  have ht : MemLp h ∞ ν := memLp_top_of_bound hsm.aestronglyMeasurable c hbound
  let B := (ContinuousLinearMap.lpPairing ν ∞ 1 (innerSL ℝ)) (ht.toLp h)
  have Beq (u : Lp G 1 ν) : B u = ∫ x, inner ℝ (u x) (h x) ∂ν := by
    dsimp [B]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp] with x hx
    rw [innerSL_apply_apply, hx, real_inner_comm]
  have eqFB (u : Lp G 1 ν) : F u = B u := by
    refine Lp.induction ENNReal.one_ne_top (fun u => F u = B u) ?_ ?_ (isClosed_eq F.continuous B.continuous) u
    · intro v s hs hμs
      let g := s.indicator (fun _ => v)
      have hg : MemLp g 2 ν := (memLp_const v).indicator hs
      have he : (↑(Lp.simpleFunc.indicatorConst 1 hs hμs.ne v) : Lp G 1 ν) = (hg.integrable (by norm_num)).toL1 g := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        exact Lp.ext (indicatorConstLp_coeFn.trans (hg.integrable (by norm_num)).coeFn_toL1.symm)
      rw [he, hr g hg, Beq]
      exact integral_congr_ae ((hg.integrable (by norm_num)).coeFn_toL1.mono fun x hx =>
        congrArg (fun y => inner ℝ y (h x)) hx.symm)
    · intro f g hf hg _ h₁ h₂
      simp only [map_add, h₁, h₂]
  intro f hf
  rw [eqFB, Beq]
  exact integral_congr_ae (hf.coeFn_toL1.mono fun x hx => congrArg (fun y => inner ℝ y (h x)) hx)

lemma sigmaRep {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (μ : Measure α) [SigmaFinite μ]
    (F : Lp G 1 μ →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) (hF : ‖F‖ ≤ c) :
    ∃ H : α → G, AEStronglyMeasurable H μ ∧ (∀ᵐ x ∂μ, ‖H x‖ ≤ c) ∧
      ∀ (f : α → G) (hf : Integrable f μ), F (hf.toL1 f) = ∫ x, inner ℝ (f x) (H x) ∂μ := by
  classical
  let ν := μ.toFinite
  let ρ : α → NNReal := fun x => (μ.rnDeriv ν x).toNNReal
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
  have hμ : ν.withDensity (fun x => (ρ x : ENNReal)) = μ := by
    rw [withDensity_congr_ae (g := μ.rnDeriv ν), μ.withDensity_rnDeriv_eq ν (absolutelyContinuous_toFinite μ)]
    filter_upwards [μ.rnDeriv_lt_top ν] with x hx using ENNReal.coe_toNNReal hx.ne
  revert F hF
  rw [← hμ]
  intro F hF
  let T : Lp G 1 (ν.withDensity fun x => (ρ x : ENNReal)) →ₗᵢ[ℝ] Lp G 1 ν := withDensitySMulLI ν hρ
  obtain ⟨F', hF', hExt⟩ := extendFunctional T.toLinearMap F.toLinearMap hc (fun a => by
    simpa only [LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map, ContinuousLinearMap.coe_coe] using
      (F.le_opNorm a).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg a)))
  obtain ⟨H, hH, hb, hr⟩ := finiteRepresentation ν F' hc hF'
  refine ⟨H, hH.mono_ac (withDensity_absolutelyContinuous _ _), ?_, ?_⟩
  · exact (withDensity_absolutelyContinuous _ _).ae_le hb
  intro f hf
  have h1 : Integrable (fun x => ρ x • f x) ν := by
    exact (integrable_withDensity_iff_integrable_smul hρ).mp hf
  have hT : T (hf.toL1 f) = h1.toL1 (fun x => ρ x • f x) := by
    change withDensitySMulLI ν hρ (hf.toL1 f) = _
    rw [withDensitySMulLI_apply]
    apply Lp.ext
    refine Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
    refine Filter.EventuallyEq.trans ?_ h1.coeFn_toL1.symm
    have he : (hf.toL1 f : α → G) =ᵐ[ν.withDensity (fun x => (ρ x : ENNReal))] f := hf.coeFn_toL1
    have hν : ae (ν.withDensity (fun x => (ρ x : ENNReal))) = ae ν := by rw [hμ]; exact ae_toFinite.symm
    rw [hν] at he
    filter_upwards [he] with x hx
    exact congrArg (fun y : G => ρ x • y) hx
  have hex : F (hf.toL1 f) = F' (T (hf.toL1 f)) := (hExt _).symm
  rw [hex, hT, hr, integral_withDensity_eq_integral_smul hρ]
  congr 1
  funext x
  simp [NNReal.smul_def, real_inner_smul_left]

noncomputable def normal {n d : ℕ} (e : Fin n → E d) : E d →ₗ[ℝ] E d :=
  LinearMap.id - ∑ i, (innerSL ℝ (e i)).toLinearMap.smulRight (e i)

lemma normal_apply {n d : ℕ} (e : Fin n → E d) (v : E d) :
    normal e v = v - ∑ i, inner ℝ (e i) v • e i := by
  simp [normal, LinearMap.sum_apply]

lemma normal_dot {n d : ℕ} {e : Fin n → E d} (he : Orthonormal ℝ e) (v : E d) (i : Fin n) :
    inner ℝ (e i) (normal e v) = 0 := by
  classical
  rw [normal_apply, inner_sub_right, inner_sum]
  rw [orthonormal_iff_ite] at he
  simp [inner_smul_right, he]

lemma normal_selfAdj {n d : ℕ} (e : Fin n → E d) (u v : E d) :
    inner ℝ u (normal e v) = inner ℝ (normal e u) v := by
  simp only [normal_apply, inner_sub_right, inner_sub_left, inner_sum, sum_inner,
    inner_smul_right, real_inner_smul_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm u (e i), mul_comm]

lemma normal_mem {n d : ℕ} {e : Fin n → E d} (he : Orthonormal ℝ e) (v : E d) :
    normal e v ∈ (tangentPlane e).orthogonal := by
  have h (i : Fin n) : inner ℝ (normal e v) (e i) = 0 :=
    (real_inner_comm _ _).trans (normal_dot he v i)
  have hs : tangentPlane e ≤ (innerSL ℝ (normal e v)).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (h i)
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [real_inner_comm]
  exact LinearMap.mem_ker.mp (hs hy)

lemma normal_sq {n d : ℕ} {e : Fin n → E d} (he : Orthonormal ℝ e) (v : E d) :
    inner ℝ v (normal e v) = ‖normal e v‖ ^ 2 := by
  have h := congrArg (fun w => inner ℝ (normal e v) w) (normal_apply e v)
  have hz (i : Fin n) : inner ℝ (normal e v) (e i) = 0 :=
    (real_inner_comm _ _).trans (normal_dot he v i)
  simp only [inner_sub_right, inner_sum, inner_smul_right, hz, mul_zero, Finset.sum_const_zero,
    sub_zero, real_inner_self_eq_norm_sq] at h
  rw [normal_selfAdj, h]

lemma normal_norm {n d : ℕ} {e : Fin n → E d} (he : Orthonormal ℝ e) (v : E d) :
    ‖normal e v‖ ≤ ‖v‖ := by
  have hi := real_inner_le_norm v (normal e v)
  rw [normal_sq he] at hi
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (norm_nonneg v) h)]

lemma gram_normal {n d : ℕ} {e : Fin n → E d} (he : Orthonormal ℝ e)
    (v : E d) (σ : ℝ) (hσ : |σ| = 1) : wedgeNorm σ e v = ‖normal e v‖ := by
  classical
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => inner ℝ v v
  let B : Matrix (Fin 1) (Fin n) ℝ := fun _ j => inner ℝ v (e j)
  let C : Matrix (Fin n) (Fin 1) ℝ := fun i _ => inner ℝ (e i) v
  let equiv : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
    { toFun := Fin.cases (Sum.inl 0) Sum.inr
      invFun := Sum.elim (fun _ => 0) Fin.succ
      left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
      right_inv := by
        rintro (i | i)
        · rw [Subsingleton.elim i 0]
          rfl
        · rfl }
  have hzero : equiv 0 = Sum.inl 0 := rfl
  have hsucc (i : Fin n) : equiv i.succ = Sum.inr i := rfl
  let w : Fin (n + 1) → E d := Fin.cons v e
  have he' := orthonormal_iff_ite.mp he
  have hmat : (Matrix.of (fun i j => inner ℝ (w i) (w j))) =
      (Matrix.fromBlocks A B C 1).submatrix equiv equiv := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    all_goals simp [Matrix.fromBlocks, A, B, C, he', Matrix.one_apply, hzero, hsucc, w]
  rw [wedgeNorm, hσ, one_mul, hmat, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_one₂₂,
    Matrix.det_fin_one]
  change Real.sqrt (inner ℝ v v - ∑ i, inner ℝ v (e i) * inner ℝ (e i) v) = _
  have h1 := congrArg (inner ℝ v) (normal_apply e v)
  simp only [inner_sub_right, inner_sum, inner_smul_right] at h1
  simp_rw [mul_comm (inner ℝ v (e _))]
  rw [← h1, normal_sq he, Real.sqrt_sq (norm_nonneg _)]

lemma normal_meas {n d : ℕ} {μ : Measure (E d)} {e : E d → Fin n → E d} {f : E d → E d}
    (he : AEMeasurable e μ) (hf : AEMeasurable f μ) : AEMeasurable (fun x => normal (e x) (f x)) μ := by
  simp only [normal_apply]
  apply hf.sub
  apply Finset.aemeasurable_fun_sum
  intro i _
  have hi : AEMeasurable (fun x => e x i) μ := (continuous_apply i).measurable.comp_aemeasurable he
  have ha : AEMeasurable (fun x => inner ℝ (e x i) (f x)) μ := hi.inner hf
  exact ha.smul hi

lemma integrableCompact {d : ℕ} {F : Type*} [NormedAddCommGroup F] {μ : Measure (E d)}
    {f : E d → F} (hf : Continuous f) (hc : HasCompactSupport f) (hm : μ (tsupport f) < ⊤) :
    Integrable f μ := by
  let : IsFiniteMeasure (μ.restrict (tsupport f)) := ⟨by simpa using hm⟩
  exact (integrableOn_iff_integrable_of_support_subset (μ := μ) (f := f) (subset_tsupport f)).mp
    (hf.integrable_of_hasCompactSupport hc)

def testSpace {d : ℕ} (V : Set (E d)) : Submodule ℝ (E d → E d) where
  carrier := {X | TestField V X}
  zero_mem' := by
    show TestField V 0
    refine ⟨contDiff_const, ?_, ?_⟩ <;> simp [HasCompactSupport, Pi.zero_def]
  add_mem' := by
    intro X Y hx hy
    exact ⟨hx.1.add hy.1, hx.2.1.add hy.2.1,
      (tsupport_add X Y).trans (Set.union_subset hx.2.2 hy.2.2)⟩
  smul_mem' := by
    intro c X hx
    have hsub : tsupport (c • X) ⊆ tsupport X := by
      apply closure_mono
      intro x hx'
      by_contra h
      exact hx' (by change c • X x = 0; rw [show X x = 0 from not_not.mp h, smul_zero])
    exact ⟨hx.1.const_smul c, hx.2.1.smul_left, hsub.trans hx.2.2⟩

lemma integrableDiv {n d : ℕ} {U V : Set (E d)} {μ : Measure (E d)}
    {e : E d → Fin n → E d} (he : AEMeasurable e μ) (ho : ∀ᵐ x ∂μ, Orthonormal ℝ (e x))
    (hm : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) (hVU : V ⊆ U)
    {X : E d → E d} (hX : TestField V X) : Integrable (tangentialDiv e X) μ := by
  have hcont : Continuous (fderiv ℝ X) := hX.1.continuous_fderiv (by norm_num)
  have hdf : Integrable (fderiv ℝ X) μ :=
    integrableCompact hcont (hX.2.1.fderiv ℝ)
      (hm _ (hX.2.1.fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans (hX.2.2.trans hVU)))
  have ht (i : Fin n) : AEMeasurable (fun x => e x i) μ := (continuous_apply i).measurable.comp_aemeasurable he
  unfold tangentialDiv
  apply integrable_finsetSum
  intro i _
  refine hdf.norm.mono' ?_ ?_
  · have hD : AEMeasurable (fun x => fderiv ℝ X x (e x i)) μ :=
      (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (E d →L[ℝ] E d) × E d => p.1 p.2)).measurable.comp_aemeasurable
        (hcont.measurable.aemeasurable.prodMk (ht i))
    exact (hD.inner (ht i)).aestronglyMeasurable
  · filter_upwards [ho] with x hx
    have hnorm := hx.norm_eq_one i
    exact (abs_real_inner_le_norm _ _).trans (by simpa [hnorm] using (fderiv ℝ X x).le_opNorm (e x i))

set_option maxHeartbeats 1000000 in
noncomputable def variation {n d : ℕ} {U V : Set (E d)} {μ : Measure (E d)}
    {e : E d → Fin n → E d} (he : AEMeasurable e μ) (ho : ∀ᵐ x ∂μ, Orthonormal ℝ (e x))
    (hm : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) (hVU : V ⊆ U) :
    testSpace V →ₗ[ℝ] ℝ where
  toFun X := ∫ x, tangentialDiv e X.val x ∂μ
  map_add' X Y := by
    have hx : TestField V X.val := X.property
    have hy : TestField V Y.val := Y.property
    have hpoint : tangentialDiv e (X.val + Y.val) = tangentialDiv e X.val + tangentialDiv e Y.val := by
      funext x
      change (∑ i, inner ℝ (fderiv ℝ (X.val + Y.val) x (e x i)) (e x i)) = _
      rw [fderiv_add (hx.1.differentiable (by norm_num) x) (hy.1.differentiable (by norm_num) x)]
      simp [tangentialDiv, Finset.sum_add_distrib, inner_add_left]
    change (∫ x, tangentialDiv e (X.val + Y.val) x ∂μ) = _
    rw [hpoint]
    exact integral_add (integrableDiv he ho hm hVU hx) (integrableDiv he ho hm hVU hy)
  map_smul' c X := by
    have hx : TestField V X.val := X.property
    have hpoint : tangentialDiv e (c • X.val) = c • tangentialDiv e X.val := by
      funext x
      change (∑ i, inner ℝ (fderiv ℝ (c • X.val) x (e x i)) (e x i)) = _
      rw [fderiv_const_smul (hx.1.differentiable (by norm_num) x) c]
      simp [tangentialDiv, Finset.mul_sum, real_inner_smul_left, smul_eq_mul]
    change (∫ x, tangentialDiv e (c • X.val) x ∂μ) = _
    rw [hpoint]
    exact integral_smul c _

lemma sigmaOfLocal {d : ℕ} {U : Set (E d)} {μ : Measure (E d)} (hU : IsOpen U)
    (hm : ∀ K : Set (E d), IsCompact K → K ⊆ U → μ K < ⊤) (hzero : μ Uᶜ = 0) : SigmaFinite μ := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let s : ℕ → Set (E d) := fun i => Subtype.val '' K i ∪ Uᶜ
  have hK (i : ℕ) : IsCompact (Subtype.val '' K i) := (K.isCompact i).image continuous_subtype_val
  refine ⟨⟨s, fun i => Set.mem_univ _, fun i => ?_, ?_⟩⟩
  · dsimp [s]
    exact (measure_union_le _ _).trans_lt (by rw [hzero, add_zero]; exact hm _ (hK i) (by rintro _ ⟨x, _, rfl⟩; exact x.property))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ U
    · obtain ⟨i, hi⟩ := K.exists_mem (⟨x, hx⟩ : U)
      exact ⟨i, Or.inl ⟨⟨x, hx⟩, hi, rfl⟩⟩
    · exact ⟨0, Or.inr hx⟩

noncomputable def projLp {n d : ℕ} {μ : Measure (E d)} {P : Submodule ℝ (E d → E d)}
    (N : (Fin n → E d) → E d →ₗ[ℝ] E d) (e : E d → Fin n → E d)
    (hJ : ∀ X : P, Integrable (fun x => N (e x) (X.val x)) μ) : P →ₗ[ℝ] Lp (E d) 1 μ where
  toFun X := (hJ X).toL1 _
  map_add' X Y := by
    apply Lp.ext
    filter_upwards [(hJ (X + Y)).coeFn_toL1, (hJ X).coeFn_toL1, (hJ Y).coeFn_toL1,
      Lp.coeFn_add ((hJ X).toL1 _) ((hJ Y).toL1 _)] with x hab ha hb hsum
    rw [hab, hsum]
    change N (e x) (X.val x + Y.val x) = ((hJ X).toL1 _) x + ((hJ Y).toL1 _) x
    rw [ha, hb, map_add]
  map_smul' c X := by
    apply Lp.ext
    filter_upwards [(hJ (c • X)).coeFn_toL1, (hJ X).coeFn_toL1,
      Lp.coeFn_smul c ((hJ X).toL1 _)] with x hcx hx hsm
    rw [hcx]
    change N (e x) (c • X.val x) = (c • (hJ X).toL1 _) x
    rw [hsm]
    change N (e x) (c • X.val x) = c • ((hJ X).toL1 _) x
    rw [hx, map_smul]

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_239440.main := by
  classical
  intro n k U M θ σ e lam hU hD hlam
  dsimp only
  intro h
  let μ := massMeasure n M θ
  let ν := (hausdorff n (n + k)).restrict M
  let V := U \ boundarySupport U μ σ e
  rcases hD with ⟨hMU, _, _, _, _, he, hgood, hmass⟩
  have hac : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have heμ : AEMeasurable e μ := he.mono_ac hac
  have hgoodμ : ∀ᵐ x ∂μ, |σ x| = 1 ∧ Orthonormal ℝ (e x) :=
    hac.ae_le (hgood.mono fun x hx => ⟨hx.2.1, hx.2.2.1⟩)
  have hout : μ Uᶜ = 0 := by
    apply hac
    change ((hausdorff n (n + k)).restrict M) Uᶜ = 0
    rw [Measure.restrict_apply hU.measurableSet.compl]
    have hs : Uᶜ ∩ M = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hy⟩
      exact hx (hMU hy)
    rw [hs, measure_empty]
  let : SigmaFinite μ := sigmaOfLocal hU hmass hout
  have hVU : V ⊆ U := Set.sdiff_subset
  have hJ (X : testSpace V) : Integrable (fun x => normal (e x) (X.val x)) μ := by
    have hX : TestField V X.val := X.property
    have hi : Integrable X.val μ :=
      integrableCompact hX.1.continuous hX.2.1 (hmass _ hX.2.1 (hX.2.2.trans hVU))
    refine hi.mono (normal_meas heμ hi.aemeasurable).aestronglyMeasurable ?_
    exact hgoodμ.mono fun x hx => normal_norm hx.2 (X.val x)
  let T := projLp normal e hJ
  let L := variation heμ (hgoodμ.mono fun _ hx => hx.2) hmass hVU
  have hb (X : testSpace V) : ‖L X‖ ≤ lam * ‖T X‖ := by
    change |∫ x, tangentialDiv e X.val x ∂μ| ≤ lam * ‖(hJ X).toL1 _‖
    rw [L1.norm_of_fun_eq_integral_norm (hJ X)]
    have heq : (∫ x, wedgeNorm (σ x) (e x) (X.val x) ∂μ) =
        ∫ x, ‖normal (e x) (X.val x)‖ ∂μ :=
      integral_congr_ae (hgoodμ.mono fun x hx => gram_normal hx.2 (X.val x) (σ x) hx.1)
    rw [← heq]
    exact h X.val X.property
  obtain ⟨F, hF, hExt⟩ := extendFunctional T L hlam hb
  obtain ⟨G, hG, hGb, hrep⟩ := sigmaRep μ F hlam hF
  refine ⟨fun x => normal (e x) (G x), normal_meas heμ hG.aemeasurable, ?_, ?_⟩
  · filter_upwards [hgoodμ, hGb] with x hx hb
    exact ⟨(normal_norm hx.2 (G x)).trans hb, normal_mem hx.2 (G x)⟩
  · intro X hX
    let Y : testSpace V := ⟨X, hX⟩
    calc
      (∫ x, tangentialDiv e X x ∂μ) = F (T Y) := (hExt Y).symm
      _ = ∫ x, inner ℝ (normal (e x) (X x)) (G x) ∂μ := hrep _ (hJ Y)
      _ = ∫ x, inner ℝ (X x) (normal (e x) (G x)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (normal_selfAdj (e x) (X x) (G x)).symm)
