import OMAStatements.S_mo_426177

open Filter Set Topology ContinuousAlternatingMap OMA.S_mo_426177
open scoped Classical

namespace OMA.S_mo_426177.Proof

noncomputable section

/-! ### Helper lemmas for the proof -/

private lemma SmoothForm.ext {n k : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {a b : SmoothForm n X k} (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a; cases b; congr; funext x; exact h x

private lemma cpInsert_self {k : ℕ} (i : Fin (k + 1)) (w : Fin k → ℂ) :
    cpInsert i w i = 1 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) i 1 w

private lemma cpInsert_succAbove {k : ℕ} (i : Fin (k + 1)) (w : Fin k → ℂ) (j : Fin k) :
    cpInsert i w (i.succAbove j) = w j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 1 w j

private lemma cpInsert_ne_zero {k : ℕ} (i : Fin (k + 1)) (w : Fin k → ℂ) :
    cpInsert i w ≠ 0 := fun h => by
  have h1 : cpInsert i w i = 0 := congr_fun h i
  rw [cpInsert_self] at h1
  exact one_ne_zero h1

private lemma pglAction_mk {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hA : IsUnit A.det) (v : Fin (r + 1) → ℂ) (hv : v ≠ 0) :
    pglAction A hA (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (A.mulVec v) (fun h0 => by
        have hinv := congr_arg (A⁻¹.mulVec) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hv hinv) := by
  have hmk := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
  rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
  rcases hmk with ⟨c, hc⟩
  change Projectivization.mk ℂ (A.mulVec (Projectivization.mk ℂ v hv).rep) _ =
    Projectivization.mk ℂ (A.mulVec v) _
  rw [Projectivization.mk_eq_mk_iff ℂ]
  refine ⟨c, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul, ← Units.smul_def, hc]

private lemma pglAction_mul {r : ℕ}
    (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (z : CP r) :
    pglAction A hA (pglAction B hB z) =
      pglAction (A * B) (by rw [Matrix.det_mul]; exact hA.mul hB) z := by
  rw [← Projectivization.mk_rep z, pglAction_mk, pglAction_mk, pglAction_mk]
  congr 1
  rw [Matrix.mulVec_mulVec]

/-- Two invertible matrices inducing the same action on CP^r differ by a nonzero scalar. -/
private lemma exists_scalar_of_pglAction_eq {r : ℕ}
    (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (h : ∀ z : CP r, pglAction A hA z = pglAction B hB z) :
    ∃ c : ℂˣ, B = (c : ℂ) • A := by
  have hvec : ∀ v : Fin (r + 1) → ℂ, v ≠ 0 → ∃ c : ℂˣ, B.mulVec v = (c : ℂ) • A.mulVec v := by
    intro v hv
    have hz := h (Projectivization.mk ℂ v hv)
    rw [pglAction_mk, pglAction_mk, Projectivization.mk_eq_mk_iff ℂ] at hz
    rcases hz with ⟨c, hc⟩
    have hc' : (c : ℂ) • B.mulVec v = A.mulVec v := hc
    refine ⟨c⁻¹, ?_⟩
    rw [← hc', Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
  have he_ne : ∀ j : Fin (r + 1), Pi.single (M := fun _ => ℂ) j (1 : ℂ) ≠ 0 := fun j h0 => by
    have := congr_fun h0 j
    simp at this
  choose c hc using fun j : Fin (r + 1) => hvec (Pi.single (M := fun _ => ℂ) j 1) (he_ne j)
  have hceq : ∀ j : Fin (r + 1), c j = c 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; rfl
    · have hsum_ne : Pi.single (M := fun _ => ℂ) j (1 : ℂ) +
          Pi.single (M := fun _ => ℂ) (0 : Fin (r + 1)) (1 : ℂ) ≠ 0 := fun h0 => by
        have := congr_fun h0 j
        simp [hj] at this
      rcases hvec _ hsum_ne with ⟨d, hd⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hc j, hc 0, smul_add] at hd
      have hlin : A.mulVec (((c j : ℂ) - (d : ℂ)) • Pi.single (M := fun _ => ℂ) j 1 +
          ((c 0 : ℂ) - (d : ℂ)) • Pi.single (M := fun _ => ℂ) 0 1) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        ext m
        have hdm := congr_fun hd m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hdm ⊢
        linear_combination hdm
      have hker : ((c j : ℂ) - (d : ℂ)) • Pi.single (M := fun _ => ℂ) j (1 : ℂ) +
          ((c 0 : ℂ) - (d : ℂ)) • Pi.single (M := fun _ => ℂ) 0 1 = 0 := by
        have hinv := congr_arg (A⁻¹.mulVec) hlin
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hinv
      have h1 := congr_fun hker j
      have h2 := congr_fun hker 0
      simp [hj, Ne.symm hj] at h1 h2
      ext
      exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
  refine ⟨c 0, ?_⟩
  ext i j
  have hcol := congr_fun (hc j) i
  rw [hceq j] at hcol
  simpa [Matrix.mulVec_single, mul_one] using hcol

/-- Complex norm squared sum ||v||_2^2 on Fin m -> C. -/
private def vecNormSq {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ∑ j : Fin m, Complex.normSq (v j)

private lemma vecNormSq_pos {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) : 0 < vecNormSq v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

private lemma vecNormSq_smul {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

/-- Projective weight Phi(A, v) = ||A v||_2^{2(r+1)} / |det A|^2, invariant under scaling A. -/
private def pglWeight {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (v : Fin (r + 1) → ℂ) : ℝ :=
  (vecNormSq (A.mulVec v)) ^ (r + 1) / Complex.normSq A.det

private lemma pglWeight_pos {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hA : IsUnit A.det) (v : Fin (r + 1) → ℂ) (hv : v ≠ 0) :
    0 < pglWeight A v := by
  have hAv : A.mulVec v ≠ 0 := fun h0 => by
    have hinv := congr_arg (A⁻¹.mulVec) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hv hinv
  exact div_pos (pow_pos (vecNormSq_pos hAv) (r + 1)) (Complex.normSq_pos.mpr hA.ne_zero)

private lemma pglWeight_smul_left {r : ℕ} (c : ℂ) (hc : c ≠ 0)
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (v : Fin (r + 1) → ℂ) :
    pglWeight (c • A) v = pglWeight A v := by
  simp only [pglWeight, Matrix.smul_mulVec, vecNormSq_smul, mul_pow,
    Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have hcn : (Complex.normSq c) ^ (r + 1) ≠ 0 := pow_ne_zero _ (Complex.normSq_pos.mpr hc).ne'
  rw [mul_div_mul_left _ _ hcn]

private lemma pglWeight_mul_smul {r : ℕ}
    (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hB : IsUnit B.det)
    (v w : Fin (r + 1) → ℂ) (lam : ℂ) (hBw : B.mulVec w = lam • v) :
    pglWeight (A * B) w =
      Complex.normSq (lam ^ (r + 1) / B.det) * pglWeight A v := by
  simp only [pglWeight, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_smul, vecNormSq_smul,
    mul_pow, Matrix.det_mul, map_mul, map_div₀, map_pow]
  have hBn : Complex.normSq B.det ≠ 0 := (Complex.normSq_pos.mpr hB.ne_zero).ne'
  field_simp [hBn]

/-! ### Compactness of CP^r and of the total space P -/

private lemma compactSpace_CP (r : ℕ) : CompactSpace (CP r) := by
  constructor
  set S : Set (Fin (r + 1) → ℂ) := Metric.sphere (0 : Fin (r + 1) → ℂ) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : ∀ v ∈ S, v ≠ 0 := fun v hv h0 => by
    have : (1 : ℝ) = 0 := by simpa [S, h0] using hv
    exact one_ne_zero this
  let f : S → CP r := fun v => cpProj r ⟨v.1, hS_ne v.1 v.2⟩
  have hf_cont : Continuous f := by
    have hcont_sub : Continuous (fun v : S => (⟨v.1, hS_ne v.1 v.2⟩ : {v : Fin (r + 1) → ℂ // v ≠ 0})) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_coinduced_rng.comp hcont_sub
  have hf_surj : Function.Surjective f := by
    intro p
    set v := p.rep
    have hv : v ≠ 0 := p.rep_nonzero
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    set u : Fin (r + 1) → ℂ := ((‖v‖ : ℂ)⁻¹) • v
    have huS : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
      exact inv_mul_cancel₀ hnv
    refine ⟨⟨u, huS⟩, ?_⟩
    show Projectivization.mk ℂ u _ = p
    conv_rhs => rw [← Projectivization.mk_rep p]
    rw [Projectivization.mk_eq_mk_iff ℂ]
    refine ⟨(Units.mk0 (‖v‖ : ℂ) (Complex.ofReal_ne_zero.mpr hnv))⁻¹, ?_⟩
    rfl
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  rw [← Set.range_eq_univ.mpr hf_surj]
  exact isCompact_range hf_cont

private lemma compactSpace_total {n r : ℕ} {M P : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) M]
    [TopologicalSpace P]
    [ChartedSpace (Fin (n + r) → ℂ) P]
    [IsManifold (modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (⊤ : WithTop ℕ∞) P]
    (π : HolomorphicProjectiveBundle n r M P) : CompactSpace P := by
  have : CompactSpace (CP r) := compactSpace_CP r
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℂ) M
  have hcov : ∀ x : M, ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ π.baseOpen x := fun x => by
    obtain ⟨K, hKc, hxint, hKsub⟩ := exists_compact_subset (π.isOpen_baseOpen x) (π.mem_baseOpen x)
    exact ⟨K, hKc, mem_interior_iff_mem_nhds.mp hxint, hKsub⟩
  choose K hKc hKnhds hKsub using hcov
  have hMcomp : IsCompact (Set.univ : Set M) := isCompact_univ
  obtain ⟨t, ht⟩ := hMcomp.elim_nhds_subcover K (fun x _ => hKnhds x)
  constructor
  have hPeq : (Set.univ : Set P) =
      ⋃ x ∈ t, (π.triv x).symm '' (K x ×ˢ (Set.univ : Set (CP r))) := by
    ext p
    simp only [mem_univ, true_iff, mem_iUnion, mem_image, Prod.exists, mem_prod, and_true]
    have hpx : π.proj p ∈ ⋃ x ∈ t, K x := ht.2 (mem_univ (π.proj p))
    simp only [mem_iUnion] at hpx
    rcases hpx with ⟨x, hxt, hpK⟩
    have hpsrc : p ∈ (π.triv x).source := by
      rw [π.triv_source]
      exact hKsub x hpK
    refine ⟨x, hxt, π.proj p, (π.triv x p).2, hpK, ?_⟩
    have h1 : (π.triv x p).1 = π.proj p := π.triv_fst x p hpsrc
    have hpair : (π.proj p, (π.triv x p).2) = π.triv x p := Prod.ext h1.symm rfl
    rw [hpair, (π.triv x).left_inv hpsrc]
  rw [hPeq]
  refine t.isCompact_biUnion fun x _ => ?_
  have hprod : IsCompact (K x ×ˢ (Set.univ : Set (CP r))) := (hKc x).prod isCompact_univ
  have hsub : K x ×ˢ (Set.univ : Set (CP r)) ⊆ (π.triv x).target := by
    rw [π.triv_target]
    exact Set.prod_mono (hKsub x) Subset.rfl
  exact hprod.image_of_continuousOn ((π.triv x).continuousOn_invFun.mono hsub)

/-! ### Real smooth manifold structure on complex manifolds -/

private lemma isManifold_real_of_complex {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) (⊤ : WithTop ℕ∞) X] :
    IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ((⊤ : ℕ∞) : WithTop ℕ∞) X := by
  refine isManifold_of_contDiffOn (modelWithCornersSelf ℝ (Fin d → ℂ)) ((⊤ : ℕ∞) : WithTop ℕ∞) X ?_
  intro e e' he he'
  have hmem := HasGroupoid.compatible
    (G := contDiffGroupoid (⊤ : WithTop ℕ∞) (modelWithCornersSelf ℂ (Fin d → ℂ))) he he'
  have hcd : ContDiffOn ℂ (⊤ : WithTop ℕ∞) (e' ∘ e.symm) (e.symm.trans e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm] using hmem.1
  have hcd' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e' ∘ e.symm) (e.symm.trans e').source :=
    (hcd.of_le le_top).restrict_scalars ℝ
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hcd'

/-! ### Local dd^c operator on any complex normed space -/

section LocalDDC

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private def mulICLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

private lemma mulICLM_apply (v : E) : mulICLM E v = Complex.I • v := rfl

private def dcCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip (-mulICLM E)))

private lemma dcCLM_apply (L : E →L[ℝ] ℝ) (v : Fin 1 → E) :
    dcCLM E L v = -((L (Complex.I • v 0) : ℝ) : ℂ) := by
  simp [dcCLM, mulICLM_apply]

private def dcForm (f : E → ℝ) (z : E) : E [⋀^Fin 1]→L[ℝ] ℂ :=
  dcCLM E (fderiv ℝ f z)

private def ddcForm (f : E → ℝ) (z : E) : E [⋀^Fin 2]→L[ℝ] ℂ :=
  extDeriv (dcForm f) z

private lemma dcForm_contDiffAt {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dcForm f) z := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) z := hf.fderiv_right (by simp)
  exact (dcCLM E).contDiff.contDiffAt.comp z h1

private lemma ddcForm_contDiffAt {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ddcForm f) z := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (dcForm f)) z :=
    (dcForm_contDiffAt hf).fderiv_right (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := 1)).contDiff.contDiffAt.comp z h1

private lemma extDeriv_ddcForm {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) :
    extDeriv (ddcForm f) z = 0 :=
  extDeriv_extDeriv_apply (dcForm_contDiffAt hf)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)

private lemma ddcForm_apply {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) (u v : E) :
    ddcForm f z ![u, v] =
      ((fderiv ℝ (fderiv ℝ f) z v (Complex.I • u) -
        fderiv ℝ (fderiv ℝ f) z u (Complex.I • v) : ℝ) : ℂ) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiableAt (by simp)
  have hdc : DifferentiableAt ℝ (dcForm f) z :=
    (dcCLM E).differentiableAt.comp z hfd
  rw [ddcForm, extDeriv_apply hdc, Fin.sum_univ_two]
  have hstep : ∀ w : E,
      fderiv ℝ (fun y => dcForm f y ![w]) z =
        (-(Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).comp (fderiv ℝ (fderiv ℝ f) z)))) := by
    intro w
    have h1 : (fun y => dcForm f y ![w]) =
        fun y => -(Complex.ofRealCLM ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)) (fderiv ℝ f y))) := by
      funext y
      simp [dcForm, dcCLM_apply]
    rw [h1]
    have hcomp : HasFDerivAt
        (fun y => Complex.ofRealCLM ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)) (fderiv ℝ f y)))
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).comp (fderiv ℝ (fderiv ℝ f) z))) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • w)).hasFDerivAt.comp z hfd.hasFDerivAt)
    exact hcomp.neg.fderiv
  have hr0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by ext i; fin_cases i; rfl
  have hr1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by ext i; fin_cases i; rfl
  simp only [hr0, hr1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul]
  rw [hstep v, hstep u]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, neg_neg, Complex.ofReal_sub]
  ring

private lemma ddcForm_im {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) (u v : E) :
    (ddcForm f z ![u, v]).im = 0 := by
  rw [ddcForm_apply hf u v, Complex.ofReal_im]

private lemma ddcForm_J_invariant {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) (u v : E) :
    ddcForm f z ![Complex.I • u, Complex.I • v] = ddcForm f z ![u, v] := by
  rw [ddcForm_apply hf, ddcForm_apply hf]
  have hsym := hf.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hII : ∀ x : E, Complex.I • (Complex.I • x) = -x := fun x => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hII u, hII v, map_neg, map_neg, hsym (Complex.I • v) u, hsym (Complex.I • u) v]
  congr 1
  ring

private lemma ddcForm_re_diag {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) (u : E) :
    (ddcForm f z ![u, Complex.I • u]).re =
      fderiv ℝ (fderiv ℝ f) z u u +
        fderiv ℝ (fderiv ℝ f) z (Complex.I • u) (Complex.I • u) := by
  rw [ddcForm_apply hf u (Complex.I • u), Complex.ofReal_re]
  have hII : Complex.I • (Complex.I • u) = -u := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hII, map_neg]
  ring

private lemma sndFDeriv_eq_deriv_deriv {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) (v : E) :
    fderiv ℝ (fderiv ℝ f) z v v = deriv (deriv (fun t : ℝ => f (z + t • v))) 0 := by
  let γ : ℝ → E := fun t => z + t • v
  have hγ : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => z + x • v) (0 + (1 : ℝ) • v) t :=
      (hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const v)
    simpa [γ] using h1
  have hγ0 : γ 0 = z := by simp [γ]
  have hcd_nhds : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y := by
    have h1 := (hf.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp)
    filter_upwards [h1] with y hy
    exact hy.differentiableAt (by simp)
  have hγ_cont : ContinuousAt γ 0 := (hγ 0).continuousAt
  have hderiv_eq : deriv (fun t : ℝ => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ f (γ t) v := by
    filter_upwards [hγ_cont.eventually (by rwa [hγ0])] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)) (γ 0) := by
    rw [hγ0]
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hfd.hasFDerivAt
  have h2_eq : deriv (fun t : ℝ => fderiv ℝ f (γ t) v) 0 = fderiv ℝ (fderiv ℝ f) z v v := by
    have hcomp' := hcomp.comp_hasDerivAt (0 : ℝ) (hγ 0)
    exact hcomp'.deriv
  rw [hderiv_eq.deriv_eq, h2_eq]

private lemma ddcForm_add {f g : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z)
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) :
    ddcForm (fun y => f y + g y) z = ddcForm f z + ddcForm g z := by
  have hnhds : dcForm (fun y => f y + g y) =ᶠ[𝓝 z] fun y => dcForm f y + dcForm g y := by
    have hf1 := (hf.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp)
    have hg1 := (hg.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp)
    filter_upwards [hf1, hg1] with y hyf hyg
    have hdf := hyf.differentiableAt (by simp)
    have hdg := hyg.differentiableAt (by simp)
    simp only [dcForm, fderiv_fun_add hdf hdg, map_add]
  rw [ddcForm, hnhds.extDeriv_eq]
  exact extDeriv_fun_add ((dcForm_contDiffAt hf).differentiableAt (by simp))
    ((dcForm_contDiffAt hg).differentiableAt (by simp))

private lemma ddcForm_congr {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    ddcForm f z = ddcForm g z := by
  have hdc : dcForm f =ᶠ[𝓝 z] dcForm g := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp only [dcForm, hy.fderiv_eq]
  exact hdc.extDeriv_eq

/-- Holomorphic pullback invariance of dd^c. -/
private lemma ddcForm_comp_holomorphic {φ : E → F} {f : F → ℝ} {z : E}
    (hφ : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) φ z)
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (φ z)) :
    ddcForm (f ∘ φ) z = (ddcForm f (φ z)).compContinuousLinearMap (fderiv ℝ φ z) := by
  have hφ_nhds := (hφ.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp)
  have hf_nhds := hφ.continuousAt.eventually
    ((hf.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp))
  have hdc_eq : dcForm (f ∘ φ) =ᶠ[𝓝 z]
      fun w => (dcForm f (φ w)).compContinuousLinearMap (fderiv ℝ φ w) := by
    filter_upwards [hφ_nhds, hf_nhds] with w hwφ hwf
    have hφC : DifferentiableAt ℂ φ w := hwφ.differentiableAt (by simp)
    have hφR : DifferentiableAt ℝ φ w := hφC.restrictScalars ℝ
    have hfR : DifferentiableAt ℝ f (φ w) := hwf.differentiableAt (by simp)
    have hIcomm : ∀ v : E, fderiv ℝ φ w (Complex.I • v) = Complex.I • fderiv ℝ φ w v := fun v => by
      have hres : fderiv ℝ φ w = (fderiv ℂ φ w).restrictScalars ℝ :=
        (hφC.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hres]
      exact (fderiv ℂ φ w).map_smul Complex.I v
    ext v
    simp only [dcForm, dcCLM_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_apply]
    rw [fderiv_comp w hfR hφR, ContinuousLinearMap.comp_apply, hIcomm]
  rw [ddcForm, hdc_eq.extDeriv_eq]
  exact extDeriv_pullback ((dcForm_contDiffAt hf).differentiableAt (by simp))
    (hφ.restrict_scalars ℝ)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)

/-- dd^c vanishes on log |h|^2 for any nowhere-vanishing holomorphic function h. -/
private lemma ddcForm_log_normSq_holomorphic {h : E → ℂ} {z : E}
    (hh : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) h z) (hz : h z ≠ 0) :
    ddcForm (fun w => Real.log (Complex.normSq (h w))) z = 0 := by
  have hne_nhds : ∀ᶠ w in 𝓝 z, h w ≠ 0 :=
    hh.continuousAt.eventually (isOpen_ne.mem_nhds hz)
  have hh_nhds := (hh.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp)
  let g : E → (E →L[ℂ] ℂ) := fun w => ((2 : ℂ) * (h w)⁻¹) • fderiv ℂ h w
  let restrictCLM : (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun L => L.restrictScalars ℝ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun L => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v => L.le_opNorm v)
  let Ψ : (E →L[ℂ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp
        ((ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.imCLM).comp restrictCLM))
  have hdc_eq : dcForm (fun w => Real.log (Complex.normSq (h w))) =ᶠ[𝓝 z]
      fun w => Ψ (g w) := by
    filter_upwards [hne_nhds, hh_nhds] with w hwn hwh
    have hhC : DifferentiableAt ℂ h w := hwh.differentiableAt (by simp)
    have hnsq_deriv : HasFDerivAt (fun y => Complex.normSq (h y))
        (Complex.reCLM.comp ((((2 : ℂ) * star (h w)) • fderiv ℂ h w).restrictScalars ℝ)) w := by
      have h1 : HasFDerivAt (fun y => (h y).re ^ 2 + (h y).im ^ 2)
          ((2 * (h w).re) • (Complex.reCLM.comp ((fderiv ℂ h w).restrictScalars ℝ)) +
           (2 * (h w).im) • (Complex.imCLM.comp ((fderiv ℂ h w).restrictScalars ℝ))) w := by
        have hre : HasFDerivAt (fun y => (h y).re)
            (Complex.reCLM.comp ((fderiv ℂ h w).restrictScalars ℝ)) w :=
          Complex.reCLM.hasFDerivAt.comp w (hhC.hasFDerivAt.restrictScalars ℝ)
        have him : HasFDerivAt (fun y => (h y).im)
            (Complex.imCLM.comp ((fderiv ℂ h w).restrictScalars ℝ)) w :=
          Complex.imCLM.hasFDerivAt.comp w (hhC.hasFDerivAt.restrictScalars ℝ)
        have hre2 := hre.pow 2
        have him2 := him.pow 2
        refine (hre2.add him2).congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
          nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      convert h1 using 1
      · funext y; simp [Complex.normSq_apply, sq]
      · ext v
        simp [Complex.mul_re, Complex.mul_im] <;> ring
    have hlog_deriv : HasFDerivAt (fun y => Real.log (Complex.normSq (h y)))
        ((Complex.normSq (h w))⁻¹ •
          (Complex.reCLM.comp ((((2 : ℂ) * star (h w)) • fderiv ℂ h w).restrictScalars ℝ))) w := by
      have hpos : Complex.normSq (h w) ≠ 0 := (Complex.normSq_pos.mpr hwn).ne'
      exact (Real.hasDerivAt_log hpos).comp_hasFDerivAt w hnsq_deriv
    ext v
    have hΨ_app : Ψ (g w) v = ((2 * (h w)⁻¹ * fderiv ℂ h w (v 0)).im : ℂ) := rfl
    rw [hΨ_app, dcForm, dcCLM_apply, hlog_deriv.fderiv, ← Complex.ofReal_neg]
    congr 1
    have hlin : fderiv ℂ h w (Complex.I • v 0) = Complex.I * fderiv ℂ h w (v 0) := by
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, smul_eq_mul, hlin,
      Complex.star_def]
    rw [Complex.inv_def]
    simp only [Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [ddcForm, hdc_eq.extDeriv_eq]
  have hgC : DifferentiableAt ℂ g z := by
    have hinvC : DifferentiableAt ℂ (fun w => (2 : ℂ) * (h w)⁻¹) z :=
      ((hh.differentiableAt (by simp)).inv hz).const_mul 2
    have hfdC : DifferentiableAt ℂ (fderiv ℂ h) z :=
      (hh.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiableAt (by simp)
    exact hinvC.smul hfdC
  have hΨg : DifferentiableAt ℝ (fun w => Ψ (g w)) z :=
    Ψ.differentiableAt.comp z (hgC.restrictScalars ℝ)
  ext v
  have hv01 : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv01, extDeriv_apply hΨg, Fin.sum_univ_two]
  have hr0 : (0 : Fin 2).removeNth ![v 0, v 1] = ![v 1] := by ext i; fin_cases i; rfl
  have hr1 : (1 : Fin 2).removeNth ![v 0, v 1] = ![v 0] := by ext i; fin_cases i; rfl
  simp only [hr0, hr1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hdg_ev : ∀ w₀ : E,
      fderiv ℝ (fun w => Ψ (g w) ![w₀]) z =
        Complex.ofRealCLM.comp (Complex.imCLM.comp
          (((ContinuousLinearMap.apply ℂ ℂ w₀).comp (fderiv ℂ g z)).restrictScalars ℝ)) := by
    intro w₀
    have heq : (fun w => Ψ (g w) ![w₀]) =
        fun w => Complex.ofRealCLM (Complex.imCLM ((ContinuousLinearMap.apply ℂ ℂ w₀) (g w))) := by
      funext w; rfl
    rw [heq]
    have h1 : HasFDerivAt (fun w => (ContinuousLinearMap.apply ℂ ℂ w₀) (g w))
        ((ContinuousLinearMap.apply ℂ ℂ w₀).comp (fderiv ℂ g z)) z :=
      (ContinuousLinearMap.apply ℂ ℂ w₀).hasFDerivAt.comp z hgC.hasFDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp z
      (Complex.imCLM.hasFDerivAt.comp z (h1.restrictScalars ℝ))).fderiv
  rw [hdg_ev (v 1), hdg_ev (v 0)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply]
  suffices hsym : fderiv ℂ g z (v 0) (v 1) = fderiv ℂ g z (v 1) (v 0) by
    rw [hsym, add_neg_cancel]
  have hinv_deriv : HasFDerivAt (fun w => 2 * (h w)⁻¹)
      ((-2 * ((h z) ^ 2)⁻¹) • fderiv ℂ h z) z := by
    have h1 : HasDerivAt (fun x : ℂ => 2 * x⁻¹) (2 * (-(h z ^ 2)⁻¹)) (h z) :=
      (hasDerivAt_inv hz).const_mul 2
    have h2 := h1.comp_hasFDerivAt z (hh.differentiableAt (by simp)).hasFDerivAt
    refine h2.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hfdC : DifferentiableAt ℂ (fderiv ℂ h) z :=
    (hh.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiableAt (by simp)
  have hg_deriv : HasFDerivAt g
      ((2 * (h z)⁻¹) • fderiv ℂ (fderiv ℂ h) z +
        ((-2 * ((h z) ^ 2)⁻¹) • fderiv ℂ h z).smulRight (fderiv ℂ h z)) z :=
    hinv_deriv.smul hfdC.hasFDerivAt
  rw [hg_deriv.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hsym2 := hh.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) (v 0) (v 1)
  rw [hsym2]
  ring

end LocalDDC

/-! ### 1D real convexity of log-sum-exp and Lagrange strict positivity -/

/-- Second derivative of log(sum c_i exp(phi_i(t))) is >= weighted average of phi_i''(0). -/
private lemma deriv2_log_sum_exp_ge {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) (hs : s.Nonempty)
    (φ : ι → ℝ → ℝ) (hφ : ∀ i ∈ s, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i) 0) :
    (∑ i ∈ s, c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0) /
        (∑ i ∈ s, c i * Real.exp (φ i 0)) ≤
      deriv (deriv (fun t => Real.log (∑ i ∈ s, c i * Real.exp (φ i t)))) 0 := by
  let S : ℝ → ℝ := fun t => ∑ i ∈ s, c i * Real.exp (φ i t)
  have hS_pos : ∀ t, 0 < S t := fun t =>
    Finset.sum_pos (fun i hi => mul_pos (hc i hi) (Real.exp_pos _)) hs
  have hφ_nhds : ∀ i ∈ s, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (φ i) t := fun i hi => by
    filter_upwards [((hφ i hi).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).eventually (by simp)] with t ht
    exact ht.differentiableAt (by simp)
  have hS_deriv_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt S (∑ i ∈ s, c i * Real.exp (φ i t) * deriv (φ i) t) t := by
    have hall_gen : ∀ u : Finset ι, (∀ i ∈ u, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (φ i) t) →
        ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ u, DifferentiableAt ℝ (φ i) t := by
      intro u
      refine Finset.induction_on u (fun _ => Filter.Eventually.of_forall fun _ _ h => absurd h (Finset.notMem_empty _)) ?_
      intro a t _ ih hu
      filter_upwards [hu a (Finset.mem_insert_self a t),
        ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))] with x hxa hxt
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hxa
      · exact hxt i hit
    filter_upwards [hall_gen s hφ_nhds] with t ht
    have hterm : ∀ i ∈ s, HasDerivAt (fun x => c i * Real.exp (φ i x))
        (c i * Real.exp (φ i t) * deriv (φ i) t) t := fun i hi => by
      have h1 := ((ht i hi).hasDerivAt.exp).const_mul (c i)
      simpa [mul_assoc] using h1
    exact HasDerivAt.fun_sum hterm
  have hlog_deriv_nhds : deriv (fun t => Real.log (S t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (∑ i ∈ s, c i * Real.exp (φ i t) * deriv (φ i) t) / S t := by
    filter_upwards [hS_deriv_nhds] with t ht
    exact (ht.log (hS_pos t).ne').deriv
  have hnum_deriv : HasDerivAt
      (fun t => ∑ i ∈ s, c i * Real.exp (φ i t) * deriv (φ i) t)
      (∑ i ∈ s, (c i * Real.exp (φ i 0) * (deriv (φ i) 0) ^ 2 +
        c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0)) 0 := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    have h1 : DifferentiableAt ℝ (φ i) 0 := (hφ i hi).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (deriv (φ i)) 0 := by
      have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (deriv (φ i)) 0 := by
        have hf : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ (φ i)) 0 :=
          (hφ i hi).fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
        have heq : deriv (φ i) = fun t => fderiv ℝ (φ i) t 1 := by
          funext t; rw [fderiv_apply_one_eq_deriv]
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hf
      exact hcd1.differentiableAt one_ne_zero
    have ha : HasDerivAt (fun t => c i * Real.exp (φ i t))
        (c i * Real.exp (φ i 0) * deriv (φ i) 0) 0 := by
      simpa [mul_assoc] using (h1.hasDerivAt.exp).const_mul (c i)
    have hmul : HasDerivAt (fun t => c i * Real.exp (φ i t) * deriv (φ i) t)
        (c i * Real.exp (φ i 0) * deriv (φ i) 0 * deriv (φ i) 0 +
          c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0) 0 := ha.mul h2.hasDerivAt
    have hmul_eq : c i * Real.exp (φ i 0) * deriv (φ i) 0 * deriv (φ i) 0 +
        c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0 =
        c i * Real.exp (φ i 0) * (deriv (φ i) 0) ^ 2 +
        c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0 := by ring
    rwa [hmul_eq] at hmul
  have hS0 : HasDerivAt S (∑ i ∈ s, c i * Real.exp (φ i 0) * deriv (φ i) 0) 0 :=
    hS_deriv_nhds.self_of_nhds
  have hquot : HasDerivAt (fun t => (∑ i ∈ s, c i * Real.exp (φ i t) * deriv (φ i) t) / S t)
      (((∑ i ∈ s, (c i * Real.exp (φ i 0) * (deriv (φ i) 0) ^ 2 +
          c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0)) * S 0 -
        (∑ i ∈ s, c i * Real.exp (φ i 0) * deriv (φ i) 0) *
          (∑ i ∈ s, c i * Real.exp (φ i 0) * deriv (φ i) 0)) / (S 0) ^ 2) 0 :=
    hnum_deriv.div hS0 (hS_pos 0).ne'
  rw [hlog_deriv_nhds.deriv_eq, hquot.deriv]
  set W : ℝ := S 0
  have hW : 0 < W := hS_pos 0
  set A : ℝ := ∑ i ∈ s, c i * Real.exp (φ i 0) * deriv (φ i) 0
  set B : ℝ := ∑ i ∈ s, c i * Real.exp (φ i 0) * (deriv (φ i) 0) ^ 2
  set C : ℝ := ∑ i ∈ s, c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0
  have hsum_split : ∑ i ∈ s, (c i * Real.exp (φ i 0) * (deriv (φ i) 0) ^ 2 +
      c i * Real.exp (φ i 0) * deriv (deriv (φ i)) 0) = B + C := Finset.sum_add_distrib
  rw [hsum_split]
  have hcs : A ^ 2 ≤ W * B := by
    have hnn : 0 ≤ ∑ i ∈ s, c i * Real.exp (φ i 0) * (W * deriv (φ i) 0 - A) ^ 2 :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (mul_nonneg (hc i hi).le (Real.exp_pos _).le) (sq_nonneg _)
    have hexp : ∑ i ∈ s, c i * Real.exp (φ i 0) * (W * deriv (φ i) 0 - A) ^ 2 =
        W * (W * B - A ^ 2) := by
      have hterm : ∀ i ∈ s,
          c i * Real.exp (φ i 0) * (W * deriv (φ i) 0 - A) ^ 2 =
          W ^ 2 * (c i * Real.exp (φ i 0) * (deriv (φ i) 0) ^ 2) -
          2 * W * A * (c i * Real.exp (φ i 0) * deriv (φ i) 0) +
          A ^ 2 * (c i * Real.exp (φ i 0)) := fun i _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      change W ^ 2 * B - 2 * W * A * A + A ^ 2 * W = W * (W * B - A ^ 2)
      ring
    rw [hexp] at hnn
    nlinarith
  rw [div_le_div_iff₀ hW (pow_pos hW 2)]
  nlinarith

/-- Strict real Laplacian positivity of log ||a + t b||_2^2 for linearly independent a, b in C^m. -/
private lemma laplacian_log_vecNormSq_pos {m : ℕ} (a b : Fin m → ℂ)
    (hli : ∀ α β : ℂ, α • a + β • b = 0 → α = 0 ∧ β = 0) :
    0 < deriv (deriv (fun s : ℝ => Real.log (vecNormSq (a + (s : ℂ) • b)))) 0 +
        deriv (deriv (fun τ : ℝ => Real.log (vecNormSq (a + ((τ : ℂ) * Complex.I) • b)))) 0 := by
  have ha0 : a ≠ 0 := fun h => by
    have := hli 1 0 (by simp [h])
    exact one_ne_zero this.1
  have hQ0 : 0 < vecNormSq a := vecNormSq_pos ha0
  let p : ℝ := vecNormSq a
  let q : ℝ := vecNormSq b
  let z_inner : ℂ := ∑ j : Fin m, star (a j) * b j
  have hpoly_re : ∀ s : ℝ, vecNormSq (a + (s : ℂ) • b) = p + 2 * z_inner.re * s + q * s ^ 2 := by
    intro s
    simp only [vecNormSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, q, z_inner,
      Complex.re_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hpoly_im : ∀ τ : ℝ, vecNormSq (a + ((τ : ℂ) * Complex.I) • b) =
      p - 2 * z_inner.im * τ + q * τ ^ 2 := by
    intro τ
    simp only [vecNormSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, q, z_inner,
      Complex.im_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hquad_d2 : ∀ (c₁ : ℝ),
      deriv (deriv (fun t : ℝ => Real.log (p + c₁ * t + q * t ^ 2))) 0 =
        (2 * q * p - c₁ ^ 2) / p ^ 2 := by
    intro c₁
    let g : ℝ → ℝ := fun t => p + c₁ * t + q * t ^ 2
    have hg0 : 0 < g 0 := by simpa [g, p] using hQ0
    have hg_cont : Continuous g := by fun_prop
    have hg_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
      hg_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hg0)
    have hg_deriv : ∀ t, HasDerivAt g (c₁ + 2 * q * t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => p + c₁ * x) c₁ t := by
        simpa using (hasDerivAt_id t |>.const_mul c₁).const_add p
      have h2 : HasDerivAt (fun x : ℝ => q * x ^ 2) (2 * q * t) t := by
        have h2' : HasDerivAt (fun x : ℝ => q * x ^ 2) (q * ((2 : ℕ) * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul q
        have hval : q * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = 2 * q * t := by norm_num; ring
        rwa [hval] at h2'
      exact h1.add h2
    have hd1 : deriv (fun t => Real.log (g t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (c₁ + 2 * q * t) / g t := by
      filter_upwards [hg_pos] with t ht
      exact ((hg_deriv t).log ht.ne').deriv
    have hd2 : HasDerivAt (fun t => (c₁ + 2 * q * t) / g t)
        ((2 * q * g 0 - (c₁ + 2 * q * 0) * (c₁ + 2 * q * 0)) / (g 0) ^ 2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => c₁ + 2 * q * t) (2 * q) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ) |>.const_mul (2 * q)).const_add c₁
      exact hnum.div (hg_deriv 0) hg0.ne'
    rw [hd1.deriv_eq, hd2.deriv]
    simp only [g, mul_zero, add_zero, zero_pow two_ne_zero]
    ring
  have h1 : deriv (deriv (fun s : ℝ => Real.log (vecNormSq (a + (s : ℂ) • b)))) 0 =
      (2 * q * p - (2 * z_inner.re) ^ 2) / p ^ 2 := by
    simp_rw [hpoly_re]
    exact hquad_d2 (2 * z_inner.re)
  have h2 : deriv (deriv (fun τ : ℝ => Real.log (vecNormSq (a + ((τ : ℂ) * Complex.I) • b)))) 0 =
      (2 * q * p - (-2 * z_inner.im) ^ 2) / p ^ 2 := by
    have hrew : ∀ τ : ℝ, p - 2 * z_inner.im * τ + q * τ ^ 2 = p + (-2 * z_inner.im) * τ + q * τ ^ 2 :=
      fun τ => by ring
    simp_rw [hpoly_im, hrew]
    exact hquad_d2 (-2 * z_inner.im)
  rw [h1, h2]
  have hlag : 2 * (p * q - Complex.normSq z_inner) =
      ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (a j * b l - a l * b j) := by
    have hterm : ∀ j l : Fin m,
        Complex.normSq (a j * b l - a l * b j) =
          Complex.normSq (a j) * Complex.normSq (b l) +
          Complex.normSq (a l) * Complex.normSq (b j) -
          2 * ((star (a j) * b j) * star (star (a l) * b l)).re := by
      intro j l
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (a j) * Complex.normSq (b l) = p * q := by
      simp only [p, q, vecNormSq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hs2 : ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (a l) * Complex.normSq (b j) = p * q := by
      rw [Finset.sum_comm]
      exact hs1
    have hs3 : ∑ j : Fin m, ∑ l : Fin m,
        2 * ((star (a j) * b j) * star (star (a l) * b l)).re = 2 * Complex.normSq z_inner := by
      simp only [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
      have hconj : ∑ l : Fin m, star (star (a l) * b l) = star z_inner := by
        simp only [z_inner, Complex.star_def, _root_.map_sum]
      rw [hconj]
      change 2 * (z_inner * star z_inner).re = 2 * Complex.normSq z_inner
      rw [Complex.star_def, Complex.mul_conj]
      simp
    rw [hs1, hs2, hs3]
    ring
  have hstrict : 0 < p * q - Complex.normSq z_inner := by
    have hnn : 0 ≤ ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (a j * b l - a l * b j) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _
    have hne : ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (a j * b l - a l * b j) ≠ 0 := by
      intro h0
      have hall : ∀ j l : Fin m, a j * b l - a l * b j = 0 := by
        intro j l
        have hj := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)).mp h0 j (Finset.mem_univ j)
        have hjl := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => Complex.normSq_nonneg _)).mp hj l (Finset.mem_univ l)
        exact Complex.normSq_eq_zero.mp hjl
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha0
      simp only [Pi.zero_apply] at hj₀
      have hdep : (b j₀ / a j₀) • a + (-1 : ℂ) • b = 0 := by
        ext l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, Pi.zero_apply]
        have hjl := hall j₀ l
        have heq : a j₀ * b l = a l * b j₀ := sub_eq_zero.mp hjl
        field_simp [hj₀]
        linear_combination -heq
      have h01 := (hli (b j₀ / a j₀) (-1) hdep).2
      norm_num at h01
    have hpos : 0 < ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (a j * b l - a l * b j) :=
      lt_of_le_of_ne hnn (Ne.symm hne)
    linarith
  have hnum : 0 < (2 * q * p - (2 * z_inner.re) ^ 2) + (2 * q * p - (-2 * z_inner.im) ^ 2) := by
    have hns : Complex.normSq z_inner = z_inner.re ^ 2 + z_inner.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    nlinarith
  rw [← add_div]
  exact div_pos hnum (pow_pos hQ0 2)

/-! ### Pullback of a Kahler form along the bundle projection -/

section PullbackForm

variable {n r : ℕ} {M P : Type}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
  [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) M]
  [TopologicalSpace P] [ChartedSpace (Fin (n + r) → ℂ) P]
  [IsManifold (modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (⊤ : WithTop ℕ∞) P]

private lemma chart_trans_holomorphic {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) (⊤ : WithTop ℕ∞) X]
    {e₁ e₂ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin d → ℂ) X) (he₂ : e₂ ∈ atlas (Fin d → ℂ) X) :
    ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source := by
  have hmem := HasGroupoid.compatible
    (G := contDiffGroupoid (⊤ : WithTop ℕ∞) (modelWithCornersSelf ℂ (Fin d → ℂ))) he₁ he₂
  have htop : ContDiffOn ℂ (⊤ : WithTop ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm] using hmem.1
  exact htop.of_le le_top

/-- Real basis vector of Fin d -> C indexed by Fin d x Bool (false -> 1, true -> I). -/
private def basisR {d : ℕ} (a : Fin d × Bool) : Fin d → ℂ :=
  Pi.single (M := fun _ => ℂ) a.1 (if a.2 then Complex.I else 1)

/-- Real coordinate functional of Fin d -> C dual to basisR. -/
private def coordR {d : ℕ} (a : Fin d × Bool) : (Fin d → ℂ) →L[ℝ] ℝ :=
  (if a.2 then Complex.imCLM else Complex.reCLM).comp (ContinuousLinearMap.proj (R := ℝ) a.1)

private lemma sum_coordR_smul_basisR {d : ℕ} (x : Fin d → ℂ) :
    ∑ a : Fin d × Bool, coordR a x • basisR a = x := by
  ext j
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Complex.real_smul, basisR, coordR, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      Pi.single_eq_same, mul_one, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [add_comm]
    exact Complex.re_add_im (x j)
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Constant elementary real 2-form dx_c wedge dx_d on Fin m -> C. -/
private def dxWedge {m : ℕ} (c d : Fin m × Bool) : FormAt m 2 where
  toFun v := ((coordR c (v 0) * coordR d (v 1) - coordR c (v 1) * coordR d (v 0) : ℝ) : ℂ)
  map_update_add' v i x y := by
    fin_cases i
    · change ((coordR c (Function.update v 0 (x + y) 0) * coordR d (Function.update v 0 (x + y) 1) -
          coordR c (Function.update v 0 (x + y) 1) * coordR d (Function.update v 0 (x + y) 0) : ℝ) : ℂ) =
        ((coordR c (Function.update v 0 x 0) * coordR d (Function.update v 0 x 1) -
          coordR c (Function.update v 0 x 1) * coordR d (Function.update v 0 x 0) : ℝ) : ℂ) +
        ((coordR c (Function.update v 0 y 0) * coordR d (Function.update v 0 y 1) -
          coordR c (Function.update v 0 y 1) * coordR d (Function.update v 0 y 0) : ℝ) : ℂ)
      simp only [Function.update_self, Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
        map_add, ← Complex.ofReal_add]
      congr 1; ring
    · change ((coordR c (Function.update v 1 (x + y) 0) * coordR d (Function.update v 1 (x + y) 1) -
          coordR c (Function.update v 1 (x + y) 1) * coordR d (Function.update v 1 (x + y) 0) : ℝ) : ℂ) =
        ((coordR c (Function.update v 1 x 0) * coordR d (Function.update v 1 x 1) -
          coordR c (Function.update v 1 x 1) * coordR d (Function.update v 1 x 0) : ℝ) : ℂ) +
        ((coordR c (Function.update v 1 y 0) * coordR d (Function.update v 1 y 1) -
          coordR c (Function.update v 1 y 1) * coordR d (Function.update v 1 y 0) : ℝ) : ℂ)
      simp only [Function.update_self, Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        map_add, ← Complex.ofReal_add]
      congr 1; ring
  map_update_smul' v i r x := by
    fin_cases i
    · change ((coordR c (Function.update v 0 (r • x) 0) * coordR d (Function.update v 0 (r • x) 1) -
          coordR c (Function.update v 0 (r • x) 1) * coordR d (Function.update v 0 (r • x) 0) : ℝ) : ℂ) =
        r • ((coordR c (Function.update v 0 x 0) * coordR d (Function.update v 0 x 1) -
          coordR c (Function.update v 0 x 1) * coordR d (Function.update v 0 x 0) : ℝ) : ℂ)
      simp only [Function.update_self, Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
        map_smul, smul_eq_mul, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1; ring
    · change ((coordR c (Function.update v 1 (r • x) 0) * coordR d (Function.update v 1 (r • x) 1) -
          coordR c (Function.update v 1 (r • x) 1) * coordR d (Function.update v 1 (r • x) 0) : ℝ) : ℂ) =
        r • ((coordR c (Function.update v 1 x 0) * coordR d (Function.update v 1 x 1) -
          coordR c (Function.update v 1 x 1) * coordR d (Function.update v 1 x 0) : ℝ) : ℂ)
      simp only [Function.update_self, Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        map_smul, smul_eq_mul, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1; ring
  map_eq_zero_of_eq' v i j h hij := by
    have hv : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.symm
      · exact absurd rfl hij
    simp [hv]
  cont := by
    have h0 : Continuous (fun v : Fin 2 → Fin m → ℂ => coordR c (v 0) * coordR d (v 1)) :=
      ((coordR c).continuous.comp (continuous_apply 0)).mul ((coordR d).continuous.comp (continuous_apply 1))
    have h1 : Continuous (fun v : Fin 2 → Fin m → ℂ => coordR c (v 1) * coordR d (v 0)) :=
      ((coordR c).continuous.comp (continuous_apply 1)).mul ((coordR d).continuous.comp (continuous_apply 0))
    exact Complex.continuous_ofReal.comp (h0.sub h1)

private lemma formAt2_eval_basis {d : ℕ} (α : FormAt d 2) (u v : Fin d → ℂ) :
    α ![u, v] = ∑ a : Fin d × Bool, ∑ b : Fin d × Bool,
      ((coordR a u * coordR b v : ℝ) : ℂ) * α ![basisR a, basisR b] := by
  have hu : u = ∑ a : Fin d × Bool, coordR a u • basisR a := (sum_coordR_smul_basisR u).symm
  have hv : v = ∑ b : Fin d × Bool, coordR b v • basisR b := (sum_coordR_smul_basisR v).symm
  have h1 : ∀ w : Fin d → ℂ,
      α ![u, w] = ∑ a : Fin d × Bool, (coordR a u : ℂ) * α ![basisR a, w] := fun w => by
    conv_lhs => rw [hu]
    have hsum0 : ∀ (s : Finset (Fin d × Bool)),
        α ![∑ a ∈ s, coordR a u • basisR a, w] = ∑ a ∈ s, (coordR a u : ℂ) * α ![basisR a, w] := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp only [Finset.sum_empty]
        exact α.map_coord_zero (0 : Fin 2) rfl
      · intro a s has ih
        rw [Finset.sum_insert has, Finset.sum_insert has]
        have hupd : ![coordR a u • basisR a + ∑ b ∈ s, coordR b u • basisR b, w] =
            Function.update ![0, w] 0 (coordR a u • basisR a + ∑ b ∈ s, coordR b u • basisR b) := by
          ext j; fin_cases j <;> simp
        rw [hupd, α.map_update_add, α.map_update_smul, Complex.real_smul]
        have ha : Function.update ![0, w] 0 (basisR a) = ![basisR a, w] := by ext j; fin_cases j <;> simp
        have hs : Function.update ![0, w] 0 (∑ b ∈ s, coordR b u • basisR b) =
            ![∑ b ∈ s, coordR b u • basisR b, w] := by ext j; fin_cases j <;> simp
        rw [ha, hs, ih]
    exact hsum0 Finset.univ
  have h2 : ∀ a : Fin d × Bool,
      α ![basisR a, v] = ∑ b : Fin d × Bool, (coordR b v : ℂ) * α ![basisR a, basisR b] := fun a => by
    conv_lhs => rw [hv]
    have hsum1 : ∀ (s : Finset (Fin d × Bool)),
        α ![basisR a, ∑ b ∈ s, coordR b v • basisR b] =
          ∑ b ∈ s, (coordR b v : ℂ) * α ![basisR a, basisR b] := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp only [Finset.sum_empty]
        exact α.map_coord_zero (1 : Fin 2) rfl
      · intro b s hbs ih
        rw [Finset.sum_insert hbs, Finset.sum_insert hbs]
        have hupd : ![basisR a, coordR b v • basisR b + ∑ c ∈ s, coordR c v • basisR c] =
            Function.update ![basisR a, 0] 1 (coordR b v • basisR b + ∑ c ∈ s, coordR c v • basisR c) := by
          ext j; fin_cases j <;> simp
        rw [hupd, α.map_update_add, α.map_update_smul, Complex.real_smul]
        have hb : Function.update ![basisR a, 0] 1 (basisR b) = ![basisR a, basisR b] := by
          ext j; fin_cases j <;> simp
        have hs : Function.update ![basisR a, 0] 1 (∑ c ∈ s, coordR c v • basisR c) =
            ![basisR a, ∑ c ∈ s, coordR c v • basisR c] := by ext j; fin_cases j <;> simp
        rw [hb, hs, ih]
    exact hsum1 Finset.univ
  rw [h1 v]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h2 a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.ofReal_mul, mul_assoc]

private lemma compCLM_eq_sum_dxWedge {n m : ℕ} (α : FormAt n 2)
    (L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)) :
    α.compContinuousLinearMap L =
      (2 : ℂ)⁻¹ • ∑ c : Fin m × Bool, ∑ d : Fin m × Bool,
        (∑ a : Fin n × Bool, ∑ b : Fin n × Bool,
          ((coordR a (L (basisR c)) * coordR b (L (basisR d)) : ℝ) : ℂ) * α ![basisR a, basisR b]) •
          dxWedge c d := by
  ext v
  have hfun : (⇑L ∘ v) = ![L (v 0), L (v 1)] := by ext i; fin_cases i <;> rfl
  have hswap : α ![L (v 1), L (v 0)] = -α ![L (v 0), L (v 1)] := by
    have hs := α.map_swap ![L (v 0), L (v 1)] (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
    have hsw : ![L (v 0), L (v 1)] ∘ Equiv.swap (0 : Fin 2) 1 = ![L (v 1), L (v 0)] := by
      ext i; fin_cases i <;> simp
    rw [hsw] at hs
    exact hs
  have hrhs_term : ∀ (c d : Fin m × Bool),
      (∑ a : Fin n × Bool, ∑ b : Fin n × Bool,
        ((coordR a (L (basisR c)) * coordR b (L (basisR d)) : ℝ) : ℂ) * α ![basisR a, basisR b]) =
      α ![L (basisR c), L (basisR d)] := fun c d => (formAt2_eval_basis α (L (basisR c)) (L (basisR d))).symm
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul, hfun]
  have hcalc : ∑ c : Fin m × Bool, ∑ d : Fin m × Bool,
      (∑ a : Fin n × Bool, ∑ b : Fin n × Bool,
        ((coordR a (L (basisR c)) * coordR b (L (basisR d)) : ℝ) : ℂ) * α ![basisR a, basisR b]) *
        dxWedge c d v = 2 * α ![L (v 0), L (v 1)] := by
    have hsplit : ∀ c d : Fin m × Bool,
        (∑ a : Fin n × Bool, ∑ b : Fin n × Bool,
          ((coordR a (L (basisR c)) * coordR b (L (basisR d)) : ℝ) : ℂ) * α ![basisR a, basisR b]) *
          dxWedge c d v =
        ((coordR c (v 0) * coordR d (v 1) : ℝ) : ℂ) * α ![L (basisR c), L (basisR d)] -
        ((coordR c (v 1) * coordR d (v 0) : ℝ) : ℂ) * α ![L (basisR c), L (basisR d)] := fun c d => by
      rw [hrhs_term c d]
      change α ![L (basisR c), L (basisR d)] * ((coordR c (v 0) * coordR d (v 1) - coordR c (v 1) * coordR d (v 0) : ℝ) : ℂ) = _
      rw [Complex.ofReal_sub]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hev : ∀ u w : Fin m → ℂ,
        ∑ c : Fin m × Bool, ∑ d : Fin m × Bool,
          ((coordR c u * coordR d w : ℝ) : ℂ) * α ![L (basisR c), L (basisR d)] = α ![L u, L w] := by
      intro u w
      have h1 := formAt2_eval_basis (α.compContinuousLinearMap L) u w
      have hcomp : ∀ x y : Fin m → ℂ, (⇑L ∘ ![x, y]) = ![L x, L y] := fun x y => by
        ext j; fin_cases j <;> rfl
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp] at h1
      exact h1.symm
    rw [hev (v 0) (v 1), hev (v 1) (v 0), hswap]
    ring
  rw [hcalc, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

private lemma proj_in_charts_holomorphic (π : HolomorphicProjectiveBundle n r M P)
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {eM : OpenPartialHomeomorph M (Fin n → ℂ)} (heM : eM ∈ atlas (Fin n → ℂ) M)
    {z : Fin (n + r) → ℂ} (hz : z ∈ eP.target) (hx : π.proj (eP.symm z) ∈ eM.source) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (eM ∘ π.proj ∘ eP.symm) z := by
  have hmd := π.proj_holomorphic.contMDiffAt (x := eP.symm z)
  have hmemP := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (n := ⊤) heP
  have hmemM := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin n → ℂ)) (n := ⊤) heM
  have hiff := (contMDiffAt_iff_of_mem_maximalAtlas hmemP hmemM (eP.map_target hz) hx).mp hmd
  have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (eM ∘ π.proj ∘ eP.symm) z := by
    simpa [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      eP.right_inv hz, contDiffWithinAt_univ, Function.comp_assoc] using hiff.2
  exact hcd.of_le le_top

private lemma pullback_localRep_eq (π : HolomorphicProjectiveBundle n r M P)
    (ω : SmoothForm n M 2)
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {eM : OpenPartialHomeomorph M (Fin n → ℂ)} (heM : eM ∈ atlas (Fin n → ℂ) M)
    {z : Fin (n + r) → ℂ} (hz : z ∈ eP.target) (hx : π.proj (eP.symm z) ∈ eM.source) :
    localRep
      (fun p => (ω.toFun (π.proj p)).compContinuousLinearMap
        (fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p) ∘ π.proj ∘ (chartAt (Fin (n + r) → ℂ) p).symm)
          (chartAt (Fin (n + r) → ℂ) p p))) eP z =
      (localRep ω.toFun eM (eM (π.proj (eP.symm z)))).compContinuousLinearMap
        (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z) := by
  set p := eP.symm z
  set x := π.proj p
  set ep := chartAt (Fin (n + r) → ℂ) p
  set em := chartAt (Fin n → ℂ) x
  have hep : ep ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas (Fin (n + r) → ℂ) p
  have hem : em ∈ atlas (Fin n → ℂ) M := chart_mem_atlas (Fin n → ℂ) x
  have hp_ep : p ∈ ep.source := mem_chart_source (Fin (n + r) → ℂ) p
  have hx_em : x ∈ em.source := mem_chart_source (Fin n → ℂ) x
  have h1 : DifferentiableAt ℝ (ep ∘ eP.symm) z := by
    have hU : (eP.symm.trans ep).source ∈ 𝓝 z := (eP.symm.trans ep).open_source.mem_nhds ⟨hz, hp_ep⟩
    exact (((chart_trans_holomorphic heP hep).contDiffAt hU).differentiableAt (by simp)).restrictScalars ℝ
  have h2 : DifferentiableAt ℝ (em ∘ π.proj ∘ ep.symm) (ep p) := by
    exact ((proj_in_charts_holomorphic π hep hem (ep.map_source hp_ep)
      (by simpa [ep.left_inv hp_ep] using hx_em)).differentiableAt (by simp)).restrictScalars ℝ
  have h3 : DifferentiableAt ℝ (eM ∘ π.proj ∘ eP.symm) z :=
    ((proj_in_charts_holomorphic π heP heM hz hx).differentiableAt (by simp)).restrictScalars ℝ
  have h4 : DifferentiableAt ℝ (em ∘ eM.symm) (eM x) := by
    have hU : (eM.symm.trans em).source ∈ 𝓝 (eM x) :=
      (eM.symm.trans em).open_source.mem_nhds ⟨eM.map_source hx, by simpa [eM.left_inv hx] using hx_em⟩
    exact (((chart_trans_holomorphic heM hem).contDiffAt hU).differentiableAt (by simp)).restrictScalars ℝ
  have heq1 : (em ∘ π.proj ∘ eP.symm) =ᶠ[𝓝 z] ((em ∘ π.proj ∘ ep.symm) ∘ (ep ∘ eP.symm)) := by
    have hU : (eP.symm.trans ep).source ∈ 𝓝 z := (eP.symm.trans ep).open_source.mem_nhds ⟨hz, hp_ep⟩
    filter_upwards [hU] with w hw
    have hw2 : eP.symm w ∈ ep.source := hw.2
    show em (π.proj (eP.symm w)) = em (π.proj (ep.symm (ep (eP.symm w))))
    rw [ep.left_inv hw2]
  have heq2 : (em ∘ π.proj ∘ eP.symm) =ᶠ[𝓝 z] ((em ∘ eM.symm) ∘ (eM ∘ π.proj ∘ eP.symm)) := by
    have hcont : ContinuousAt (π.proj ∘ eP.symm) z :=
      π.proj_holomorphic.continuous.continuousAt.comp
        (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz))
    filter_upwards [eP.open_target.mem_nhds hz, hcont.eventually (eM.open_source.mem_nhds hx)] with w _ hwx
    have hwx' : π.proj (eP.symm w) ∈ eM.source := hwx
    show em (π.proj (eP.symm w)) = em (eM.symm (eM (π.proj (eP.symm w))))
    rw [eM.left_inv hwx']
  have hd_lhs : fderiv ℝ (em ∘ π.proj ∘ eP.symm) z =
      (fderiv ℝ (em ∘ π.proj ∘ ep.symm) (ep p)).comp (fderiv ℝ (ep ∘ eP.symm) z) := by
    rw [heq1.fderiv_eq]
    exact fderiv_comp z h2 h1
  have hd_rhs : fderiv ℝ (em ∘ π.proj ∘ eP.symm) z =
      (fderiv ℝ (em ∘ eM.symm) (eM x)).comp (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z) := by
    rw [heq2.fderiv_eq]
    exact fderiv_comp z h4 h3
  ext v
  simp only [localRep, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    eM.left_inv hx]
  have hcomp_eq : (fun j => (fderiv ℝ (em ∘ π.proj ∘ ep.symm) (ep p)) ((fderiv ℝ (ep ∘ eP.symm) z) (v j))) =
      (fun j => (fderiv ℝ (em ∘ eM.symm) (eM x)) ((fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z) (v j))) := by
    funext j
    have h1j := congr_arg (fun L => L (v j)) hd_lhs
    have h2j := congr_arg (fun L => L (v j)) hd_rhs
    exact h1j.symm.trans h2j
  exact congr_arg (ω.toFun x) hcomp_eq

private def pullbackForm (π : HolomorphicProjectiveBundle n r M P) (ω : SmoothForm n M 2) :
    SmoothForm (n + r) P 2 where
  toFun p :=
    (ω.toFun (π.proj p)).compContinuousLinearMap
      (fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p) ∘ π.proj ∘ (chartAt (Fin (n + r) → ℂ) p).symm)
        (chartAt (Fin (n + r) → ℂ) p p))
  smooth_localRep eP heP := by
    intro z₀ hz₀
    set x₀ := π.proj (eP.symm z₀)
    set eM := chartAt (Fin n → ℂ) x₀
    have heM : eM ∈ atlas (Fin n → ℂ) M := chart_mem_atlas (Fin n → ℂ) x₀
    have hx₀ : x₀ ∈ eM.source := mem_chart_source (Fin n → ℂ) x₀
    have hcont : ContinuousAt (π.proj ∘ eP.symm) z₀ :=
      π.proj_holomorphic.continuous.continuousAt.comp
        (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀))
    have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ eP.target ∧ π.proj (eP.symm z) ∈ eM.source :=
      Filter.inter_mem (eP.open_target.mem_nhds hz₀) (hcont.eventually (eM.open_source.mem_nhds hx₀))
    have heq : localRep
        (fun p => (ω.toFun (π.proj p)).compContinuousLinearMap
          (fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p) ∘ π.proj ∘ (chartAt (Fin (n + r) → ℂ) p).symm)
            (chartAt (Fin (n + r) → ℂ) p p))) eP =ᶠ[𝓝 z₀]
        fun z => (2 : ℂ)⁻¹ • ∑ c : Fin (n + r) × Bool, ∑ d : Fin (n + r) × Bool,
          (∑ a : Fin n × Bool, ∑ b : Fin n × Bool,
            ((coordR a (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z (basisR c)) *
              coordR b (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z (basisR d)) : ℝ) : ℂ) *
              localRep ω.toFun eM ((eM ∘ π.proj ∘ eP.symm) z) ![basisR a, basisR b]) •
            dxWedge c d := by
      filter_upwards [hnhds] with z ⟨hz, hx⟩
      rw [pullback_localRep_eq π ω heP heM hz hx, compCLM_eq_sum_dxWedge]
      rfl
    have hφ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (eM ∘ π.proj ∘ eP.symm) z₀ :=
      (proj_in_charts_holomorphic π heP heM hz₀ hx₀).restrict_scalars ℝ
    have hω : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (localRep ω.toFun eM) ((eM ∘ π.proj ∘ eP.symm) z₀) :=
      (ω.smooth_localRep eM heM).contDiffAt (eM.open_target.mem_nhds (eM.map_source hx₀))
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => localRep ω.toFun eM ((eM ∘ π.proj ∘ eP.symm) z)) z₀ :=
      hω.comp z₀ hφ
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z) z₀ :=
      hφ.fderiv_right (by simp)
    have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => (2 : ℂ)⁻¹ • ∑ c : Fin (n + r) × Bool, ∑ d : Fin (n + r) × Bool,
          (∑ a : Fin n × Bool, ∑ b : Fin n × Bool,
            ((coordR a (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z (basisR c)) *
              coordR b (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z (basisR d)) : ℝ) : ℂ) *
              localRep ω.toFun eM ((eM ∘ π.proj ∘ eP.symm) z) ![basisR a, basisR b]) •
            dxWedge c d) z₀ := by
      let Lsc : FormAt (n + r) 2 →L[ℝ] FormAt (n + r) 2 :=
        ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (FormAt (n + r) 2)).restrictScalars ℝ
      refine Lsc.contDiff.contDiffAt.comp z₀ ?_
      refine ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ => ?_
      let Ldx : ℂ →L[ℝ] FormAt (n + r) 2 :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (dxWedge c d)).restrictScalars ℝ
      refine Ldx.contDiff.contDiffAt.comp z₀ ?_
      refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
      have hLa : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z => coordR a (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z (basisR c))) z₀ :=
        (coordR a).contDiff.contDiffAt.comp z₀
          ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (basisR c)).contDiff.contDiffAt.comp z₀ h2)
      have hLb : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z => coordR b (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z (basisR d))) z₀ :=
        (coordR b).contDiff.contDiffAt.comp z₀
          ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (basisR d)).contDiff.contDiffAt.comp z₀ h2)
      have hα : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z => localRep ω.toFun eM ((eM ∘ π.proj ∘ eP.symm) z) ![basisR a, basisR b]) z₀ :=
        (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ ![basisR a, basisR b]).contDiff.contDiffAt.comp z₀ h1
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ (hLa.mul hLb)).mul hα
    exact (h3.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma pullbackForm_closed (π : HolomorphicProjectiveBundle n r M P)
    {ω : SmoothForm n M 2} (hclosed : extDerivForm ω = 0) :
    extDerivForm (pullbackForm π ω) = 0 := by
  refine SmoothForm.ext fun p => ?_
  set eP := chartAt (Fin (n + r) → ℂ) p
  set x := π.proj p
  set eM := chartAt (Fin n → ℂ) x
  have heP : eP ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas (Fin (n + r) → ℂ) p
  have heM : eM ∈ atlas (Fin n → ℂ) M := chart_mem_atlas (Fin n → ℂ) x
  have hp : p ∈ eP.source := mem_chart_source (Fin (n + r) → ℂ) p
  have hx : x ∈ eM.source := mem_chart_source (Fin n → ℂ) x
  have hz : eP p ∈ eP.target := eP.map_source hp
  have hcont : ContinuousAt (π.proj ∘ eP.symm) (eP p) :=
    π.proj_holomorphic.continuous.continuousAt.comp
      (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz))
  have heq : localRep (pullbackForm π ω).toFun eP =ᶠ[𝓝 (eP p)]
      fun z => (localRep ω.toFun eM ((eM ∘ π.proj ∘ eP.symm) z)).compContinuousLinearMap
        (fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z) := by
    have hnhds : ∀ᶠ z in 𝓝 (eP p), z ∈ eP.target ∧ π.proj (eP.symm z) ∈ eM.source :=
      Filter.inter_mem (eP.open_target.mem_nhds hz)
        (hcont.eventually (eM.open_source.mem_nhds (by simpa [eP.left_inv hp] using hx)))
    filter_upwards [hnhds] with z ⟨hzt, hxs⟩
    exact pullback_localRep_eq π ω heP heM hzt hxs
  change extDeriv (localRep (pullbackForm π ω).toFun eP) (eP p) = 0
  rw [heq.extDeriv_eq]
  have hφ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (eM ∘ π.proj ∘ eP.symm) (eP p) :=
    (proj_in_charts_holomorphic π heP heM hz (by simpa [eP.left_inv hp] using hx)).restrict_scalars ℝ
  have hωd : DifferentiableAt ℝ (localRep ω.toFun eM) ((eM ∘ π.proj ∘ eP.symm) (eP p)) := by
    have hx' : (eM ∘ π.proj ∘ eP.symm) (eP p) = eM x := by simp [eP.left_inv hp, x]
    rw [hx']
    exact ((ω.smooth_localRep eM heM).contDiffAt (eM.open_target.mem_nhds (eM.map_source hx))).differentiableAt (by simp)
  rw [extDeriv_pullback hωd hφ
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)]
  have h0 : extDeriv (localRep ω.toFun eM) ((eM ∘ π.proj ∘ eP.symm) (eP p)) = 0 := by
    have hx' : (eM ∘ π.proj ∘ eP.symm) (eP p) = eM x := by simp [eP.left_inv hp, x]
    rw [hx']
    exact congr_fun (congr_arg SmoothForm.toFun hclosed) x
  rw [h0]
  ext v
  simp

private lemma pullbackForm_real (π : HolomorphicProjectiveBundle n r M P)
    {ω : SmoothForm n M 2} (hreal : ∀ x u v, (ω.toFun x ![u, v]).im = 0)
    (p : P) (u v : Fin (n + r) → ℂ) :
    ((pullbackForm π ω).toFun p ![u, v]).im = 0 := by
  set L := fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p) ∘ π.proj ∘ (chartAt (Fin (n + r) → ℂ) p).symm)
    (chartAt (Fin (n + r) → ℂ) p p)
  have heq : (pullbackForm π ω).toFun p ![u, v] = ω.toFun (π.proj p) ![L u, L v] := by
    change ω.toFun (π.proj p) (fun j => L (![u, v] j)) = _
    congr 1; ext j; fin_cases j <;> rfl
  rw [heq]
  exact hreal (π.proj p) (L u) (L v)

private lemma pullbackForm_J_invariant (π : HolomorphicProjectiveBundle n r M P)
    {ω : SmoothForm n M 2}
    (hJ : ∀ x u v, ω.toFun x ![Complex.I • u, Complex.I • v] = ω.toFun x ![u, v])
    (p : P) (u v : Fin (n + r) → ℂ) :
    (pullbackForm π ω).toFun p ![Complex.I • u, Complex.I • v] =
      (pullbackForm π ω).toFun p ![u, v] := by
  set eP := chartAt (Fin (n + r) → ℂ) p
  set eM := chartAt (Fin n → ℂ) (π.proj p)
  have hinv_p : eP.symm (eP p) = p := eP.left_inv (mem_chart_source _ p)
  have hC : DifferentiableAt ℂ (eM ∘ π.proj ∘ eP.symm) (eP p) :=
    (proj_in_charts_holomorphic π (chart_mem_atlas _ p) (chart_mem_atlas _ (π.proj p))
      (eP.map_source (mem_chart_source _ p))
      (by rw [hinv_p]; exact mem_chart_source (Fin n → ℂ) (π.proj p))).differentiableAt (by simp)
  set L := fderiv ℝ (eM ∘ π.proj ∘ eP.symm) (eP p)
  have hLI : ∀ w, L (Complex.I • w) = Complex.I • L w := fun w => by
    have hres : L = (fderiv ℂ (eM ∘ π.proj ∘ eP.symm) (eP p)).restrictScalars ℝ :=
      (hC.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hres]
    exact (fderiv ℂ (eM ∘ π.proj ∘ eP.symm) (eP p)).map_smul Complex.I w
  have heq1 : (pullbackForm π ω).toFun p ![Complex.I • u, Complex.I • v] =
      ω.toFun (π.proj p) ![Complex.I • L u, Complex.I • L v] := by
    change ω.toFun (π.proj p) (fun j => L (![Complex.I • u, Complex.I • v] j)) = _
    congr 1; ext j; fin_cases j <;> simp [hLI]
  have heq2 : (pullbackForm π ω).toFun p ![u, v] = ω.toFun (π.proj p) ![L u, L v] := by
    change ω.toFun (π.proj p) (fun j => L (![u, v] j)) = _
    congr 1; ext j; fin_cases j <;> rfl
  rw [heq1, heq2, hJ]

private lemma pullbackForm_nonneg (π : HolomorphicProjectiveBundle n r M P)
    {ω : SmoothForm n M 2}
    (hpos : ∀ x u, u ≠ 0 → 0 < (ω.toFun x ![u, Complex.I • u]).re)
    (p : P) (u : Fin (n + r) → ℂ) :
    0 ≤ ((pullbackForm π ω).toFun p ![u, Complex.I • u]).re := by
  set eP := chartAt (Fin (n + r) → ℂ) p
  set eM := chartAt (Fin n → ℂ) (π.proj p)
  have hinv_p : eP.symm (eP p) = p := eP.left_inv (mem_chart_source _ p)
  have hC : DifferentiableAt ℂ (eM ∘ π.proj ∘ eP.symm) (eP p) :=
    (proj_in_charts_holomorphic π (chart_mem_atlas _ p) (chart_mem_atlas _ (π.proj p))
      (eP.map_source (mem_chart_source _ p))
      (by rw [hinv_p]; exact mem_chart_source (Fin n → ℂ) (π.proj p))).differentiableAt (by simp)
  set L := fderiv ℝ (eM ∘ π.proj ∘ eP.symm) (eP p)
  have hLI : L (Complex.I • u) = Complex.I • L u := by
    have hres : L = (fderiv ℂ (eM ∘ π.proj ∘ eP.symm) (eP p)).restrictScalars ℝ :=
      (hC.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hres]
    exact (fderiv ℂ (eM ∘ π.proj ∘ eP.symm) (eP p)).map_smul Complex.I u
  have heq : (pullbackForm π ω).toFun p ![u, Complex.I • u] =
      ω.toFun (π.proj p) ![L u, Complex.I • L u] := by
    change ω.toFun (π.proj p) (fun j => L (![u, Complex.I • u] j)) = _
    congr 1; ext j; fin_cases j <;> simp [hLI]
  rw [heq]
  by_cases hLu : L u = 0
  · have hz : ![L u, Complex.I • L u] = (0 : Fin 2 → Fin n → ℂ) := by
      ext j; fin_cases j <;> simp [hLu]
    rw [hz]
    have h0 : ω.toFun (π.proj p) 0 = 0 := by
      simpa using ω.toFun (π.proj p) |>.map_coord_zero (0 : Fin 2) rfl
    rw [h0]; simp
  · exact (hpos (π.proj p) (L u) hLu).le

private lemma pullbackForm_pos_of_dproj_ne_zero (π : HolomorphicProjectiveBundle n r M P)
    {ω : SmoothForm n M 2}
    (hpos : ∀ x u, u ≠ 0 → 0 < (ω.toFun x ![u, Complex.I • u]).re)
    (p : P) (u : Fin (n + r) → ℂ)
    (hne : fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p) ∘ π.proj ∘ (chartAt (Fin (n + r) → ℂ) p).symm)
      (chartAt (Fin (n + r) → ℂ) p p) u ≠ 0) :
    0 < ((pullbackForm π ω).toFun p ![u, Complex.I • u]).re := by
  set eP := chartAt (Fin (n + r) → ℂ) p
  set eM := chartAt (Fin n → ℂ) (π.proj p)
  have hinv_p : eP.symm (eP p) = p := eP.left_inv (mem_chart_source _ p)
  have hC : DifferentiableAt ℂ (eM ∘ π.proj ∘ eP.symm) (eP p) :=
    (proj_in_charts_holomorphic π (chart_mem_atlas _ p) (chart_mem_atlas _ (π.proj p))
      (eP.map_source (mem_chart_source _ p))
      (by rw [hinv_p]; exact mem_chart_source (Fin n → ℂ) (π.proj p))).differentiableAt (by simp)
  set L := fderiv ℝ (eM ∘ π.proj ∘ eP.symm) (eP p)
  have hLI : L (Complex.I • u) = Complex.I • L u := by
    have hres : L = (fderiv ℂ (eM ∘ π.proj ∘ eP.symm) (eP p)).restrictScalars ℝ :=
      (hC.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hres]
    exact (fderiv ℂ (eM ∘ π.proj ∘ eP.symm) (eP p)).map_smul Complex.I u
  have heq : (pullbackForm π ω).toFun p ![u, Complex.I • u] =
      ω.toFun (π.proj p) ![L u, Complex.I • L u] := by
    change ω.toFun (π.proj p) (fun j => L (![u, Complex.I • u] j)) = _
    congr 1; ext j; fin_cases j <;> simp [hLI]
  rw [heq]
  exact hpos (π.proj p) (L u) hne

end PullbackForm

/-! ### Relative anticanonical curvature form Theta on P -/

section RelativeCurvature

variable {n r : ℕ} {M P : Type}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
  [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) M]
  [TopologicalSpace P] [ChartedSpace (Fin (n + r) → ℂ) P]
  [IsManifold (modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (⊤ : WithTop ℕ∞) P]

private structure PGLPartitionData (π : HolomorphicProjectiveBundle n r M P) where
  ι : Type
  fintype : Fintype ι
  center : ι → M
  ρ : ι → M → ℝ
  nonneg : ∀ i x, 0 ≤ ρ i x
  sum_eq_one : ∀ x, ∑ i ∈ @Finset.univ ι fintype, ρ i x = 1
  tsupport_sub : ∀ i, tsupport (ρ i) ⊆ π.baseOpen (center i)
  smooth : ∀ i (eM : OpenPartialHomeomorph M (Fin n → ℂ)), eM ∈ atlas (Fin n → ℂ) M →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ i ∘ eM.symm) eM.target

private def termWeight {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1)) (i : D.ι) (p : P) : ℝ :=
  if h : π.proj p ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i) then
    let ex := π.transition_pgl x₀ (D.center i) (π.proj p) h
    let A := Classical.choose (Classical.choose_spec ex)
    D.ρ i (π.proj p) * pglWeight (A (π.proj p)) (cpInsert k₀ (cpChart r k₀ (π.triv x₀ p).2))
  else 0

private lemma termWeight_eq_of_lift {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1)) (i : D.ι) (p : P)
    (hp : π.proj p ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i))
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hB : IsUnit B.det)
    (hact : ∀ z : CP r, (π.triv (D.center i) ((π.triv x₀).symm (π.proj p, z))).2 = pglAction B hB z) :
    termWeight D x₀ k₀ i p =
      D.ρ i (π.proj p) * pglWeight B (cpInsert k₀ (cpChart r k₀ (π.triv x₀ p).2)) := by
  simp only [termWeight, dif_pos hp]
  set ex := π.transition_pgl x₀ (D.center i) (π.proj p) hp
  set W := Classical.choose ex
  set A := Classical.choose (Classical.choose_spec ex)
  set hdet := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))
  have hmemW : π.proj p ∈ W := hspec.2.1
  have hAact : ∀ z : CP r,
      pglAction (A (π.proj p)) (hdet (π.proj p) hmemW) z = pglAction B hB z := fun z =>
    (hspec.2.2.2.2 (π.proj p) hmemW z).symm.trans (hact z)
  obtain ⟨c, hc⟩ := exists_scalar_of_pglAction_eq (A (π.proj p)) B (hdet (π.proj p) hmemW) hB hAact
  rw [hc, pglWeight_smul_left (c : ℂ) c.ne_zero]

private lemma termWeight_nonneg {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1)) (i : D.ι) (p : P) :
    0 ≤ termWeight D x₀ k₀ i p := by
  by_cases h : π.proj p ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i)
  · simp only [termWeight, dif_pos h]
    exact mul_nonneg (D.nonneg i (π.proj p))
      (div_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) _)
        (Complex.normSq_nonneg _))
  · rw [termWeight, dif_neg h]

private def localH {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1)) (p : P) : ℝ :=
  letI := D.fintype
  ∑ i : D.ι, termWeight D x₀ k₀ i p

private lemma localH_pos {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1)) (p : P)
    (hp : π.proj p ∈ π.baseOpen x₀) :
    0 < localH D x₀ k₀ p := by
  letI := D.fintype
  have hex : ∃ i : D.ι, 0 < D.ρ i (π.proj p) := by
    by_contra! h
    have hz : ∀ i : D.ι, D.ρ i (π.proj p) = 0 := fun i => le_antisymm (h i) (D.nonneg i (π.proj p))
    have h1 := D.sum_eq_one (π.proj p)
    simp [hz] at h1
  rcases hex with ⟨i₀, hi₀⟩
  have hmem : π.proj p ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i₀) :=
    ⟨hp, D.tsupport_sub i₀ (subset_tsupport _ (ne_of_gt hi₀))⟩
  have htpos : 0 < termWeight D x₀ k₀ i₀ p := by
    obtain ⟨W, A, hdet, _, hxW, _, _, hact⟩ := π.transition_pgl x₀ (D.center i₀) (π.proj p) hmem
    rw [termWeight_eq_of_lift D x₀ k₀ i₀ p hmem (A (π.proj p)) (hdet _ hxW) (hact _ hxW)]
    exact mul_pos hi₀ (pglWeight_pos (A (π.proj p)) (hdet _ hxW) _ (cpInsert_ne_zero k₀ _))
  exact Finset.sum_pos' (fun i _ => termWeight_nonneg D x₀ k₀ i p) ⟨i₀, Finset.mem_univ i₀, htpos⟩

private lemma triv_snd_in_charts_holomorphic (π : HolomorphicProjectiveBundle n r M P)
    (x₀ : M) (k₀ : Fin (r + 1))
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {z : Fin (n + r) → ℂ} (hz : z ∈ eP.target)
    (hp : π.proj (eP.symm z) ∈ π.baseOpen x₀)
    (hk : (π.triv x₀ (eP.symm z)).2 ∈ (cpChart r k₀).source) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => cpChart r k₀ (π.triv x₀ (eP.symm w)).2) z := by
  set p := eP.symm z
  have hpsrc : p ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hp
  have hmd_triv : ContMDiffAt (modelWithCornersSelf ℂ (Fin (n + r) → ℂ))
      ((modelWithCornersSelf ℂ (Fin n → ℂ)).prod (modelWithCornersSelf ℂ (Fin r → ℂ)))
      (⊤ : WithTop ℕ∞) (π.triv x₀) p :=
    (π.triv_holomorphic x₀).contMDiffAt ((π.triv x₀).open_source.mem_nhds hpsrc)
  have hmd_snd : ContMDiffAt (modelWithCornersSelf ℂ (Fin (n + r) → ℂ))
      (modelWithCornersSelf ℂ (Fin r → ℂ)) (⊤ : WithTop ℕ∞)
      (fun q => (π.triv x₀ q).2) p :=
    contMDiff_snd.contMDiffAt.comp p hmd_triv
  have hmemP := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (n := ⊤) heP
  have hmemC := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin r → ℂ)) (n := ⊤)
    (show cpChart r k₀ ∈ atlas (Fin r → ℂ) (CP r) from ⟨k₀, rfl⟩)
  have hiff := (contMDiffAt_iff_of_mem_maximalAtlas hmemP hmemC (eP.map_target hz) hk).mp hmd_snd
  have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun w => cpChart r k₀ (π.triv x₀ (eP.symm w)).2) z := by
    simpa [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      eP.right_inv hz, contDiffWithinAt_univ, Function.comp_def] using hiff.2
  exact hcd.of_le le_top

private lemma matEntry_comp_proj_holomorphic (π : HolomorphicProjectiveBundle n r M P)
    {W : Set M} (hW : IsOpen W)
    {f : M → ℂ} (hf : ContMDiffOn (modelWithCornersSelf ℂ (Fin n → ℂ))
      (modelWithCornersSelf ℂ ℂ) (⊤ : WithTop ℕ∞) f W)
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {z : Fin (n + r) → ℂ} (hz : z ∈ eP.target) (hx : π.proj (eP.symm z) ∈ W) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => f (π.proj (eP.symm w))) z := by
  have hmd_f : ContMDiffAt (modelWithCornersSelf ℂ (Fin n → ℂ))
      (modelWithCornersSelf ℂ ℂ) (⊤ : WithTop ℕ∞) f (π.proj (eP.symm z)) :=
    hf.contMDiffAt (hW.mem_nhds hx)
  have hmd := hmd_f.comp (eP.symm z) (π.proj_holomorphic.contMDiffAt)
  have hmemP := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (n := ⊤) heP
  have hmemC := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ ℂ) (n := ⊤)
    (chart_mem_atlas ℂ (f (π.proj (eP.symm z))))
  have hiff := (contMDiffAt_iff_of_mem_maximalAtlas hmemP hmemC (eP.map_target hz) (mem_chart_source ℂ _)).mp hmd
  have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun w => f (π.proj (eP.symm w))) z := by
    simpa [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      chartAt_self_eq, eP.right_inv hz, contDiffWithinAt_univ, Function.comp_def] using hiff.2
  exact hcd.of_le le_top

private lemma rho_comp_proj_smooth {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (i : D.ι)
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {z : Fin (n + r) → ℂ} (hz : z ∈ eP.target) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => D.ρ i (π.proj (eP.symm w))) z := by
  set x := π.proj (eP.symm z)
  set eM := chartAt (Fin n → ℂ) x
  have heM : eM ∈ atlas (Fin n → ℂ) M := chart_mem_atlas (Fin n → ℂ) x
  have hx : x ∈ eM.source := mem_chart_source (Fin n → ℂ) x
  have hρ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (D.ρ i ∘ eM.symm) (eM x) :=
    (D.smooth i eM heM).contDiffAt (eM.open_target.mem_nhds (eM.map_source hx))
  have hφ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (eM ∘ π.proj ∘ eP.symm) z :=
    (proj_in_charts_holomorphic π heP heM hz hx).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((D.ρ i ∘ eM.symm) ∘ (eM ∘ π.proj ∘ eP.symm)) z :=
    hρ.comp z hφ
  have hcont : ContinuousAt (π.proj ∘ eP.symm) z :=
    π.proj_holomorphic.continuous.continuousAt.comp
      (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz))
  have heq : (fun w => D.ρ i (π.proj (eP.symm w))) =ᶠ[𝓝 z]
      ((D.ρ i ∘ eM.symm) ∘ (eM ∘ π.proj ∘ eP.symm)) := by
    filter_upwards [hcont.eventually (eM.open_source.mem_nhds hx)] with w hw
    have hw' : π.proj (eP.symm w) ∈ eM.source := hw
    show D.ρ i (π.proj (eP.symm w)) = D.ρ i (eM.symm (eM (π.proj (eP.symm w))))
    rw [eM.left_inv hw']
  exact hcomp.congr_of_eventuallyEq heq

private lemma contDiffAt_complex_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {z : E} (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => Complex.normSq (g w)) z := by
  have hre : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => (g w).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hg
  have him : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => (g w).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hg
  have hsq : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => (g w).re * (g w).re + (g w).im * (g w).im) z :=
    (hre.mul hre).add (him.mul him)
  simpa [Complex.normSq_apply] using hsq

private lemma contDiffAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ} {z : E}
    (hA : ∀ a b, ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => A w a b) z) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => (A w).det) z := by
  have heq : (fun w => (A w).det) =
      fun w => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin m, A w (σ a) a := by
    funext w
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (∏ a : Fin m, fun w => A w (σ a) a) z :=
    Finset.prod_induction (fun a w => A w (σ a) a)
      (fun g => ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) g z)
      (fun _ _ ha hb => ha.mul hb) contDiffAt_const (fun a _ => hA (σ a) a)
  have hprod_eq : (fun w => ∏ a : Fin m, A w (σ a) a) = (∏ a : Fin m, fun w => A w (σ a) a) := by
    funext w; simp [Finset.prod_apply]
  rw [hprod_eq]
  exact hprod

private lemma log_localH_contDiffAt {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1))
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {z₀ : Fin (n + r) → ℂ} (hz₀ : z₀ ∈ eP.target)
    (hp₀ : π.proj (eP.symm z₀) ∈ π.baseOpen x₀)
    (hk₀ : (π.triv x₀ (eP.symm z₀)).2 ∈ (cpChart r k₀).source) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => Real.log (localH D x₀ k₀ (eP.symm z))) z₀ := by
  letI := D.fintype
  have hpos : 0 < localH D x₀ k₀ (eP.symm z₀) := localH_pos D x₀ k₀ (eP.symm z₀) hp₀
  suffices hH : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => localH D x₀ k₀ (eP.symm z)) z₀ from
    hH.log hpos.ne'
  change ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ∑ i : D.ι, termWeight D x₀ k₀ i (eP.symm z)) z₀
  refine ContDiffAt.sum fun i _ => ?_
  have hcont_proj : ContinuousAt (π.proj ∘ eP.symm) z₀ :=
    π.proj_holomorphic.continuous.continuousAt.comp
      (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀))
  by_cases hi : π.proj (eP.symm z₀) ∈ π.baseOpen (D.center i)
  · obtain ⟨W, A, hdet, hWopen, hxW, hWsub, hAhol, hAact⟩ :=
      π.transition_pgl x₀ (D.center i) (π.proj (eP.symm z₀)) ⟨hp₀, hi⟩
    have heq : (fun z => termWeight D x₀ k₀ i (eP.symm z)) =ᶠ[𝓝 z₀]
        fun z => D.ρ i (π.proj (eP.symm z)) *
          pglWeight (A (π.proj (eP.symm z))) (cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2)) := by
      filter_upwards [hcont_proj.eventually (hWopen.mem_nhds hxW)] with z hzW
      exact termWeight_eq_of_lift D x₀ k₀ i (eP.symm z) (hWsub hzW)
        (A (π.proj (eP.symm z))) (hdet _ hzW) (hAact _ hzW)
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hρ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => D.ρ i (π.proj (eP.symm z))) z₀ :=
      rho_comp_proj_smooth D i heP hz₀
    have hA_cd : ∀ a b, ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => A (π.proj (eP.symm z)) a b) z₀ :=
      fun a b => matEntry_comp_proj_holomorphic π hWopen (hAhol a b) heP hz₀ hxW
    have hw_cd : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => cpChart r k₀ (π.triv x₀ (eP.symm z)).2) z₀ :=
      triv_snd_in_charts_holomorphic π x₀ k₀ heP hz₀ hp₀ hk₀
    have hins_cd : ∀ b : Fin (r + 1), ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2) b) z₀ := by
      intro b
      by_cases hb : b = k₀
      · subst hb; simp_rw [cpInsert_self]; exact contDiffAt_const
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
        simp_rw [cpInsert_succAbove]
        exact (contDiff_apply ℂ ℂ j).contDiffAt.comp z₀ hw_cd
    have hmv_cd : ∀ a : Fin (r + 1), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => ((A (π.proj (eP.symm z))).mulVec (cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2))) a) z₀ := by
      intro a
      have heq_a : (fun z => ((A (π.proj (eP.symm z))).mulVec
          (cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2))) a) =
          fun z => ∑ b : Fin (r + 1), A (π.proj (eP.symm z)) a b *
            cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2) b := by
        funext z; simp [Matrix.mulVec, dotProduct]
      rw [heq_a]
      exact (ContDiffAt.sum fun b _ => (hA_cd a b).mul (hins_cd b)).restrict_scalars ℝ
    have hns_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => vecNormSq ((A (π.proj (eP.symm z))).mulVec
          (cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2)))) z₀ :=
      ContDiffAt.sum fun a _ => contDiffAt_complex_normSq (hmv_cd a)
    have hdet_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => Complex.normSq (A (π.proj (eP.symm z))).det) z₀ :=
      contDiffAt_complex_normSq ((contDiffAt_matrix_det hA_cd).restrict_scalars ℝ)
    have hdet_ne : Complex.normSq (A (π.proj (eP.symm z₀))).det ≠ 0 :=
      (Complex.normSq_pos.mpr (hdet _ hxW).ne_zero).ne'
    exact hρ.mul ((hns_cd.pow (r + 1)).div hdet_cd hdet_ne)
  · have hnot : π.proj (eP.symm z₀) ∉ tsupport (D.ρ i) := fun h => hi (D.tsupport_sub i h)
    have hzero : (fun z => termWeight D x₀ k₀ i (eP.symm z)) =ᶠ[𝓝 z₀] fun _ => 0 := by
      have hopen : IsOpen (tsupport (D.ρ i))ᶜ := isClosed_tsupport (D.ρ i) |>.isOpen_compl
      filter_upwards [hcont_proj.eventually (hopen.mem_nhds hnot)] with z hz
      have hρ0 : D.ρ i (π.proj (eP.symm z)) = 0 := by
        by_contra hne
        exact hz (subset_tsupport _ hne)
      by_cases hm : π.proj (eP.symm z) ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i)
      · rw [termWeight, dif_pos hm, hρ0, zero_mul]
      · rw [termWeight, dif_neg hm]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- Overlap independence of dd^c log H_{x0, k0}. -/
private lemma ddcForm_log_localH_indep {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ x₁ : M) (k₀ k₁ : Fin (r + 1))
    {eP : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (heP : eP ∈ atlas (Fin (n + r) → ℂ) P)
    {z₀ : Fin (n + r) → ℂ} (hz₀ : z₀ ∈ eP.target)
    (hp₀ : π.proj (eP.symm z₀) ∈ π.baseOpen x₀)
    (hp₁ : π.proj (eP.symm z₀) ∈ π.baseOpen x₁)
    (hk₀ : (π.triv x₀ (eP.symm z₀)).2 ∈ (cpChart r k₀).source)
    (hk₁ : (π.triv x₁ (eP.symm z₀)).2 ∈ (cpChart r k₁).source) :
    ddcForm (fun z => Real.log (localH D x₁ k₁ (eP.symm z))) z₀ =
      ddcForm (fun z => Real.log (localH D x₀ k₀ (eP.symm z))) z₀ := by
  letI := D.fintype
  obtain ⟨W, B, hBdet, hWopen, hxW, hWsub, hBhol, hBact⟩ :=
    π.transition_pgl x₁ x₀ (π.proj (eP.symm z₀)) ⟨hp₁, hp₀⟩
  let lam : (Fin (n + r) → ℂ) → ℂ := fun z =>
    ((B (π.proj (eP.symm z))).mulVec (cpInsert k₁ (cpChart r k₁ (π.triv x₁ (eP.symm z)).2))) k₀
  let h : (Fin (n + r) → ℂ) → ℂ := fun z =>
    (lam z) ^ (r + 1) / (B (π.proj (eP.symm z))).det
  have hcont_proj : ContinuousAt (π.proj ∘ eP.symm) z₀ :=
    π.proj_holomorphic.continuous.continuousAt.comp
      (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀))
  have hcont_t0 : ContinuousAt (fun z => (π.triv x₀ (eP.symm z)).2) z₀ := by
    have hpsrc : eP.symm z₀ ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hp₀
    exact continuous_snd.continuousAt.comp
      (((π.triv x₀).continuousOn_toFun.continuousAt ((π.triv x₀).open_source.mem_nhds hpsrc)).comp
        (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀)))
  have hcont_t1 : ContinuousAt (fun z => (π.triv x₁ (eP.symm z)).2) z₀ := by
    have hpsrc : eP.symm z₀ ∈ (π.triv x₁).source := by rw [π.triv_source]; exact hp₁
    exact continuous_snd.continuousAt.comp
      (((π.triv x₁).continuousOn_toFun.continuousAt ((π.triv x₁).open_source.mem_nhds hpsrc)).comp
        (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀)))
  have hrel : ∀ z, π.proj (eP.symm z) ∈ W →
      (π.triv x₀ (eP.symm z)).2 ∈ (cpChart r k₀).source →
      (π.triv x₁ (eP.symm z)).2 ∈ (cpChart r k₁).source →
      ((B (π.proj (eP.symm z))).mulVec (cpInsert k₁ (cpChart r k₁ (π.triv x₁ (eP.symm z)).2)) =
        lam z • cpInsert k₀ (cpChart r k₀ (π.triv x₀ (eP.symm z)).2)) ∧ lam z ≠ 0 := by
    intro z hzW hzk0 hzk1
    set p := eP.symm z
    set y := π.proj p
    have hp1 : p ∈ (π.triv x₁).source := by rw [π.triv_source]; exact (hWsub hzW).1
    have hp_eq : (π.triv x₁).symm (y, (π.triv x₁ p).2) = p := by
      have hpair : (y, (π.triv x₁ p).2) = π.triv x₁ p := Prod.ext (π.triv_fst x₁ p hp1).symm rfl
      rw [hpair, (π.triv x₁).left_inv hp1]
    have hact_p : (π.triv x₀ p).2 = pglAction (B y) (hBdet y hzW) (π.triv x₁ p).2 := by
      simpa [hp_eq] using hBact y hzW (π.triv x₁ p).2
    have hinv1 : Projectivization.mk ℂ (cpInsert k₁ (cpChart r k₁ (π.triv x₁ p).2))
        (cpInsert_ne_zero k₁ _) = (π.triv x₁ p).2 :=
      (cpChart r k₁).left_inv hzk1
    have hinv0 : Projectivization.mk ℂ (cpInsert k₀ (cpChart r k₀ (π.triv x₀ p).2))
        (cpInsert_ne_zero k₀ _) = (π.triv x₀ p).2 :=
      (cpChart r k₀).left_inv hzk0
    have hBmul_ne : (B y).mulVec (cpInsert k₁ (cpChart r k₁ (π.triv x₁ p).2)) ≠ 0 := fun h0 => by
      have hinv := congr_arg ((B y)⁻¹.mulVec) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (B y) (hBdet y hzW), Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact cpInsert_ne_zero k₁ _ hinv
    have hmk_eq : Projectivization.mk ℂ ((B y).mulVec (cpInsert k₁ (cpChart r k₁ (π.triv x₁ p).2))) hBmul_ne =
        Projectivization.mk ℂ (cpInsert k₀ (cpChart r k₀ (π.triv x₀ p).2)) (cpInsert_ne_zero k₀ _) := by
      rw [← pglAction_mk (B y) (hBdet y hzW) _ (cpInsert_ne_zero k₁ _), hinv1, ← hact_p, hinv0]
    rw [Projectivization.mk_eq_mk_iff ℂ] at hmk_eq
    rcases hmk_eq with ⟨c, hc⟩
    have hc_eq : (c : ℂ) = lam z := by
      have h0 := congr_fun hc k₀
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, cpInsert_self, mul_one] at h0
      exact h0
    have hvec : (B y).mulVec (cpInsert k₁ (cpChart r k₁ (π.triv x₁ p).2)) =
        lam z • cpInsert k₀ (cpChart r k₀ (π.triv x₀ p).2) := by
      rw [← hc_eq, ← hc]
      rfl
    exact ⟨hvec, by rw [← hc_eq]; exact c.ne_zero⟩
  have hlog_eq : (fun z => Real.log (localH D x₁ k₁ (eP.symm z))) =ᶠ[𝓝 z₀]
      fun z => Real.log (Complex.normSq (h z)) + Real.log (localH D x₀ k₀ (eP.symm z)) := by
    have hnhds : ∀ᶠ z in 𝓝 z₀,
        π.proj (eP.symm z) ∈ W ∧
        (π.triv x₀ (eP.symm z)).2 ∈ (cpChart r k₀).source ∧
        (π.triv x₁ (eP.symm z)).2 ∈ (cpChart r k₁).source :=
      Filter.inter_mem (hcont_proj.eventually (hWopen.mem_nhds hxW))
        (Filter.inter_mem (hcont_t0.eventually ((cpChart r k₀).open_source.mem_nhds hk₀))
          (hcont_t1.eventually ((cpChart r k₁).open_source.mem_nhds hk₁)))
    filter_upwards [hnhds] with z ⟨hzW, hzk0, hzk1⟩
    obtain ⟨hvec, hlam_ne⟩ := hrel z hzW hzk0 hzk1
    have hH_mul : localH D x₁ k₁ (eP.symm z) = Complex.normSq (h z) * localH D x₀ k₀ (eP.symm z) := by
      simp only [localH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      set p := eP.symm z
      set y := π.proj p
      by_cases hi : y ∈ π.baseOpen (D.center i)
      · have h0i : y ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i) := ⟨(hWsub hzW).2, hi⟩
        have h1i : y ∈ π.baseOpen x₁ ∩ π.baseOpen (D.center i) := ⟨(hWsub hzW).1, hi⟩
        obtain ⟨Wi, Ai, hAidet, _, hyWi, _, _, hAiact⟩ := π.transition_pgl x₀ (D.center i) y h0i
        have hcomp_act : ∀ u : CP r,
            (π.triv (D.center i) ((π.triv x₁).symm (y, u))).2 =
              pglAction (Ai y * B y) (by rw [Matrix.det_mul]; exact (hAidet y hyWi).mul (hBdet y hzW)) u := by
          intro u
          have hu_t1 : (y, u) ∈ (π.triv x₁).target := by rw [π.triv_target]; exact ⟨(hWsub hzW).1, mem_univ _⟩
          have hp_src0 : (π.triv x₁).symm (y, u) ∈ (π.triv x₀).source := by
            rw [π.triv_source]
            show π.proj ((π.triv x₁).symm (y, u)) ∈ π.baseOpen x₀
            have h1 := π.triv_fst x₁ ((π.triv x₁).symm (y, u)) ((π.triv x₁).map_target hu_t1)
            rw [(π.triv x₁).right_inv hu_t1] at h1
            rw [← h1]; exact (hWsub hzW).2
          have hpair0 : (y, (π.triv x₀ ((π.triv x₁).symm (y, u))).2) =
              π.triv x₀ ((π.triv x₁).symm (y, u)) := by
            refine Prod.ext ?_ rfl
            have h1 := π.triv_fst x₁ ((π.triv x₁).symm (y, u)) ((π.triv x₁).map_target hu_t1)
            rw [(π.triv x₁).right_inv hu_t1] at h1
            rw [π.triv_fst x₀ _ hp_src0, ← h1]
          have hrew : (π.triv x₁).symm (y, u) =
              (π.triv x₀).symm (y, (π.triv x₀ ((π.triv x₁).symm (y, u))).2) := by
            rw [hpair0, (π.triv x₀).left_inv hp_src0]
          conv_lhs => rw [hrew]
          rw [hAiact y hyWi, hBact y hzW, pglAction_mul]
        rw [termWeight_eq_of_lift D x₁ k₁ i p h1i (Ai y * B y)
            (by rw [Matrix.det_mul]; exact (hAidet y hyWi).mul (hBdet y hzW)) hcomp_act,
          termWeight_eq_of_lift D x₀ k₀ i p h0i (Ai y) (hAidet y hyWi) (hAiact y hyWi),
          pglWeight_mul_smul (Ai y) (B y) (hBdet y hzW) _ _ (lam z) hvec]
        change D.ρ i y * (Complex.normSq (h z) * _) = Complex.normSq (h z) * (D.ρ i y * _)
        ring
      · have h0i : y ∉ π.baseOpen x₀ ∩ π.baseOpen (D.center i) := fun hc => hi hc.2
        have h1i : y ∉ π.baseOpen x₁ ∩ π.baseOpen (D.center i) := fun hc => hi hc.2
        rw [termWeight, dif_neg h1i, termWeight, dif_neg h0i, mul_zero]
    rw [hH_mul, Real.log_mul]
    · exact (Complex.normSq_pos.mpr (div_ne_zero (pow_ne_zero _ hlam_ne) (hBdet _ hzW).ne_zero)).ne'
    · exact (localH_pos D x₀ k₀ (eP.symm z) (hWsub hzW).2).ne'
  have hB_cd : ∀ a b, ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => B (π.proj (eP.symm z)) a b) z₀ :=
    fun a b => matEntry_comp_proj_holomorphic π hWopen (hBhol a b) heP hz₀ hxW
  have hw1_cd : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => cpChart r k₁ (π.triv x₁ (eP.symm z)).2) z₀ :=
    triv_snd_in_charts_holomorphic π x₁ k₁ heP hz₀ hp₁ hk₁
  have hins1_cd : ∀ b : Fin (r + 1), ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => cpInsert k₁ (cpChart r k₁ (π.triv x₁ (eP.symm z)).2) b) z₀ := by
    intro b
    by_cases hb : b = k₁
    · subst hb; simp_rw [cpInsert_self]; exact contDiffAt_const
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
      simp_rw [cpInsert_succAbove]
      exact (contDiff_apply ℂ ℂ j).contDiffAt.comp z₀ hw1_cd
  have hlam_cd : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) lam z₀ := by
    have heq : lam = fun z => ∑ b : Fin (r + 1), B (π.proj (eP.symm z)) k₀ b *
        cpInsert k₁ (cpChart r k₁ (π.triv x₁ (eP.symm z)).2) b := by
      funext z; simp [lam, Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffAt.sum fun b _ => (hB_cd k₀ b).mul (hins1_cd b)
  have hdetB_cd : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => (B (π.proj (eP.symm z))).det) z₀ :=
    contDiffAt_matrix_det hB_cd
  have hh_cd : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) h z₀ :=
    (hlam_cd.pow (r + 1)).div hdetB_cd (hBdet _ hxW).ne_zero
  have hh_ne : h z₀ ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (hrel z₀ hxW hk₀ hk₁).2) (hBdet _ hxW).ne_zero
  have hlogh_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => Real.log (Complex.normSq (h z))) z₀ :=
    (contDiffAt_complex_normSq (hh_cd.restrict_scalars ℝ)).log (Complex.normSq_pos.mpr hh_ne).ne'
  have hlogH0_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => Real.log (localH D x₀ k₀ (eP.symm z))) z₀ :=
    log_localH_contDiffAt D x₀ k₀ heP hz₀ hp₀ hk₀
  rw [ddcForm_congr hlog_eq, ddcForm_add hlogh_cd hlogH0_cd,
    ddcForm_log_normSq_holomorphic hh_cd hh_ne, zero_add]

private def thetaFun {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (p : P) : FormAt (n + r) 2 :=
  let e := chartAt (Fin (n + r) → ℂ) p
  let x₀ := π.proj p
  let k₀ := cpNonzeroIndex (π.triv x₀ p).2
  ddcForm (fun z => Real.log (localH D x₀ k₀ (e.symm z))) (e p)

private lemma localRep_thetaFun_eq {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (x₀ : M) (k₀ : Fin (r + 1))
    {e : OpenPartialHomeomorph P (Fin (n + r) → ℂ)} (he : e ∈ atlas (Fin (n + r) → ℂ) P)
    {z : Fin (n + r) → ℂ} (hz : z ∈ e.target)
    (hp : π.proj (e.symm z) ∈ π.baseOpen x₀)
    (hk : (π.triv x₀ (e.symm z)).2 ∈ (cpChart r k₀).source) :
    localRep (thetaFun D) e z =
      ddcForm (fun w => Real.log (localH D x₀ k₀ (e.symm w))) z := by
  set p := e.symm z
  set ec := chartAt (Fin (n + r) → ℂ) p
  have hec : ec ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas (Fin (n + r) → ℂ) p
  have hp_ec : p ∈ ec.source := mem_chart_source (Fin (n + r) → ℂ) p
  have hz_ec : ec p ∈ ec.target := ec.map_source hp_ec
  have hinv_p : ec.symm (ec p) = p := ec.left_inv hp_ec
  have htheta_eq : thetaFun D p =
      ddcForm (fun w => Real.log (localH D x₀ k₀ (ec.symm w))) (ec p) := by
    have hpx : π.proj (ec.symm (ec p)) ∈ π.baseOpen (π.proj p) := by
      rw [hinv_p]; exact π.mem_baseOpen (π.proj p)
    have hkx : (π.triv (π.proj p) (ec.symm (ec p))).2 ∈
        (cpChart r (cpNonzeroIndex (π.triv (π.proj p) p).2)).source := by
      rw [hinv_p]
      exact Classical.choose_spec (Function.ne_iff.mp (π.triv (π.proj p) p).2.rep_nonzero)
    exact ddcForm_log_localH_indep D x₀ (π.proj p) k₀ (cpNonzeroIndex (π.triv (π.proj p) p).2)
      hec hz_ec (by rwa [hinv_p]) hpx (by rwa [hinv_p]) hkx
  change (thetaFun D p).compContinuousLinearMap (fderiv ℝ (ec ∘ e.symm) z) = _
  rw [htheta_eq]
  have hU : (e.symm.trans ec).source ∈ 𝓝 z := (e.symm.trans ec).open_source.mem_nhds ⟨hz, hp_ec⟩
  have hφ : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (ec ∘ e.symm) z :=
    (chart_trans_holomorphic he hec).contDiffAt hU
  have hinv_p' : ec.symm ((ec ∘ e.symm) z) = p := hinv_p
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => Real.log (localH D x₀ k₀ (ec.symm w))) ((ec ∘ e.symm) z) :=
    log_localH_contDiffAt D x₀ k₀ hec hz_ec (by rwa [hinv_p']) (by rwa [hinv_p'])
  change (ddcForm (fun w => Real.log (localH D x₀ k₀ (ec.symm w))) ((ec ∘ e.symm) z)).compContinuousLinearMap
    (fderiv ℝ (ec ∘ e.symm) z) = _
  rw [← ddcForm_comp_holomorphic hφ hf]
  refine ddcForm_congr ?_
  filter_upwards [hU] with w hw
  have hw2 : e.symm w ∈ ec.source := hw.2
  show Real.log (localH D x₀ k₀ (ec.symm (ec (e.symm w)))) = Real.log (localH D x₀ k₀ (e.symm w))
  rw [ec.left_inv hw2]

private def thetaForm {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) : SmoothForm (n + r) P 2 where
  toFun := thetaFun D
  smooth_localRep e he := by
    intro z₀ hz₀
    set p₀ := e.symm z₀
    set x₀ := π.proj p₀
    set k₀ := cpNonzeroIndex (π.triv x₀ p₀).2
    have hp₀ : π.proj p₀ ∈ π.baseOpen x₀ := π.mem_baseOpen x₀
    have hk₀ : (π.triv x₀ p₀).2 ∈ (cpChart r k₀).source :=
      Classical.choose_spec (Function.ne_iff.mp (π.triv x₀ p₀).2.rep_nonzero)
    have hcont_proj : ContinuousAt (π.proj ∘ e.symm) z₀ :=
      π.proj_holomorphic.continuous.continuousAt.comp
        (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hz₀))
    have hcont_t0 : ContinuousAt (fun z => (π.triv x₀ (e.symm z)).2) z₀ := by
      have hpsrc : p₀ ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hp₀
      exact continuous_snd.continuousAt.comp
        (((π.triv x₀).continuousOn_toFun.continuousAt ((π.triv x₀).open_source.mem_nhds hpsrc)).comp
          (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hz₀)))
    have heq : localRep (thetaFun D) e =ᶠ[𝓝 z₀]
        ddcForm (fun w => Real.log (localH D x₀ k₀ (e.symm w))) := by
      have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ e.target ∧ π.proj (e.symm z) ∈ π.baseOpen x₀ ∧
          (π.triv x₀ (e.symm z)).2 ∈ (cpChart r k₀).source :=
        Filter.inter_mem (e.open_target.mem_nhds hz₀)
          (Filter.inter_mem (hcont_proj.eventually ((π.isOpen_baseOpen x₀).mem_nhds hp₀))
            (hcont_t0.eventually ((cpChart r k₀).open_source.mem_nhds hk₀)))
      filter_upwards [hnhds] with z ⟨hz, hzp, hzk⟩
      exact localRep_thetaFun_eq D x₀ k₀ he hz hzp hzk
    have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (ddcForm (fun w => Real.log (localH D x₀ k₀ (e.symm w)))) z₀ :=
      ddcForm_contDiffAt (log_localH_contDiffAt D x₀ k₀ he hz₀ hp₀ hk₀)
    exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma thetaForm_closed {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) : extDerivForm (thetaForm D) = 0 := by
  refine SmoothForm.ext fun p => ?_
  set e := chartAt (Fin (n + r) → ℂ) p
  have he : e ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas (Fin (n + r) → ℂ) p
  have hp : p ∈ e.source := mem_chart_source (Fin (n + r) → ℂ) p
  have hz₀ : e p ∈ e.target := e.map_source hp
  set x₀ := π.proj p
  set k₀ := cpNonzeroIndex (π.triv x₀ p).2
  have hp₀ : π.proj (e.symm (e p)) ∈ π.baseOpen x₀ := by rw [e.left_inv hp]; exact π.mem_baseOpen x₀
  have hk₀ : (π.triv x₀ (e.symm (e p))).2 ∈ (cpChart r k₀).source := by
    rw [e.left_inv hp]
    exact Classical.choose_spec (Function.ne_iff.mp (π.triv x₀ p).2.rep_nonzero)
  have hcont_proj : ContinuousAt (π.proj ∘ e.symm) (e p) :=
    π.proj_holomorphic.continuous.continuousAt.comp
      (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hz₀))
  have hcont_t0 : ContinuousAt (fun z => (π.triv x₀ (e.symm z)).2) (e p) := by
    have hpsrc : e.symm (e p) ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hp₀
    exact continuous_snd.continuousAt.comp
      (((π.triv x₀).continuousOn_toFun.continuousAt ((π.triv x₀).open_source.mem_nhds hpsrc)).comp
        (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hz₀)))
  have heq : localRep (thetaForm D).toFun e =ᶠ[𝓝 (e p)]
      ddcForm (fun w => Real.log (localH D x₀ k₀ (e.symm w))) := by
    have hnhds : ∀ᶠ z in 𝓝 (e p), z ∈ e.target ∧ π.proj (e.symm z) ∈ π.baseOpen x₀ ∧
        (π.triv x₀ (e.symm z)).2 ∈ (cpChart r k₀).source :=
      Filter.inter_mem (e.open_target.mem_nhds hz₀)
        (Filter.inter_mem (hcont_proj.eventually ((π.isOpen_baseOpen x₀).mem_nhds hp₀))
          (hcont_t0.eventually ((cpChart r k₀).open_source.mem_nhds hk₀)))
    filter_upwards [hnhds] with z ⟨hz, hzp, hzk⟩
    exact localRep_thetaFun_eq D x₀ k₀ he hz hzp hzk
  change extDeriv (localRep (thetaForm D).toFun e) (e p) = 0
  rw [heq.extDeriv_eq]
  exact extDeriv_ddcForm (log_localH_contDiffAt D x₀ k₀ he hz₀ hp₀ hk₀)

private lemma thetaForm_real {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (p : P) (u v : Fin (n + r) → ℂ) :
    ((thetaForm D).toFun p ![u, v]).im = 0 := by
  set e := chartAt (Fin (n + r) → ℂ) p
  have hp : p ∈ e.source := mem_chart_source (Fin (n + r) → ℂ) p
  set x₀ := π.proj p
  set k₀ := cpNonzeroIndex (π.triv x₀ p).2
  have hcd := log_localH_contDiffAt D x₀ k₀ (chart_mem_atlas _ p) (e.map_source hp)
    (by rw [e.left_inv hp]; exact π.mem_baseOpen x₀)
    (by rw [e.left_inv hp]; exact Classical.choose_spec (Function.ne_iff.mp (π.triv x₀ p).2.rep_nonzero))
  exact ddcForm_im hcd u v

private lemma thetaForm_J_invariant {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (p : P) (u v : Fin (n + r) → ℂ) :
    (thetaForm D).toFun p ![Complex.I • u, Complex.I • v] = (thetaForm D).toFun p ![u, v] := by
  set e := chartAt (Fin (n + r) → ℂ) p
  have hp : p ∈ e.source := mem_chart_source (Fin (n + r) → ℂ) p
  set x₀ := π.proj p
  set k₀ := cpNonzeroIndex (π.triv x₀ p).2
  have hcd := log_localH_contDiffAt D x₀ k₀ (chart_mem_atlas _ p) (e.map_source hp)
    (by rw [e.left_inv hp]; exact π.mem_baseOpen x₀)
    (by rw [e.left_inv hp]; exact Classical.choose_spec (Function.ne_iff.mp (π.triv x₀ p).2.rep_nonzero))
  exact ddcForm_J_invariant hcd u v

/-- Strict fiberwise positivity of Theta on vertical tangent vectors (ker d(proj)). -/
private lemma thetaForm_pos_of_dproj_eq_zero {π : HolomorphicProjectiveBundle n r M P}
    (D : PGLPartitionData π) (p₀ : P) (u : Fin (n + r) → ℂ) (hu : u ≠ 0)
    (hvert : fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p₀) ∘ π.proj ∘ (chartAt (Fin (n + r) → ℂ) p₀).symm)
      (chartAt (Fin (n + r) → ℂ) p₀ p₀) u = 0) :
    0 < ((thetaForm D).toFun p₀ ![u, Complex.I • u]).re := by
  letI := D.fintype
  set eP := chartAt (Fin (n + r) → ℂ) p₀
  set x₀ := π.proj p₀
  set eM := chartAt (Fin n → ℂ) x₀
  set k₀ := cpNonzeroIndex (π.triv x₀ p₀).2
  set z₀ := eP p₀
  have heP : eP ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas _ p₀
  have heM : eM ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ x₀
  have hp₀_src : p₀ ∈ eP.source := mem_chart_source _ p₀
  have hx₀_src : x₀ ∈ eM.source := mem_chart_source _ x₀
  have hz₀_tgt : z₀ ∈ eP.target := eP.map_source hp₀_src
  have hp₀_open : x₀ ∈ π.baseOpen x₀ := π.mem_baseOpen x₀
  have hk₀_src : (π.triv x₀ p₀).2 ∈ (cpChart r k₀).source :=
    Classical.choose_spec (Function.ne_iff.mp (π.triv x₀ p₀).2.rep_nonzero)
  have hinv_p₀ : eP.symm z₀ = p₀ := eP.left_inv hp₀_src
  let Ψ : (Fin (n + r) → ℂ) → (Fin n → ℂ) × (Fin r → ℂ) :=
    fun z => (eM (π.proj (eP.symm z)), cpChart r k₀ (π.triv x₀ (eP.symm z)).2)
  let Ψinv : (Fin n → ℂ) × (Fin r → ℂ) → (Fin (n + r) → ℂ) :=
    fun q => eP ((π.triv x₀).symm (eM.symm q.1, (cpChart r k₀).symm q.2))
  have hΨ_hol : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ z₀ :=
    (proj_in_charts_holomorphic π heP heM hz₀_tgt (by rwa [hinv_p₀])).prodMk
      (triv_snd_in_charts_holomorphic π x₀ k₀ heP hz₀_tgt (by rwa [hinv_p₀]) (by rwa [hinv_p₀]))
  have hΨz₀ : Ψ z₀ = (eM x₀, cpChart r k₀ (π.triv x₀ p₀).2) := by simp [Ψ, hinv_p₀, x₀]
  have hΨinv_hol : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψinv (Ψ z₀) := by
    have hq_tgt : (x₀, (π.triv x₀ p₀).2) ∈ (π.triv x₀).target := by
      rw [π.triv_target]; exact ⟨hp₀_open, mem_univ _⟩
    have hmd_symm : ContMDiffAt
        ((modelWithCornersSelf ℂ (Fin n → ℂ)).prod (modelWithCornersSelf ℂ (Fin r → ℂ)))
        (modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (⊤ : WithTop ℕ∞)
        (π.triv x₀).symm (x₀, (π.triv x₀ p₀).2) :=
      (π.triv_symm_holomorphic x₀).contMDiffAt ((π.triv x₀).open_target.mem_nhds hq_tgt)
    have hmemM := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin n → ℂ)) (n := ⊤) heM
    have hmemC := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin r → ℂ)) (n := ⊤)
      (show cpChart r k₀ ∈ atlas (Fin r → ℂ) (CP r) from ⟨k₀, rfl⟩)
    have hmemProd := IsManifold.mem_maximalAtlas_prod hmemM hmemC
    have hmemP := IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (n := ⊤) heP
    have hsymm_eq : (π.triv x₀).symm (x₀, (π.triv x₀ p₀).2) = p₀ := by
      have hp_triv : p₀ ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hp₀_open
      have hpair : (x₀, (π.triv x₀ p₀).2) = π.triv x₀ p₀ := Prod.ext (π.triv_fst x₀ p₀ hp_triv).symm rfl
      rw [hpair, (π.triv x₀).left_inv hp_triv]
    have hiff := (contMDiffAt_iff_of_mem_maximalAtlas (f := (π.triv x₀).symm)
      (x := (x₀, (π.triv x₀ p₀).2)) hmemProd hmemP ⟨hx₀_src, hk₀_src⟩ (by rwa [hsymm_eq])).mp hmd_symm
    have hcd_raw : ContDiffWithinAt ℂ (⊤ : WithTop ℕ∞) Ψinv Set.univ (Ψ z₀) := by
      have h2 := hiff.2
      have hr : Set.range ((modelWithCornersSelf ℂ (Fin n → ℂ)).prod (modelWithCornersSelf ℂ (Fin r → ℂ))) = Set.univ := by
        ext ⟨a, b⟩; simp [ModelWithCorners.prod]
      have hpt : (eM.prod (cpChart r k₀)).extend
          ((modelWithCornersSelf ℂ (Fin n → ℂ)).prod (modelWithCornersSelf ℂ (Fin r → ℂ)))
          (x₀, (π.triv x₀ p₀).2) = Ψ z₀ := by
        simp [OpenPartialHomeomorph.extend, ModelWithCorners.prod, hΨz₀]
      have hfn : (eP.extend (modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) ∘ (π.triv x₀).symm ∘
          ((eM.prod (cpChart r k₀)).extend
            ((modelWithCornersSelf ℂ (Fin n → ℂ)).prod (modelWithCornersSelf ℂ (Fin r → ℂ)))).symm) = Ψinv := by
        funext ⟨a, b⟩
        simp [OpenPartialHomeomorph.extend, ModelWithCorners.prod, Ψinv]
      rw [hr, hpt, hfn] at h2
      exact h2
    exact (contDiffWithinAt_univ.mp hcd_raw).of_le le_top
  have hcomp_id : (Ψinv ∘ Ψ) =ᶠ[𝓝 z₀] id := by
    have hcont_proj : ContinuousAt (π.proj ∘ eP.symm) z₀ :=
      π.proj_holomorphic.continuous.continuousAt.comp
        (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀_tgt))
    have hcont_t0 : ContinuousAt (fun z => (π.triv x₀ (eP.symm z)).2) z₀ := by
      have hpsrc : eP.symm z₀ ∈ (π.triv x₀).source := by rw [π.triv_source, hinv_p₀]; exact hp₀_open
      exact continuous_snd.continuousAt.comp
        (((π.triv x₀).continuousOn_toFun.continuousAt ((π.triv x₀).open_source.mem_nhds hpsrc)).comp
          (eP.continuousOn_invFun.continuousAt (eP.open_target.mem_nhds hz₀_tgt)))
    have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ eP.target ∧ π.proj (eP.symm z) ∈ eM.source ∧
        π.proj (eP.symm z) ∈ π.baseOpen x₀ ∧ (π.triv x₀ (eP.symm z)).2 ∈ (cpChart r k₀).source :=
      Filter.inter_mem (eP.open_target.mem_nhds hz₀_tgt)
        (Filter.inter_mem (hcont_proj.eventually (eM.open_source.mem_nhds (show π.proj (eP.symm z₀) ∈ eM.source by rwa [hinv_p₀])))
          (Filter.inter_mem (hcont_proj.eventually ((π.isOpen_baseOpen x₀).mem_nhds (show π.proj (eP.symm z₀) ∈ π.baseOpen x₀ by rwa [hinv_p₀])))
            (hcont_t0.eventually ((cpChart r k₀).open_source.mem_nhds (show (π.triv x₀ (eP.symm z₀)).2 ∈ (cpChart r k₀).source by rwa [hinv_p₀])))))
    filter_upwards [hnhds] with z ⟨hzt, hzm, hzb, hzk⟩
    have hpsrc : eP.symm z ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hzb
    have hpair : (π.proj (eP.symm z), (π.triv x₀ (eP.symm z)).2) = π.triv x₀ (eP.symm z) :=
      Prod.ext (π.triv_fst x₀ _ hpsrc).symm rfl
    simp only [Function.comp_apply, Ψinv, Ψ, id_eq, eM.left_inv hzm, (cpChart r k₀).left_inv hzk,
      hpair, (π.triv x₀).left_inv hpsrc, eP.right_inv hzt]
  have hd_id : (fderiv ℝ Ψinv (Ψ z₀)).comp (fderiv ℝ Ψ z₀) = ContinuousLinearMap.id ℝ _ := by
    have h1 := fderiv_comp z₀ ((hΨinv_hol.differentiableAt (by simp)).restrictScalars ℝ)
      ((hΨ_hol.differentiableAt (by simp)).restrictScalars ℝ)
    rw [← h1, hcomp_id.fderiv_eq, fderiv_id]
  have hΨu_ne : fderiv ℝ Ψ z₀ u ≠ 0 := fun h0 => by
    have h1 := congr_arg (fun L => L u) hd_id
    simp only [ContinuousLinearMap.comp_apply, h0, _root_.map_zero, ContinuousLinearMap.id_apply] at h1
    exact hu h1.symm
  have hΨu_fst : (fderiv ℝ Ψ z₀ u).1 = 0 := by
    have hfst : (ContinuousLinearMap.fst ℝ (Fin n → ℂ) (Fin r → ℂ)).comp (fderiv ℝ Ψ z₀) =
        fderiv ℝ (eM ∘ π.proj ∘ eP.symm) z₀ :=
      (((ContinuousLinearMap.fst ℝ (Fin n → ℂ) (Fin r → ℂ)).hasFDerivAt.comp z₀
        ((hΨ_hol.differentiableAt (by simp)).restrictScalars ℝ).hasFDerivAt).fderiv).symm
    have h1 := congr_arg (fun L => L u) hfst
    simpa [hvert] using h1
  set v : Fin r → ℂ := (fderiv ℝ Ψ z₀ u).2
  have hv_ne : v ≠ 0 := fun h0 => hΨu_ne (Prod.ext hΨu_fst h0)
  have hΨu_eq : fderiv ℝ Ψ z₀ u = (0, v) := Prod.ext hΨu_fst rfl
  let g : (Fin n → ℂ) × (Fin r → ℂ) → ℝ :=
    fun q => Real.log (localH D x₀ k₀ (eP.symm (Ψinv q)))
  have hg_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Ψ z₀) := by
    have hlog := log_localH_contDiffAt D x₀ k₀ heP hz₀_tgt (by rwa [hinv_p₀]) (by rwa [hinv_p₀])
    have hΨinv_z₀ : Ψinv (Ψ z₀) = z₀ := hcomp_id.self_of_nhds
    exact (by rwa [hΨinv_z₀] : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z => Real.log (localH D x₀ k₀ (eP.symm z))) (Ψinv (Ψ z₀))).comp (Ψ z₀)
      (hΨinv_hol.restrict_scalars ℝ)
  have hlog_comp : (fun z => Real.log (localH D x₀ k₀ (eP.symm z))) =ᶠ[𝓝 z₀] g ∘ Ψ := by
    filter_upwards [hcomp_id] with z hz
    have hz' : Ψinv (Ψ z) = z := hz
    simp only [Function.comp_apply, g, hz']
  have hIcomm : fderiv ℝ Ψ z₀ (Complex.I • u) = Complex.I • fderiv ℝ Ψ z₀ u := by
    have hC := (hΨ_hol.differentiableAt (by simp)).hasFDerivAt
    rw [(hC.restrictScalars ℝ).fderiv]
    exact (fderiv ℂ Ψ z₀).map_smul Complex.I u
  have htheta_eq : ((thetaForm D).toFun p₀ ![u, Complex.I • u]).re =
      deriv (deriv (fun s : ℝ => g (Ψ z₀ + s • ((0 : Fin n → ℂ), v)))) 0 +
      deriv (deriv (fun τ : ℝ => g (Ψ z₀ + τ • (Complex.I • ((0 : Fin n → ℂ), v))))) 0 := by
    change (ddcForm (fun z => Real.log (localH D x₀ k₀ (eP.symm z))) z₀ ![u, Complex.I • u]).re = _
    rw [ddcForm_congr hlog_comp, ddcForm_comp_holomorphic hΨ_hol hg_cd]
    have hcomp_app : ((ddcForm g (Ψ z₀)).compContinuousLinearMap (fderiv ℝ Ψ z₀)) ![u, Complex.I • u] =
        ddcForm g (Ψ z₀) ![(0, v), Complex.I • (0, v)] := by
      change ddcForm g (Ψ z₀) (fun j => fderiv ℝ Ψ z₀ (![u, Complex.I • u] j)) = _
      congr 1
      funext j
      fin_cases j
      · exact hΨu_eq
      · change fderiv ℝ Ψ z₀ (Complex.I • u) = Complex.I • (0, v)
        rw [hIcomm, hΨu_eq]
    rw [hcomp_app, ddcForm_re_diag hg_cd (0, v), sndFDeriv_eq_deriv_deriv hg_cd (0, v),
      sndFDeriv_eq_deriv_deriv hg_cd (Complex.I • (0, v))]
  rw [htheta_eq]
  -- Evaluate g along the fiber over x₀
  set w₀ : Fin r → ℂ := cpChart r k₀ (π.triv x₀ p₀).2
  let H_fib : (Fin r → ℂ) → ℝ :=
    fun w => localH D x₀ k₀ ((π.triv x₀).symm (x₀, (cpChart r k₀).symm w))
  have hg_slice : ∀ (dir : Fin r → ℂ),
      (fun t : ℝ => g (Ψ z₀ + t • ((0 : Fin n → ℂ), dir))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Real.log (H_fib (w₀ + t • dir)) := by
    intro dir
    have hcont_symm : ContinuousAt (fun t : ℝ => (π.triv x₀).symm (x₀, (cpChart r k₀).symm (w₀ + t • dir))) 0 := by
      have hq_tgt : (x₀, (cpChart r k₀).symm w₀) ∈ (π.triv x₀).target := by
        rw [π.triv_target]; exact ⟨hp₀_open, mem_univ _⟩
      have hlin_c : ContinuousAt (fun t : ℝ => w₀ + t • dir) 0 := by fun_prop
      have hcp : ContinuousAt (fun w => (cpChart r k₀).symm w) ((fun t : ℝ => w₀ + t • dir) 0) := by
        simpa using (cpChart r k₀).continuousOn_invFun.continuousAt (isOpen_univ.mem_nhds (mem_univ w₀))
      have h1 : ContinuousAt (fun t : ℝ => (x₀, (cpChart r k₀).symm (w₀ + t • dir))) 0 :=
        continuousAt_const.prodMk (ContinuousAt.comp (f := fun t : ℝ => w₀ + t • dir)
          (g := fun w => (cpChart r k₀).symm w) hcp hlin_c)
      have htriv_c : ContinuousAt (fun q => (π.triv x₀).symm q)
          ((fun t : ℝ => (x₀, (cpChart r k₀).symm (w₀ + t • dir))) 0) := by
        simpa using (π.triv x₀).continuousOn_invFun.continuousAt ((π.triv x₀).open_target.mem_nhds hq_tgt)
      exact ContinuousAt.comp (f := fun t : ℝ => (x₀, (cpChart r k₀).symm (w₀ + t • dir)))
        (g := fun q => (π.triv x₀).symm q) htriv_c h1
    have h0_val : (π.triv x₀).symm (x₀, (cpChart r k₀).symm (w₀ + (0 : ℝ) • dir)) ∈ eP.source := by
      have hp_triv : p₀ ∈ (π.triv x₀).source := by rw [π.triv_source]; exact hp₀_open
      have hpair : (x₀, (cpChart r k₀).symm w₀) = π.triv x₀ p₀ := by
        rw [(cpChart r k₀).left_inv hk₀_src]
        exact Prod.ext (π.triv_fst x₀ p₀ hp_triv).symm rfl
      simp only [zero_smul, add_zero, hpair, (π.triv x₀).left_inv hp_triv]
      exact hp₀_src
    filter_upwards [hcont_symm.eventually (eP.open_source.mem_nhds h0_val)] with t ht
    have hq : Ψ z₀ + t • ((0 : Fin n → ℂ), dir) = (eM x₀, w₀ + t • dir) := by
      rw [hΨz₀]; ext <;> simp [w₀]
    have ht' : (π.triv x₀).symm (x₀, (cpChart r k₀).symm (w₀ + t • dir)) ∈ eP.source := ht
    simp only [g, hq, Ψinv, eM.left_inv hx₀_src, eP.left_inv ht', H_fib]
  have hdir1 : deriv (deriv (fun s : ℝ => g (Ψ z₀ + s • ((0 : Fin n → ℂ), v)))) 0 =
      deriv (deriv (fun s : ℝ => Real.log (H_fib (w₀ + s • v)))) 0 := by
    have h1 := hg_slice v
    have h2 : deriv (fun s : ℝ => g (Ψ z₀ + s • ((0 : Fin n → ℂ), v))) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun s : ℝ => Real.log (H_fib (w₀ + s • v))) := by
      filter_upwards [h1.eventuallyEq_nhds] with s hs
      exact hs.deriv_eq
    exact h2.deriv_eq
  have hdir2 : deriv (deriv (fun τ : ℝ => g (Ψ z₀ + τ • (Complex.I • ((0 : Fin n → ℂ), v))))) 0 =
      deriv (deriv (fun τ : ℝ => Real.log (H_fib (w₀ + τ • (Complex.I • v))))) 0 := by
    have hIpair : Complex.I • ((0 : Fin n → ℂ), v) = ((0 : Fin n → ℂ), Complex.I • v) := by
      ext <;> simp
    rw [hIpair]
    have h1 := hg_slice (Complex.I • v)
    have h2 : deriv (fun τ : ℝ => g (Ψ z₀ + τ • ((0 : Fin n → ℂ), Complex.I • v))) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun τ : ℝ => Real.log (H_fib (w₀ + τ • (Complex.I • v)))) := by
      filter_upwards [h1.eventuallyEq_nhds] with τ hτ
      exact hτ.deriv_eq
    exact h2.deriv_eq
  rw [hdir1, hdir2]
  -- Write H_fib as a positive sum of exponentials over s_pos = {i | 0 < D.ρ i x₀}
  set s_pos : Finset D.ι := Finset.univ.filter (fun i => 0 < D.ρ i x₀)
  have hs_ne : s_pos.Nonempty := by
    by_contra! h
    have hz : ∀ i : D.ι, D.ρ i x₀ = 0 := fun i => by
      have hi : i ∉ s_pos := by rw [h]; exact Finset.notMem_empty i
      simp only [s_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (D.nonneg i x₀)
    have h1 := D.sum_eq_one x₀
    simp [hz] at h1
  have hmem_pos : ∀ i ∈ s_pos, x₀ ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i) := fun i hi => by
    simp only [s_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨hp₀_open, D.tsupport_sub i (subset_tsupport _ (ne_of_gt hi))⟩
  have hchoose_A : ∀ i : D.ι, ∃ (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
      (i ∈ s_pos → ∃ hA : IsUnit A.det,
        ∀ z : CP r, (π.triv (D.center i) ((π.triv x₀).symm (x₀, z))).2 = pglAction A hA z) := by
    intro i
    by_cases hi : i ∈ s_pos
    · obtain ⟨W, A, hdet, _, hxW, _, _, hact⟩ := π.transition_pgl x₀ (D.center i) x₀ (hmem_pos i hi)
      exact ⟨A x₀, fun _ => ⟨hdet x₀ hxW, hact x₀ hxW⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose Ai hAi using hchoose_A
  let φ : D.ι → (Fin r → ℂ) → ℝ := fun i w =>
    Real.log (pglWeight (Ai i) (cpInsert k₀ w))
  have hH_fib_eq : ∀ w : Fin r → ℂ,
      H_fib w = ∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w) := by
    intro w
    set q := (π.triv x₀).symm (x₀, (cpChart r k₀).symm w)
    have hqtgt : (x₀, (cpChart r k₀).symm w) ∈ (π.triv x₀).target := by
      rw [π.triv_target]; exact ⟨hp₀_open, mem_univ _⟩
    have hqsrc : q ∈ (π.triv x₀).source := (π.triv x₀).map_target hqtgt
    have hq_triv : π.triv x₀ q = (x₀, (cpChart r k₀).symm w) := (π.triv x₀).right_inv hqtgt
    have hq_proj : π.proj q = x₀ := by
      have h1 := π.triv_fst x₀ q hqsrc
      rw [hq_triv] at h1
      exact h1.symm
    have hq_w : cpChart r k₀ (π.triv x₀ q).2 = w := by
      rw [hq_triv]
      exact (cpChart r k₀).right_inv (mem_univ w)
    change ∑ i : D.ι, termWeight D x₀ k₀ i q = ∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < D.ρ i x₀)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < D.ρ i x₀), termWeight D x₀ k₀ i q = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hρ0 : D.ρ i x₀ = 0 := le_antisymm hi (D.nonneg i x₀)
      by_cases hm : π.proj q ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i)
      · have hρq : D.ρ i (π.proj q) = 0 := by rw [hq_proj]; exact hρ0
        rw [termWeight, dif_pos hm]
        dsimp only
        rw [hρq, zero_mul]
      · rw [termWeight, dif_neg hm]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hAidet, hAiact⟩ := hAi i hi
    have hmem_q : π.proj q ∈ π.baseOpen x₀ ∩ π.baseOpen (D.center i) := by
      rw [hq_proj]; exact hmem_pos i hi
    rw [termWeight_eq_of_lift D x₀ k₀ i q hmem_q (Ai i) hAidet (by rw [hq_proj]; exact hAiact),
      hq_proj, hq_w]
    simp only [φ, Real.exp_log (pglWeight_pos (Ai i) hAidet _ (cpInsert_ne_zero k₀ w))]
  simp_rw [hH_fib_eq]
  have hφ_cd : ∀ i ∈ s_pos, ∀ dir : Fin r → ℂ,
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => φ i (w₀ + t • dir)) 0 := by
    intro i hi dir
    obtain ⟨hAidet, _⟩ := hAi i hi
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => cpInsert k₀ (w₀ + t • dir)) := by
      refine contDiff_pi.mpr fun m => ?_
      by_cases hm : m = k₀
      · subst hm; simp_rw [cpInsert_self]; exact contDiff_const
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
        simp_rw [cpInsert_succAbove]
        have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => w₀ j + t • dir j) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        exact h1
    have hmv : ∀ a : Fin (r + 1), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => ((Ai i).mulVec (cpInsert k₀ (w₀ + t • dir))) a) := by
      intro a
      have heq : (fun t : ℝ => ((Ai i).mulVec (cpInsert k₀ (w₀ + t • dir))) a) =
          fun t => ∑ b : Fin (r + 1), Ai i a b * cpInsert k₀ (w₀ + t • dir) b := by
        funext t; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      exact ContDiff.sum fun b _ => contDiff_const.mul ((contDiff_apply ℝ ℂ b).comp hlin)
    have hns : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => vecNormSq ((Ai i).mulVec (cpInsert k₀ (w₀ + t • dir)))) 0 :=
      ContDiffAt.sum fun a _ => contDiffAt_complex_normSq (hmv a).contDiffAt
    have hpw : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => pglWeight (Ai i) (cpInsert k₀ (w₀ + t • dir))) 0 :=
      (hns.pow (r + 1)).div contDiffAt_const (Complex.normSq_pos.mpr hAidet.ne_zero).ne'
    exact hpw.log (by simpa using (pglWeight_pos (Ai i) hAidet _ (cpInsert_ne_zero k₀ w₀)).ne')
  have hge1 := deriv2_log_sum_exp_ge s_pos (fun i => D.ρ i x₀)
    (fun i hi => (Finset.mem_filter.mp hi).2) hs_ne
    (fun i s => φ i (w₀ + s • v)) (fun i hi => hφ_cd i hi v)
  have hge2 := deriv2_log_sum_exp_ge s_pos (fun i => D.ρ i x₀)
    (fun i hi => (Finset.mem_filter.mp hi).2) hs_ne
    (fun i τ => φ i (w₀ + τ • (Complex.I • v))) (fun i hi => hφ_cd i hi (Complex.I • v))
  have hden_pos : 0 < ∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w₀) :=
    Finset.sum_pos (fun i hi => mul_pos (Finset.mem_filter.mp hi).2 (Real.exp_pos _)) hs_ne
  have hterm_pos : ∀ i ∈ s_pos,
      0 < deriv (deriv (fun s : ℝ => φ i (w₀ + s • v))) 0 +
          deriv (deriv (fun τ : ℝ => φ i (w₀ + τ • (Complex.I • v)))) 0 := by
    intro i hi
    obtain ⟨hAidet, _⟩ := hAi i hi
    set a : Fin (r + 1) → ℂ := (Ai i).mulVec (cpInsert k₀ w₀)
    set v0 : Fin (r + 1) → ℂ := Fin.insertNth (α := fun _ => ℂ) k₀ 0 v
    set b : Fin (r + 1) → ℂ := (Ai i).mulVec v0
    have hli : ∀ α β : ℂ, α • a + β • b = 0 → α = 0 ∧ β = 0 := by
      intro α β hlin
      have hmv : (Ai i).mulVec (α • cpInsert k₀ w₀ + β • v0) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact hlin
      have hker : α • cpInsert k₀ w₀ + β • v0 = 0 := by
        have hinv := congr_arg ((Ai i)⁻¹.mulVec) hmv
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (Ai i) hAidet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hinv
      have hα : α = 0 := by
        have hk := congr_fun hker k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cpInsert_self, v0,
          Fin.insertNth_apply_same, mul_one, mul_zero, add_zero, Pi.zero_apply] at hk
        exact hk
      have hβ : β = 0 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
        have hkj := congr_fun hker (k₀.succAbove j)
        simp only [hα, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul, v0,
          Fin.insertNth_apply_succAbove, Pi.zero_apply] at hkj
        exact (mul_eq_zero.mp hkj).resolve_right hj
      exact ⟨hα, hβ⟩
    have hmul_split : ∀ (t : ℂ),
        (Ai i).mulVec (cpInsert k₀ (w₀ + t • v)) = a + t • b := fun t => by
      have hins : cpInsert k₀ (w₀ + t • v) = cpInsert k₀ w₀ + t • v0 := by
        ext m
        by_cases hm : m = k₀
        · subst hm
          simp [cpInsert_self, v0, Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
          simp [cpInsert_succAbove, v0, Fin.insertNth_apply_succAbove]
      rw [hins, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hφ_eq_s : (fun s : ℝ => φ i (w₀ + s • v)) =
        fun s : ℝ => ((r + 1 : ℕ) : ℝ) * Real.log (vecNormSq (a + (s : ℂ) • b)) -
          Real.log (Complex.normSq (Ai i).det) := by
      funext s
      have hsm : w₀ + s • v = w₀ + (s : ℂ) • v := by ext j; simp [Complex.real_smul]
      rw [hsm]
      simp only [φ, pglWeight, hmul_split (s : ℂ)]
      have hpos1 : 0 < vecNormSq (a + (s : ℂ) • b) := by
        have hne : a + (s : ℂ) • b ≠ 0 := fun h0 => by
          have := hli 1 (s : ℂ) (by simpa using h0)
          exact one_ne_zero this.1
        exact vecNormSq_pos hne
      rw [Real.log_div (pow_pos hpos1 (r + 1)).ne' (Complex.normSq_pos.mpr hAidet.ne_zero).ne',
        Real.log_pow]
    have hφ_eq_τ : (fun τ : ℝ => φ i (w₀ + τ • (Complex.I • v))) =
        fun τ : ℝ => ((r + 1 : ℕ) : ℝ) * Real.log (vecNormSq (a + ((τ : ℂ) * Complex.I) • b)) -
          Real.log (Complex.normSq (Ai i).det) := by
      funext τ
      have hsm : w₀ + τ • (Complex.I • v) = w₀ + ((τ : ℂ) * Complex.I) • v := by
        ext j; simp [Complex.real_smul, mul_assoc]
      rw [hsm]
      simp only [φ, pglWeight, hmul_split ((τ : ℂ) * Complex.I)]
      have hpos1 : 0 < vecNormSq (a + ((τ : ℂ) * Complex.I) • b) := by
        have hne : a + ((τ : ℂ) * Complex.I) • b ≠ 0 := fun h0 => by
          have := hli 1 ((τ : ℂ) * Complex.I) (by simpa using h0)
          exact one_ne_zero this.1
        exact vecNormSq_pos hne
      rw [Real.log_div (pow_pos hpos1 (r + 1)).ne' (Complex.normSq_pos.mpr hAidet.ne_zero).ne',
        Real.log_pow]
    have hd2_scale : ∀ (f : ℝ → ℝ) (c₁ c₂ : ℝ),
        deriv (deriv (fun t => c₁ * f t - c₂)) 0 = c₁ * deriv (deriv f) 0 := by
      intro f c₁ c₂
      have h1 : deriv (fun t => c₁ * f t - c₂) = fun t => c₁ * deriv f t := by
        funext t
        rw [deriv_sub_const, deriv_const_mul_field]
      rw [h1, deriv_const_mul_field]
    rw [hφ_eq_s, hφ_eq_τ, hd2_scale, hd2_scale, ← mul_add]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos r)) (laplacian_log_vecNormSq_pos a b hli)
  have hsum_pos : 0 < ∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w₀) *
      (deriv (deriv (fun s : ℝ => φ i (w₀ + s • v))) 0 +
       deriv (deriv (fun τ : ℝ => φ i (w₀ + τ • (Complex.I • v)))) 0) :=
    Finset.sum_pos (fun i hi => mul_pos (mul_pos (Finset.mem_filter.mp hi).2 (Real.exp_pos _))
      (hterm_pos i hi)) hs_ne
  have havg_eq : (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i (w₀ + (0 : ℝ) • v)) *
        deriv (deriv (fun s : ℝ => φ i (w₀ + s • v))) 0) /
        (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i (w₀ + (0 : ℝ) • v))) +
      (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i (w₀ + (0 : ℝ) • (Complex.I • v))) *
        deriv (deriv (fun τ : ℝ => φ i (w₀ + τ • (Complex.I • v)))) 0) /
        (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i (w₀ + (0 : ℝ) • (Complex.I • v)))) =
      (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w₀) *
        (deriv (deriv (fun s : ℝ => φ i (w₀ + s • v))) 0 +
         deriv (deriv (fun τ : ℝ => φ i (w₀ + τ • (Complex.I • v)))) 0)) /
      (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w₀)) := by
    simp only [zero_smul, add_zero, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpos_avg : 0 < (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w₀) *
      (deriv (deriv (fun s : ℝ => φ i (w₀ + s • v))) 0 +
       deriv (deriv (fun τ : ℝ => φ i (w₀ + τ • (Complex.I • v)))) 0)) /
      (∑ i ∈ s_pos, D.ρ i x₀ * Real.exp (φ i w₀)) := div_pos hsum_pos hden_pos
  linarith

end RelativeCurvature

private lemma smoothForm_localRep_diag_continuousOn {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (F : SmoothForm d X 2) (e : OpenPartialHomeomorph X (Fin d → ℂ))
    (he : e ∈ atlas (Fin d → ℂ) X) :
    ContinuousOn (fun q : (Fin d → ℂ) × (Fin d → ℂ) =>
      (localRep F.toFun e q.1 ![q.2, Complex.I • q.2]).re) (e.target ×ˢ Set.univ) := by
  have heq : (fun q : (Fin d → ℂ) × (Fin d → ℂ) =>
      (localRep F.toFun e q.1 ![q.2, Complex.I • q.2]).re) =
      fun q => ∑ c₁ : Fin d × Bool, ∑ c₂ : Fin d × Bool,
        (coordR c₁ q.2 * coordR c₂ (mulICLM (Fin d → ℂ) q.2)) *
          (localRep F.toFun e q.1 ![basisR c₁, basisR c₂]).re := by
    funext q
    rw [formAt2_eval_basis, Complex.re_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    simp [mulICLM_apply]
  rw [heq]
  have hbase : ContinuousOn (localRep F.toFun e) e.target := (F.smooth_localRep e he).continuousOn
  refine continuousOn_finsetSum _ fun c₁ _ => continuousOn_finsetSum _ fun c₂ _ => ?_
  have hc1 : ContinuousOn (fun q : (Fin d → ℂ) × (Fin d → ℂ) => coordR c₁ q.2)
      (e.target ×ˢ Set.univ) := ((coordR c₁).continuous.comp continuous_snd).continuousOn
  have hc2 : ContinuousOn (fun q : (Fin d → ℂ) × (Fin d → ℂ) =>
      coordR c₂ (mulICLM (Fin d → ℂ) q.2)) (e.target ×ˢ Set.univ) :=
    (((coordR c₂).comp (mulICLM (Fin d → ℂ))).continuous.comp continuous_snd).continuousOn
  have hF1 : ContinuousOn (fun z : Fin d → ℂ =>
      (localRep F.toFun e z ![basisR c₁, basisR c₂]).re) e.target :=
    (Complex.continuous_re.comp (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ ![basisR c₁, basisR c₂]).continuous).comp_continuousOn hbase
  have hF : ContinuousOn (fun q : (Fin d → ℂ) × (Fin d → ℂ) =>
      (localRep F.toFun e q.1 ![basisR c₁, basisR c₂]).re) (e.target ×ˢ Set.univ) :=
    hF1.comp continuous_fst.continuousOn (fun q hq => hq.1)
  exact (hc1.mul hc2).mul hF

/-- Compactness lemma on the unit sphere in C^d: if a(z, v) and b(z, v) are continuous on U x C^d,
b >= 0 on U x C^d, and at z0 every nonzero v has a(z0, v) > 0 or b(z0, v) > 0, then there exist
an open neighborhood Uz <= U of z0 and C >= 1 such that a(z, w) + C * b(z, w) > 0 on Uz x S^1. -/
private lemma exists_local_C_on_sphere {d : ℕ}
    {U : Set (Fin d → ℂ)} (hUopen : IsOpen U) {z₀ : Fin d → ℂ} (hz₀ : z₀ ∈ U)
    (a b : (Fin d → ℂ) → (Fin d → ℂ) → ℝ)
    (ha_cont : ContinuousOn (fun q : (Fin d → ℂ) × (Fin d → ℂ) => a q.1 q.2) (U ×ˢ Set.univ))
    (hb_cont : ContinuousOn (fun q : (Fin d → ℂ) × (Fin d → ℂ) => b q.1 q.2) (U ×ˢ Set.univ))
    (hb_nonneg : ∀ z ∈ U, ∀ v : Fin d → ℂ, 0 ≤ b z v)
    (hat_z₀ : ∀ v : Fin d → ℂ, v ≠ 0 → 0 < a z₀ v ∨ 0 < b z₀ v) :
    ∃ (Uz : Set (Fin d → ℂ)) (C : ℝ), IsOpen Uz ∧ z₀ ∈ Uz ∧ Uz ⊆ U ∧ 1 ≤ C ∧
      ∀ z ∈ Uz, ∀ w ∈ Metric.sphere (0 : Fin d → ℂ) 1, 0 < a z w + C * b z w := by
  set S : Set (Fin d → ℂ) := Metric.sphere (0 : Fin d → ℂ) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hopen_prod : IsOpen (U ×ˢ (Set.univ : Set (Fin d → ℂ))) := hUopen.prod isOpen_univ
  have hcov_S : ∀ v ∈ S, ∃ (Uz Vv : Set (Fin d → ℂ)) (Cv : ℝ),
      IsOpen Uz ∧ z₀ ∈ Uz ∧ Uz ⊆ U ∧ IsOpen Vv ∧ v ∈ Vv ∧ 1 ≤ Cv ∧
      ∀ z ∈ Uz, ∀ w ∈ Vv, 0 < a z w + Cv * b z w := by
    intro v hv
    have hv_ne : v ≠ 0 := fun h0 => by simp [S, h0] at hv
    have hCv : ∃ Cv : ℝ, 1 ≤ Cv ∧ 0 < a z₀ v + Cv * b z₀ v := by
      rcases hat_z₀ v hv_ne with ha_pos | hb_pos
      · exact ⟨1, le_rfl, by linarith [hb_nonneg z₀ hz₀ v]⟩
      · set Mv : ℝ := max 1 ((|a z₀ v| + 1) / b z₀ v)
        refine ⟨Mv, le_max_left _ _, ?_⟩
        have h1 : (|a z₀ v| + 1) / b z₀ v * b z₀ v = |a z₀ v| + 1 := div_mul_cancel₀ _ hb_pos.ne'
        have h2 : (|a z₀ v| + 1) / b z₀ v * b z₀ v ≤ Mv * b z₀ v :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hb_pos.le
        linarith [neg_abs_le (a z₀ v)]
    rcases hCv with ⟨Cv, hCv1, hpos0⟩
    have hmem_prod : (z₀, v) ∈ U ×ˢ (Set.univ : Set (Fin d → ℂ)) := ⟨hz₀, mem_univ v⟩
    have hcont_at : ContinuousAt (fun q : (Fin d → ℂ) × (Fin d → ℂ) =>
        a q.1 q.2 + Cv * b q.1 q.2) (z₀, v) :=
      (ha_cont.continuousAt (hopen_prod.mem_nhds hmem_prod)).add
        (continuousAt_const.mul (hb_cont.continuousAt (hopen_prod.mem_nhds hmem_prod)))
    have hnhds : {q : (Fin d → ℂ) × (Fin d → ℂ) | 0 < a q.1 q.2 + Cv * b q.1 q.2} ∈ 𝓝 (z₀, v) :=
      hcont_at.eventually (isOpen_Ioi.mem_nhds hpos0)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U₁, hU₁, V₁, hV₁, hsub_prod⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem hU₁ (hUopen.mem_nhds hz₀)) with
      ⟨Uz, hUz_sub, hUz_open, hz₀_Uz⟩
    rcases mem_nhds_iff.mp hV₁ with ⟨Vv, hVv_sub, hVv_open, hv_Vv⟩
    refine ⟨Uz, Vv, Cv, hUz_open, hz₀_Uz, hUz_sub.trans inter_subset_right, hVv_open, hv_Vv, hCv1, ?_⟩
    intro z hz w hw
    exact hsub_prod (show (z, w) ∈ U₁ ×ˢ V₁ from ⟨(hUz_sub hz).1, hVv_sub hw⟩)
  have hcov_S' : ∀ v : Fin d → ℂ, ∃ (Uz Vv : Set (Fin d → ℂ)) (Cv : ℝ),
      v ∈ S → IsOpen Uz ∧ z₀ ∈ Uz ∧ Uz ⊆ U ∧ IsOpen Vv ∧ v ∈ Vv ∧ 1 ≤ Cv ∧
        ∀ z ∈ Uz, ∀ w ∈ Vv, 0 < a z w + Cv * b z w := by
    intro v
    by_cases hv : v ∈ S
    · rcases hcov_S v hv with ⟨Uz, Vv, Cv, h⟩
      exact ⟨Uz, Vv, Cv, fun _ => h⟩
    · exact ⟨Set.univ, Set.univ, 1, fun h => absurd h hv⟩
  choose Uz Vv Cv hspec using hcov_S'
  have hVopen : ∀ v ∈ S, IsOpen (Vv v) := fun v hv => (hspec v hv).2.2.2.1
  have hVcov : S ⊆ ⋃ v ∈ S, Vv v := fun v hv => Set.mem_biUnion hv (hspec v hv).2.2.2.2.1
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hS_comp.elim_finite_subcover_image hVopen hVcov
  let tf : Finset (Fin d → ℂ) := ht_fin.toFinset
  set U_coord : Set (Fin d → ℂ) := U ∩ ⋂ v ∈ t, Uz v
  have hU_open : IsOpen U_coord :=
    hUopen.inter (ht_fin.isOpen_biInter fun v hv => (hspec v (ht_sub hv)).1)
  have hz₀_U : z₀ ∈ U_coord :=
    ⟨hz₀, Set.mem_iInter₂.mpr fun v hv => (hspec v (ht_sub hv)).2.1⟩
  let C : ℝ := 1 + ∑ v ∈ tf, Cv v
  have hC1 : 1 ≤ C := by
    have hnn : 0 ≤ ∑ v ∈ tf, Cv v :=
      Finset.sum_nonneg fun v hv =>
        le_trans zero_le_one (hspec v (ht_sub (ht_fin.mem_toFinset.mp hv))).2.2.2.2.2.1
    linarith
  have hCv_le : ∀ v ∈ t, Cv v ≤ C := fun v hv => by
    have hle : Cv v ≤ ∑ w ∈ tf, Cv w :=
      Finset.single_le_sum
        (fun w hw => le_trans zero_le_one (hspec w (ht_sub (ht_fin.mem_toFinset.mp hw))).2.2.2.2.2.1)
        (ht_fin.mem_toFinset.mpr hv)
    linarith
  refine ⟨U_coord, C, hU_open, hz₀_U, inter_subset_left, hC1, ?_⟩
  intro z hz w hwS
  have hw_cov := ht_cov hwS
  simp only [mem_iUnion] at hw_cov
  rcases hw_cov with ⟨v₀, hv₀t, hw_Vv⟩
  have hz_Uz : z ∈ Uz v₀ := Set.mem_iInter₂.mp hz.2 v₀ hv₀t
  have hpos_w : 0 < a z w + Cv v₀ * b z w :=
    (hspec v₀ (ht_sub hv₀t)).2.2.2.2.2.2 z hz_Uz w hw_Vv
  have hbnn : 0 ≤ b z w := hb_nonneg z hz.1 w
  have hmul : Cv v₀ * b z w ≤ C * b z w := mul_le_mul_of_nonneg_right (hCv_le v₀ hv₀t) hbnn
  linarith

/-! ### Main theorem: existence of a Kahler metric on P -/

/-- Every holomorphic projective bundle over a compact Hausdorff Kahler manifold
admits a Kahler metric. -/
theorem main_proof :
    ∀ (n r : ℕ) (M P : Type)
      [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Fin n → ℂ) M]
      [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) M]
      [TopologicalSpace P]
      [ChartedSpace (Fin (n + r) → ℂ) P]
      [IsManifold (modelWithCornersSelf ℂ (Fin (n + r) → ℂ)) (⊤ : WithTop ℕ∞) P]
      (π : HolomorphicProjectiveBundle n r M P),
      IsKahlerManifold n M → IsKahlerManifold (n + r) P := by
  intro n r M P _ _ _ _ _ _ _ _ π ⟨ωM, hωM_real, hωM_J, hωM_pos, hωM_closed⟩
  have : CompactSpace P := compactSpace_total π
  have : IsManifold (modelWithCornersSelf ℝ (Fin n → ℂ)) ((⊤ : ℕ∞) : WithTop ℕ∞) M :=
    isManifold_real_of_complex
  obtain ⟨ι, fs, hsub⟩ := SmoothBumpCovering.exists_isSubordinate
    (modelWithCornersSelf ℝ (Fin n → ℂ)) isClosed_univ
    (fun x _ => (π.isOpen_baseOpen x).mem_nhds (π.mem_baseOpen x))
  have : Fintype ι := fs.fintype
  let ρ := fs.toSmoothPartitionOfUnity
  let D : PGLPartitionData π :=
    { ι := ι
      fintype := inferInstance
      center := fs.c
      ρ := fun i x => ρ i x
      nonneg := fun i x => ρ.nonneg i x
      sum_eq_one := fun x => by
        have h1 := ρ.sum_eq_one (mem_univ x)
        rwa [finsum_eq_sum_of_fintype] at h1
      tsupport_sub := fun i =>
        (closure_mono (fs.support_toSmoothPartitionOfUnity_subset i)).trans (hsub i)
      smooth := fun i eM heM => by
        have hmd := (ρ i).contMDiff
        intro z hz
        have hmemM := IsManifold.subset_maximalAtlas
          (I := modelWithCornersSelf ℝ (Fin n → ℂ)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) heM
        have hmemR := IsManifold.subset_maximalAtlas
          (I := modelWithCornersSelf ℝ ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
            (chart_mem_atlas ℝ (ρ i (eM.symm z)))
        have hiff := (contMDiffAt_iff_of_mem_maximalAtlas hmemM hmemR
          (eM.map_target hz) (mem_chart_source ℝ _)).mp (hmd.contMDiffAt (x := eM.symm z))
        have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => ρ i (eM.symm w)) z := by
          simpa [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, chartAt_self_eq, eM.right_inv hz,
            contDiffWithinAt_univ, Function.comp_def] using hiff.2
        exact hcd.contDiffWithinAt }
  let Θ : SmoothForm (n + r) P 2 := thetaForm D
  let Ω : SmoothForm (n + r) P 2 := pullbackForm π ωM
  -- Local compactness argument: for every p₀ ∈ P, find an open neighborhood U and C ≥ 1
  -- such that for all p ∈ U and u ≠ 0, ((Θ + C • Ω).toFun p ![u, I • u]).re > 0.
  have hloc_C : ∀ p₀ : P, ∃ (U : Set P) (C : ℝ), IsOpen U ∧ p₀ ∈ U ∧ 1 ≤ C ∧
      ∀ p ∈ U, ∀ u : Fin (n + r) → ℂ, u ≠ 0 →
        0 < ((Θ.toFun p ![u, Complex.I • u]).re + C * (Ω.toFun p ![u, Complex.I • u]).re) := by
    intro p₀
    set e := chartAt (Fin (n + r) → ℂ) p₀
    have he : e ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas _ p₀
    have hp₀_src : p₀ ∈ e.source := mem_chart_source _ p₀
    set z₀ := e p₀
    have hz₀_tgt : z₀ ∈ e.target := e.map_source hp₀_src
    let a : (Fin (n + r) → ℂ) → (Fin (n + r) → ℂ) → ℝ :=
      fun z v => (localRep Θ.toFun e z ![v, Complex.I • v]).re
    let b : (Fin (n + r) → ℂ) → (Fin (n + r) → ℂ) → ℝ :=
      fun z v => (localRep Ω.toFun e z ![v, Complex.I • v]).re
    -- Relate localRep in chart e to toFun at p ∈ e.source via the holomorphic chart transition
    have hrel_chart : ∀ p ∈ e.source,
        ∃ (L : (Fin (n + r) → ℂ) →L[ℂ] (Fin (n + r) → ℂ)),
          Function.Bijective L ∧
          (∀ v : Fin (n + r) → ℂ, a (e p) v = (Θ.toFun p ![L v, Complex.I • L v]).re) ∧
          (∀ v : Fin (n + r) → ℂ, b (e p) v = (Ω.toFun p ![L v, Complex.I • L v]).re) := by
      intro p hp
      set ec := chartAt (Fin (n + r) → ℂ) p
      have hec : ec ∈ atlas (Fin (n + r) → ℂ) P := chart_mem_atlas _ p
      have hpc : p ∈ ec.source := mem_chart_source _ p
      have hU1 : (e.symm.trans ec).source ∈ 𝓝 (e p) :=
        (e.symm.trans ec).open_source.mem_nhds ⟨e.map_source hp, by simpa [e.left_inv hp] using hpc⟩
      have hU2 : (ec.symm.trans e).source ∈ 𝓝 (ec p) :=
        (ec.symm.trans e).open_source.mem_nhds ⟨ec.map_source hpc, by simpa [ec.left_inv hpc] using hp⟩
      have hφ1 : DifferentiableAt ℂ (ec ∘ e.symm) (e p) :=
        ((chart_trans_holomorphic he hec).contDiffAt hU1).differentiableAt (by simp)
      have hφ2 : DifferentiableAt ℂ (e ∘ ec.symm) (ec p) :=
        ((chart_trans_holomorphic hec he).contDiffAt hU2).differentiableAt (by simp)
      set L := fderiv ℂ (ec ∘ e.symm) (e p)
      set Linv := fderiv ℂ (e ∘ ec.symm) (ec p)
      have hcomp1 : (e ∘ ec.symm) ∘ (ec ∘ e.symm) =ᶠ[𝓝 (e p)] id := by
        filter_upwards [hU1] with z hz
        have hz2 : e.symm z ∈ ec.source := hz.2
        show e (ec.symm (ec (e.symm z))) = z
        rw [ec.left_inv hz2, e.right_inv hz.1]
      have hcomp2 : (ec ∘ e.symm) ∘ (e ∘ ec.symm) =ᶠ[𝓝 (ec p)] id := by
        filter_upwards [hU2] with z hz
        have hz2 : ec.symm z ∈ e.source := hz.2
        show ec (e.symm (e (ec.symm z))) = z
        rw [e.left_inv hz2, ec.right_inv hz.1]
      have hL1 : Linv.comp L = ContinuousLinearMap.id ℂ _ := by
        have hc : (ec ∘ e.symm) (e p) = ec p := by simp [e.left_inv hp]
        have h1 := fderiv_comp (e p) (by rwa [hc] : DifferentiableAt ℂ (e ∘ ec.symm) ((ec ∘ e.symm) (e p))) hφ1
        rw [hc] at h1
        rw [← h1, hcomp1.fderiv_eq, fderiv_id]
      have hL2 : L.comp Linv = ContinuousLinearMap.id ℂ _ := by
        have hc : (e ∘ ec.symm) (ec p) = e p := by simp [ec.left_inv hpc]
        have h1 := fderiv_comp (ec p) (by rwa [hc] : DifferentiableAt ℂ (ec ∘ e.symm) ((e ∘ ec.symm) (ec p))) hφ2
        rw [hc] at h1
        rw [← h1, hcomp2.fderiv_eq, fderiv_id]
      have hbij : Function.Bijective L :=
        ⟨Function.LeftInverse.injective (fun v => by
          have := congr_arg (fun f => f v) hL1; simpa using this),
         Function.RightInverse.surjective (fun v => by
          have := congr_arg (fun f => f v) hL2; simpa using this)⟩
      have hres : fderiv ℝ (ec ∘ e.symm) (e p) = L.restrictScalars ℝ :=
        (hφ1.hasFDerivAt.restrictScalars ℝ).fderiv
      have hres_app : ∀ w : Fin (n + r) → ℂ, fderiv ℝ (ec ∘ e.symm) (e p) w = L w := fun w => by
        rw [hres]; rfl
      refine ⟨L, hbij, ?_, ?_⟩
      · intro v
        simp only [a, localRep, e.left_inv hp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 2; funext j; fin_cases j
        · exact hres_app v
        · change fderiv ℝ (ec ∘ e.symm) (e p) (Complex.I • v) = Complex.I • L v
          rw [hres_app, L.map_smul]
      · intro v
        simp only [b, localRep, e.left_inv hp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 2; funext j; fin_cases j
        · exact hres_app v
        · change fderiv ℝ (ec ∘ e.symm) (e p) (Complex.I • v) = Complex.I • L v
          rw [hres_app, L.map_smul]
    have hb_nonneg : ∀ z ∈ e.target, ∀ v : Fin (n + r) → ℂ, 0 ≤ b z v := by
      intro z hz v
      have hp : e.symm z ∈ e.source := e.map_target hz
      obtain ⟨L, _, _, hbL⟩ := hrel_chart (e.symm z) hp
      rw [e.right_inv hz] at hbL
      rw [hbL v]
      exact pullbackForm_nonneg π hωM_pos (e.symm z) (L v)
    have hat_z₀ : ∀ v : Fin (n + r) → ℂ, v ≠ 0 → 0 < a z₀ v ∨ 0 < b z₀ v := by
      intro v hv
      obtain ⟨L, hLbij, haL, hbL⟩ := hrel_chart p₀ hp₀_src
      rw [haL v, hbL v]
      have hLv : L v ≠ 0 := fun h0 => hv (hLbij.1 (by simpa using h0))
      by_cases hdp : fderiv ℝ (chartAt (Fin n → ℂ) (π.proj p₀) ∘ π.proj ∘
          (chartAt (Fin (n + r) → ℂ) p₀).symm) (chartAt (Fin (n + r) → ℂ) p₀ p₀) (L v) = 0
      · exact Or.inl (thetaForm_pos_of_dproj_eq_zero D p₀ (L v) hLv hdp)
      · exact Or.inr (pullbackForm_pos_of_dproj_ne_zero π hωM_pos p₀ (L v) hdp)
    have ha_cont : ContinuousOn (fun q : (Fin (n + r) → ℂ) × (Fin (n + r) → ℂ) => a q.1 q.2)
        (e.target ×ˢ Set.univ) := smoothForm_localRep_diag_continuousOn Θ e he
    have hb_cont : ContinuousOn (fun q : (Fin (n + r) → ℂ) × (Fin (n + r) → ℂ) => b q.1 q.2)
        (e.target ×ˢ Set.univ) := smoothForm_localRep_diag_continuousOn Ω e he
    obtain ⟨U_coord, C, hU_open, hz₀_U, _, hC1, hpos_sphere⟩ :=
      exists_local_C_on_sphere e.open_target hz₀_tgt a b ha_cont hb_cont hb_nonneg hat_z₀
    set U_P : Set P := e.source ∩ e ⁻¹' U_coord
    have hUP_open : IsOpen U_P :=
      ContinuousOn.isOpen_inter_preimage e.continuousOn_toFun e.open_source hU_open
    have hp₀_UP : p₀ ∈ U_P := ⟨hp₀_src, hz₀_U⟩
    refine ⟨U_P, C, hUP_open, hp₀_UP, hC1, ?_⟩
    intro p hp u hu
    obtain ⟨L, hLbij, haL, hbL⟩ := hrel_chart p hp.1
    obtain ⟨v, hvL⟩ := hLbij.2 u
    have hv_ne : v ≠ 0 := fun h0 => hu (by rw [← hvL, h0, _root_.map_zero])
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    set w : Fin (n + r) → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hwS : w ∈ Metric.sphere (0 : Fin (n + r) → ℂ) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, w, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    have hpos_C : 0 < a (e p) w + C * b (e p) w := hpos_sphere (e p) hp.2 w hwS
    have hscale_a : a (e p) v = ‖v‖ ^ 2 * a (e p) w := by
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnv.ne']
      conv_lhs => rw [hv_eq]
      have hsm : ![‖v‖ • w, Complex.I • (‖v‖ • w)] =
          Function.update (![w, Complex.I • (‖v‖ • w)]) 0 (‖v‖ • w) := by
        ext j; fin_cases j <;> simp
      have hsm2 : ![w, Complex.I • (‖v‖ • w)] =
          Function.update (![w, Complex.I • w]) 1 (‖v‖ • (Complex.I • w)) := by
        funext j; fin_cases j
        · simp
        · change Complex.I • (‖v‖ • w) = ‖v‖ • (Complex.I • w)
          rw [smul_comm]
      have h1 : localRep Θ.toFun e (e p) ![‖v‖ • w, Complex.I • (‖v‖ • w)] =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * localRep Θ.toFun e (e p) ![w, Complex.I • w] := by
        rw [hsm, ContinuousAlternatingMap.map_update_smul]
        have hu0 : Function.update ![w, Complex.I • (‖v‖ • w)] 0 w = ![w, Complex.I • (‖v‖ • w)] := by
          ext j; fin_cases j <;> simp
        rw [hu0, hsm2, ContinuousAlternatingMap.map_update_smul]
        have hu1 : Function.update ![w, Complex.I • w] 1 (Complex.I • w) = ![w, Complex.I • w] := by
          ext j; fin_cases j <;> simp
        rw [hu1, smul_smul, Complex.real_smul, sq]
      simp only [a, h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hscale_b : b (e p) v = ‖v‖ ^ 2 * b (e p) w := by
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnv.ne']
      conv_lhs => rw [hv_eq]
      have hsm : ![‖v‖ • w, Complex.I • (‖v‖ • w)] =
          Function.update (![w, Complex.I • (‖v‖ • w)]) 0 (‖v‖ • w) := by
        ext j; fin_cases j <;> simp
      have hsm2 : ![w, Complex.I • (‖v‖ • w)] =
          Function.update (![w, Complex.I • w]) 1 (‖v‖ • (Complex.I • w)) := by
        funext j; fin_cases j
        · simp
        · change Complex.I • (‖v‖ • w) = ‖v‖ • (Complex.I • w)
          rw [smul_comm]
      have h1 : localRep Ω.toFun e (e p) ![‖v‖ • w, Complex.I • (‖v‖ • w)] =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * localRep Ω.toFun e (e p) ![w, Complex.I • w] := by
        rw [hsm, ContinuousAlternatingMap.map_update_smul]
        have hu0 : Function.update ![w, Complex.I • (‖v‖ • w)] 0 w = ![w, Complex.I • (‖v‖ • w)] := by
          ext j; fin_cases j <;> simp
        rw [hu0, hsm2, ContinuousAlternatingMap.map_update_smul]
        have hu1 : Function.update ![w, Complex.I • w] 1 (Complex.I • w) = ![w, Complex.I • w] := by
          ext j; fin_cases j <;> simp
        rw [hu1, smul_smul, Complex.real_smul, sq]
      simp only [b, h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hvL, ← haL v, ← hbL v, hscale_a, hscale_b]
    have hfac : ‖v‖ ^ 2 * a (e p) w + C * (‖v‖ ^ 2 * b (e p) w) =
        ‖v‖ ^ 2 * (a (e p) w + C * b (e p) w) := by ring
    rw [hfac]
    exact mul_pos (pow_pos hnv 2) hpos_C
  -- Global compactness on P: finitely many U_p cover P
  choose U C hUopen hpU hC1 hUpos using hloc_C
  obtain ⟨tP, htP⟩ := (isCompact_univ : IsCompact (Set.univ : Set P)).elim_finite_subcover U hUopen
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hpU p⟩)
  let C_glob : ℝ := 1 + ∑ p ∈ tP, C p
  have hC_le : ∀ p ∈ tP, C p ≤ C_glob := fun p hp => by
    have hle : C p ≤ ∑ q ∈ tP, C q :=
      Finset.single_le_sum (fun q _ => le_trans zero_le_one (hC1 q)) hp
    linarith
  refine ⟨Θ + (C_glob : ℂ) • Ω, ?_, ?_, ?_, ?_⟩
  · intro p u v
    change ((Θ.toFun p ![u, v] + (C_glob : ℂ) * Ω.toFun p ![u, v])).im = 0
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      thetaForm_real D p u v, pullbackForm_real π hωM_real p u v]
    ring
  · intro p u v
    change Θ.toFun p ![Complex.I • u, Complex.I • v] +
        (C_glob : ℂ) • Ω.toFun p ![Complex.I • u, Complex.I • v] =
      Θ.toFun p ![u, v] + (C_glob : ℂ) • Ω.toFun p ![u, v]
    rw [thetaForm_J_invariant D p u v, pullbackForm_J_invariant π hωM_J p u v]
  · intro p u hu
    have hp_cov := htP (mem_univ p)
    simp only [mem_iUnion] at hp_cov
    rcases hp_cov with ⟨q, hqt, hpUq⟩
    have hpos_q := hUpos q p hpUq u hu
    have hnn : 0 ≤ (Ω.toFun p ![u, Complex.I • u]).re := pullbackForm_nonneg π hωM_pos p u
    have hle : C q * (Ω.toFun p ![u, Complex.I • u]).re ≤ C_glob * (Ω.toFun p ![u, Complex.I • u]).re :=
      mul_le_mul_of_nonneg_right (hC_le q hqt) hnn
    change 0 < (Θ.toFun p ![u, Complex.I • u] + (C_glob : ℂ) * Ω.toFun p ![u, Complex.I • u]).re
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  · rw [map_add, map_smul, thetaForm_closed D, pullbackForm_closed π hωM_closed, smul_zero, add_zero]

end

end OMA.S_mo_426177.Proof

theorem OMA.solution : type_of% @OMA.S_mo_426177.main :=
  @OMA.S_mo_426177.Proof.main_proof
