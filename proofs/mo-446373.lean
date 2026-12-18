import OMAStatements.S_mo_446373

open Set Filter MeasureTheory Matrix Module
open Bundle (TotalSpace Trivialization Trivial)
open scoped Manifold ContDiff Topology NNReal ENNReal Matrix

namespace OMA.S_mo_446373

section Geometry
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev V (x : M) := TangentSpace (I n) x
abbrev End (x : M) := V (n := n) x →L[ℝ] V (n := n) x

noncomputable def basisAt (a x : M)
    (hx : x ∈ (extChartAt (I n) a).source) : Basis (Fin n) ℝ (V (n := n) x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    ((trivializationAt (Coord n) (V (n := n) : M → Type _) a).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx)).symm.toLinearEquiv

lemma basisAt_apply (a x : M) (hx : x ∈ (extChartAt (I n) a).source) (i : Fin n) :
    basisAt a x hx i = chartFrame a x (EuclideanSpace.single i 1) := by
  unfold basisAt
  rw [Basis.map_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact congrFun (Trivialization.symm_continuousLinearEquivAt_eq _ _) _

noncomputable abbrev toBilin {x : M} (b : TangentForm (n := n) x) : LinearMap.BilinForm ℝ (V (n := n) x) :=
  LinearMap.mk₂ ℝ (fun v w => b v w)
    (fun v w z => congrArg (fun q : V (n := n) x →L[ℝ] ℝ => q z) (b.map_add v w))
    (fun c v w => congrArg (fun q : V (n := n) x →L[ℝ] ℝ => q w) (b.map_smul c v))
    (by intros; exact map_add ..) (by intros; exact map_smul ..)

lemma gram_eq (a x : M) (hx : x ∈ (extChartAt (I n) a).source)
    (b : TangentForm (n := n) x) :
    gram a x b = (toBilin b).toMatrix (basisAt a x hx) := by
  ext i j
  simp [gram, basisAt_apply]

lemma gram_pos (g : Metric (n := n) M) (a x : M) (hx : x ∈ (extChartAt (I n) a).source) :
    (gram a x (g.inner x)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun v hv => ?_)
  · ext i j
    simpa [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (g.symm x (chartFrame a x (EuclideanSpace.single j 1)) (chartFrame a x (EuclideanSpace.single i 1)))
  · rw [gram_eq a x hx, show star v = v by ext i; simp,
      LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    apply g.pos
    intro he
    exact hv ((basisAt a x hx).equivFun.symm.injective (he.trans (map_zero _).symm))

noncomputable abbrev mat {x : M} (e : Basis (Fin n) ℝ (V (n := n) x)) (A : End (n := n) x) : Sq n :=
  LinearMap.toMatrix e e A.toLinearMap

-- Raise one index of h with the original metric. The resulting action is intrinsic.
noncomputable def action (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) : End (n := n) x :=
  let e := basisAt x x (mem_extChartAt_source (I := I n) x)
  letI : T2Space (V (n := n) x) := (show T2Space (Coord n) from inferInstance)
  letI : FiniteDimensional ℝ (V (n := n) x) := e.finiteDimensional_of_finite
  (Matrix.toLin e e ((gram x x (g.inner x))⁻¹ * gram x x (h x))).toContinuousLinearMap

lemma action_matrix (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    mat (basisAt x x (mem_extChartAt_source (I := I n) x)) (action g h x) =
      (gram x x (g.inner x))⁻¹ * gram x x (h x) := by
  let e := basisAt x x (mem_extChartAt_source (I := I n) x)
  change LinearMap.toMatrix e e (Matrix.toLin e e _) = _
  exact LinearMap.toMatrix_toLin _ _ _

lemma gram_compRight {x : M} (a : M) (hx : x ∈ (extChartAt (I n) a).source)
    (g : TangentForm (n := n) x) (A : End (n := n) x) :
    (toBilin g |>.compRight A.toLinearMap).toMatrix (basisAt a x hx) =
      gram a x g * mat (basisAt a x hx) A := by
  rw [gram_eq a x hx]; exact LinearMap.BilinForm.toMatrix_compRight ..

lemma action_eq (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M)
    (v w : V (n := n) x) :
    g.inner x v (action g h x w) = h x v w := by
  let hx := mem_extChartAt_source (I := I n) x
  have hm := gram_compRight x hx (g.inner x) (action g h x)
  rw [action_matrix, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr
    (gram_pos g x x hx).det_pos.ne'), gram_eq x x hx] at hm
  exact congrArg (fun B : LinearMap.BilinForm ℝ (V (n := n) x) => B v w)
    ((LinearMap.BilinForm.toMatrix (basisAt x x hx)).injective hm)

lemma action_matrix_at (g : Metric (n := n) M) (h : Tensor (n := n) M) (a x : M)
    (hx : x ∈ (extChartAt (I n) a).source) :
    mat (basisAt a x hx) (action g h x) = (gram a x (g.inner x))⁻¹ * gram a x (h x) := by
  have hb : (toBilin (g.inner x)).compRight (action g h x).toLinearMap = toBilin (h x) := by
    ext v w
    exact action_eq g h x v w
  have hm := (gram_compRight a hx (g.inner x) (action g h x)).symm
  rw [hb, ← gram_eq a x hx] at hm
  rw [← hm, Matrix.nonsing_inv_mul_cancel_left _ _
    (isUnit_iff_ne_zero.mpr (gram_pos g a x hx).det_pos.ne')]

lemma trace_eq_trace_action (g : Metric (n := n) M) (h : Tensor (n := n) M) (a x : M)
    (hx : x ∈ (extChartAt (I n) a).source) :
    traceTensor g h x = ((gram a x (g.inner x))⁻¹ * gram a x (h x)).trace := by
  simp only [traceTensor, ← action_matrix_at g h x x (mem_extChartAt_source (I := I n) x),
    ← action_matrix_at g h a x hx, ← LinearMap.trace_eq_matrix_trace]

end Geometry
end OMA.S_mo_446373

namespace OMA.S_mo_446373

section MatrixCalculus
variable {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {n : ℕ} {p : X}

def SmoothEntriesAt (J : ModelWithCorners ℝ E H) (A : X → Sq n) (p : X) : Prop :=
  ∀ i j, ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) p

lemma SmoothEntriesAt.const (A : Sq n) : SmoothEntriesAt J (fun _ : X => A) p :=
  fun _ _ => contMDiffAt_const

lemma SmoothEntriesAt.add {A B : X → Sq n} (hA : SmoothEntriesAt J A p)
    (hB : SmoothEntriesAt J B p) : SmoothEntriesAt J (fun x => A x + B x) p :=
  fun i j => (hA i j).add (hB i j)

lemma SmoothEntriesAt.mul {A B : X → Sq n} (hA : SmoothEntriesAt J A p)
    (hB : SmoothEntriesAt J B p) : SmoothEntriesAt J (fun x => A x * B x) p := by
  intro i j
  simp only [Matrix.mul_apply]
  exact contMDiffAt_finsetSum fun k _ => (hA i k).mul (hB k j)

lemma SmoothEntriesAt.smul {A : X → Sq n} {f : X → ℝ} (hA : SmoothEntriesAt J A p)
    (hf : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ f p) : SmoothEntriesAt J (fun x => f x • A x) p :=
  fun i j => hf.mul (hA i j)

lemma SmoothEntriesAt.transpose {A : X → Sq n} (hA : SmoothEntriesAt J A p) :
    SmoothEntriesAt J (fun x => (A x)ᵀ) p := fun i j => hA j i

lemma SmoothEntriesAt.trace {A : X → Sq n} (hA : SmoothEntriesAt J A p) :
    ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun x => (A x).trace) p := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact contMDiffAt_finsetSum fun i _ => hA i i

lemma SmoothEntriesAt.det {A : X → Sq n} (hA : SmoothEntriesAt J A p) :
    ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun x => (A x).det) p := by
  classical
  simp only [Matrix.det_apply']
  exact contMDiffAt_finsetSum fun σ _ =>
    contMDiffAt_const.mul (contMDiffAt_finsetProd fun i _ => hA (σ i) i)

lemma SmoothEntriesAt.inv {A : X → Sq n} (hA : SmoothEntriesAt J A p) (hNz : (A p).det ≠ 0) :
    SmoothEntriesAt J (fun x => (A x)⁻¹) p := by
  intro i j
  have hC : SmoothEntriesAt J (fun x => (A x).updateRow j (Pi.single i 1)) p := by
    intro k l
    by_cases hk : k = j
    · subst k
      simpa only [Matrix.updateRow_self] using
        (contMDiffAt_const (c := (Pi.single i (1 : ℝ) : Fin n → ℝ) l) (x := p) (I := J) (I' := 𝓘(ℝ, ℝ)) (n := ∞))
    · simpa only [Matrix.updateRow_ne hk] using hA k l
  have hInv : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun x => ((A x).det)⁻¹) p :=
    hA.det.inv₀ hNz
  have hEq : ∀ x : X, (A x)⁻¹ i j = ((A x).det)⁻¹ * ((A x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Matrix.adjugate_apply]
  exact (hInv.mul hC.det).congr_of_eventuallyEq (Eventually.of_forall hEq)

end MatrixCalculus

section LocalSmoothness
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

noncomputable abbrev tensorTriv (a : M) := trivializationAt (Form n) (TangentForm (n := n) : M → Type _) a

noncomputable def tensorCoord (a : M) {x : M} (b : TangentForm (n := n) x) : Form n :=
  (tensorTriv a (TotalSpace.mk' (Form n) x b)).2

lemma inTensorBase (a x : M) (hx : x ∈ (extChartAt (I n) a).source) :
    x ∈ (tensorTriv (n := n) a).baseSet := by
  simp only [tensorTriv, hom_trivializationAt, Bundle.Trivialization.baseSet_continuousLinearMap,
    Trivial.fiberBundle_trivializationAt', TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I n)]
  exact ⟨hx, hx, Set.mem_univ _⟩

lemma tensorCoord_apply {a x : M} (hx : x ∈ (extChartAt (I n) a).source)
    (b : TangentForm (n := n) x) (v w : Coord n) :
    tensorCoord a b v w = b (chartFrame a x v) (chartFrame a x w) := by
  have ht : x ∈ (trivializationAt (Coord n) (V (n := n) : M → Type _) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  unfold tensorCoord tensorTriv
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates (Coord n) (V (n := n)) (Coord n →L[ℝ] ℝ)
    (fun y : M => V (n := n) y →L[ℝ] ℝ) a x a x b v w = _
  rw [inCoordinates_apply_eq₂ ht ht (Set.mem_univ _)]
  simp [chartFrame, Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization, Trivialization.symmL_apply _ ht]

lemma smoothGramAt (b : Tensor (n := n) M) (hb : SmoothTensor b) (a x : M)
    (hx : x ∈ (extChartAt (I n) a).source) :
    SmoothEntriesAt (I n) (fun y => gram a y (b y)) x := by
  let : ∀ y : M, ContinuousAdd (V (n := n) y →L[ℝ] ℝ) :=
    fun _ => (show ContinuousAdd (Coord n →L[ℝ] ℝ) from inferInstance)
  have hC : ContMDiffAt (I n) 𝓘(ℝ, Form n) ∞ (fun y => tensorCoord a (b y)) x := by
    change ContMDiffAt _ _ _ (fun y => (tensorTriv a ⟨y, b y⟩).2) x
    exact ((tensorTriv a).contMDiffAt_section_iff (inTensorBase a x hx)).mp (hb x)
  intro i j
  refine ((hC.clm_apply (contMDiffAt_const (c := EuclideanSpace.single i 1))).clm_apply
    (contMDiffAt_const (c := EuclideanSpace.single j 1))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := I n) a).mem_nhds hx] with y hy
  exact (tensorCoord_apply hy (b y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).symm

noncomputable def fromMatrix (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Form n := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let F : (Fin n → Fin n → ℝ) →ₗ[ℝ] Form n := {
    toFun := fun A => ((Matrix.of A).toBilin e).toContinuousBilinearMap
    map_add' := by
      intro A B
      change ((Matrix.of A + Matrix.of B).toBilin e).toContinuousBilinearMap = _
      ext v w
      change (Matrix.toBilin e (Matrix.of A + Matrix.of B)) v w =
        (Matrix.toBilin e (Matrix.of A)) v w + (Matrix.toBilin e (Matrix.of B)) v w
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
    map_smul' := by
      intro c A
      change ((c • Matrix.of A).toBilin e).toContinuousBilinearMap = _
      ext v w
      change (Matrix.toBilin e (c • Matrix.of A)) v w = c * (Matrix.toBilin e (Matrix.of A)) v w
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] }
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin n → Fin n → ℝ) (F' := Form n)) F

lemma fromMatrix_gram {a x : M} (hx : x ∈ (extChartAt (I n) a).source)
    (b : TangentForm (n := n) x) : fromMatrix n (gram a x b) = tensorCoord a b := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B : LinearMap.BilinForm ℝ (Coord n) := LinearMap.mk₂ ℝ
    (fun v w => b (chartFrame a x v) (chartFrame a x w))
    (fun v w z => by
      rw [(chartFrame a x).map_add]
      exact congrArg (fun q : V (n := n) x →L[ℝ] ℝ => q (chartFrame a x z)) (b.map_add _ _))
    (fun c v w => by
      rw [(chartFrame a x).map_smul]
      exact congrArg (fun q : V (n := n) x →L[ℝ] ℝ => q (chartFrame a x w)) (b.map_smul _ _))
    (fun v w z => by rw [(chartFrame a x).map_add, (b _).map_add])
    (fun c v w => by rw [(chartFrame a x).map_smul, (b _).map_smul])
  have he : B.toMatrix e = gram a x b := by
    ext i j
    simp [B, e, gram, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext v w
  rw [← he, tensorCoord_apply hx]
  change (Matrix.toBilin e (B.toMatrix e)) v w = B v w
  rw [Matrix.toBilin_toMatrix]

end LocalSmoothness
end OMA.S_mo_446373

namespace OMA.S_mo_446373

section Variation
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

-- Pull back g by an affine family of fiber endomorphisms.
noncomputable def step (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M) : End (n := n) x :=
  ContinuousLinearMap.id ℝ (V (n := n) x) + (t / 2) • action g h x

noncomputable def stepDet (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M) : ℝ :=
  (step g h t x).toLinearMap.det

noncomputable def targetDensity (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M) : ℝ :=
  1 + t / 2 * traceTensor g h x

-- Set the volume density relative to g to the prescribed affine function of time.
noncomputable def conformalFactor (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M) : ℝ :=
  (targetDensity g h t x / stepDet g h t x) ^ (2 / (n : ℝ))

noncomputable def variation (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) : Tensor (n := n) M :=
  fun x =>
    letI : T2Space (V (n := n) x) := (show T2Space (Coord n) from inferInstance)
    letI : FiniteDimensional ℝ (V (n := n) x) :=
      (basisAt x x (mem_extChartAt_source (I := I n) x)).finiteDimensional_of_finite
    (conformalFactor g h t x • (toBilin (g.inner x)).comp
      (step g h t x).toLinearMap (step g h t x).toLinearMap).toContinuousBilinearMap

lemma step_apply (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) {x : M} (v : V (n := n) x) :
    step g h t x v = v + (t / 2) • action g h x v := rfl

lemma variation_apply (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) {x : M} (v w : V (n := n) x) :
    variation g h t x v w = conformalFactor g h t x * g.inner x (step g h t x v) (step g h t x w) := rfl

lemma step_matrix (g : Metric (n := n) M) (h : Tensor (n := n) M) (a x : M) (t : ℝ)
    (hx : x ∈ (extChartAt (I n) a).source) :
    mat (basisAt a x hx) (step g h t x) = 1 + (t / 2) • ((gram a x (g.inner x))⁻¹ * gram a x (h x)) := by
  change LinearMap.toMatrix (basisAt a x hx) (basisAt a x hx)
    (LinearMap.id + (t / 2) • (action g h x).toLinearMap) = _
  rw [map_add, map_smul, LinearMap.toMatrix_id, ← action_matrix_at g h a x hx]

lemma stepDet_eq (g : Metric (n := n) M) (h : Tensor (n := n) M) (a x : M) (t : ℝ)
    (hx : x ∈ (extChartAt (I n) a).source) :
    stepDet g h t x = (1 + (t / 2) • ((gram a x (g.inner x))⁻¹ * gram a x (h x))).det := by
  rw [← step_matrix g h a x t hx, LinearMap.det_toMatrix]; rfl

lemma variation_matrix (g : Metric (n := n) M) (h : Tensor (n := n) M) (a x : M) (t : ℝ)
    (hx : x ∈ (extChartAt (I n) a).source) :
    gram a x (variation g h t x) = conformalFactor g h t x •
      ((mat (basisAt a x hx) (step g h t x))ᵀ * gram a x (g.inner x) * mat (basisAt a x hx) (step g h t x)) := by
  have hB : toBilin (variation g h t x) = conformalFactor g h t x •
      (toBilin (g.inner x)).comp (step g h t x).toLinearMap (step g h t x).toLinearMap := by
    ext v w
    rfl
  let e := basisAt a x hx
  rw [gram_eq a x hx (variation g h t x), hB, (LinearMap.BilinForm.toMatrix e).map_smul]
  rw [LinearMap.BilinForm.toMatrix_comp e e, ← gram_eq a x hx]

lemma variation_density (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M)
    (hd : 0 < stepDet g h t x) (hr : 0 < targetDensity g h t x) :
    density g (variation g h t) x = targetDensity g h t x := by
  let hx := mem_extChartAt_source (I := I n) x
  have hg := (gram_pos g x x hx).det_pos
  have hp : (mat (basisAt x x hx) (step g h t x)).det = stepDet g h t x :=
    LinearMap.det_toMatrix _ _
  rw [density, variation_matrix g h x x t hx, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hp, Fintype.card_fin]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hdv : 0 < targetDensity g h t x / stepDet g h t x := div_pos hr hd
  have hscale : conformalFactor g h t x ^ n = (targetDensity g h t x / stepDet g h t x) ^ 2 := by
    rw [conformalFactor, ← Real.rpow_mul_natCast hdv.le]
    rw [show 2 / (n : ℝ) * (n : ℝ) = 2 by field_simp, Real.rpow_two]
  rw [hscale]
  have hSq : (targetDensity g h t x / stepDet g h t x) ^ 2 *
      (stepDet g h t x * (gram x x (g.inner x)).det * stepDet g h t x) /
        (gram x x (g.inner x)).det = (targetDensity g h t x) ^ 2 := by
    field_simp
  rw [hSq, Real.sqrt_sq hr.le]

lemma factor_pos (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M)
    (hd : 0 < stepDet g h t x) (hr : 0 < targetDensity g h t x) :
    0 < conformalFactor g h t x := Real.rpow_pos_of_pos (div_pos hr hd) _

lemma step_zero (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    step g h 0 x = ContinuousLinearMap.id ℝ (V (n := n) x) := by simp [step]

lemma stepDet_zero (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    stepDet g h 0 x = 1 := by simp [stepDet, step_zero]

lemma targetDensity_zero (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    targetDensity g h 0 x = 1 := by simp [targetDensity]

lemma factor_zero (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    conformalFactor g h 0 x = 1 := by simp [conformalFactor, targetDensity_zero, stepDet_zero]

lemma variation_zero (g : Metric (n := n) M) (h : Tensor (n := n) M) : variation g h 0 = g.inner := by
  funext x
  ext v w
  simp [variation_apply, step_zero, factor_zero]

lemma stepDet_derivative (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    HasDerivAt (fun t => stepDet g h t x) (traceTensor g h x / 2) 0 := by
  let A := (gram x x (g.inner x))⁻¹ * gram x x (h x)
  let p := (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det
  have hp : HasDerivAt (fun t => p.eval t) A.trace 0 := by
    rw [← Matrix.derivative_det_one_add_X_smul A]
    exact p.hasDerivAt 0
  have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have H := (show HasDerivAt (fun t => p.eval t) A.trace ((0 : ℝ) / 2) from by simpa using hp).comp 0 ht
  have hEq : (fun t => stepDet g h t x) = (fun t => p.eval t) ∘ (fun t => t / 2) := by
    funext t
    rw [stepDet_eq g h x x t (mem_extChartAt_source (I := I n) x)]
    let ev := Polynomial.evalRingHom (t / 2)
    change (1 + (t / 2) • A).det = ev p
    rw [show p = (1 + Polynomial.X • A.map Polynomial.C).det from rfl, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    have hOne : ev ((1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j) = (1 : Sq n) i j :=
      congrArg (fun D : Sq n => D i j) (Matrix.map_one ev ev.map_zero ev.map_one)
    have hX : ev Polynomial.X = t / 2 := Polynomial.eval_X
    have hC : ev (Polynomial.C (A i j)) = A i j := Polynomial.eval_C
    change (1 + (t / 2) • A) i j = ev ((1 + Polynomial.X • A.map Polynomial.C : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul]
    rw [hOne, hX, hC]
  rw [hEq, show traceTensor g h x / 2 = A.trace * (1 / 2) by change A.trace / 2 = _; ring]
  exact H

lemma targetDensity_derivative (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    HasDerivAt (fun t => targetDensity g h t x) (traceTensor g h x / 2) 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (traceTensor g h x)).const_add 1 using 1 <;>
    first | rfl | ring

lemma factor_derivative (g : Metric (n := n) M) (h : Tensor (n := n) M) (x : M) :
    HasDerivAt (fun t => conformalFactor g h t x) 0 0 := by
  have he := (targetDensity_derivative g h x).div (stepDet_derivative g h x) (by simp [stepDet_zero])
  have hq := he.rpow_const (p := (2 / (n : ℝ))) (Or.inl (by simp [stepDet_zero, targetDensity_zero]))
  simpa [conformalFactor, stepDet_zero, targetDensity_zero] using hq

lemma variation_derivative (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SymmetricTensor h)
    (x : M) (v w : V (n := n) x) :
    HasDerivAt (fun t => variation g h t x v w) (h x v w) 0 := by
  let av := action g h x v
  let aw := action g h x w
  have hleft : g.inner x av w = h x v w := by
    rw [g.symm, show av = action g h x v from rfl, action_eq, hs x w v]
  have hright : g.inner x v aw = h x v w := action_eq g h x v w
  have hraw : ∀ t : ℝ, g.inner x (step g h t x v) (step g h t x w) =
      g.inner x v w + t * h x v w + (t / 2) ^ 2 * g.inner x av aw := by
    intro t
    change (toBilin (g.inner x)) (v + (t / 2) • av) (w + (t / 2) • aw) = _
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    change g.inner x v w + t / 2 * g.inner x av w +
      t / 2 * (g.inner x v aw + t / 2 * g.inner x av aw) = _
    rw [hleft, hright]
    ring
  have ht1 := (hasDerivAt_id (0 : ℝ)).mul_const (h x v w)
  have ht2 := ((((hasDerivAt_id (0 : ℝ)).div_const 2).pow 2).mul_const (g.inner x av aw))
  have H := (factor_derivative g h x).mul ((ht1.const_add (g.inner x v w)).add ht2)
  simp only [id_eq, one_mul, zero_div, show 2 - 1 = (1 : ℕ) by decide, pow_one, mul_zero,
    zero_mul, add_zero, factor_zero, zero_add] at H
  apply H.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change variation g h t x v w = conformalFactor g h t x * _
    rw [variation_apply, hraw]
    rfl

end Variation
end OMA.S_mo_446373

namespace OMA.S_mo_446373

section JointSmoothness
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

noncomputable abbrev timeModel (n : ℕ) [NeZero n] := 𝓘(ℝ, ℝ).prod (I n)

noncomputable def raisedMatrix (g : Metric (n := n) M) (h : Tensor (n := n) M) (a x : M) : Sq n :=
  (gram a x (g.inner x))⁻¹ * gram a x (h x)

lemma raisedSmooth (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h)
    (a x : M) (hx : x ∈ (extChartAt (I n) a).source) :
    SmoothEntriesAt (I n) (raisedMatrix g h a) x :=
  ((smoothGramAt g.inner g.contMDiff a x hx).inv (gram_pos g a x hx).det_pos.ne').mul
    (smoothGramAt h hs a x hx)

lemma traceSmooth (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h) :
    ContMDiff (I n) 𝓘(ℝ, ℝ) ∞ (traceTensor g h) := by
  intro x
  have hx := mem_extChartAt_source (I := I n) x
  apply ((raisedSmooth g h hs x x hx).trace).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := I n) x).mem_nhds hx] with y hy
  exact trace_eq_trace_action g h x y hy

noncomputable def stepChart (g : Metric (n := n) M) (h : Tensor (n := n) M) (a : M) (p : ℝ × M) : Sq n :=
  1 + (p.1 / 2) • raisedMatrix g h a p.2

lemma stepChart_smooth (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h)
    (a : M) (p : ℝ × M) (hp : p.2 ∈ (extChartAt (I n) a).source) :
    SmoothEntriesAt (timeModel n) (stepChart g h a) p := by
  have hm : SmoothEntriesAt (timeModel n) (fun q : ℝ × M => raisedMatrix g h a q.2) p :=
    fun i j => (raisedSmooth g h hs a p.2 hp i j).comp p contMDiffAt_snd
  exact (SmoothEntriesAt.const 1).add (hm.smul (contMDiffAt_fst.div_const 2))

omit [IsManifold (I n) ∞ M] in
lemma locally_in_chart (a : M) (p : ℝ × M) (hp : p.2 ∈ (extChartAt (I n) a).source) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ (extChartAt (I n) a).source :=
  continuous_snd.continuousAt ((isOpen_extChartAt_source (I := I n) a).mem_nhds hp)

lemma stepDet_smooth (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h) :
    ContMDiff (timeModel n) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => stepDet g h p.1 p.2) := by
  intro p
  have hp := mem_extChartAt_source (I := I n) p.2
  apply ((stepChart_smooth g h hs p.2 p hp).det).congr_of_eventuallyEq
  filter_upwards [locally_in_chart p.2 p hp] with q hq
  exact stepDet_eq g h p.2 q.2 q.1 hq

lemma targetDensity_smooth (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h) :
    ContMDiff (timeModel n) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => targetDensity g h p.1 p.2) := by
  intro p
  exact contMDiffAt_const.add ((contMDiffAt_fst.div_const 2).mul
    (((traceSmooth g h hs) p.2).comp p contMDiffAt_snd))

-- Use a single tangent trivialization near the base point to verify joint smoothness.
lemma variation_joint (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h)
    (u : Set ℝ) (hpos : ∀ t ∈ u, ∀ x : M, 0 < stepDet g h t x ∧ 0 < targetDensity g h t x) :
    SmoothFamily u (variation g h) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  let a := p.2
  have ha : a ∈ (extChartAt (I n) a).source := mem_extChartAt_source (I := I n) a
  have hpos' := hpos p.1 hp.1 p.2
  have hquot : ContMDiffAt (timeModel n) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => targetDensity g h q.1 q.2 / stepDet g h q.1 q.2) p :=
    ((targetDensity_smooth g h hs) p).div₀ ((stepDet_smooth g h hs) p) hpos'.1.ne'
  have hRpow : ContDiffAt ℝ ∞ (fun r : ℝ => r ^ (2 / (n : ℝ)))
      (targetDensity g h p.1 p.2 / stepDet g h p.1 p.2) :=
    Real.contDiffAt_rpow_const_of_ne (div_pos hpos'.2 hpos'.1).ne'
  have hfactor : ContMDiffAt (timeModel n) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => conformalFactor g h q.1 q.2) p := by
    exact hRpow.comp_contMDiffAt
      (f := fun q : ℝ × M => targetDensity g h q.1 q.2 / stepDet g h q.1 q.2) (x := p) hquot
  have hg : SmoothEntriesAt (timeModel n) (fun q : ℝ × M => gram a q.2 (g.inner q.2)) p :=
    fun i j => (smoothGramAt g.inner g.contMDiff a a ha i j).comp p contMDiffAt_snd
  have hstep := stepChart_smooth g h hs a p ha
  let K : ℝ × M → Sq n := fun q => conformalFactor g h q.1 q.2 •
    ((stepChart g h a q)ᵀ * gram a q.2 (g.inner q.2) * stepChart g h a q)
  have hK : SmoothEntriesAt (timeModel n) K p := ((hstep.transpose.mul hg).mul hstep).smul hfactor
  have hKC : ContMDiffAt (timeModel n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun q : ℝ × M => fun i j => K q i j) p :=
    contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mpr fun j => hK i j
  have hFrom := ContinuousLinearMap.contMDiffAt (𝕜 := ℝ) (E := Fin n → Fin n → ℝ)
    (F := Form n) (n := ∞) (x := fun i j => K p i j) (fromMatrix n)
  have hF := hFrom.comp p hKC
  change ContMDiffAt (timeModel n) 𝓘(ℝ, Form n) ∞
    (fun q : ℝ × M => tensorCoord a (variation g h q.1 q.2)) p
  apply hF.congr_of_eventuallyEq
  filter_upwards [locally_in_chart a p ha] with q hq
  rw [← fromMatrix_gram hq, variation_matrix g h a q.2 q.1 hq,
    step_matrix g h a q.2 q.1 hq]
  rfl

lemma local_uniform_ball {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : Set (ℝ × X)) (hS : IsOpen S) (h0 : ∀ x : X, (0, x) ∈ S) :
    ∃ ε > (0 : ℝ), Metric.ball 0 ε ×ˢ (Set.univ : Set X) ⊆ S := by
  have hnb : ∀ x ∈ (Set.univ : Set X), S ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 x := by
    intro x _
    rw [← nhds_prod_eq]
    exact hS.mem_nhds (h0 x)
  have hc : IsCompact (Set.univ : Set X) := isCompact_univ
  have ht := hc.mem_prod_nhdsSet_of_forall hnb
  rw [nhdsSet_univ] at ht
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨ε, hε, fun p hp => huv ⟨hsub hp.1, Filter.mem_top_iff_forall.mp hv p.2⟩⟩

lemma existence_interval [CompactSpace M] (g : Metric (n := n) M) (h : Tensor (n := n) M)
    (hs : SmoothTensor h) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Metric.ball 0 ε, ∀ x : M,
      0 < stepDet g h t x ∧ 0 < targetDensity g h t x := by
  let S : Set (ℝ × M) := {p | 0 < stepDet g h p.1 p.2} ∩ {p | 0 < targetDensity g h p.1 p.2}
  have hS₁ : IsOpen {p : ℝ × M | 0 < stepDet g h p.1 p.2} :=
    isOpen_lt continuous_const (stepDet_smooth g h hs).continuous
  have hS₂ : IsOpen {p : ℝ × M | 0 < targetDensity g h p.1 p.2} :=
    isOpen_lt continuous_const (targetDensity_smooth g h hs).continuous
  have h0 (x : M) : (0, x) ∈ S := by
    change 0 < stepDet g h 0 x ∧ 0 < targetDensity g h 0 x
    rw [stepDet_zero, targetDensity_zero]
    exact ⟨zero_lt_one, zero_lt_one⟩
  obtain ⟨ε, hε, hsub⟩ := local_uniform_ball S (hS₁.inter hS₂) h0
  exact ⟨ε, hε, fun t ht x => hsub (show (t, x) ∈ Metric.ball 0 ε ×ˢ Set.univ from
    ⟨ht, Set.mem_univ x⟩)⟩

end JointSmoothness
end OMA.S_mo_446373

namespace OMA.S_mo_446373

section Boundary
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

noncomputable def firstCoord (x : M) : V (n := n) x →ₗ[ℝ] ℝ where
  toFun v := (show Coord n from v) 0
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma metric_nondegenerate (g : Metric (n := n) M) (x : M) : (toBilin (g.inner x)).Nondegenerate := by
  constructor <;> intro v hv <;> by_contra hv0 <;> exact (g.pos x v hv0).ne' (hv v)

lemma exists_normal (g : Metric (n := n) M) (x : M) :
    ∃ w : V (n := n) x, OutwardUnitNormal (g.inner x) w := by
  let : FiniteDimensional ℝ (V (n := n) x) :=
    (basisAt x x (mem_extChartAt_source (I := I n) x)).finiteDimensional_of_finite
  let d := firstCoord (n := n) x
  let B := toBilin (g.inner x)
  let w := (B.toDual (metric_nondegenerate g x)).symm (-d)
  have hw (v : V (n := n) x) : B w v = -d v := LinearMap.BilinForm.apply_toDual_symm_apply (-d) v
  have hw0 : w ≠ 0 := by
    intro hz
    let e : V (n := n) x := EuclideanSpace.single 0 1
    have he : d e = 1 := by
      change (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 1
      simp [EuclideanSpace.single]
    have h := hw e
    rw [hz, LinearMap.BilinForm.zero_left, he] at h
    norm_num at h
  have hp : 0 < B w w := g.pos x w hw0
  have hs : 0 < Real.sqrt (B w w) := Real.sqrt_pos.2 hp
  have hc : 0 < (Real.sqrt (B w w))⁻¹ := inv_pos.mpr hs
  refine ⟨(Real.sqrt (B w w))⁻¹ • w, ?_, ?_, ?_⟩
  · change d ((Real.sqrt (B w w))⁻¹ • w) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (by linarith [hw w])
  · change B ((Real.sqrt (B w w))⁻¹ • w) ((Real.sqrt (B w w))⁻¹ • w) = 1
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    let r := Real.sqrt (B w w)
    change r⁻¹ * (r⁻¹ * B w w) = 1
    have hs2 : r ^ 2 = B w w := Real.sq_sqrt hp.le
    calc
      r⁻¹ * (r⁻¹ * B w w) = r⁻¹ * (r⁻¹ * r ^ 2) :=
        congrArg (fun a : ℝ => r⁻¹ * (r⁻¹ * a)) hs2.symm
      _ = 1 := by field_simp [show r ≠ 0 from hs.ne']
  · intro v hv
    change B ((Real.sqrt (B w w))⁻¹ • w) v = 0
    change d v = 0 at hv
    rw [LinearMap.BilinForm.smul_left, hw v, hv]
    simp

-- The annihilator of the tangent hyperplane is a line for every positive definite form.
lemma orthogonal_line {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (d : W →ₗ[ℝ] ℝ) (u w : W)
    (hpos : ∀ v : W, v ≠ 0 → 0 < B v v) (hu : d u ≠ 0)
    (huO : ∀ v : W, d v = 0 → B u v = 0) (hwO : ∀ v : W, d v = 0 → B w v = 0) :
    ∃ c : ℝ, w = c • u := by
  let c := d w / d u
  let z := w - c • u
  have hz : d z = 0 := by
    rw [show d z = d w - c * d u by simp [z]]
    dsimp [c]
    field_simp
    ring
  have hzB : B z z = 0 := by
    change B (w - c • u) z = 0
    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, hwO z hz, huO z hz]
    simp
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra H
  exact (hpos z H).ne' hzB

lemma variation_cross (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SymmetricTensor h)
    (x : M) (w : V (n := n) x) (hw : OutwardUnitNormal (g.inner x) w)
    (hh : ∀ v : V (n := n) x, firstCoord x v = 0 → h x w v = 0) (t : ℝ)
    (v : V (n := n) x) (hv : firstCoord x v = 0) : variation g h t x w v = 0 := by
  let B := toBilin (g.inner x)
  let d := firstCoord (n := n) x
  have hw0 : d w ≠ 0 := ne_of_lt hw.1
  have hwo : ∀ v : V (n := n) x, d v = 0 → B w v = 0 := hw.2.2
  have hAO (z : V (n := n) x) (hz : d z = 0) : B (action g h x w) z = 0 := by
    change g.inner x (action g h x w) z = 0
    rw [g.symm, action_eq, hs x z w]
    exact hh z hz
  obtain ⟨k, hk⟩ := orthogonal_line B d w (action g h x w) (g.pos x) hw0 hwo hAO
  have hStepW : step g h t x w = (1 + (t / 2) * k) • w := by
    rw [step_apply, hk, smul_smul, add_smul, one_smul]
  have hG : B w (step g h t x v) = 0 := by
    rw [step_apply, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hwo v hv]
    change 0 + (t / 2) * g.inner x w (action g h x v) = 0
    rw [action_eq, hh v hv, mul_zero, add_zero]
  rw [variation_apply, hStepW]
  change conformalFactor g h t x * B ((1 + (t / 2) * k) • w) (step g h t x v) = 0
  rw [LinearMap.BilinForm.smul_left, hG]
  simp

lemma variation_posDef (g : Metric (n := n) M) (h : Tensor (n := n) M) (t : ℝ) (x : M)
    (hp : 0 < stepDet g h t x ∧ 0 < targetDensity g h t x)
    (v : V (n := n) x) (hv : v ≠ 0) : 0 < variation g h t x v v := by
  let : FiniteDimensional ℝ (V (n := n) x) :=
    (basisAt x x (mem_extChartAt_source (I := I n) x)).finiteDimensional_of_finite
  have hi : Function.Injective (step g h t x) := by
    change Function.Injective (step g h t x).toLinearMap
    exact LinearMap.ker_eq_bot.mp (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hp.1.ne'))
  rw [variation_apply]
  exact mul_pos (factor_pos g h t x hp.1 hp.2) (g.pos x _ (by
    intro he
    exact hv (hi (he.trans (map_zero _).symm))))

-- At time t the unit normal is on the original line. Hold it fixed when differentiating.
lemma normal_derivative (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SymmetricTensor h)
    (u : Set ℝ)
    (hpos : ∀ t ∈ u, ∀ x : M, 0 < stepDet g h t x ∧ 0 < targetDensity g h t x)
    (x : M) (hh : ∀ w v : V (n := n) x,
      OutwardUnitNormal (g.inner x) w → firstCoord x v = 0 → h x w v = 0)
    (t : ℝ) (ht : t ∈ u) (w v : V (n := n) x)
    (hw : OutwardUnitNormal (variation g h t x) w) (hv : firstCoord x v = 0) :
    HasDerivAt (fun s => variation g h s x w v) 0 t := by
  obtain ⟨N, hN⟩ := exists_normal g x
  have hNcross (s : ℝ) (z : V (n := n) x) (hz : firstCoord x z = 0) : variation g h s x N z = 0 :=
    variation_cross g h hs x N hN (fun z hz => hh N z hN hz) s z hz
  let B := toBilin (variation g h t x)
  have hwO : ∀ z : V (n := n) x, firstCoord x z = 0 → B w z = 0 := hw.2.2
  obtain ⟨c, hc⟩ := orthogonal_line B (firstCoord x) N w
    (variation_posDef g h t x (hpos t ht x)) (ne_of_lt hN.1) (hNcross t) hwO
  have he : ∀ s : ℝ, variation g h s x w v = 0 := by
    intro s
    change (toBilin (variation g h s x)) w v = 0
    rw [hc, LinearMap.BilinForm.smul_left]
    change c * variation g h s x N v = 0
    rw [hNcross s v hv, mul_zero]
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall he)

end Boundary
end OMA.S_mo_446373

namespace OMA.S_mo_446373

section Assemble
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

lemma metric_exists (g : Metric (n := n) M) (h : Tensor (n := n) M) (u : Set ℝ)
    (hSmooth : SmoothFamily u (variation g h))
    (hpos : ∀ t ∈ u, ∀ x : M, 0 < stepDet g h t x ∧ 0 < targetDensity g h t x)
    (t : ℝ) (ht : t ∈ u) : ∃ k : Metric (n := n) M, k.inner = variation g h t := by
  refine ⟨{ inner := variation g h t
            symm := fun x v w => by rw [variation_apply, variation_apply, g.symm x (step g h t x v)]
            pos := fun x => variation_posDef g h t x (hpos t ht x)
            isVonNBounded := ?_
            contMDiff := ?_ }, rfl⟩
  · intro x
    let : T2Space (V (n := n) x) := (show T2Space (Coord n) from inferInstance)
    let : FiniteDimensional ℝ (V (n := n) x) :=
      (basisAt x x (mem_extChartAt_source (I := I n) x)).finiteDimensional_of_finite
    let B := toBilin (g.inner x)
    let E := (step g h t x).toContinuousLinearEquivOfDetNeZero (hpos t ht x).1.ne'
    let r := Real.sqrt (conformalFactor g h t x)
    have hr : 0 < r := Real.sqrt_pos.mpr (factor_pos g h t x (hpos t ht x).1 (hpos t ht x).2)
    have hr2 : r ^ 2 = conformalFactor g h t x := Real.sq_sqrt (factor_pos g h t x (hpos t ht x).1 (hpos t ht x).2).le
    let L : End (n := n) x := r⁻¹ • E.symm.toContinuousLinearMap
    refine ((g.isVonNBounded x).image L).subset ?_
    intro v hv
    refine ⟨r • E v, ?_, ?_⟩
    · change B (r • E v) (r • E v) < 1
      rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      change r * (r * g.inner x (step g h t x v) (step g h t x v)) < 1
      rw [← mul_assoc, ← pow_two, hr2, ← variation_apply]
      exact hv
    · change r⁻¹ • E.symm (r • E v) = v
      rw [E.symm.map_smul, E.symm_apply_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · have htSmooth : ContMDiff (I n) (timeModel n) ∞ (fun x : M => (t, x)) :=
      contMDiff_const.prodMk contMDiff_id
    exact hSmooth.comp_contMDiff htSmooth fun _ => ⟨ht, Set.mem_univ _⟩

lemma volume_constant [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : Metric (n := n) M) (h : Tensor (n := n) M) (hs : SmoothTensor h)
    (μ : Measure M) [IsFiniteMeasure μ] (hmean : (∫ x, traceTensor g h x ∂μ) = 0)
    (t : ℝ) (hp : ∀ x : M, 0 < stepDet g h t x ∧ 0 < targetDensity g h t x) :
    relativeVolume μ g (variation g h t) = relativeVolume μ g g.inner := by
  have hintegrable : Integrable (traceTensor g h) μ :=
    (traceSmooth g h hs).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : density g (variation g h t) = fun x => 1 + (t / 2) * traceTensor g h x :=
    funext fun x => variation_density g h t x (hp x).1 (hp x).2
  have hg : density g g.inner = fun _ => 1 := by
    funext x
    unfold density
    rw [div_self (gram_pos g x x (mem_extChartAt_source (I := I n) x)).det_pos.ne', Real.sqrt_one]
  rw [relativeVolume, relativeVolume, hd, hg, integral_add (integrable_const _)
    (hintegrable.const_mul _), integral_const_mul, hmean, mul_zero, add_zero]

end Assemble

end OMA.S_mo_446373

open OMA.S_mo_446373

theorem OMA.solution : type_of% @OMA.S_mo_446373.main := by
  intro n hn _ M _ _ _ _ _ _ _ g μ _ hμ h hs hsym hmean hboundary
  obtain ⟨ε, hε, hpos⟩ := existence_interval g h hs
  let u := Metric.ball (0 : ℝ) ε
  have hSmooth : SmoothFamily u (variation g h) := variation_joint g h hs u hpos
  refine ⟨u, variation g h, Metric.isOpen_ball, Metric.mem_ball_self hε, hSmooth,
    variation_zero g h, metric_exists g h u hSmooth hpos, ?_, ?_, ?_⟩
  · intro t ht
    exact volume_constant g h hs μ hmean t (hpos t ht)
  · exact variation_derivative g h hsym
  · intro t ht x hx w v hw hv
    exact normal_derivative g h hsym u hpos x (hboundary x hx) t ht w v hw hv
