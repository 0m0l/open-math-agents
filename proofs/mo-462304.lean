import OMAStatements.S_mo_462304

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace WickRotationCounterexample

open OMA.S_mo_462304

private abbrev Flat (K : Type) [NontriviallyNormedField K] [SecondCountableTopology K]
    [ConnectedSpace K] (k : ℕ∞ω) : Mfd K 4 k where
  X := E K 4

private def coord {K : Type} [NontriviallyNormedField K] (i : Fin 4) : E K 4 →L[K] K :=
  ContinuousLinearMap.proj i

private def timeForm {K : Type} [NontriviallyNormedField K] (x : E K 4) :
    E K 4 →L[K] K :=
  coord 0 + (x 0 * x 1) • coord 2 - (x 0 * x 2) • coord 1

private theorem timeForm_apply {K : Type} [NontriviallyNormedField K] (x v : E K 4) :
    timeForm x v = v 0 + x 0 * (x 1 * v 2 - x 2 * v 1) := by
  simp [timeForm, coord, smul_eq_mul]
  ring

private def rawMetric {K : Type} [NontriviallyNormedField K] (sgn : K) (x : E K 4) :
    E K 4 →L[K] E K 4 →L[K] K :=
  sgn • (timeForm x).smulRight (timeForm x) +
    (coord 1).smulRight (coord 1) +
    (coord 2).smulRight (coord 2) +
    (coord 3).smulRight (coord 3)

private theorem rawMetric_apply {K : Type} [NontriviallyNormedField K] (sgn : K)
    (x v w : E K 4) :
    rawMetric sgn x v w = sgn * (timeForm x v * timeForm x w) +
      (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) := by
  simp [rawMetric, coord, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private def unitVec {K : Type} [NontriviallyNormedField K] (i : Fin 4) : E K 4 :=
  Pi.single i 1

private theorem rawMetric_nd {K : Type} [NontriviallyNormedField K] {sgn : K} (nonzero : sgn ≠ 0)
    (x v : E K 4) (null : ∀ w, rawMetric sgn x v w = 0) : v = 0 := by
  have tau : timeForm x v = 0 := by
    have test := null (unitVec 0)
    rw [rawMetric_apply, timeForm_apply x (unitVec 0)] at test
    simp [unitVec] at test
    exact test.resolve_left nonzero
  have v₁ : v 1 = 0 := by
    have test := null (unitVec 1)
    rw [rawMetric_apply, tau] at test
    simpa [unitVec, Pi.single_apply] using test
  have v₂ : v 2 = 0 := by
    have test := null (unitVec 2)
    rw [rawMetric_apply, tau] at test
    simpa [unitVec, Pi.single_apply] using test
  have v₃ : v 3 = 0 := by
    have test := null (unitVec 3)
    rw [rawMetric_apply, tau] at test
    simpa [unitVec, Pi.single_apply] using test
  have v₀ : v 0 = 0 := by simpa [timeForm_apply, v₁, v₂] using tau
  ext i
  fin_cases i <;> assumption

private theorem rawMetric_symm {K : Type} [NontriviallyNormedField K] (sgn : K)
    (x v w : E K 4) : rawMetric sgn x v w = rawMetric sgn x w v := by
  rw [rawMetric_apply, rawMetric_apply]
  ring

private def metric {K : Type} [NontriviallyNormedField K] [SecondCountableTopology K]
    [ConnectedSpace K] (k : ℕ∞ω) (sgn : K) (hs : sgn ≠ 0) : Metric (Flat K k) where
  g := rawMetric sgn
  symm := rawMetric_symm sgn
  nd := rawMetric_nd hs
  regular := by
    intro p v w
    change ContDiffOn K k (fun x => rawMetric sgn x
      (mfderiv (I K 4) (I K 4) (id : E K 4 → E K 4) x v)
      (mfderiv (I K 4) (I K 4) (id : E K 4 → E K 4) x w)) Set.univ
    simp only [mfderiv_id]
    change ContDiffOn K k (fun x : E K 4 => rawMetric sgn x v w) Set.univ
    simp only [rawMetric_apply, timeForm_apply]
    exact (by fun_prop : ContDiff K k _).contDiffOn

private theorem spatial_pos (v : E ℝ 4) (h : v ≠ 0) (tau : timeForm x v = 0) :
    0 < v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
  by_contra! hz
  have q₁ : v 1 * v 1 = 0 := le_antisymm (by nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)])
    (mul_self_nonneg _)
  have q₂ : v 2 * v 2 = 0 := le_antisymm (by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 3)])
    (mul_self_nonneg _)
  have q₃ : v 3 * v 3 = 0 := le_antisymm (by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)])
    (mul_self_nonneg _)
  have v₁ : v 1 = 0 := (mul_self_eq_zero.mp q₁)
  have v₂ : v 2 = 0 := (mul_self_eq_zero.mp q₂)
  have v₃ : v 3 = 0 := (mul_self_eq_zero.mp q₃)
  have v₀ : v 0 = 0 := by simpa [timeForm_apply, v₁, v₂] using tau
  apply h
  ext i
  fin_cases i <;> assumption

private theorem timelike_timeVector (x : E ℝ 4) :
    rawMetric (-1 : ℝ) x (unitVec 0) (unitVec 0) < 0 := by
  simp [rawMetric_apply, timeForm_apply, unitVec]

private theorem spatial_spaceLike (x v : E ℝ 4) (nonzero : v ≠ 0)
    (orth : rawMetric (-1 : ℝ) x (unitVec 0) v = 0) : 0 < rawMetric (-1 : ℝ) x v v := by
  have tau : timeForm x v = 0 := by
    rw [rawMetric_apply, timeForm_apply x (unitVec 0)] at orth
    simpa [unitVec] using orth
  simpa [rawMetric_apply, tau] using spatial_pos v nonzero tau

private def lorentz : Space where
  P := Flat ℝ ∞
  m := metric ∞ (-1 : ℝ) (by norm_num)
  T := fun _ => unitVec 0
  smoothT := by
    change ContMDiff (I ℝ 4) ((I ℝ 4).prod (I ℝ 4)) ∞
      (fun x : E ℝ 4 => (⟨x, unitVec 0⟩ : TangentBundle (I ℝ 4) (E ℝ 4)))
    have pair : ContDiff ℝ ∞ (fun x : E ℝ 4 =>
        ((x, unitVec 0) : ModelProd (E ℝ 4) (E ℝ 4))) := contDiff_id.prodMk contDiff_const
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I ℝ 4) (n := ∞)).comp
      pair.contMDiff
  timelike := timelike_timeVector
  spaceLike := spatial_spaceLike

private def riemannian : Metric (Flat ℝ ∞) :=
  metric ∞ (1 : ℝ) one_ne_zero

private theorem riemannian_pos (x v : E ℝ 4) (nonzero : v ≠ 0) :
    0 < rawMetric (1 : ℝ) x v v := by
  rw [rawMetric_apply, one_mul]
  by_cases tz : timeForm x v = 0
  · simpa [tz] using spatial_pos v nonzero tz
  · nlinarith [mul_self_pos.mpr tz, mul_self_nonneg (v 1),
      mul_self_nonneg (v 2), mul_self_nonneg (v 3)]

private def phase (rotate : Bool) (i : Fin 4) : ℂ :=
  if rotate = true ∧ i = 0 then Complex.I else 1

private def liftSlice (rotate : Bool) : E ℝ 4 →L[ℝ] E ℂ 4 :=
  ContinuousLinearMap.pi fun i => (phase rotate i • Complex.ofRealCLM).comp (coord i)

private theorem liftSlice_apply (rotate : Bool) (x : E ℝ 4) (i : Fin 4) :
    liftSlice rotate x i = phase rotate i * (x i : ℂ) := by
  simp [liftSlice, coord, smul_eq_mul]

private def sliceProjection (rotate : Bool) (z : E ℂ 4) : E ℝ 4 :=
  fun i => if rotate = true ∧ i = 0 then (z i).im else (z i).re

private theorem projection_continuous (rotate : Bool) : Continuous (sliceProjection rotate) := by
  apply continuous_pi
  intro i
  by_cases h : rotate = true ∧ i = 0
  · simp only [sliceProjection, if_pos h]
    exact Complex.continuous_im.comp (continuous_apply i)
  · simp only [sliceProjection, if_neg h]
    exact Complex.continuous_re.comp (continuous_apply i)

private theorem projection_leftInverse (rotate : Bool) :
    Function.LeftInverse (sliceProjection rotate) (liftSlice rotate) := by
  intro x
  ext i
  by_cases h : rotate = true ∧ i = 0 <;> simp [sliceProjection, liftSlice_apply, phase, h,
    Complex.mul_im]

private theorem liftSlice_timeForm (rotate : Bool) (x v : E ℝ 4) :
    timeForm (liftSlice rotate x) (liftSlice rotate v) =
      phase rotate 0 * (timeForm x v : ℂ) := by
  cases rotate
  · simp [timeForm_apply, liftSlice_apply, phase]
  · simp [timeForm_apply, liftSlice_apply, phase]
    ring

private theorem liftSlice_metric (rotate : Bool) (x v w : E ℝ 4) :
    rawMetric (-1 : ℂ) (liftSlice rotate x) (liftSlice rotate v) (liftSlice rotate w) =
      (rawMetric (if rotate then (1 : ℝ) else -1) x v w : ℂ) := by
  have square (u v : ℂ) : -(Complex.I * u * (Complex.I * v)) = u * v := by
    linear_combination -u * v * Complex.I_sq
  cases rotate
  · simp [rawMetric_apply, liftSlice_timeForm, liftSlice_apply, phase]
  · simp [rawMetric_apply, liftSlice_timeForm, liftSlice_apply, phase, square]

private def complexMetric : Metric (Flat ℂ ω) := metric ω (-1 : ℂ) (by norm_num)

private def slicedMetric (rotate : Bool) : Metric (Flat ℝ ∞) :=
  metric ∞ (if rotate then (1 : ℝ) else -1) (by cases rotate <;> norm_num)

private def slice (rotate : Bool) : Slice (Flat ℝ ∞) (slicedMetric rotate) (Flat ℂ ω) complexMetric where
  f := liftSlice rotate
  emb := (projection_leftInverse rotate).isEmbedding (projection_continuous rotate)
    (liftSlice rotate).continuous
  smooth := (liftSlice rotate).contDiff.contMDiff
  induced := by
    intro x v w
    change rawMetric (-1 : ℂ) (liftSlice rotate x)
      (mfderiv (I ℝ 4) IR (liftSlice rotate) x v)
      (mfderiv (I ℝ 4) IR (liftSlice rotate) x w) = _
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact liftSlice_metric rotate x v w

private def sliceConj (rotate : Bool) : E ℂ 4 →ₗ[ℝ] E ℂ 4 :=
  (ContinuousLinearMap.pi fun i =>
    (if rotate = true ∧ i = 0 then -(Complex.conjCLE : ℂ →L[ℝ] ℂ)
      else (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp (coord i |>.restrictScalars ℝ)).toLinearMap

private theorem sliceConj_apply (rotate : Bool) (z : E ℂ 4) (i : Fin 4) :
    sliceConj rotate z i =
      if rotate = true ∧ i = 0 then -star (z i) else star (z i) := by
  by_cases h : rotate = true ∧ i = 0 <;> simp [sliceConj, coord, h]

private theorem sliceConj_fixed (rotate : Bool) (z : E ℂ 4) :
    sliceConj rotate z = z ↔ z ∈ Set.range (liftSlice rotate) := by
  constructor
  · intro eq
    refine ⟨sliceProjection rotate z, ?_⟩
    ext i
    have hi := congrArg (fun c : E ℂ 4 => c i) eq
    by_cases h : rotate = true ∧ i = 0
    · have hre : (z i).re = 0 := by
        rw [sliceConj_apply, if_pos h] at hi
        have hr := congrArg Complex.re hi
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hr
        linarith
      apply Complex.ext <;> simp [liftSlice_apply, sliceProjection, phase, if_pos h, hre,
        Complex.mul_re, Complex.mul_im]
    · have him : (z i).im = 0 := by
        have hi' := congrArg Complex.im hi
        simp only [sliceConj_apply, h, if_false, Complex.star_def, Complex.conj_im] at hi'
        linarith
      apply Complex.ext <;> simp [liftSlice_apply, sliceProjection, phase, h, him]
  · rintro ⟨r, rfl⟩
    ext i
    by_cases h : rotate = true ∧ i = 0 <;> simp [sliceConj_apply, liftSlice_apply, phase, h]

private theorem sliceConj_isConjFor (rotate : Bool) :
    ConjFor (Set.range (liftSlice rotate)) (sliceConj rotate) := by
  refine ⟨?_, ?_, sliceConj_fixed rotate⟩
  · intro z
    ext i
    by_cases h : rotate = true ∧ i = 0 <;> simp [sliceConj_apply, h]
  · intro z
    ext i
    by_cases h : rotate = true ∧ i = 0 <;>
      simp [sliceConj_apply, h, smul_eq_mul, star_mul, mul_comm]

private theorem sliceConj_commute : Function.Commute (sliceConj false) (sliceConj true) := by
  intro z
  ext i
  by_cases h : i = 0 <;> simp [sliceConj_apply, h]

private def commonWick : WickPair lorentz where
  A := Flat ℂ ω
  realSmoothA := inferInstance
  h := complexMetric
  Q := Flat ℝ ∞
  mQ := riemannian
  pos := riemannian_pos
  l := slice false
  r := slice true

private theorem commonWick_standard : StandardWickRotation commonWick := by
  refine ⟨(0 : E ℝ 4), (0 : E ℝ 4), ?_, sliceConj false, sliceConj true, ?_, ?_,
    sliceConj_commute⟩
  · change liftSlice false 0 = liftSlice true 0
    simp
  · change ConjFor (Set.range (mfderiv (I ℝ 4) IR (liftSlice false) 0)) (sliceConj false)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact sliceConj_isConjFor false
  · change ConjFor (Set.range (mfderiv (I ℝ 4) IR (liftSlice true) 0)) (sliceConj true)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact sliceConj_isConjFor true

private def spatialProduct (v w : E ℝ 4) : ℝ :=
  v 1 * w 1 + v 2 * w 2 + v 3 * w 3

private def Future (x v : E ℝ 4) : Prop :=
  spatialProduct v v < (timeForm x v) ^ 2 ∧ 0 < timeForm x v

private theorem futureCone_add {x v w : E ℝ 4} (hv : Future x v) (hw : Future x w) :
    Future x (v + w) := by
  have a := hv.2
  have b := hw.2
  have s₁ := sub_pos.mpr hv.1
  have s₂ := sub_pos.mpr hw.1
  let u := timeForm x v
  let t := timeForm x w
  have cross : spatialProduct v w < u * t := by
    by_contra! reverse
    have nonpos : 2 * u * t * (u * t - spatialProduct v w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by dsimp [u,t]; positivity) (sub_nonpos.mpr reverse)
    have identity : 2 * u * t * (u*t - spatialProduct v w) =
        t ^ 2 * (u ^ 2 - spatialProduct v v) + u ^ 2 * (t ^ 2 - spatialProduct w w) +
        (t * v 1 - u * w 1) ^ 2 + (t * v 2 - u * w 2) ^ 2 + (t * v 3 - u * w 3) ^ 2 := by
      unfold spatialProduct
      ring
    have first : 0 < t ^ 2 * (u ^ 2 - spatialProduct v v) := mul_pos (by dsimp [t]; positivity) s₁
    have second : 0 < u ^ 2 * (t ^ 2 - spatialProduct w w) := mul_pos (by dsimp [u]; positivity) s₂
    nlinarith only [nonpos, identity, first, second, sq_nonneg (t * v 1 - u * w 1),
      sq_nonneg (t * v 2 - u * w 2), sq_nonneg (t * v 3 - u * w 3)]
  have expand : spatialProduct (v+w) (v+w) =
      spatialProduct v v + spatialProduct w w + 2 * spatialProduct v w := by
    unfold spatialProduct
    simp only [Pi.add_apply]
    ring
  refine ⟨?_, ?_⟩
  · rw [expand, map_add]
    change _ < (u + t) ^ 2
    nlinarith only [s₁, s₂, cross]
  · rw [map_add]
    exact add_pos a b

private theorem futureCone_smul {x v : E ℝ 4} (h : Future x v) {a : ℝ} (pos : 0 < a) :
    Future x (a • v) := by
  have prod : spatialProduct (a • v) (a • v) = a ^ 2 * spatialProduct v v := by
    unfold spatialProduct
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [prod, map_smul, smul_eq_mul, mul_pow]
    exact mul_lt_mul_of_pos_left h.1 (by positivity)
  · rw [map_smul, smul_eq_mul]
    exact mul_pos pos h.2

private def rotation (θ : ℝ) (x : E ℝ 4) : E ℝ 4 :=
  ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2, x 3]

private def angular (x : E ℝ 4) : E ℝ 4 :=
  ![0, -x 2, x 1, 0]

private theorem time_rotate (θ : ℝ) (x v : E ℝ 4) :
    timeForm (rotation θ x) (rotation θ v) = timeForm x v := by
  suffices determinant :
      rotation θ x 1 * rotation θ v 2 - rotation θ x 2 * rotation θ v 1 = x 1 * v 2 - x 2 * v 1 by
    rw [timeForm_apply, timeForm_apply, determinant]
    rfl
  simp [rotation, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  linear_combination (x 1 * v 2 - x 2 * v 1) * Real.cos_sq_add_sin_sq θ

private theorem spatial_rotate (θ : ℝ) (v : E ℝ 4) :
    spatialProduct (rotation θ v) (rotation θ v) = spatialProduct v v := by
  simp [spatialProduct, rotation]
  linear_combination (v 1 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem future_rotate (θ : ℝ) {x v : E ℝ 4} (h : Future x v) :
    Future (rotation θ x) (rotation θ v) := by
  simpa only [Future, time_rotate, spatial_rotate] using h

private theorem rotate_angular (θ : ℝ) (x : E ℝ 4) :
    angular (rotation θ x) = rotation θ (angular x) := by
  ext i
  fin_cases i <;> simp [rotation, angular] <;> ring

private def favorable : Set (E ℝ 4) := {x | Future x (angular x)}

private theorem favorable_open : IsOpen favorable := by
  have s : Continuous (fun x : E ℝ 4 => spatialProduct (angular x) (angular x)) := by
    simp only [spatialProduct, angular, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    fun_prop
  have t : Continuous (fun x : E ℝ 4 => timeForm x (angular x)) := by
    simp only [timeForm_apply, angular, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    fun_prop
  exact (isOpen_lt s (t.pow 2)).inter (isOpen_lt continuous_const t)

private abbrev testPoint : E ℝ 4 := ![1, 2, 0, 0]

private theorem testPoint_favorable : testPoint ∈ favorable := by
  norm_num [favorable, Future, spatialProduct, angular, timeForm_apply, testPoint,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem future_iff (c : ℝ → E ℝ 4) (s : ℝ) :
    futureTimelike lorentz c s ↔ Future (c s) (deriv c s) := by
  let v : E ℝ 4 := mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) c s 1
  change (rawMetric (-1 : ℝ) (c s) v v < 0 ∧
    rawMetric (-1 : ℝ) (c s) (unitVec 0) v < 0) ↔ _
  have velocity : v = deriv c s := by
    dsimp only [v]
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← velocity]
  have τ : timeForm (c s) (unitVec 0) = 1 := by simp [timeForm_apply, unitVec]
  rw [rawMetric_apply, rawMetric_apply, τ]
  simp only [one_mul, neg_one_mul, unitVec, Pi.single_apply, Fin.reduceEq,
    if_false, zero_mul, add_zero, neg_lt_zero]
  rw [Future, spatialProduct, pow_two]
  constructor <;> rintro ⟨hl, ht⟩ <;> exact ⟨by linarith only [hl], ht⟩

private def twist (θ : ℝ → ℝ) (c : ℝ → E ℝ 4) (s : ℝ) : E ℝ 4 :=
  rotation (θ s) (c s)

private theorem twist_smooth {θ : ℝ → ℝ} {c : ℝ → E ℝ 4}
    (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (twist θ c) := by
  rw [contDiff_pi]
  intro i
  have h (j : Fin 4) : ContDiff ℝ ∞ (fun s => c s j) := contDiff_pi.mp hc j
  fin_cases i <;> simp [twist, rotation, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail] <;> fun_prop

private theorem twist_deriv {θ : ℝ → ℝ} {c : ℝ → E ℝ 4} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hc : DifferentiableAt ℝ c s) :
    deriv (twist θ c) s = rotation (θ s) (deriv c s) + deriv θ s • angular (twist θ c s) := by
  have h := hasDerivAt_pi.mp hc.hasDerivAt
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [twist, rotation, angular] using h 0
  · convert ((hθ.hasDerivAt.cos.mul (h 1)).sub (hθ.hasDerivAt.sin.mul (h 2))) using 1
    · rfl
    · simp [twist, rotation, angular, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
      ring
  · convert ((hθ.hasDerivAt.sin.mul (h 1)).add (hθ.hasDerivAt.cos.mul (h 2))) using 1
    · rfl
    · simp [twist, rotation, angular, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
      ring
  · simpa [twist, rotation, angular, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] using h 3

/-- Rotate a curve by a varying angle. Extra angular velocity is used only
where the rotation generator itself lies in the future timelike cone. -/
private theorem twist_future {θ : ℝ → ℝ} {c : ℝ → E ℝ 4} {s : ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) (future : futureTimelike lorentz c s)
    (nonneg : 0 ≤ deriv θ s) (active : 0 < deriv θ s → c s ∈ favorable) :
    futureTimelike lorentz (twist θ c) s := by
  rw [future_iff] at future ⊢
  rw [twist_deriv (hθ.differentiable (by simp) s) (hc.differentiable (by simp) s)]
  have first := future_rotate (θ s) future
  rcases nonneg.eq_or_lt with hz | hp
  · simpa [← hz, twist] using first
  · have second : Future (twist θ c s) (angular (twist θ c s)) := by
      simpa only [twist, rotate_angular] using
        future_rotate (θ s) (active hp : Future (c s) (angular (c s)))
    exact futureCone_add first (futureCone_smul second hp)

private def transition (a b : ℝ) (s : ℝ) : ℝ :=
  Real.pi * Real.smoothTransition ((s - a) / (b - a))

private theorem transition_left {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    transition a b s = 0 := by
  simp [transition, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hab.le))]

private theorem transition_right {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    transition a b s = Real.pi := by
  have hr : 1 ≤ (s - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp [transition, Real.smoothTransition.one_of_one_le hr]

private theorem transition_smooth {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (transition a b) := by
  unfold transition
  have : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  fun_prop

private theorem transition_monotone {a b : ℝ} (hab : a < b) : Monotone (transition a b) := by
  intro x y le
  unfold transition
  exact mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right le _)
      (sub_nonneg.mpr hab.le))) Real.pi_pos.le

private theorem transition_active {a b s : ℝ} (hab : a < b) (pos : 0 < deriv (transition a b) s) :
    s ∈ Set.Icc a b := by
  have hleft (h : s < a) : transition a b =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with t ht
    exact transition_left hab (show t < a from ht).le
  have hright (h : b < s) : transition a b =ᶠ[𝓝 s] fun _ => Real.pi := by
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact transition_right hab (show b < t from ht).le
  refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
  · simpa [(hleft h).deriv_eq] using pos
  · simpa [(hright h).deriv_eq] using pos

private theorem rotate_chrono {c : ℝ → E ℝ 4} {a b : ℝ} (hab : a < b) (offset : ℝ)
    (hc : ContDiff ℝ ∞ c) (future : ∀ s ∈ Set.Icc (0 : ℝ) 1, futureTimelike lorentz c s)
    (region : ∀ s ∈ Set.Icc a b, c s ∈ favorable) :
    let θ := fun s => transition a b s - offset
    chronoBefore lorentz (twist θ c 0) (twist θ c 1) := by
  intro θ
  have hθ : ContDiff ℝ ∞ θ := (transition_smooth hab).sub contDiff_const
  refine ⟨twist θ c, (twist_smooth hθ hc).contMDiff, rfl, rfl, ?_⟩
  intro s hs
  have dh : deriv θ s = deriv (transition a b) s := deriv_sub_const offset
  exact twist_future hθ hc (future s hs) (by rw [dh]; exact (transition_monotone hab).deriv_nonneg)
    (fun pos => region s (transition_active hab (by simpa only [dh] using pos)))

private theorem favorable_radius {c : ℝ → E ℝ 4} (hc : ContDiff ℝ ∞ c)
    {s : ℝ} (h : c s ∈ favorable) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t, |t - s| ≤ r → c t ∈ favorable := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (favorable_open.preimage hc.continuous) s h
  let r := min (R / 2) (1 / 2)
  refine ⟨r, lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun t ht => hball ?_⟩
  change dist t s < R
  rw [Real.dist_eq]
  exact ht.trans_lt ((min_le_left _ _).trans_lt (by linarith))

private abbrev otherPoint : E ℝ 4 := ![1, -2, 0, 0]

private theorem rotation_zero (x : E ℝ 4) : rotation 0 x = x := by
  ext i
  fin_cases i <;> simp [rotation, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

private theorem rotation_pi : rotation Real.pi testPoint = otherPoint := by
  ext i
  fin_cases i <;> norm_num [rotation, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Real.cos_pi, Real.sin_pi]

private theorem rotation_neg_pi : rotation (-Real.pi) testPoint = otherPoint := by
  ext i
  fin_cases i <;> norm_num [rotation, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]

private theorem reach_other {a : E ℝ 4} (h : chronoBefore lorentz a testPoint) :
    chronoBefore lorentz a otherPoint := by
  obtain ⟨c, hcm, c0, c1, future⟩ := h
  change (ℝ → E ℝ 4) at c
  have hc : ContDiff ℝ ∞ c := hcm.contDiff
  obtain ⟨r, hr, small, close⟩ := favorable_radius hc (s := 1)
    (by simpa only [c1] using testPoint_favorable)
  have wide : 1 - r < (1 : ℝ) := by linarith
  have moved := rotate_chrono wide 0 hc future (fun s hs => close s (abs_le.mpr
    ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  simpa only [twist, sub_zero, transition_left wide (by linarith : 0 ≤ 1 - r),
    transition_right wide le_rfl, rotation_zero, c0, c1, rotation_pi] using moved

private theorem depart_other {b : E ℝ 4} (h : chronoBefore lorentz testPoint b) :
    chronoBefore lorentz otherPoint b := by
  obtain ⟨c, hcm, c0, c1, future⟩ := h
  change (ℝ → E ℝ 4) at c
  have hc : ContDiff ℝ ∞ c := hcm.contDiff
  obtain ⟨r, hr, small, close⟩ := favorable_radius hc (s := 0)
    (by simpa only [c0] using testPoint_favorable)
  have moved := rotate_chrono hr Real.pi hc future (fun s hs => close s (abs_le.mpr
    ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  simpa only [twist, transition_left hr le_rfl, transition_right hr small.le,
    zero_sub, sub_self, rotation_zero, c0, c1, rotation_neg_pi] using moved

private theorem not_strongly_causal : ¬ StronglyCausal lorentz := by
  intro strong
  let U : Set (E ℝ 4) := {x | 0 < x 1}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 1)
  have test_in : testPoint ∈ U := by norm_num [U, testPoint]
  have other_out : otherPoint ∉ U := by norm_num [U, otherPoint]
  obtain ⟨a, b, reaches, departs, sub⟩ := strong testPoint U hU test_in
  exact other_out (sub ⟨reach_other reaches, depart_other departs⟩)

theorem result : ¬ (∀ S : Space, (∃ B : WickPair S, StandardWickRotation B) → StronglyCausal S) :=
  fun claim => not_strongly_causal (claim lorentz ⟨commonWick, commonWick_standard⟩)

end WickRotationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462304.main) :=
  WickRotationCounterexample.result
