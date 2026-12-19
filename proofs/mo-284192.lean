import OMAStatements.S_mo_284192
import Mathlib

open MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold

namespace OMA.S_mo_284192

noncomputable local instance : MeasurableSpace Circle := borel Circle

local instance : BorelSpace Circle := ⟨rfl⟩

private theorem normSq_star (z : ℂ) :
    Complex.normSq (starRingEnd ℂ z) = Complex.normSq z :=
  Complex.normSq_conj z

theorem rotate_hopf (g : Circle) (p : S3) : hopf (rotate g p) = hopf p := by
  have hg : (g : ℂ) * star (g : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  apply Subtype.ext
  apply Prod.ext
  · change 2 * ((g : ℂ) * p.1.1) * star ((g : ℂ) * p.1.2) = 2 * p.1.1 * star p.1.2
    rw [star_mul]
    calc
      _ = ((g : ℂ) * star (g : ℂ)) * (2 * p.1.1 * star p.1.2) := by ring
      _ = _ := by rw [hg, one_mul]
  · change Complex.normSq ((g : ℂ) * p.1.1) - Complex.normSq ((g : ℂ) * p.1.2) =
      Complex.normSq p.1.1 - Complex.normSq p.1.2
    rw [Complex.normSq_mul, Complex.normSq_mul, Circle.normSq_coe, one_mul, one_mul]

theorem hopf_fiber (p q : S3) : hopf p = hopf q ↔ ∃ g : Circle, rotate g p = q := by
  constructor
  · intro h
    let a := p.1.1
    let b := p.1.2
    let c := q.1.1
    let d := q.1.2
    have hp : Complex.normSq a + Complex.normSq b = 1 := p.2
    have hq : Complex.normSq c + Complex.normSq d = 1 := q.2
    have hd : Complex.normSq a - Complex.normSq b = Complex.normSq c - Complex.normSq d :=
      congrArg (fun z : S2 => z.1.2) h
    have hab := congrArg (fun z : S2 => z.1.1) h
    change 2 * a * star b = 2 * c * star d at hab
    have hcross : a * star b = c * star d :=
      mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa only [mul_assoc] using hab)
    have hcross' : b * star a = d * star c := by
      simpa only [star_mul, star_star] using congrArg (fun u : ℂ => star u) hcross
    have ha : Complex.normSq a = Complex.normSq c := by linarith
    have hb : Complex.normSq b = Complex.normSq d := by linarith
    let u : ℂ := c * star a + d * star b
    have mul_star (v : ℂ) : v * star v = (Complex.normSq v : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hcSum : (Complex.normSq a : ℂ) + (Complex.normSq d : ℂ) = 1 := by
      exact_mod_cast (show Complex.normSq a + Complex.normSq d = 1 by linarith)
    have hdSum : (Complex.normSq c : ℂ) + (Complex.normSq b : ℂ) = 1 := by
      exact_mod_cast (show Complex.normSq c + Complex.normSq b = 1 by linarith)
    have hua : u * a = c := calc
      u * a = c * (a * star a) + d * (a * star b) := by dsimp [u]; ring
      _ = c * (a * star a) + c * (d * star d) := by rw [hcross]; ring
      _ = c := by rw [mul_star a, mul_star d, ← mul_add, hcSum, mul_one]
    have hub : u * b = d := calc
      u * b = c * (b * star a) + d * (b * star b) := by dsimp [u]; ring
      _ = d * (c * star c) + d * (b * star b) := by rw [hcross']; ring
      _ = d := by rw [mul_star c, mul_star b, ← mul_add, hdSum, mul_one]
    have hu : Complex.normSq u = 1 := calc
      _ = Complex.normSq u * (Complex.normSq a + Complex.normSq b) := by rw [hp, mul_one]
      _ = Complex.normSq (u * a) + Complex.normSq (u * b) := by simp only [Complex.normSq_mul, mul_add]
      _ = 1 := by rw [hua, hub, hq]
    have hnorm : ‖u‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at hu
      exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).1 (by simpa using hu)
    let g : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hnorm⟩
    refine ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact hua
    · exact hub
  · rintro ⟨g, rfl⟩
    exact (rotate_hopf g p).symm

theorem hopf_surjective : Function.Surjective hopf := by
  intro y
  let c := y.1.1
  let t := y.1.2
  have hy : Complex.normSq c + t ^ 2 = 1 := y.2
  have ht : -1 ≤ t := (abs_le_of_sq_le_sq' (show t ^ 2 ≤ (1 : ℝ) ^ 2 by
    nlinarith [Complex.normSq_nonneg c]) zero_le_one).1
  by_cases h : t = -1
  · have hc : c = 0 := Complex.normSq_eq_zero.mp (by rw [h] at hy; nlinarith)
    refine ⟨⟨(0, 1), by simp⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change 2 * 0 * star (1 : ℂ) = c
      simp [hc]
    · change Complex.normSq (0 : ℂ) - Complex.normSq (1 : ℂ) = t
      simp [h]
  · let r := Real.sqrt ((1 + t) / 2)
    have hpos : 0 < (1 + t) / 2 := by
      have ht' := lt_of_le_of_ne ht (Ne.symm h)
      linarith
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    have hrsq : r ^ 2 = (1 + t) / 2 := Real.sq_sqrt hpos.le
    let a : ℂ := r
    let b : ℂ := star c / (2 * a)
    have ha : Complex.normSq a = (1 + t) / 2 := by
      change Complex.normSq (r : ℂ) = _
      rw [Complex.normSq_ofReal, ← sq, hrsq]
    have hb : Complex.normSq b = (1 - t) / 2 := by
      dsimp [b]
      rw [Complex.normSq_div, Complex.normSq_mul, ha, normSq_star]
      norm_num
      have hden : 4 * ((1 + t) / 2) ≠ 0 := by positivity
      apply (div_eq_iff hden).2
      nlinarith
    have hab : Complex.normSq a + Complex.normSq b = 1 := by rw [ha, hb]; ring
    have han : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hstar_a : star a = a := by simp [a]
    refine ⟨⟨(a, b), hab⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change 2 * a * star b = c
      have hb' : star b = c / (2 * a) := by
        simp [b, star_div₀, star_mul, hstar_a, mul_comm]
      rw [hb']
      exact mul_div_cancel₀ c (mul_ne_zero (by norm_num) han)
    · change Complex.normSq a - Complex.normSq b = t
      rw [ha, hb]
      ring

theorem northChart_eq (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1) :
    northChart u = northChartOn u hu := dif_pos hu

theorem northChart_coords (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1) :
    northCoordinates (northChart u) = u := by
  rw [northChart_eq u hu]
  rfl

theorem northCoordinates_chart (p : S2) (hp : 0 ≤ p.1.2) :
    northChart (northCoordinates p) = p := by
  have he : p.1.1.re ^ 2 + p.1.1.im ^ 2 + p.1.2 ^ 2 = 1 := by
    have h := p.property
    change p.1.1.re * p.1.1.re + p.1.1.im * p.1.1.im + p.1.2 ^ 2 = 1 at h
    convert h using 1 <;> ring
  have hle : p.1.1.re ^ 2 + p.1.1.im ^ 2 ≤ 1 :=
    le_of_sub_nonneg (by linarith [sq_nonneg p.1.2])
  rw [northChart_eq _ hle]
  apply Subtype.ext
  apply Prod.ext
  · apply Complex.ext <;> rfl
  · change Real.sqrt (1 - (p.1.1.re ^ 2 + p.1.1.im ^ 2)) = p.1.2
    rw [show 1 - (p.1.1.re ^ 2 + p.1.1.im ^ 2) = p.1.2 ^ 2 by linarith,
      Real.sqrt_sq hp]

theorem northChart_eventually :
    ∀ᶠ u : ℝ × ℝ in 𝓝 0, u.1 ^ 2 + u.2 ^ 2 < 1 := by
  have h : Continuous (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) := by fun_prop
  have hzero : ContinuousAt (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) 0 := h.continuousAt
  have hsmall : ∀ᶠ v : ℝ in 𝓝 ((fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) 0), v < 1 :=
    Iio_mem_nhds (by norm_num)
  exact hzero.eventually hsmall

theorem northChart_smoothAt :
    ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => (northChart u).1) 0 := by
  let graph : ℝ × ℝ → ℂ × ℝ := fun u =>
    (Complex.ofRealCLM u.1 + Complex.I * Complex.ofRealCLM u.2,
      Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)))
  have hsmooth : ContDiffAt ℝ ∞ graph 0 := by
    unfold graph
    fun_prop (disch := norm_num)
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [northChart_eventually] with u hu
  rw [northChart_eq u hu.le]
  apply Prod.ext
  · apply Complex.ext <;> simp [graph, northChartOn, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
  · rfl

theorem northPartial_re :
    northPartial (fun p => p.1.1.re) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
  apply HasFDerivAt.fderiv
  refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [northChart_eventually] with u hu
  exact congrArg Prod.fst (northChart_coords u hu.le)

theorem northPartial_im :
    northPartial (fun p => p.1.1.im) = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  apply HasFDerivAt.fderiv
  refine (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [northChart_eventually] with u hu
  exact congrArg Prod.snd (northChart_coords u hu.le)

theorem northTangent_re (u : ℝ × ℝ) : (northTangent u).1.re = u.1 := by
  let coord := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have h := (coord.hasFDerivAt.comp 0
    ((northChart_smoothAt.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change northPartial (fun p : S2 => p.1.1.re) = coord.comp northTangent at h
  rw [northPartial_re] at h
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) h).symm

theorem northTangent_im (u : ℝ × ℝ) : (northTangent u).1.im = u.2 := by
  let coord := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have h := (coord.hasFDerivAt.comp 0
    ((northChart_smoothAt.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change northPartial (fun p : S2 => p.1.1.im) = coord.comp northTangent at h
  rw [northPartial_im] at h
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) h).symm

theorem northAreaCoefficient_eq_one : northAreaCoefficient = 1 := by
  simp [northAreaCoefficient, sphereArea, north, northTangent_re, northTangent_im]

theorem areaPoisson_re_im :
    areaPoissonAtNorth (fun p => p.1.1.re) (fun p => p.1.1.im) = 1 := by
  simp [areaPoissonAtNorth, northJacobian, northPartial_re, northPartial_im,
    northAreaCoefficient_eq_one]

theorem areaPoisson_zero_right (f : S2 → ℝ) : areaPoissonAtNorth f (fun _ => 0) = 0 := by
  simp [areaPoissonAtNorth, northJacobian, northPartial, Function.comp_def]

local instance : Measure.IsMulLeftInvariant circleProbability := by
  unfold circleProbability
  infer_instance

theorem circleProbability_univ : circleProbability Set.univ = 1 := by
  simpa [circleProbability] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle)))


theorem hopfSection_hopf (b : S2) : hopf (hopfSection b) = b := by
  unfold hopfSection
  exact Classical.epsilon_spec (hopf_surjective b)

theorem orbitMap_injective (p : S3) : Function.Injective (fun g : Circle => rotate g p) := by
  intro a b hab
  have h₁ : (a : ℂ) * p.1.1 = (b : ℂ) * p.1.1 := congrArg (fun z : S3 => z.1.1) hab
  have h₂ : (a : ℂ) * p.1.2 = (b : ℂ) * p.1.2 := congrArg (fun z : S3 => z.1.2) hab
  apply Subtype.ext
  by_cases hfirst : p.1.1 = 0
  · have hsecond : p.1.2 ≠ 0 := by
      intro hz
      have hp := p.2
      simp [hfirst, hz] at hp
    exact mul_right_cancel₀ hsecond h₂
  · exact mul_right_cancel₀ hfirst h₁

theorem continuous_orbitMap (p : S3) : Continuous (fun g : Circle => rotate g p) := by
  apply Continuous.subtype_mk
  change Continuous (fun g : Circle => ((g : ℂ) * p.1.1, (g : ℂ) * p.1.2))
  exact (continuous_subtype_val.mul continuous_const).prodMk
    (continuous_subtype_val.mul continuous_const)

theorem orbitMap_range (p : S3) : Set.range (fun g : Circle => rotate g p) =
    {x | hopf x = hopf p} := by
  ext x
  exact (hopf_fiber p x).symm.trans eq_comm

theorem fiberAverage_eq_integral (f : S3 → ℝ) (hf : Continuous f) (b : S2) :
    fiberAverage f b = ∫ x, f x ∂fiberMeasure b := by
  unfold fiberMeasure fiberAverage
  symm
  exact integral_map (continuous_orbitMap (hopfSection b)).aemeasurable
    hf.measurable.aestronglyMeasurable

theorem rotate_mul (a b : Circle) (p : S3) :
    rotate a (rotate b p) = rotate (b * a) p := by
  apply Subtype.ext
  apply Prod.ext <;> change _ * (_ * _) = _ * _
  all_goals rw [Circle.coe_mul] <;> ring

theorem fiberAverage_hopf (f : S3 → ℝ) (p : S3) :
    fiberAverage f (hopf p) = ∫ g : Circle, f (rotate g p) ∂circleProbability := by
  obtain ⟨a, ha⟩ := (hopf_fiber p (hopfSection (hopf p))).mp
    (hopfSection_hopf (hopf p)).symm
  unfold fiberAverage
  rw [← ha]
  simp_rw [rotate_mul]
  exact MeasureTheory.integral_mul_left_eq_self (fun g => f (rotate g p)) a

theorem fiberAverage_basic (f : S2 → ℝ) :
    fiberAverage (f ∘ hopf) = f := by
  funext b
  simp only [fiberAverage, Function.comp_apply, rotate_hopf, hopfSection_hopf, integral_const,
    Measure.real_def, circleProbability_univ, ENNReal.toReal_one, one_smul]

def realWitness (p : S3) : ℝ := ((hopf p).1.1).re

def imagWitness (p : S3) : ℝ := ((hopf p).1.1).im

def oddWitness (p : S3) : ℝ := p.1.1.re

theorem realWitness_smooth : SphereSmooth realWitness := by
  refine ⟨fun z => Complex.reCLM (2 * z.1 * Complex.conjCLE z.2), by fun_prop, ?_⟩
  intro p
  rfl

theorem imagWitness_smooth : SphereSmooth imagWitness := by
  refine ⟨fun z => Complex.imCLM (2 * z.1 * Complex.conjCLE z.2), by fun_prop, ?_⟩
  intro p
  rfl

theorem oddWitness_smooth : SphereSmooth oddWitness := by
  exact ⟨fun z => Complex.reCLM z.1, by fun_prop, fun _ => rfl⟩

theorem rotate_neg_one_odd (a : Circle) (p : S3) :
    oddWitness (rotate ((-(1 : Circle)) * a) p) = -oddWitness (rotate a p) := by
  change (((((-(1 : Circle)) * a : Circle) : ℂ) * p.1.1).re) =
    -((a : ℂ) * p.1.1).re
  simp [neg_mul]

theorem fiberAverage_odd :
    fiberAverage oddWitness = fun _ => 0 := by
  funext b
  unfold fiberAverage
  exact MeasureTheory.integral_eq_zero_of_mul_left_eq_neg
    (g := -(1 : Circle)) (fun a => rotate_neg_one_odd a (hopfSection b))

theorem fiberAverage_imag_mul_odd :
    fiberAverage (fun p => imagWitness p * oddWitness p) = fun _ => 0 := by
  funext b
  unfold fiberAverage
  apply MeasureTheory.integral_eq_zero_of_mul_left_eq_neg (g := -(1 : Circle))
  intro a
  change imagWitness (rotate ((-(1 : Circle)) * a) (hopfSection b)) *
    oddWitness (rotate ((-(1 : Circle)) * a) (hopfSection b)) =
    -(imagWitness (rotate a (hopfSection b)) * oddWitness (rotate a (hopfSection b)))
  simp only [imagWitness, rotate_hopf, rotate_neg_one_odd, mul_neg]

theorem hopf_sourcePole : hopf sourcePole = north := by
  apply Subtype.ext
  apply Prod.ext <;> simp [hopf, sourcePole, north]

private theorem realEuclidean_normSq {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

def sourceCoordinates (z : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z.1.re, z.1.im, z.2.re, z.2.im]

def targetCoordinates (b : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b.1.re, b.1.im, b.2]

def sourceFromCoordinates (z : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (⟨z 0, z 1⟩, ⟨z 2, z 3⟩)

def targetFromCoordinates (b : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (⟨b 0, b 1⟩, b 2)

theorem sourceCoordinates_inverse (z : EuclideanSpace ℝ (Fin 4)) :
    sourceCoordinates (sourceFromCoordinates z) = z := by
  ext i
  fin_cases i <;> rfl

theorem targetCoordinates_inverse (b : EuclideanSpace ℝ (Fin 3)) :
    targetCoordinates (targetFromCoordinates b) = b := by
  ext i
  fin_cases i <;> rfl

theorem sourceCoordinates_normSq (z : ℂ × ℂ) :
    ‖sourceCoordinates z‖ ^ 2 = Complex.normSq z.1 + Complex.normSq z.2 := by
  rw [sourceCoordinates, realEuclidean_normSq]
  simp [Fin.sum_univ_succ, Complex.normSq_apply, pow_two, add_assoc]

theorem targetCoordinates_normSq (b : ℂ × ℝ) :
    ‖targetCoordinates b‖ ^ 2 = Complex.normSq b.1 + b.2 ^ 2 := by
  rw [targetCoordinates, realEuclidean_normSq]
  simp [Fin.sum_univ_succ, Complex.normSq_apply, pow_two, add_assoc]

def sourceUnitSphere : S3 ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun z := ⟨sourceCoordinates z.1, mem_sphere_zero_iff_norm.mpr (by
    have h := sourceCoordinates_normSq z.1
    rw [z.2] at h
    nlinarith [norm_nonneg (sourceCoordinates z.1)])⟩
  invFun z := ⟨sourceFromCoordinates z.1, by
    rw [← sourceCoordinates_normSq, sourceCoordinates_inverse,
      mem_sphere_zero_iff_norm.mp z.2, one_pow]⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := Subtype.ext (sourceCoordinates_inverse z.1)

def targetUnitSphere : S2 ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun b := ⟨targetCoordinates b.1, mem_sphere_zero_iff_norm.mpr (by
    have h := targetCoordinates_normSq b.1
    rw [b.2] at h
    nlinarith [norm_nonneg (targetCoordinates b.1)])⟩
  invFun b := ⟨targetFromCoordinates b.1, by
    rw [← targetCoordinates_normSq, targetCoordinates_inverse,
      mem_sphere_zero_iff_norm.mp b.2, one_pow]⟩
  left_inv _ := Subtype.ext rfl
  right_inv b := Subtype.ext (targetCoordinates_inverse b.1)

theorem sourceFromCoordinates_contDiff : ContDiff ℝ ∞ sourceFromCoordinates := by
  let coordinate (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
  let asComplex (i : Fin 4) := Complex.ofRealCLM.comp (coordinate i)
  have hcoordinate (i : Fin 4) : ContDiff ℝ ∞ (asComplex i) := (asComplex i).contDiff
  have h : ContDiff ℝ ∞ (fun z => (asComplex 0 z + asComplex 1 z * Complex.I,
      asComplex 2 z + asComplex 3 z * Complex.I)) := by fun_prop
  convert h using 1
  funext z
  simp only [sourceFromCoordinates, Complex.mk_eq_add_mul_I, asComplex, coordinate,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, PiLp.proj_apply]

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩

/-- The witness functions are smooth on the standard embedded sphere. -/
theorem SphereSmooth.contMDiff {f : S3 → ℝ} (hf : SphereSmooth f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ sourceUnitSphere.symm) := by
  obtain ⟨F, hF, hEq⟩ := hf
  have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1) := contMDiff_coe_sphere
  have heq : f ∘ sourceUnitSphere.symm =
      fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (sourceFromCoordinates z.1) := by
    funext z
    exact (hEq (sourceUnitSphere.symm z)).symm
  rw [heq]
  exact (hF.comp sourceFromCoordinates_contDiff).contMDiff.comp hcoe

end OMA.S_mo_284192

open OMA.S_mo_284192

theorem OMA.solution : type_of% @OMA.S_mo_284192.main := by
  refine ⟨realWitness, imagWitness, oddWitness, realWitness_smooth, imagWitness_smooth,
    oddWitness_smooth, ?_⟩
  have hreal : fiberAverage realWitness = fun p => p.1.1.re :=
    fiberAverage_basic (fun p : S2 => p.1.1.re)
  have himag : fiberAverage imagWitness = fun p => p.1.1.im :=
    fiberAverage_basic (fun p : S2 => p.1.1.im)
  have hp : oddWitness sourcePole = 1 := by simp [oddWitness, sourcePole]
  simp [liftedBracketAtPole, fiberAverage_imag_mul_odd, fiberAverage_odd, hreal, himag,
    areaPoisson_zero_right, areaPoisson_re_im, hp]
