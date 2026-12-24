import OMAStatements.S_mo_481920

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace GaussianQuadratic

noncomputable def weight (z : ℝ) : ℝ := (1 + z ^ 2)⁻¹
noncomputable def gain (z : ℝ) : ℝ := z * weight z

lemma weight_bounds (z : ℝ) : 0 ≤ weight z ∧ weight z ≤ 1 := by
  unfold weight
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z])

lemma gain_identity (z : ℝ) : weight z ^ 2 + gain z ^ 2 = weight z := by
  unfold gain weight
  field_simp

lemma gain_sq_le (z : ℝ) : gain z ^ 2 ≤ 1 := by
  linarith [gain_identity z, (weight_bounds z).2, sq_nonneg (weight z)]

lemma moment_pointwise (z : ℝ) :
    (1-z^2)/4 ≤ weight z ^ 2 - gain z ^ 2 := by
  unfold gain weight
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (1-z^2)) (show 0 ≤ 3+z^2 by positivity)]

noncomputable abbrev normal := gaussianReal 0 1
noncomputable def A : ℝ := ∫ z : ℝ, weight z ^ 2 ∂normal
noncomputable def B : ℝ := ∫ z : ℝ, gain z ^ 2 ∂normal

lemma weight_sq_le (z : ℝ) : weight z ^ 2 ≤ 1 := by
  nlinarith [weight_bounds z, gain_identity z, sq_nonneg (gain z)]

lemma integrable_sq_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) :
    Integrable (fun x => weight (Z x)^2) μ := by
  refine Integrable.of_bound (by unfold weight; fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (weight (Z x)))] using weight_sq_le (Z x)

lemma integrable_sq_gain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) :
    Integrable (fun x => gain (Z x)^2) μ := by
  refine Integrable.of_bound (by unfold gain weight; fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (gain (Z x)))] using gain_sq_le (Z x)

lemma constants_sum : A+B = ∫ z : ℝ, 1/(1+z^2) ∂normal := by
  rw [A, B, ← integral_add (integrable_sq_weight (Z := fun z : ℝ => z) measurable_id) (integrable_sq_gain (Z := fun z : ℝ => z) measurable_id)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simpa [weight, one_div] using gain_identity z)

lemma constants_order : B ≤ A := by
  have hi : Integrable (fun z : ℝ => z^2) normal := IsGaussian.memLp_two_id.integrable_sq
  have hz : ∫ z : ℝ, z^2 ∂normal = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa [integral_id_gaussianReal] using h
  have h := integral_mono (μ := normal) (((integrable_const 1).sub hi).div_const 4)
    ((integrable_sq_weight (Z := fun z : ℝ => z) measurable_id).sub (integrable_sq_gain (Z := fun z : ℝ => z) measurable_id)) moment_pointwise
  change (∫ z : ℝ, (1-z^2)/4 ∂normal) ≤ ∫ z : ℝ, weight z^2 - gain z^2 ∂normal at h
  rw [integral_div, integral_sub (integrable_const 1) hi, hz, integral_const,
    integral_sub (integrable_sq_weight (Z := fun z : ℝ => z) measurable_id) (integrable_sq_gain (Z := fun z : ℝ => z) measurable_id)] at h
  simpa [A, B] using h

lemma independent_trial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z H : Ω → ℝ} (hZ : Measurable Z)
    (hLaw : HasLaw Z normal μ) (hInd : IndepFun Z H μ)
    (hI : Integrable H μ) (hI₂ : Integrable (fun x => H x^2) μ)
    (hMean : ∫ x, H x ∂μ = 0) (a : ℝ) :
    Integrable (fun x => (a*weight (Z x)-gain (Z x)*H x)^2) μ ∧
      (∫ x, (a*weight (Z x)-gain (Z x)*H x)^2 ∂μ) = a^2*A+B*(∫ x, H x^2 ∂μ) := by
  have hww := integrable_sq_weight (μ := μ) hZ
  have htt := integrable_sq_gain (μ := μ) hZ
  have hwt : Integrable (fun x => weight (Z x)*gain (Z x)) μ := by
    refine Integrable.of_bound (by unfold gain weight; fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_bounds _).1]
    have ht : |gain (Z x)| ≤ 1 := by
      nlinarith [sq_abs (gain (Z x)), gain_sq_le (Z x), abs_nonneg (gain (Z x))]
    simpa using mul_le_mul (weight_bounds _).2 ht (abs_nonneg _) zero_le_one
  have h₁ : IndepFun (fun x => weight (Z x)*gain (Z x)) H μ :=
    hInd.comp (φ := fun z => weight z * gain z) (ψ := id) (by unfold gain weight; fun_prop) measurable_id
  have h₂ : IndepFun (fun x => gain (Z x)^2) (fun x => H x^2) μ :=
    hInd.comp (φ := fun z => gain z ^ 2) (ψ := fun y => y ^ 2) (by unfold gain weight; fun_prop) (by fun_prop)
  have hmid : Integrable (fun x => (2*a) * (weight (Z x)*gain (Z x)*H x)) μ :=
    (h₁.integrable_mul hwt hI).const_mul (2*a)
  have hlast : Integrable (fun x => gain (Z x)^2 * H x^2) μ :=
    h₂.integrable_mul htt hI₂
  have hfirst := hww.const_mul (a^2)
  have hdiff : Integrable (fun x => a^2 * weight (Z x)^2 - (2*a) * (weight (Z x)*gain (Z x)*H x)) μ :=
    hfirst.sub hmid
  have heq : (fun x => (a*weight (Z x)-gain (Z x)*H x)^2) =
      fun x => a^2 * weight (Z x)^2 - (2*a) * (weight (Z x)*gain (Z x)*H x) +
        gain (Z x)^2 * H x^2 := by funext; ring
  rw [heq]
  refine ⟨(hfirst.sub hmid).add hlast, ?_⟩
  rw [integral_add hdiff hlast, integral_sub hfirst hmid,
    integral_const_mul, integral_const_mul,
    h₁.integral_fun_mul_eq_mul_integral hwt.aestronglyMeasurable hI.aestronglyMeasurable,
    h₂.integral_fun_mul_eq_mul_integral htt.aestronglyMeasurable hI₂.aestronglyMeasurable, hMean]
  have ha : (∫ x, weight (Z x)^2 ∂μ) = A :=
    hLaw.integral_comp (f := fun z => weight z^2) (by unfold weight; fun_prop)
  have hb : (∫ x, gain (Z x)^2 ∂μ) = B :=
    hLaw.integral_comp (f := fun z => gain z^2) (by unfold gain weight; fun_prop)
  simp [ha,hb]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma unit_law (u : E) (hu : ‖u‖ = 1) :
    HasLaw (fun g : E => ⟪u,g⟫) (gaussianReal 0 1) (stdGaussian E) := by
  refine ⟨by fun_prop, ?_⟩
  change (stdGaussian E).map (innerSL ℝ u) = _
  rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hu]
  norm_num

lemma orthogonal_independent (u v : E) (h : ⟪u,v⟫ = 0) :
    IndepFun (fun g : E => ⟪u,g⟫) (fun g : E => ⟪v,g⟫) (stdGaussian E) := by
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero
  · exact IsGaussian.hasGaussianLaw_id.map ((innerSL ℝ u).prod (innerSL ℝ v))
  · rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
    exact h

lemma inner_second_moment (v : E) :
    ∫ g : E, ⟪v,g⟫ ^ 2 ∂stdGaussian E = ‖v‖^2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian, innerSL_apply_norm] at h
  simpa using h

lemma row_trial (u v : E) (hu : ‖u‖ = 1) :
    Integrable (fun g : E => (⟪v,u⟫ - gain ⟪u,g⟫ * ⟪v,g⟫)^2) (stdGaussian E) ∧
    (∫ g : E, (⟪v,u⟫ - gain ⟪u,g⟫ * ⟪v,g⟫)^2 ∂stdGaussian E) ≤ A * ‖v‖^2 := by
  let a := ⟪v,u⟫
  let w := v - a • u
  have hw : ⟪u,w⟫ = 0 := by simp [w, a, inner_sub_right, real_inner_smul_right, hu, real_inner_comm u v]
  have hws : ‖w‖^2 = ‖v‖^2 - a^2 := by
    simp [w, norm_sub_sq_real, norm_smul, hu, real_inner_smul_right, Real.norm_eq_abs, sq_abs, a]
    ring
  have hg : HasGaussianLaw (fun g : E => ⟪w,g⟫) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map (innerSL ℝ w)
  have h := independent_trial (Z := fun g : E => ⟪u,g⟫) (H := fun g : E => ⟪w,g⟫)
    (by fun_prop) (unit_law u hu) (orthogonal_independent u w hw)
    hg.integrable hg.memLp_two.integrable_sq (integral_strongDual_stdGaussian (innerSL ℝ w)) a
  have heq (g : E) : a * weight ⟪u,g⟫ - gain ⟪u,g⟫ * ⟪w,g⟫ =
      ⟪v,u⟫ - gain ⟪u,g⟫ * ⟪v,g⟫ := by
    simp only [w, a, inner_sub_left, real_inner_smul_left, gain, weight]
    field_simp
    ring
  simp_rw [heq] at h
  refine ⟨h.1, h.2.trans_le ?_⟩
  rw [inner_second_moment]
  rw [show ‖v‖^2 = a^2 + ‖w‖^2 by linarith]
  nlinarith only [mul_le_mul_of_nonneg_right constants_order (sq_nonneg ‖w‖)]

variable {n : ℕ}

noncomputable abbrev grid (n : ℕ) := Measure.pi (fun _ : Fin n => normal)

lemma lift_inner (v w : Fin n → ℝ) : ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ = v ⬝ᵥ w := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma lift_norm_sq (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖^2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, lift_inner]

lemma lift_law : HasLaw (WithLp.toLp 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) (grid n) :=
  ⟨(WithLp.measurable_toLp _ _).aemeasurable, map_pi_eq_stdGaussian⟩

lemma norm_one (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) : ‖WithLp.toLp 2 u‖ = 1 := by
  nlinarith [lift_norm_sq u, norm_nonneg (WithLp.toLp 2 u)]

lemma coordinate_law (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) :
    HasLaw (fun g => u ⬝ᵥ g) normal (grid n) := by
  simpa only [lift_inner] using (unit_law _ (norm_one u hu)).fun_comp lift_law

lemma coordinate_row (u v : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) :
    Integrable (fun g => (v ⬝ᵥ u - gain (u ⬝ᵥ g) * (v ⬝ᵥ g))^2) (grid n) ∧
    (∫ g, (v ⬝ᵥ u - gain (u ⬝ᵥ g) * (v ⬝ᵥ g))^2 ∂grid n) ≤ A*(v ⬝ᵥ v) := by
  let F := fun g : EuclideanSpace ℝ (Fin n) =>
    (⟪WithLp.toLp 2 v, WithLp.toLp 2 u⟫ - gain ⟪WithLp.toLp 2 u,g⟫ * ⟪WithLp.toLp 2 v,g⟫)^2
  have hm : Measurable F := by unfold F gain weight; fun_prop
  obtain ⟨hi,hb⟩ := row_trial _ (WithLp.toLp 2 v) (norm_one u hu)
  have hi' : Integrable F ((grid n).map (WithLp.toLp 2)) := by rw [map_pi_eq_stdGaussian]; exact hi
  have h := (integrable_map_measure hm.aestronglyMeasurable lift_law.aemeasurable).mp hi'
  have he := lift_law.integral_comp (f := F) hm.aestronglyMeasurable
  change (∫ g, F g ∂stdGaussian _) ≤ _ at hb
  simpa only [F, Function.comp_def, lift_inner, lift_norm_sq] using And.intro h (he.trans_le hb)

noncomputable def bil (X : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :=
  (X *ᵥ u) ⬝ᵥ v

noncomputable def posterior (X : Matrix (Fin n) (Fin n) ℝ) (u g : Fin n → ℝ) :=
  bil X u u - (bil X u g)^2 / (1 + bil X g g)

lemma bil_nonneg {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (g : Fin n → ℝ) :
    0 ≤ bil X g g := by simpa [bil, dotProduct_comm] using hX.dotProduct_mulVec_nonneg g

lemma bil_swap {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u v : Fin n → ℝ) :
    bil X u v = bil X v u := by
  have ht : Xᵀ = X := by simpa [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  simpa only [bil, ht, dotProduct_comm v, dotProduct_comm u] using dotProduct_transpose_mulVec X v u

lemma trial_gap {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u g : Fin n → ℝ) (t : ℝ) :
    bil X (u-t•g) (u-t•g) + t^2 - posterior X u g =
      (1+bil X g g)*(t-bil X u g/(1+bil X g g))^2 := by
  have hd : 0 < 1 + bil X g g := by linarith [bil_nonneg hX g]
  have hs := bil_swap hX u g
  unfold posterior bil at *
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  rw [hs]
  ring

lemma optimizer {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u g : Fin n → ℝ) :
    let t := bil X u g/(1+bil X g g)
    posterior X u g = bil X (u-t•g) (u-t•g) + t^2 := by
  dsimp only
  have h := trial_gap hX u g (bil X u g/(1+bil X g g))
  simpa using (sub_eq_zero.mp (by simpa using h)).symm

lemma posterior_bounds {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u g : Fin n → ℝ) :
    0 ≤ posterior X u g ∧ posterior X u g ≤ bil X u u := by
  constructor
  · rw [optimizer hX u g]
    exact add_nonneg (bil_nonneg hX _) (sq_nonneg _)
  · unfold posterior
    have := bil_nonneg hX g
    exact sub_le_self _ (by positivity)

lemma objective_integral {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u : Fin n → ℝ) :
    OMA.S_mo_481920.objective u X = ∫ g, posterior X u g ∂grid n := by
  have hi : Integrable (fun g => (bil X u g)^2/(1+bil X g g)) (grid n) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (bil X u u) ?_
    · simp only [bil, Matrix.mulVec, dotProduct]
      fun_prop
    filter_upwards [] with g
    have hn := bil_nonneg hX g
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [show 0 ≤ bil X u u - (bil X u g)^2/(1+bil X g g) from (posterior_bounds hX u g).1]
  unfold posterior
  rw [integral_sub (integrable_const (bil X u u)) hi]
  simp [OMA.S_mo_481920.objective, bil, grid]

lemma integrable_posterior {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u : Fin n → ℝ) :
    Integrable (posterior X u) (grid n) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (bil X u u) ?_
  · change Measurable (fun g => bil X u u - (bil X u g)^2/(1+bil X g g))
    simp only [bil, Matrix.mulVec, dotProduct]
    fun_prop
  · filter_upwards [] with g
    simpa only [Real.norm_eq_abs, abs_of_nonneg (posterior_bounds hX u g).1] using (posterior_bounds hX u g).2

lemma gram_bil (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    bil (Dᵀ * D) v v = ∑ i, (D i ⬝ᵥ v)^2 := by
  rw [bil, ← mulVec_mulVec, dotProduct_comm _ v, dotProduct_transpose_mulVec]
  simp only [sq]
  rfl

lemma gram_trace (D : Matrix (Fin n) (Fin n) ℝ) :
    (Dᵀ * D).trace = ∑ i, D i ⬝ᵥ D i := by
  rw [Matrix.trace_mul_comm]
  rfl

lemma trial_le {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (u g : Fin n → ℝ) (t : ℝ) :
    posterior X u g ≤ bil X (u-t•g) (u-t•g) + t^2 := by
  have hg := trial_gap hX u g t
  have hpos : 0 ≤ 1+bil X g g := by linarith [bil_nonneg hX g]
  linarith only [hg, mul_nonneg hpos (sq_nonneg (t-bil X u g/(1+bil X g g)))]

open scoped MatrixOrder Matrix.Norms.L2Operator

lemma upper {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (ht : X.trace = 1)
    (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) :
    OMA.S_mo_481920.objective u X ≤ ∫ z : ℝ, 1/(1+z^2) ∂normal := by
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have hgram : X = Dᵀ * D := by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hD
  let r := fun (i : Fin n) (g : Fin n → ℝ) => (D i ⬝ᵥ u - gain (u ⬝ᵥ g)*(D i ⬝ᵥ g))^2
  have hrows (i : Fin n) : Integrable (r i) (grid n) ∧ (∫ g, r i g ∂grid n) ≤ A*(D i ⬝ᵥ D i) :=
    coordinate_row u (D i) hu
  have hs : Integrable (fun g => ∑ i, r i g) (grid n) := integrable_finsetSum _ fun i _ => (hrows i).1
  have hm : Measurable (fun g => u ⬝ᵥ g) := by unfold dotProduct; fun_prop
  have hi := integrable_sq_gain (μ := grid n) hm
  have hb : (∫ g, gain (u ⬝ᵥ g)^2 ∂grid n) = B :=
    (coordinate_law u hu).integral_comp (f := fun z => gain z^2) (by unfold gain weight; fun_prop)
  have hpoint (g : Fin n → ℝ) : posterior X u g ≤ (∑ i, r i g) + gain (u ⬝ᵥ g)^2 := by
    apply (trial_le hX u g (gain (u ⬝ᵥ g))).trans_eq
    rw [hgram, gram_bil]
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  calc
    OMA.S_mo_481920.objective u X = _ := objective_integral hX u
    _ ≤ ∫ g, (∑ i, r i g) + gain (u ⬝ᵥ g)^2 ∂grid n := integral_mono (integrable_posterior hX u) (hs.add hi) hpoint
    _ = (∑ i, ∫ g, r i g ∂grid n) + B := by rw [integral_add hs hi, integral_finsetSum _ (fun i _ => (hrows i).1), hb]
    _ ≤ (∑ i, A*(D i ⬝ᵥ D i)) + B := by gcongr with i; exact (hrows i).2
    _ = A+B := by rw [← Finset.mul_sum, ← gram_trace D, ← hgram, ht, mul_one]
    _ = _ := constants_sum

lemma projection_bil (u v : Fin n → ℝ) : bil (vecMulVec u u) v v = (u ⬝ᵥ v)^2 := by
  rw [bil, vecMulVec_mulVec, smul_dotProduct, MulOpposite.smul_eq_mul_unop, sq]
  rfl

lemma scalar_lower (z t : ℝ) : weight z ≤ (1-t*z)^2 + t^2 := by
  unfold weight
  have hpos : 0 < 1+z^2 := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith only [sq_nonneg ((1+z^2)*t-z)]

noncomputable def regularize (u : Fin n → ℝ) (d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1-d) • vecMulVec u u + (d/(n : ℝ)) • 1

lemma regularize_properties (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    (regularize u d).PosDef ∧ (regularize u d).trace = 1 := by
  have hn : (0 : ℝ) < n := by
    by_cases he : n = 0
    · subst n
      simp [dotProduct] at hu
    · exact_mod_cast Nat.pos_of_ne_zero he
  have hp : (vecMulVec u u).PosSemidef := by simpa using posSemidef_vecMulVec_self_star u
  constructor
  · exact PosDef.posSemidef_add (hp.smul (sub_nonneg.mpr hd'.le)) (PosDef.one.smul (div_pos hd hn))
  · simp only [regularize, trace_add, trace_smul, trace_vecMulVec, hu, trace_one,
      Fintype.card_fin, smul_eq_mul, mul_one]
    field_simp
    ring

lemma regularize_lower (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) (g : Fin n → ℝ)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    (1-d)*weight (u ⬝ᵥ g) ≤ posterior (regularize u d) u g := by
  let X := regularize u d
  have hX : X.PosSemidef := (regularize_properties u hu hd hd').1.posSemidef
  let t := bil X u g / (1+bil X g g)
  let v := u-t•g
  have hv : u ⬝ᵥ v = 1-t*(u ⬝ᵥ g) := by simp [v, dotProduct_sub, dotProduct_smul, hu]
  have he : bil X v v = (1-d)*(1-t*(u ⬝ᵥ g))^2 + (d/(n : ℝ))*(v ⬝ᵥ v) := by
    change bil (regularize u d) v v = _
    simp only [regularize, bil, add_mulVec, smul_mulVec, one_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [show (vecMulVec u u *ᵥ v) ⬝ᵥ v = (u ⬝ᵥ v)^2 from projection_bil u v, hv]
  have hv₀ : 0 ≤ v ⬝ᵥ v := by rw [← lift_norm_sq]; positivity
  have hd₀ : 0 ≤ d/(n : ℝ) := by positivity
  change (1-d)*weight (u ⬝ᵥ g) ≤ posterior X u g
  calc
    _ ≤ (1-d)*((1-t*(u ⬝ᵥ g))^2 + t^2) :=
      mul_le_mul_of_nonneg_left (scalar_lower _ t) (sub_nonneg.mpr hd'.le)
    _ ≤ bil X v v + t^2 := by rw [he]; nlinarith only [mul_nonneg hd₀ hv₀, mul_nonneg hd.le (sq_nonneg t)]
    _ = _ := (optimizer hX u g).symm

noncomputable def value : ℝ := ∫ z : ℝ, weight z ∂normal

lemma weight_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) : Integrable (fun x => weight (Z x)) μ := by
  refine Integrable.of_bound (by unfold weight; fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (weight_bounds _).1] using (weight_bounds (Z x)).2

lemma value_le_one : value ≤ 1 := by
  have h := integral_mono (weight_integrable (μ := normal) (Z := fun z : ℝ => z) measurable_id)
    (integrable_const (1 : ℝ)) (fun z => (weight_bounds z).2)
  simpa [value] using h

lemma lower (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    (1-d)*value ≤ OMA.S_mo_481920.objective u (regularize u d) := by
  have hX := (regularize_properties u hu hd hd').1.posSemidef
  have hm : Measurable (fun g => u ⬝ᵥ g) := by unfold dotProduct; fun_prop
  have he : (∫ g, weight (u ⬝ᵥ g) ∂grid n) = value :=
    (coordinate_law u hu).integral_comp (f := weight) (by unfold weight; fun_prop)
  rw [objective_integral hX, ← he, ← integral_const_mul]
  exact integral_mono ((weight_integrable hm).const_mul (1-d)) (integrable_posterior hX u)
    (fun g => regularize_lower u hu g hd hd')

end GaussianQuadratic

open GaussianQuadratic

theorem OMA.solution : type_of% @OMA.S_mo_481920.main := by
  intro n u hu
  let S := {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ X.trace = 1 ∧ v = OMA.S_mo_481920.objective u X}
  change sSup S = _
  have hc : (∫ z : ℝ, 1/(1+z^2) ∂normal) = value := by simp only [value, weight, one_div]
  rw [hc]
  have hb (v : ℝ) (hv : v ∈ S) : v ≤ value := by
    obtain ⟨X,hX,ht,rfl⟩ := hv
    exact (upper hX.posSemidef ht u hu).trans_eq hc
  have hmem {d : ℝ} (hd : 0 < d) (hd' : d < 1) : OMA.S_mo_481920.objective u (regularize u d) ∈ S :=
    ⟨regularize u d, (regularize_properties u hu hd hd').1, (regularize_properties u hu hd hd').2, rfl⟩
  refine le_antisymm (csSup_le ⟨_, hmem (d := 1/2) (by norm_num) (by norm_num)⟩ hb) ?_
  apply le_of_forall_pos_sub_le
  intro ε hε
  let d := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd' : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hde : d ≤ ε := (min_le_left _ _).trans (by linarith)
  have hv := mul_le_mul_of_nonneg_left value_le_one hd.le
  calc
    value-ε ≤ (1-d)*value := by linarith
    _ ≤ _ := lower u hu hd hd'
    _ ≤ sSup S := le_csSup ⟨value,hb⟩ (hmem hd hd')
