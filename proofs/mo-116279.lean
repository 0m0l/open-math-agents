import OMAStatements.S_mo_116279

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace OMAAux

noncomputable section

abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

def gZ (n : ℕ) : ℝ := ∫ v : EE n, Real.exp (-(1/2:ℝ) * ‖v‖^2)

lemma gZ_pos (n : ℕ) : 0 < gZ n := by
  unfold gZ
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  positivity

def gρ (n : ℕ) (v : EE n) : ℝ := (gZ n)⁻¹ * Real.exp (-(1/2:ℝ) * ‖v‖^2)

lemma integrable_gauss (n : ℕ) : Integrable (fun v : EE n => Real.exp (-(1/2:ℝ) * ‖v‖^2)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EE n) (b := (1/2 : ℂ))
    (by norm_num) 0 0).norm
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  norm_cast

lemma gρ_measurable (n : ℕ) : Measurable (gρ n) := by
  unfold gρ; fun_prop

def gν (n : ℕ) : Measure (EE n) := volume.withDensity (fun v => ENNReal.ofReal (gρ n v))

instance (n : ℕ) : IsFiniteMeasure (gν n) := by
  unfold gν
  apply isFiniteMeasure_withDensity_ofReal
  exact ((integrable_gauss n).const_mul _).hasFiniteIntegral

lemma charFun_gν (n : ℕ) (t : EE n) : charFun (gν n) t = Complex.exp (-‖t‖^2/2) := by
  rw [charFun_apply]
  unfold gν
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure (EE n)))
    (f := fun v => Real.toNNReal (gρ n v)) (gρ_measurable n).real_toNNReal
    (fun x => Complex.exp (inner ℝ x t * Complex.I))
  simp only [ENNReal.ofReal] 
  rw [this]
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EE n) (b := (1/2 : ℂ)) (by norm_num) Complex.I t
  have h2 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := EE n) (b := (1/2 : ℂ)) (by norm_num)
  have h3 : ((gZ n : ℝ) : ℂ) = ∫ v : EE n, Complex.exp (-(1/2:ℂ) * ‖v‖^2) := by
    unfold gZ
    rw [← integral_complex_ofReal]
    congr 1; ext v; push_cast; ring_nf
  have hZ : ((gZ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gZ_pos n).ne'
  have h4 : ∀ x : EE n, (Real.toNNReal (gρ n x)) • Complex.exp (inner ℝ x t * Complex.I)
      = ((gZ n : ℝ) : ℂ)⁻¹ * Complex.exp (-(1/2:ℂ) * ‖x‖^2 + Complex.I * inner ℝ t x) := by
    intro x
    have hpos : 0 ≤ gρ n x := by unfold gρ; have := gZ_pos n; positivity
    rw [NNReal.smul_def, Real.coe_toNNReal _ hpos]
    unfold gρ
    rw [Complex.real_smul]
    push_cast
    rw [mul_assoc, ← Complex.exp_add, real_inner_comm]
    ring_nf
  simp_rw [h4]
  rw [integral_const_mul, h1, ← h2, ← h3]
  field_simp
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

lemma stdGaussian_eq_gν (n : ℕ) : stdGaussian (EE n) = gν n :=
  Measure.ext_of_charFun (by ext t; rw [charFun_stdGaussian, charFun_gν])

def gK (n : ℕ) : ℝ := n * (volume : Measure (EE n)).real (Metric.ball 0 1) * (gZ n)⁻¹

lemma integral_smul_gν (n : ℕ) (f : EE n → ℝ) :
    ∫ v, f v ∂stdGaussian (EE n) = ∫ v, gρ n v * f v := by
  rw [stdGaussian_eq_gν]
  unfold gν
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure (EE n)))
    (f := fun v => Real.toNNReal (gρ n v)) (gρ_measurable n).real_toNNReal f
  simp only [ENNReal.ofReal]
  rw [this]
  congr 1; ext v
  have hpos : 0 ≤ gρ n v := by unfold gρ; have := gZ_pos n; positivity
  rw [NNReal.smul_def, Real.coe_toNNReal _ hpos, smul_eq_mul]

lemma integrable_iff_gν (n : ℕ) (f : EE n → ℝ) :
    Integrable f (stdGaussian (EE n)) ↔ Integrable (fun v => gρ n v * f v) := by
  rw [stdGaussian_eq_gν]
  unfold gν
  have := integrable_withDensity_iff_integrable_smul (μ := (volume : Measure (EE n)))
    (f := fun v => Real.toNNReal (gρ n v)) (gρ_measurable n).real_toNNReal (g := f)
  simp only [ENNReal.ofReal]
  rw [this]
  apply integrable_congr
  refine Filter.Eventually.of_forall fun v => ?_
  have hpos : 0 ≤ gρ n v := by unfold gρ; have := gZ_pos n; positivity
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ hpos, smul_eq_mul]

lemma radial_integral (n : ℕ) [NeZero n] (g : ℝ → ℝ) :
    ∫ v, g ‖v‖ ∂stdGaussian (EE n) =
      gK n * ∫ y in Set.Ioi (0:ℝ), y ^ (n - 1) * (Real.exp (-(1/2:ℝ) * y^2) * g y) := by
  rw [integral_smul_gν]
  have := integral_fun_norm_addHaar (μ := (volume : Measure (EE n)))
    (fun y => (gZ n)⁻¹ * (Real.exp (-(1/2:ℝ) * y^2) * g y))
  simp only [gρ, finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul] at this ⊢
  simp_rw [mul_assoc]
  rw [this, gK]
  simp_rw [mul_left_comm _ (gZ n)⁻¹]
  rw [integral_const_mul]
  ring

lemma radial_integrable (n : ℕ) [NeZero n] (g : ℝ → ℝ) :
    Integrable (fun v => g ‖v‖) (stdGaussian (EE n)) ↔
      IntegrableOn (fun y => y ^ (n - 1) * (Real.exp (-(1/2:ℝ) * y^2) * g y)) (Set.Ioi (0:ℝ)) := by
  rw [integrable_iff_gν]
  have := integrable_fun_norm_addHaar (μ := (volume : Measure (EE n)))
    (f := fun y => (gZ n)⁻¹ * (Real.exp (-(1/2:ℝ) * y^2) * g y))
  simp only [gρ, finrank_euclideanSpace_fin, smul_eq_mul] at this ⊢
  simp_rw [mul_assoc]
  rw [this]
  simp_rw [mul_left_comm _ (gZ n)⁻¹]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero (gZ_pos n).ne')) _

lemma ioi_integrableOn_iff (a : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ a * Real.exp (-(1/2:ℝ) * y^2)) (Set.Ioi 0) ↔ -1 < a := by
  constructor
  · intro h
    by_contra ha
    push Not at ha
    have h1 : IntegrableOn (fun y : ℝ => y ^ a * Real.exp (-(1/2:ℝ) * y^2)) (Set.Ioo 0 1) :=
      h.mono_set Set.Ioo_subset_Ioi_self
    have h2 : IntegrableOn (fun y : ℝ => y ^ a) (Set.Ioo 0 1) := by
      refine (h1.const_mul (Real.exp (1/2))).mono' ?_ ?_
      · exact (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx.1))).aestronglyMeasurable
          measurableSet_Ioo
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        have hy0 : 0 < y := hy.1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
        have : 1 ≤ Real.exp (1/2) * Real.exp (-(1/2:ℝ) * y^2) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith [hy.2, hy.1]
        have hp := Real.rpow_nonneg hy0.le a
        nlinarith
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h2
    linarith
  · intro ha
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) ha

lemma ioi_integral (a : ℝ) (ha : -1 < a) :
    ∫ y in Set.Ioi (0:ℝ), y ^ a * Real.exp (-(1/2:ℝ) * y^2) =
      (1/2:ℝ) ^ (-(a+1)/2) * (1/2) * Real.Gamma ((a+1)/2) := by
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := a) (b := 1/2) (by norm_num) ha (by norm_num)
  simp only [Real.rpow_two] at this
  rw [this]

lemma ioi_ratio (n : ℕ) (hn : 3 ≤ n) :
    (∫ y in Set.Ioi (0:ℝ), y ^ ((n:ℝ) - 3) * Real.exp (-(1/2:ℝ) * y^2)) =
      (∫ y in Set.Ioi (0:ℝ), y ^ ((n:ℝ) - 1) * Real.exp (-(1/2:ℝ) * y^2)) / ((n:ℝ) - 2) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [ioi_integral _ (by linarith), ioi_integral _ (by linarith)]
  have e1 : ((n:ℝ) - 1 + 1) / 2 = ((n:ℝ) - 3 + 1) / 2 + 1 := by ring
  have e2 : -((n:ℝ) - 1 + 1) / 2 = -((n:ℝ) - 3 + 1) / 2 + (-1) := by ring
  rw [e1, e2, Real.Gamma_add_one (by linarith), Real.rpow_add (by norm_num), Real.rpow_neg_one]
  have hg : 0 < Real.Gamma (((n:ℝ) - 3 + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hp : 0 < (1/2:ℝ) ^ (-((n:ℝ) - 3 + 1) / 2) := by positivity
  have hn2 : (n:ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring_nf

lemma radial_pow_eqOn (n : ℕ) [NeZero n] (p : ℕ) :
    Set.EqOn (fun y : ℝ => y ^ (n - 1) * (Real.exp (-(1/2:ℝ) * y^2) * (y⁻¹) ^ p))
      (fun y : ℝ => y ^ ((n:ℝ) - 1 - p) * Real.exp (-(1/2:ℝ) * y^2)) (Set.Ioi 0) := by
  intro y hy
  have hy0 : 0 < y := hy
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  simp only
  rw [Real.rpow_sub hy0, ← Real.rpow_natCast y (n-1), Nat.cast_sub hn, Real.rpow_natCast, inv_pow]
  push_cast
  field_simp

lemma radial_pow_integrable (n : ℕ) [NeZero n] (p : ℕ) :
    Integrable (fun z : EE n => ‖z‖⁻¹ ^ p) (stdGaussian (EE n)) ↔ -1 < (n:ℝ) - 1 - p := by
  rw [radial_integrable n (fun y => y⁻¹ ^ p), integrableOn_congr_fun (radial_pow_eqOn n p) measurableSet_Ioi,
    ioi_integrableOn_iff]

lemma radial_pow_integral (n : ℕ) [NeZero n] (p : ℕ) :
    ∫ z, ‖z‖⁻¹ ^ p ∂(stdGaussian (EE n)) =
      gK n * ∫ y in Set.Ioi (0:ℝ), y ^ ((n:ℝ) - 1 - p) * Real.exp (-(1/2:ℝ) * y^2) := by
  rw [radial_integral n (fun y => y⁻¹ ^ p), setIntegral_congr_fun measurableSet_Ioi (radial_pow_eqOn n p)]

lemma gauss_inv_sq (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∫ z, ‖z‖⁻¹ ^ 2 ∂(stdGaussian (EE n)) = 1 / ((n:ℝ) - 2) := by
  have h0 := radial_pow_integral n 0
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, Nat.cast_zero, sub_zero] at h0
  rw [radial_pow_integral n 2]
  have : ((n:ℝ) - 1 - ((2:ℕ):ℝ)) = (n:ℝ) - 3 := by push_cast; ring
  rw [this, ioi_ratio n hn, mul_div_assoc', ← h0]

lemma map_coisometry {d n : ℕ} (L : EE d →L[ℝ] EE n) (A : EE n → EE d)
    (hA : ∀ x t, inner ℝ (L x) t = inner ℝ x (A t)) (hn : ∀ t, ‖A t‖ = ‖t‖) :
    (stdGaussian (EE d)).map L = stdGaussian (EE n) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map L.continuous.measurable.aemeasurable
    (by fun_prop), charFun_stdGaussian]
  simp_rw [hA]
  rw [← charFun_apply, charFun_stdGaussian, hn]

def projIso {d : ℕ} (K : Submodule ℝ (EE d)) {n : ℕ} (h : Module.finrank ℝ K = n) :
    K ≃ₗᵢ[ℝ] EE n :=
  ((stdOrthonormalBasis ℝ K).reindex (finCongr h)).repr

def projL {d : ℕ} (K : Submodule ℝ (EE d)) {n : ℕ} (h : Module.finrank ℝ K = n) :
    EE d →L[ℝ] EE n :=
  (projIso K h).toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto

lemma norm_projL {d : ℕ} (K : Submodule ℝ (EE d)) {n : ℕ} (h : Module.finrank ℝ K = n) (v : EE d) :
    ‖projL K h v‖ = ‖(K.orthogonalProjectionOnto v : EE d)‖ := by
  simp [projL]

lemma map_projL {d : ℕ} (K : Submodule ℝ (EE d)) {n : ℕ} (h : Module.finrank ℝ K = n) :
    (stdGaussian (EE d)).map (projL K h) = stdGaussian (EE n) := by
  apply map_coisometry _ (fun t => ((projIso K h).symm t : EE d))
  · intro x t
    simp only [projL, ContinuousLinearMap.coe_comp, Function.comp_apply]
    change inner ℝ ((projIso K h) (K.orthogonalProjectionOnto x)) t = _
    rw [LinearIsometryEquiv.inner_map_eq_flip,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  · intro t
    exact (projIso K h).symm.norm_map t

lemma stdGaussian_submodule_null {d : ℕ} (W : Submodule ℝ (EE d)) (hW : W ≠ ⊤) :
    stdGaussian (EE d) (W : Set (EE d)) = 0 := by
  rw [stdGaussian_eq_gν]
  exact withDensity_absolutelyContinuous _ _ (Measure.addHaar_submodule volume W hW)

lemma gram_cont (k d : ℕ) :
    Continuous (fun x : Fin k → Fin d → ℝ => Matrix.of x * (Matrix.of x)ᵀ) := by
  have h : Continuous (fun x : Fin k → Fin d → ℝ => (Matrix.of x : Matrix (Fin k) (Fin d) ℝ)) :=
    continuous_id
  exact h.matrix_mul h.matrix_transpose

lemma gram_det_cont (k d : ℕ) :
    Continuous (fun x : Fin k → Fin d → ℝ => (Matrix.of x * (Matrix.of x)ᵀ).det) :=
  (gram_cont k d).matrix_det

lemma pseudoEntry_eq {k d : ℕ} (i : Fin d) (j : Fin k) (x : Fin k → Fin d → ℝ) :
    OMA.S_mo_116279.pseudoEntry i j x =
      ∑ l, x l i * ((Matrix.of x * (Matrix.of x)ᵀ).det)⁻¹ *
        (Matrix.of x * (Matrix.of x)ᵀ).adjugate l j := by
  simp only [OMA.S_mo_116279.pseudoEntry, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma pseudoEntry_measurable {k d : ℕ} (i : Fin d) (j : Fin k) :
    Measurable (OMA.S_mo_116279.pseudoEntry (k := k) (d := d) i j) := by
  have h1 := (gram_det_cont k d).measurable.inv
  have h2 := fun l => ((gram_cont k d).matrix_adjugate.matrix_elem l j).measurable
  rw [show OMA.S_mo_116279.pseudoEntry (k := k) (d := d) i j = fun x => _ from
    funext (pseudoEntry_eq i j)]
  refine Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.mul (Measurable.mul ?_ h1) ?_
  · exact (measurable_pi_apply i).comp (measurable_pi_apply l)
  · exact h2 l

lemma gram_det_ne_zero_iff {k d : ℕ} (x : Fin k → Fin d → ℝ) :
    (Matrix.of x * (Matrix.of x)ᵀ).det ≠ 0 ↔ LinearIndependent ℝ x := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit,
    linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span]
  have h1 := Matrix.rank_self_mul_transpose (Matrix.of x)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row] at h1
  simp only [Set.finrank]
  rw [h1]
  rfl

def Wsp {m d : ℕ} (x : Fin (m+1) → Fin d → ℝ) (j : Fin (m+1)) : Submodule ℝ (EE d) :=
  Submodule.span ℝ (Set.range fun l : Fin m => WithLp.toLp 2 (x (j.succAbove l)))

lemma col_norm_sq {m d : ℕ} (x : Fin (m+1) → Fin d → ℝ) (j : Fin (m+1))
    (hx : LinearIndependent ℝ x) :
    ∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2 =
      ‖(((Wsp x j)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (x j)) : EE d))‖⁻¹ ^ 2 := by
  set G := Matrix.of x * (Matrix.of x)ᵀ with hGdef
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr ((gram_det_ne_zero_iff x).mpr hx)
  set M := G⁻¹ with hM
  set W := Wsp x j with hW
  set c : EE d := WithLp.toLp 2 (fun i => OMA.S_mo_116279.pseudoEntry i j x) with hc
  have hpe : ∀ i, OMA.S_mo_116279.pseudoEntry i j x = ∑ l, M l j * x l i := by
    intro i
    simp only [OMA.S_mo_116279.pseudoEntry, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, hM, hGdef]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hc_sum : c = ∑ l, M l j • WithLp.toLp 2 (x l) := by
    ext i
    simp [hc, hpe]
  have hinner : ∀ l, inner ℝ (WithLp.toLp 2 (x l) : EE d) c = if l = j then 1 else 0 := by
    intro l
    have h1 : inner ℝ (WithLp.toLp 2 (x l) : EE d) c = (Matrix.of x * ((Matrix.of x)ᵀ * M)) l j := by
      rw [PiLp.inner_apply]
      simp only [hc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.toLp_apply,
        OMA.S_mo_116279.pseudoEntry, RCLike.inner_apply, conj_trivial]
      rw [← hGdef, ← hM]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_apply]
  have hcW : c ∈ Wᗮ := by
    have hle : W ≤ (ℝ ∙ c)ᗮ := by
      rw [hW, Wsp, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      simp only [SetLike.mem_coe]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hinner, if_neg (Fin.succAbove_ne j l)]
    exact Submodule.orthogonal_le hle
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self c))
  set K := Wᗮ with hK
  set w : EE d := ∑ l : Fin m, M (j.succAbove l) j • WithLp.toLp 2 (x (j.succAbove l)) with hw
  have hwW : w ∈ W := by
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨l, rfl⟩
  have hdec : c = M j j • WithLp.toLp 2 (x j) + w := by
    rw [hc_sum, Fin.sum_univ_succAbove _ j]
  have hPc : (K.orthogonalProjectionOnto c : EE d) = c := by
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) ⟨c, hcW⟩]
  have hPw : K.orthogonalProjectionOnto w = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal W hwW)
  set p : EE d := (K.orthogonalProjectionOnto (WithLp.toLp 2 (x j)) : EE d) with hp
  have hcp : c = M j j • p := by
    conv_lhs => rw [← hPc, hdec]
    rw [map_add, hPw, add_zero, map_smul]
    rfl
  have hxp : inner ℝ (WithLp.toLp 2 (x j) : EE d) p = ‖p‖ ^ 2 := by
    rw [hp, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (K := K) (K.orthogonalProjectionOnto (WithLp.toLp 2 (x j))), real_inner_self_eq_norm_sq]
    rfl
  have h1 : M j j * ‖p‖ ^ 2 = 1 := by
    have := hinner j
    rw [if_pos rfl, hcp, inner_smul_right, hxp] at this
    exact this
  have hsum : ∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2 = ‖c‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hsum, hcp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hp0 : ‖p‖ ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hM' : M j j = (‖p‖^2)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [inv_pow, hM']
  field_simp

lemma linIndep_insertNth {m d : ℕ} (j : Fin (m+1)) (r : Fin d → ℝ) (y : Fin m → Fin d → ℝ)
    (hy : LinearIndependent ℝ y) (hr : r ∉ Submodule.span ℝ (Set.range y)) :
    LinearIndependent ℝ (Fin.insertNth j r y) := by
  rw [Fintype.linearIndependent_iff] at hy ⊢
  intro g hg
  rw [Fin.sum_univ_succAbove _ j] at hg
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hg
  have hgj : g j = 0 := by
    by_contra hne
    apply hr
    have : r = -(g j)⁻¹ • ∑ l, g (j.succAbove l) • y l := by
      have hS := eq_neg_of_add_eq_zero_right hg
      rw [hS, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨l, rfl⟩
  rw [hgj, zero_smul, zero_add] at hg
  have hrest := hy _ hg
  intro i
  induction i using Fin.succAboveCases j with
  | x => exact hgj
  | p l => exact hrest l

def γd (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (γd d) := by unfold γd; infer_instance

lemma measurable_toLp (d : ℕ) : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EE d) :=
  (PiLp.continuous_toLp 2 _).measurable

lemma γd_map (d : ℕ) : (γd d).map (WithLp.toLp 2) = stdGaussian (EE d) := map_pi_eq_stdGaussian

def Wy {m d : ℕ} (y : Fin m → Fin d → ℝ) : Submodule ℝ (EE d) :=
  Submodule.span ℝ (Set.range fun l => WithLp.toLp 2 (y l))

lemma mem_Wy {m d : ℕ} (y : Fin m → Fin d → ℝ) (r : Fin d → ℝ)
    (hr : r ∈ Submodule.span ℝ (Set.range y)) : WithLp.toLp 2 r ∈ Wy y := by
  have := Submodule.apply_mem_span_image_of_mem_span
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap) hr
  have h2 : (fun l => (WithLp.toLp 2 (y l) : EE d)) =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm ∘ y := rfl
  rw [Wy, h2, Set.range_comp]
  exact this

lemma slice_null {m d : ℕ} (hm : m < d) (y : Fin m → Fin d → ℝ) :
    γd d {r | WithLp.toLp 2 r ∈ (Wy y : Set (EE d))} = 0 := by
  have hW : Wy y ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := ℝ) (fun l => (WithLp.toLp 2 (y l) : EE d))
    simp only [Set.finrank] at h1
    rw [← Wy, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
    omega
  have hmeas : MeasurableSet (Wy y : Set (EE d)) :=
    (Submodule.closed_of_finiteDimensional _).measurableSet
  rw [show {r | WithLp.toLp 2 r ∈ (Wy y : Set (EE d))} = WithLp.toLp 2 ⁻¹' (Wy y : Set (EE d)) from rfl,
    ← Measure.map_apply (measurable_toLp d) hmeas, γd_map]
  exact stdGaussian_submodule_null _ hW

lemma piFinSuccAbove_symm_apply' {m d : ℕ} (j : Fin (m+1)) (r : Fin d → ℝ) (y : Fin m → Fin d → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin d → ℝ) j).symm (r, y) =
      Fin.insertNth j r y := rfl

lemma ae_linIndep (d : ℕ) : ∀ m, m ≤ d →
    ∀ᵐ y ∂(Measure.pi fun _ : Fin m => γd d), LinearIndependent ℝ y := by
  intro m
  induction m with
  | zero => intro _; exact Filter.Eventually.of_forall fun y => linearIndependent_empty_type
  | succ m ih =>
    intro hm
    have hB : MeasurableSet {x : Fin (m+1) → Fin d → ℝ | (Matrix.of x * (Matrix.of x)ᵀ).det = 0} :=
      (isClosed_eq (gram_det_cont (m+1) d) continuous_const).measurableSet
    rw [ae_iff]
    have hset : {a : Fin (m+1) → Fin d → ℝ | ¬LinearIndependent ℝ a} =
        {x | (Matrix.of x * (Matrix.of x)ᵀ).det = 0} := by
      ext x; simp only [Set.mem_setOf_eq, ← gram_det_ne_zero_iff, not_not]
    rw [hset]
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => γd d) 0
    rw [← (hmp.symm _).measure_preimage hB.nullMeasurableSet]
    rw [Measure.prod_apply_symm (hB.preimage (MeasurableEquiv.measurable _))]
    have hnull : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => γd d),
        γd d ((fun r => (r, y)) ⁻¹' ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m+1) => Fin d → ℝ) 0).symm ⁻¹'
          {x | (Matrix.of x * (Matrix.of x)ᵀ).det = 0})) = 0 := by
      filter_upwards [ih (by omega)] with y hy
      refine measure_mono_null ?_ (slice_null (by omega) y)
      intro r hr
      simp only [Set.mem_preimage, Set.mem_setOf_eq, piFinSuccAbove_symm_apply'] at hr ⊢
      by_contra hW
      have hind := linIndep_insertNth 0 r y hy (fun h => hW (mem_Wy y r h))
      exact (gram_det_ne_zero_iff _).mpr hind hr
    rw [lintegral_congr_ae hnull, lintegral_zero]

lemma Wsp_insertNth {m d : ℕ} (j : Fin (m+1)) (r : Fin d → ℝ) (y : Fin m → Fin d → ℝ) :
    Wsp (Fin.insertNth j r y) j = Wy y := by
  simp [Wsp, Wy, Fin.insertNth_apply_succAbove]

lemma finrank_Wy_orth {m d : ℕ} (hm : m ≤ d) (y : Fin m → Fin d → ℝ) (hy : LinearIndependent ℝ y) :
    Module.finrank ℝ (Wy y)ᗮ = d - m := by
  apply Submodule.finrank_add_finrank_orthogonal'
  have hli : LinearIndependent ℝ (fun l => (WithLp.toLp 2 (y l) : EE d)) :=
    hy.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)
  rw [Wy, finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  omega

lemma key {m d : ℕ} (hm : m < d) (j : Fin (m+1)) (G : ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ x, G (∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) ∂(Measure.pi fun _ : Fin (m+1) => γd d)
      = ∫⁻ z, G (‖z‖⁻¹ ^ 2) ∂stdGaussian (EE (d - m)) := by
  set H : (Fin (m+1) → Fin d → ℝ) → ENNReal :=
    fun x => G (∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) with hHdef
  have hH : Measurable H :=
    hG.comp (Finset.measurable_sum _ fun i _ => (pseudoEntry_measurable i j).pow_const 2)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => γd d) j
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin d → ℝ) j
  rw [← (hmp.symm _).lintegral_comp hH]
  rw [lintegral_prod_symm (fun a => H (e.symm a)) ((hH.comp e.symm.measurable).aemeasurable)]
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => γd d),
      ∫⁻ r, H (e.symm (r, y)) ∂γd d = ∫⁻ z, G (‖z‖⁻¹ ^ 2) ∂stdGaussian (EE (d - m)) := by
    filter_upwards [ae_linIndep d m hm.le] with y hy
    have hK := finrank_Wy_orth hm.le y hy
    set K := (Wy y)ᗮ
    have hmeasP : Measurable (fun v : EE d => G (‖(K.orthogonalProjectionOnto v : EE d)‖⁻¹ ^ 2)) :=
      hG.comp ((continuous_subtype_val.comp
        (K.orthogonalProjectionOnto).continuous).measurable.norm.inv.pow_const 2)
    calc ∫⁻ r, H (e.symm (r, y)) ∂γd d
        = ∫⁻ r, G (‖(K.orthogonalProjectionOnto (WithLp.toLp 2 r) : EE d)‖⁻¹ ^ 2) ∂γd d := by
          apply lintegral_congr_ae
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (slice_null hm y)] with r hr
          have hr' : r ∉ Submodule.span ℝ (Set.range y) := fun h => hr (mem_Wy y r h)
          have hind := linIndep_insertNth j r y hy hr'
          have := col_norm_sq _ j hind
          rw [Wsp_insertNth, Fin.insertNth_apply_same] at this
          show G _ = G _
          rw [piFinSuccAbove_symm_apply', this]
      _ = ∫⁻ v, G (‖(K.orthogonalProjectionOnto v : EE d)‖⁻¹ ^ 2) ∂stdGaussian (EE d) := by
          rw [← γd_map, lintegral_map hmeasP (measurable_toLp d)]
      _ = ∫⁻ v, G (‖projL K hK v‖⁻¹ ^ 2) ∂stdGaussian (EE d) := by
          simp_rw [norm_projL]
      _ = ∫⁻ z, G (‖z‖⁻¹ ^ 2) ∂stdGaussian (EE (d - m)) := by
          rw [← map_projL K hK, lintegral_map (f := fun z : EE (d - m) => G (‖z‖⁻¹ ^ 2))
            (hG.comp (measurable_norm.inv.pow_const 2)) (projL K hK).continuous.measurable]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

end

lemma gram_perm {k d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin k → Fin d → ℝ) :
    Matrix.of (fun l i => x l (σ i)) * (Matrix.of (fun l i => x l (σ i)))ᵀ =
      Matrix.of x * (Matrix.of x)ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Equiv.sum_comp σ (fun i => x a i * x b i)

lemma pe_perm {k d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) (j : Fin k) (x : Fin k → Fin d → ℝ) :
    OMA.S_mo_116279.pseudoEntry i j (fun l i => x l (σ i)) = OMA.S_mo_116279.pseudoEntry (σ i) j x := by
  rw [pseudoEntry_eq, pseudoEntry_eq, gram_perm]

lemma gram_neg {k d : ℕ} (x : Fin k → Fin d → ℝ) :
    Matrix.of (-x) * (Matrix.of (-x))ᵀ = Matrix.of x * (Matrix.of x)ᵀ := by
  ext a b
  simp [Matrix.mul_apply]

lemma pe_neg {k d : ℕ} (i : Fin d) (j : Fin k) (x : Fin k → Fin d → ℝ) :
    OMA.S_mo_116279.pseudoEntry i j (-x) = - OMA.S_mo_116279.pseudoEntry i j x := by
  rw [pseudoEntry_eq, pseudoEntry_eq, gram_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.neg_apply]; ring

lemma mp_perm {k d : ℕ} (σ : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun x : Fin k → Fin d → ℝ => fun l i => x l (σ i))
      (OMA.S_mo_116279.matrixLaw k d) (OMA.S_mo_116279.matrixLaw k d) := by
  have h1 : MeasurePreserving (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ))
      (γd d) (γd d) :=
    measurePreserving_arrowCongr' _ _ _ _ (fun _ => MeasurePreserving.id _)
  have h2 := measurePreserving_arrowCongr' (fun _ : Fin k => γd d) (fun _ : Fin k => γd d)
    (Equiv.refl _) _ (fun _ => h1)
  convert h2 using 1
  · funext x l i; rfl
  · rfl
  · rfl

lemma mp_neg {k d : ℕ} :
    MeasurePreserving (fun x : Fin k → Fin d → ℝ => -x)
      (OMA.S_mo_116279.matrixLaw k d) (OMA.S_mo_116279.matrixLaw k d) := by
  have h0 : MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    simpa using this
  have h1 : MeasurePreserving (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin d)) (MeasurableEquiv.neg ℝ))
      (γd d) (γd d) :=
    measurePreserving_arrowCongr' _ _ _ _ (fun _ => h0)
  have h2 := measurePreserving_arrowCongr' (fun _ : Fin k => γd d) (fun _ : Fin k => γd d)
    (Equiv.refl _) _ (fun _ => h1)
  convert h2 using 1
  · funext x l i; rfl
  · rfl
  · rfl

lemma map_pe_eq {k d : ℕ} (i i' : Fin d) (j : Fin k) :
    (OMA.S_mo_116279.matrixLaw k d).map (OMA.S_mo_116279.pseudoEntry i j) =
      (OMA.S_mo_116279.matrixLaw k d).map (OMA.S_mo_116279.pseudoEntry i' j) := by
  have hp := mp_perm (k := k) (Equiv.swap i' i)
  conv_lhs => rw [← hp.map_eq]
  rw [Measure.map_map (pseudoEntry_measurable i j) hp.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [pe_perm, Equiv.swap_apply_right]


lemma keyL {m d : ℕ} (hm : m < d) (j : Fin (m+1)) (G : ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ x, G (∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) ∂(OMA.S_mo_116279.matrixLaw (m+1) d)
      = ∫⁻ z, G (‖z‖⁻¹ ^ 2) ∂stdGaussian (EE (d - m)) := key hm j G hG

lemma S_meas {m d : ℕ} (j : Fin (m+1)) :
    Measurable (fun x : Fin (m+1) → Fin d → ℝ => ∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) :=
  Finset.measurable_sum _ fun i _ => (pseudoEntry_measurable i j).pow_const 2

lemma pe_integrable {m d : ℕ} (hm : m + 1 < d) (i : Fin d) (j : Fin (m+1)) :
    Integrable (OMA.S_mo_116279.pseudoEntry i j) (OMA.S_mo_116279.matrixLaw (m+1) d) := by
  have : NeZero (d - m) := ⟨by omega⟩
  have hG : Measurable (fun t : ℝ => ENNReal.ofReal (Real.sqrt t)) :=
    ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable
  have h1 := keyL (m := m) (d := d) (by omega) j _ hG
  have hz : Integrable (fun z : EE (d - m) => ‖z‖⁻¹ ^ 1) (stdGaussian (EE (d - m))) := by
    rw [radial_pow_integrable]
    have : (2:ℝ) ≤ ((d - m : ℕ) : ℝ) := by
      have : 2 ≤ d - m := by omega
      exact_mod_cast this
    push_cast; linarith
  have h2 : ∫⁻ z, ENNReal.ofReal (Real.sqrt (‖z‖⁻¹ ^ 2)) ∂stdGaussian (EE (d - m)) ≠ ⊤ := by
    have := hz.lintegral_lt_top
    simp_rw [pow_one] at this
    simp_rw [Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _))]
    exact this.ne
  rw [← h1] at h2
  have hSi := (lintegral_ofReal_ne_top_iff_integrable
    (Real.continuous_sqrt.measurable.comp (S_meas (d := d) j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)).mp h2
  refine hSi.mono' (pseudoEntry_measurable i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => (OMA.S_mo_116279.pseudoEntry i j x)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma pe_mean {k d : ℕ} (i : Fin d) (j : Fin k) :
    ∫ x, OMA.S_mo_116279.pseudoEntry i j x ∂(OMA.S_mo_116279.matrixLaw k d) = 0 := by
  have h := integral_map (μ := OMA.S_mo_116279.matrixLaw k d) mp_neg.measurable.aemeasurable
    (f := OMA.S_mo_116279.pseudoEntry i j) (pseudoEntry_measurable i j).aestronglyMeasurable
  rw [mp_neg.map_eq] at h
  simp_rw [pe_neg, integral_neg] at h
  linarith


instance (k d : ℕ) : IsProbabilityMeasure (OMA.S_mo_116279.matrixLaw k d) := by
  unfold OMA.S_mo_116279.matrixLaw; infer_instance

lemma ofReal_sq_eq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

lemma pe_var {m d : ℕ} (hm : m + 1 < d) (i : Fin d) (j : Fin (m+1)) :
    evariance (OMA.S_mo_116279.pseudoEntry i j) (OMA.S_mo_116279.matrixLaw (m+1) d) =
      if d = m + 1 + 1 then ⊤ else ENNReal.ofReal (1 / ((d : ℝ) * (d - ((m+1 : ℕ) : ℝ) - 1))) := by
  have : NeZero (d - m) := ⟨by omega⟩
  set μ := OMA.S_mo_116279.matrixLaw (m+1) d
  rw [evariance_def' (pseudoEntry_measurable i j).aestronglyMeasurable, pe_mean]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero, tsub_zero]
  have hmeasE : Measurable (fun t : ℝ => ‖t‖ₑ ^ 2) := by fun_prop
  have hsym : ∀ i', ∫⁻ x, ‖OMA.S_mo_116279.pseudoEntry i' j x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, ‖OMA.S_mo_116279.pseudoEntry i j x‖ₑ ^ 2 ∂μ := by
    intro i'
    rw [← lintegral_map (f := fun t : ℝ => ‖t‖ₑ ^ 2) hmeasE (pseudoEntry_measurable i' j),
      ← lintegral_map (f := fun t : ℝ => ‖t‖ₑ ^ 2) hmeasE (pseudoEntry_measurable i j), map_pe_eq i' i]
  have hsum : ∫⁻ x, ENNReal.ofReal (∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) ∂μ =
      (d : ENNReal) * ∫⁻ x, ‖OMA.S_mo_116279.pseudoEntry i j x‖ₑ ^ 2 ∂μ := by
    have hpt : (fun x : Fin (m+1) → Fin d → ℝ => ENNReal.ofReal (∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2)) =
        fun x => ∑ i, ‖OMA.S_mo_116279.pseudoEntry i j x‖ₑ ^ 2 := by
      funext x
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => ofReal_sq_eq _
    rw [hpt, lintegral_finset_sum _ (fun i' _ => (pseudoEntry_measurable i' j).enorm.pow_const 2),
      Finset.sum_congr rfl (fun i' _ => hsym i'), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hC := keyL (m := m) (d := d) (by omega) j ENNReal.ofReal ENNReal.measurable_ofReal
  rw [hC] at hsum
  set T := ∫⁻ x, ‖OMA.S_mo_116279.pseudoEntry i j x‖ₑ ^ 2 ∂μ
  have hd0 : (d : ENNReal) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdt : (d : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top d
  split_ifs with hd
  · have hnot : ¬ Integrable (fun z : EE (d - m) => ‖z‖⁻¹ ^ 2) (stdGaussian (EE (d - m))) := by
      rw [radial_pow_integrable]
      have : d - m = 2 := by omega
      rw [this]; norm_num
    have htop : ∫⁻ z, ENNReal.ofReal (‖z‖⁻¹ ^ 2) ∂stdGaussian (EE (d - m)) = ⊤ := by
      by_contra h
      exact hnot ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (Filter.Eventually.of_forall fun z => by positivity)).mp h)
    rw [htop] at hsum
    rcases ENNReal.mul_eq_top.mp hsum.symm with h | h
    · exact h.2
    · exact absurd h.1 hdt
  · have h3 : 3 ≤ d - m := by omega
    have hint : Integrable (fun z : EE (d - m) => ‖z‖⁻¹ ^ 2) (stdGaussian (EE (d - m))) := by
      rw [radial_pow_integrable]
      have : (3:ℝ) ≤ ((d - m : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z => by positivity), gauss_inv_sq _ h3] at hsum
    have hcast : ((d - m : ℕ) : ℝ) - 2 = (d : ℝ) - ((m+1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hsum
    have hpos : 0 < (d : ℝ) - ((m+1 : ℕ) : ℝ) - 1 := by
      rw [← hcast]
      have : (3:ℝ) ≤ ((d - m : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    rw [← ENNReal.mul_right_inj hd0 hdt, ← hsum]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp


lemma pe_not_gauss {m d : ℕ} (hm : m + 1 < d) (i : Fin d) (j : Fin (m+1)) (a : ℝ) (v : NNReal) :
    (OMA.S_mo_116279.matrixLaw (m+1) d).map (OMA.S_mo_116279.pseudoEntry i j) ≠ gaussianReal a v := by
  intro hg
  have : NeZero (d - m) := ⟨by omega⟩
  set μ := OMA.S_mo_116279.matrixLaw (m+1) d
  obtain ⟨p, hp⟩ : ∃ p, d - m = p + 1 := ⟨d - m - 1, by omega⟩
  have hmeasF : Measurable (fun t : ℝ => ENNReal.ofReal ((t ^ 2) ^ (p+1))) := by fun_prop
  have hfin : ∀ i', ∫⁻ x, ENNReal.ofReal ((OMA.S_mo_116279.pseudoEntry i' j x ^ 2) ^ (p+1)) ∂μ < ⊤ := by
    intro i'
    rw [← lintegral_map (f := fun t : ℝ => ENNReal.ofReal ((t ^ 2) ^ (p+1))) hmeasF
      (pseudoEntry_measurable i' j), map_pe_eq i' i, hg]
    have hL := (memLp_id_gaussianReal' (μ := a) (v := v) ((2*(p+1) : ℕ) : ENNReal)
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    have := hL.lintegral_lt_top
    convert this using 3 with t
    rw [id, Real.norm_eq_abs, pow_mul, sq_abs]
  have hS : ∫⁻ x, ENNReal.ofReal ((∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) ^ (p+1)) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal ((∑ i, (OMA.S_mo_116279.pseudoEntry i j x)^2) ^ (p+1)) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((d:ℝ) ^ p) *
            ∑ i, ENNReal.ofReal ((OMA.S_mo_116279.pseudoEntry i j x ^ 2) ^ (p+1)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
            (f := fun i => OMA.S_mo_116279.pseudoEntry i j x ^ 2) (fun i _ => sq_nonneg _) p
          simpa using this
      _ = ENNReal.ofReal ((d:ℝ) ^ p) *
            ∑ i, ∫⁻ x, ENNReal.ofReal ((OMA.S_mo_116279.pseudoEntry i j x ^ 2) ^ (p+1)) ∂μ := by
          have hmi : ∀ i, Measurable (fun x : Fin (m+1) → Fin d → ℝ =>
              ENNReal.ofReal ((OMA.S_mo_116279.pseudoEntry i j x ^ 2) ^ (p+1))) :=
            fun i => hmeasF.comp (pseudoEntry_measurable i j)
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
            lintegral_finset_sum _ fun i _ => hmi i]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => hfin i)
  rw [keyL (m := m) (d := d) (by omega) j (fun t => ENNReal.ofReal (t ^ (p+1)))
    (by fun_prop)] at hS
  have hnot : ¬ Integrable (fun z : EE (d - m) => ‖z‖⁻¹ ^ (2*(p+1))) (stdGaussian (EE (d - m))) := by
    rw [radial_pow_integrable, hp]
    push_cast; intro h; linarith
  apply hnot
  refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall fun z => by positivity)).mp ?_
  simp_rw [pow_mul]
  exact hS.ne


end OMAAux

theorem OMA.solution : type_of% @OMA.S_mo_116279.main := by
  intro k d hk hkd
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨?_, fun i j => ⟨OMAAux.pseudoEntry_measurable i j,
    fun a v => OMAAux.pe_not_gauss hkd i j a v, OMAAux.pe_integrable hkd i j,
    OMAAux.pe_mean i j, OMAAux.pe_var hkd i j⟩⟩
  have h := OMAAux.ae_linIndep d (m+1) hkd.le
  change ∀ᵐ x ∂(Measure.pi fun _ : Fin (m+1) => OMAAux.γd d), _
  filter_upwards [h] with x hx
  exact (OMAAux.gram_det_ne_zero_iff x).mpr hx
