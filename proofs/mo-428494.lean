import OMAStatements.S_mo_428494
open Complex renaming exp → 𝒩,ofReal_re → 𝓀,continuous_im → 𝓆,ofReal_mul → 𝓌,ext → 𝓍,ofReal_tsum → 𝓓,ofReal_cpow → 𝓔,ofReal_sum → 𝓗,ofReal_im → 𝓚,reCLM → 𝓜,imCLM → 𝓠,norm_exp → 𝓢,normSq → 𝓦,mul_re → 𝓧,add_re → 𝓨,ofReal_one → 𝓫,ofReal_exp → 𝓬,normSq_pos → 𝓭,neg_re → 𝓶,ofReal_injective → 𝓹,I_sq → 𝓼,conjCLE_apply → 𝔁,arg_eq_pi_iff → 𝔂,normSq_apply → 𝔄,ofReal_pow → 𝔈,intCast_re → 𝔉,mul_I_re → 𝔎,inv_cpow → 𝔏,cpow_neg → 𝔐,conjCLE → 𝔑,neg_im → 𝔔,mul_im → 𝔖,inv_re → 𝔗,add_im → 𝔘,re → 𝔟,tsum_exp_neg_quadratic → 𝔯,sq_norm → 𝔰,real_smul → 𝔱,re_tsum → 𝔲,reCLM_norm → 𝔳,one_re → 𝔴,ofReal_zero → 𝔵,ofReal_sub → 𝔶,ofReal_neg → 𝔷,ofReal_inv → 𝔹,ofReal_intCast → 𝔾,ofReal_div → 𝕀,normSq_mk → 𝕁,normSq_eq_zero → 𝕂,normSq_div → 𝕃,mul_I_im → 𝕄,inv_I → 𝕆,intCast_im → 𝕊,imCLM_norm → 𝕌,im → 𝕍,hasSum_ofReal → 𝕎,exp_sum → 𝕏,exp_re → 𝕐,exp_ofReal_mul_I_re → 𝕒,exp_ofReal_mul_I_im → 𝕓,exp_add → 𝕔,cpow_intCast → 𝕕,continuous_re → 𝕖,I_mul_I → 𝕗,Gamma_ofReal → 𝕘,Gamma → 𝕙
open ENNReal renaming zero_lt_top → 𝔨,toReal_ofReal → 𝔩,ofReal_tsum_of_nonneg → 𝔪,ofReal_ne_top → 𝔫,ofReal_lt_top → 𝔬,ofReal → 𝔭,continuous_ofReal → 𝔮
open Filter.Eventually renaming of_forall → 𝓪
open Finset renaming sum_range_one → 𝒹,sum_range_succ → 𝓐,mul_sum → 𝓘,sum_le_sum → 𝓱,card_range → 𝓲,sum_const → 𝓳,univ → 𝓴,range → 𝔀,sum_insert → 𝔍,sum_sub_distrib → 𝕟,sum_mul_sq_le_sq_mul_sq → 𝕠,sum_mul → 𝕡,sum_div → 𝕢,sum_congr → 𝕣,prod_nonneg → 𝕤,prod_const_one → 𝕥,induction_on → 𝕦
open Function renaming comp_def → 𝒽,Injective → 𝒾,support → 𝔧
open Int renaming cast_natCast → 𝒳,cast_one → 𝒻,cast_neg → 𝓅,cast_add → 𝓏,ofNat_inj → 𝓥,cast_zero → 𝓰,cast_abs → 𝔅,cast_injective → 𝔓
open Matrix renaming toLin'_apply' → 𝓁,SpecialLinearGroup → 𝓛,det_fin_two → 𝓯,GeneralLinearGroup → 𝓸,mulVec → 𝕚,inv_def → 𝕛,conjTranspose → 𝕝,adjugate_fin_two → 𝕞
open Nat renaming cast_add → 𝒰,cast_one → 𝒱,cast_nonneg → 𝒴,cast_zero → 𝓒,cast_ofNat → 𝓻,reduceSub → 𝔃,cast_injective → 𝔒,mul_zero → 𝔤,mul_one → 𝔦
open Real renaming exp → 𝒜,sqrt → 𝒞,exp_pos → 𝒢,pi_pos → 𝒥,sin → 𝒪,exp_add → 𝒬,exp_le_exp → 𝒯,norm_eq_abs → 𝒲,rpow_pos_of_pos → 𝒵,sq_sqrt → 𝒶,sqrt_nonneg → 𝒷,exp_nat_mul → 𝒸,pi_gt_three → 𝒿,exp_neg → 𝓂,add_one_le_exp → 𝓃,sqrt_pos → 𝓇,rpow_neg → 𝓈,cos_zero → 𝓉,Gamma → 𝓊,sum_le_exp_of_nonneg → 𝓋,rpow_nonneg → 𝓑,abs_cos_le_one → 𝓖,cos → 𝓙,map_linearMap_volume_pi_eq_smul_volume_pi → 𝓣,Gamma_pos_of_pos → 𝓩,abs_sin_le_one → 𝓮,mul_exp_neg_le_exp_neg_one → 𝓵,rpow_le_rpow_of_nonpos → 𝓷,zero_rpow → 𝓺,sqrt_inv → 𝓽,exp_zero → 𝓾,div_rpow → 𝓿,rpow_natCast_mul → 𝔇,norm_of_nonneg → 𝔊,volume_Ioi → 𝔙,pi_lt_four → 𝔚,exp_lt_exp → 𝔛,mul_rpow → 𝔞,exp_sum → 𝔡,cos_neg → 𝔢,sin_le → 𝔣,sqrt_eq_rpow → 𝕧,sqrt_div → 𝕨,sin_pos_of_pos_of_lt_pi → 𝕩,sin_pi_sub → 𝕪,sin_pi_div_three → 𝕫,sin_nonneg_of_nonneg_of_le_pi → 𝕬,sin_add → 𝕭,rpow_zero → 𝕮,rpow_neg_one → 𝕯,rpow_add → 𝕰,mul_add_one_le_add_one_pow → 𝕱,inv_rpow → 𝕲,integral_rpow_mul_exp_neg_mul_Ioi → 𝕳,exp_le_one_iff → 𝕴,cos_pi_div_three → 𝕵,cos_le_one → 𝕶,continuousAt_rpow_const → 𝕷,GammaIntegral_convergent → 𝕸


-- Problem: Extrema of real analytic Eisenstein series and more general modular functions
-- Upstream: formal-conjectures statements/mo-428494.lean (declaration OMA.S_mo_428494.main).
-- Credit: @apullin
--
-- The auxiliary Gaussian and Mellin lemmas below adapt the Apache-2.0 licensed
-- The Omega Institute trureturing development at commit 98ad25a01f37ddb4c15d666cd358a0eecffc3187:
-- https://github.com/the-omega-institute/trureturing/tree/98ad25a01f37ddb4c15d666cd358a0eecffc3187/D5/S3/Fourier
-- and the gaussian_poisson lemma from D5/S3/Analytic/Polynomial/DiagonalPadeWindow.lean.
-- Adapted for this Mathlib version and for a single file; the Eisenstein derivative
-- transfer and critical point classification are developed here.
-- The underlying estimates are in H. L. Montgomery, Minimal theta functions,
-- Glasgow Math. J. 30 (1988), 75-85; https://doi.org/10.1017/S0017089500007047.

private theorem Real.abs_sin_add_bound_OMA428494 (a b : ℝ) :
    |𝒪        (a + b)| ≤ |𝒪        a| + |𝒪        b| := by
  rw [𝕭           ]
  calc
    _ ≤ |𝒪        a * 𝓙        b| + |𝓙        a * 𝒪        b| := abs_add_le ..
    _ ≤ _ := by
      simp only [abs_mul]
      have h₁ := mul_le_mul_of_nonneg_left (𝓖                   b) (abs_nonneg (𝒪        a))
      have h₂ := mul_le_mul_of_nonneg_right (𝓖                   a) (abs_nonneg (𝒪        b))
      linarith

private theorem Real.abs_sin_sum_bound_OMA428494 {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    |𝒪        (∑ i ∈ s, f i)| ≤ ∑ i ∈ s, |𝒪        (f i)| := by
  classical
  induction s using 𝕦                   with
  | empty => simp
  | insert i s hi ih =>
    rw [𝔍                 hi, 𝔍                 hi]
    exact (Real.abs_sin_add_bound_OMA428494 _ _).trans (add_le_add_right ih _)

section

-- Adapted source: Fourier/CoordinatePoisson.lean

/- GID: D5/S3/Fourier/CoordinatePoisson
   generality: G
   mirror-B: D5/B/S3/Fourier/CoordinatePoisson
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourier coefficients of integer periodizations in coordinate volume. -/


/-! # Coordinate integer periodization

The unit cube is a fundamental domain for translation by integer vectors.
-/


open MeasureTheory Set
open scoped BigOperators

namespace D5.S3.Fourier.CoordinatePoisson
noncomputable section

variable {n : Type*} [Fintype n]

private abbrev castVector (a : n → ℤ) : n → ℝ := fun i => (a i : ℝ)

local instance integerTranslation : AddAction (n → ℤ) (n → ℝ) where
  vadd a x := castVector a + x
  zero_vadd x := by
    change castVector 0 + x = x
    ext i
    simp [castVector]
  add_vadd a b x := by
    change castVector (a + b) + x = castVector a + (castVector b + x)
    ext i
    simp [castVector, add_assoc]

local instance : ContinuousConstVAdd (n → ℤ) (n → ℝ) where
  continuous_const_vadd _ := continuous_const.add continuous_id

local instance : VAddInvariantMeasure (n → ℤ) (n → ℝ) volume where
  measure_preimage_vadd a s hs :=
    measure_preimage_add (μ := volume) (castVector a) s

private def cube : Set (n → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}

private lemma cube_fundamental :
    IsAddFundamentalDomain (n → ℤ) (cube : Set (n → ℝ)) volume := by
  refine IsAddFundamentalDomain.mk' ?_ (fun x => ?_)
  · exact (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)).nullMeasurableSet
  · have hi (i : n) : ∃! a : ℤ, (a : ℝ) + x i ∈ Ioc 0 1 := by
      simpa [add_comm] using
        existsUnique_add_zsmul_mem_Ioc (show (0 : ℝ) < 1 by norm_num) (x i) 0
    choose a ha hu using hi
    refine ⟨a, ha, fun b hb => funext (fun i => hu i (b i) (hb i))⟩

private lemma integral_eq_tsum_cube (f : (n → ℝ) → ℂ) (hf : Integrable f) :
    (∫ x, f x) = ∑' a : n → ℤ, ∫ x in cube, f (x + castVector a) := by
  have h := cube_fundamental.integral_eq_tsum'' f hf
  change (∫ x, f x) = ∑' a : n → ℤ, ∫ x in cube, f (castVector a + x) at h
  simpa only [add_comm] using h

private lemma periodic_tsum (f : (n → ℝ) → ℂ) (a : n → ℤ) (x : n → ℝ) :
    (∑' k : n → ℤ, f (x + castVector a + castVector k)) =
      ∑' k : n → ℤ, f (x + castVector k) := by
  convert (preTransparency := .default) (postTransparency := .default) (Equiv.addLeft a).tsum_eq (fun k : n → ℤ => f (x + castVector k)) using 1
  congr 1
  ext k
  congr 1
  ext i
  simp [castVector, add_assoc]

private lemma periodic_descends (F : C(n → ℝ, ℂ))
    (hF : ∀ (a : n → ℤ) x, F (x + castVector a) = F x) :
    ∃ G : C(UnitAddTorus n, ℂ), ∀ x : n → ℝ, G (fun i => (x i : UnitAddCircle)) = F x := by
  let q : (n → ℝ) → UnitAddTorus n := fun x i => (x i : UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  have hfiber (x y : n → ℝ) (h : q x = q y) : F x = F y := by
    have hi (i : n) : ∃ a : ℤ, (a : ℝ) = x i - y i := by
      have he : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun h i
      simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
    choose a ha using hi
    have he : y + castVector a = x := by ext i; dsimp [castVector]; linarith [ha i]
    rw [← he, hF a y]
  let G : UnitAddTorus n → ℂ := fun z => F (hq.surjective z).choose
  have he (x : n → ℝ) : G (q x) = F x := by
    exact hfiber _ _ (hq.surjective (q x)).choose_spec
  refine ⟨⟨G, hq.isQuotientMap.continuous_iff.mpr ?_⟩, he⟩
  simpa only [𝒽                , he] using F.continuous

private lemma quotient_add_cast (x : n → ℝ) (a : n → ℤ) :
    (fun i => ((x + castVector a) i : UnitAddCircle)) =
      (fun i => (x i : UnitAddCircle)) := by
  funext i
  have ha : ((a i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨a i, by simp⟩
  simpa [castVector, AddCircle.coe_add, ha]

private lemma mFourier_norm_apply (k : n → ℤ) (x : UnitAddTorus n) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply, Circle.norm_coe]

private lemma mFourier_cast (k : n → ℤ) (x : n → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) =
      𝒩           (-2 * Real.pi * Complex.I * (∑ i, (k i : ℝ) * x i : ℝ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← 𝕏              ]
  congr 1
  simp only [Pi.neg_apply, 𝓅           , 𝓫                 , div_one, 𝓗                 ,
    𝓌                 , 𝔾                     , 𝓘             ]
  apply 𝕣                rfl
  intro i _
  push_cast
  ring

/-- Poisson summation in coordinate volume. Local normal convergence and genuine
integrability justify periodization and its Fourier coefficient integrals. -/
theorem tsum_eq_tsum_integral {f : C(n → ℝ, ℂ)} (hf : Integrable f)
    (hloc : ∀ K : TopologicalSpace.Compacts (n → ℝ),
      Summable (fun a : n → ℤ =>
        ‖(f.comp (ContinuousMap.addRight (fun i => (a i : ℝ)))).restrict K‖))
    (hfourier : Summable (fun k : n → ℤ =>
      ∫ x : n → ℝ, 𝒩           (-2 * Real.pi * Complex.I *
        (∑ i, (k i : ℝ) * x i : ℝ)) * f x)) :
    (∑' a : n → ℤ, f (fun i => (a i : ℝ))) = ∑' k : n → ℤ,
      ∫ x : n → ℝ, 𝒩           (-2 * Real.pi * Complex.I *
        (∑ i, (k i : ℝ) * x i : ℝ)) * f x := by
  let F : C(n → ℝ, ℂ) := ∑' a : n → ℤ, f.comp (ContinuousMap.addRight (castVector a))
  have hsum := ContinuousMap.summable_of_locally_summable_norm hloc
  have hF (x : n → ℝ) : F x = ∑' a : n → ℤ, f (x + castVector a) :=
    (ContinuousMap.tsum_apply hsum x).symm
  obtain ⟨G, hG⟩ := periodic_descends F (fun a x => by simp only [hF]; exact periodic_tsum f a x)
  let K : TopologicalSpace.Compacts (n → ℝ) :=
    ⟨Icc (0 : n → ℝ) 1, isCompact_Icc⟩
  let u : (n → ℤ) → ℝ := fun a =>
    ‖(f.comp (ContinuousMap.addRight (castVector a))).restrict K‖
  have hu : Summable u := hloc K
  have hc : MeasurableSet (cube : Set (n → ℝ)) :=
    MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have hcb : (cube : Set (n → ℝ)) ⊆ (K : Set (n → ℝ)) := by
    intro x hx
    exact ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  letI hfinite : IsFiniteMeasure (volume.restrict (cube : Set (n → ℝ))) :=
    isFiniteMeasure_restrict.mpr
      (measure_mono hcb |>.trans_lt K.isCompact.measure_lt_top).ne
  have hbound (a : n → ℤ) (x : n → ℝ) (hx : x ∈ cube) :
      ‖f (x + castVector a)‖ ≤ u a := by
    simpa only [u, ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_addRight] using
      ((f.comp (ContinuousMap.addRight (castVector a))).restrict (K : Set (n → ℝ))).norm_coe_le_norm
        ⟨x, hcb hx⟩
  have hcoeff (k : n → ℤ) : UnitAddTorus.mFourierCoeff G k =
      ∫ x : n → ℝ, 𝒩           (-2 * Real.pi * Complex.I *
        (∑ i, (k i : ℝ) * x i : ℝ)) * f x := by
    let e : (n → ℝ) → ℂ := fun x =>
      UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle))
    have he : Continuous e := by dsimp [e]; fun_prop
    have hen (x : n → ℝ) : ‖e x‖ = 1 := mFourier_norm_apply _ _
    have hei : Integrable (fun x => e x * f x) := by
      apply Integrable.mono' hf.norm
        (he.mul f.continuous).aestronglyMeasurable
      exact 𝓪                           (fun x => by simp [norm_mul, hen])
    have heper (a : n → ℤ) (x : n → ℝ) : e (x + castVector a) = e x := by
      exact congrArg (UnitAddTorus.mFourier (-k)) (quotient_add_cast x a)
    have hswap : (∑' a : n → ℤ, ∫ x in cube, e x * f (x + castVector a)) =
        ∫ x in cube, ∑' a : n → ℤ, e x * f (x + castVector a) := by
      apply HasSum.tsum_eq
      apply hasSum_integral_of_dominated_convergence (fun a _ => u a)
      · intro a
        exact (he.mul (f.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      · intro a
        filter_upwards [ae_restrict_mem hc] with x hx
        simpa only [norm_mul, hen, one_mul] using hbound a x hx
      · exact 𝓪                           (fun _ => hu)
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem hc] with x hx
        exact ((hu.of_norm_bounded (fun a => hbound a x hx)).mul_left (e x)).hasSum
    rw [UnitAddTorus.mFourierCoeff_eq_integral G k 0]
    simp only [Pi.zero_apply, zero_add, smul_eq_mul]
    change (∫ x in cube, e x * G (fun i => (x i : UnitAddCircle))) = _
    simp_rw [hG, hF, ← tsum_mul_left]
    rw [← hswap]
    calc
      _ = ∑' a : n → ℤ, ∫ x in cube, e (x + castVector a) * f (x + castVector a) := by
        simp_rw [heper]
      _ = ∫ x, e x * f x := (integral_eq_tsum_cube (fun x => e x * f x) hei).symm
      _ = _ := by simp only [e, mFourier_cast]
  have hGs : Summable (UnitAddTorus.mFourierCoeff G) := by
    exact hfourier.congr (fun k => (hcoeff k).symm)
  have hrec := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hGs (0 : UnitAddTorus n)
  have hzero : G 0 = ∑' a : n → ℤ, f (castVector a) := by
    convert (preTransparency := .default) (postTransparency := .default) (hG (0 : n → ℝ)).trans (hF 0) using 1 <;> simp
  rw [← hzero]
  exact hrec.tsum_eq.symm.trans (tsum_congr (fun k => by
    simp only [hcoeff, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Pi.zero_apply, fourier_eval_zero, 𝕥                    , smul_eq_mul, mul_one]))

end
end D5.S3.Fourier.CoordinatePoisson

end

section

-- Adapted source: Fourier/MatrixGaussian.lean

/- GID: D5/S3/Fourier/MatrixGaussian
   generality: G
   mirror-B: D5/B/S3/Fourier/MatrixGaussian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate Lebesgue normalization for positive matrix Gaussian integrals. -/



open MeasureTheory Matrix
open scoped BigOperators MatrixOrder

namespace D5.S3.Fourier.MatrixGaussian
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real quadratic form in the given coordinates. -/
def quadratic (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ A *ᵥ x

set_option maxHeartbeats 800000 in
private lemma integral_mulVec (M : Matrix n n ℝ) (hM : M.det ≠ 0)
    (f : (n → ℝ) → ℂ) :
    (∫ x : n → ℝ, f (M *ᵥ x)) = |M.det|⁻¹ • ∫ y : n → ℝ, f y := by
  let e := (M.mulVecLin.equivOfDetNeZero (by simpa [← 𝓁                   ] using hM)).toContinuousLinearEquiv
  have hm := 𝓣                                             
    (f := M.mulVecLin) (by simpa [← 𝓁                   ] using hM)
  have hi := e.toHomeomorph.isClosedEmbedding.integral_map (μ := volume) f
  change (∫ y, f y ∂Measure.map M.mulVecLin volume) = ∫ x, f (M *ᵥ x) at hi
  rw [hm, integral_smul_measure] at hi
  simpa [← 𝓁                   , 𝔩                    , abs_nonneg] using hi.symm

set_option maxHeartbeats 800000 in
private lemma integrable_mulVec_iff (M : Matrix n n ℝ) (hM : M.det ≠ 0)
    (f : (n → ℝ) → ℂ) :
    Integrable (fun x : n → ℝ => f (M *ᵥ x)) ↔ Integrable f := by
  let e := (M.mulVecLin.equivOfDetNeZero (by simpa [← 𝓁                   ] using hM)).toContinuousLinearEquiv
  have hm := 𝓣                                             
    (f := M.mulVecLin) (by simpa [← 𝓁                   ] using hM)
  have hi := e.toHomeomorph.isClosedEmbedding.measurableEmbedding.integrable_map_iff
    (μ := volume) (g := f)
  change Integrable f (Measure.map M.mulVecLin volume) ↔
    Integrable (fun x => f (M *ᵥ x)) at hi
  rw [hm, integrable_smul_measure] at hi
  · exact hi.symm
  · simp [← 𝓁                   , hM]
  · exact 𝔫                    

set_option maxHeartbeats 800000 in
private lemma sqrt_transpose (A : Matrix n n ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have h := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h

set_option maxHeartbeats 800000 in
private lemma sqrt_quadratic (A : Matrix n n ℝ) (hA : A.PosDef) (x : n → ℝ) :
    ∑ i, ((CFC.sqrt A *ᵥ x) i) ^ 2 = quadratic A x := by
  rw [show (∑ i, ((CFC.sqrt A *ᵥ x) i) ^ 2) =
      (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ x) by simp [dotProduct, pow_two]]
  rw [← dotProduct_transpose_mulVec, sqrt_transpose, mulVec_mulVec,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rfl

set_option maxHeartbeats 800000 in
private lemma pd_cs (A : Matrix n n ℝ) (hA : A.PosDef) (x y : n → ℝ) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ quadratic A x * quadratic A y := by
  have h := 𝕠                              𝓴          
    (CFC.sqrt A *ᵥ y) (CFC.sqrt A *ᵥ x)
  rw [sqrt_quadratic A hA x, sqrt_quadratic A hA y] at h
  change ((CFC.sqrt A *ᵥ y) ⬝ᵥ (CFC.sqrt A *ᵥ x)) ^ 2 ≤ _ at h
  rw [← dotProduct_transpose_mulVec, sqrt_transpose, mulVec_mulVec,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg] at h
  simpa only [mul_comm (quadratic A y) (quadratic A x)] using h

set_option maxHeartbeats 800000 in
private lemma sqrt_inverse_quadratic (A : Matrix n n ℝ) (hA : A.PosDef)
    (w : n → ℝ) :
    ∑ i, (((CFC.sqrt A)⁻¹ *ᵥ w) i) ^ 2 = quadratic A⁻¹ w := by
  rw [hA.posSemidef.inv_sqrt]
  exact sqrt_quadratic A⁻¹ hA.inv w

set_option maxHeartbeats 800000 in
private lemma sqrt_det (A : Matrix n n ℝ) (hA : A.PosDef) :
    (CFC.sqrt A).det = 𝒞         A.det := by
  simpa using hA.posSemidef.det_sqrt

set_option maxHeartbeats 800000 in
private lemma sqrt_det_ne_zero (A : Matrix n n ℝ) (hA : A.PosDef) :
    (CFC.sqrt A).det ≠ 0 := by
  rw [sqrt_det A hA]
  exact (𝓇.2             hA.det_pos).ne'

set_option maxHeartbeats 800000 in
private lemma sqrt_linear (A : Matrix n n ℝ) (hA : A.PosDef) (w x : n → ℝ) :
    ((CFC.sqrt A)⁻¹ *ᵥ w) ⬝ᵥ (CFC.sqrt A *ᵥ x) = w ⬝ᵥ x := by
  have hs := sqrt_det_ne_zero A hA
  rw [← dotProduct_transpose_mulVec (CFC.sqrt A) x ((CFC.sqrt A)⁻¹ *ᵥ w),
    sqrt_transpose, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs), one_mulVec, dotProduct_comm]

set_option maxHeartbeats 800000 in
private lemma gaussian_sqrt_coordinates (A : Matrix n n ℝ) (hA : A.PosDef)
    (b c : ℂ) (w x : n → ℝ) :
    -b * (quadratic A x : ℂ) + c * (w ⬝ᵥ x : ℝ) =
      -b * ∑ i, ((CFC.sqrt A *ᵥ x) i : ℂ)^2 +
        ∑ i, (c * (((CFC.sqrt A)⁻¹ *ᵥ w) i : ℂ)) * (CFC.sqrt A *ᵥ x) i := by
  simp_rw [← 𝔈                 , ← 𝓗                 , sqrt_quadratic A hA]
  congr 1
  simp only [mul_assoc, ← 𝓘             , ← 𝓌                 ,
    ← 𝓗                 ]
  rw [show (∑ i, ((CFC.sqrt A)⁻¹ *ᵥ w) i * (CFC.sqrt A *ᵥ x) i) =
    w ⬝ᵥ x from sqrt_linear A hA w x]

set_option maxHeartbeats 800000 in
/-- A matrix Gaussian with an arbitrary complex linear phase is integrable for
coordinate Lebesgue measure. The zero-dimensional product is included. -/
theorem integrable_gaussian_linear (A : Matrix n n ℝ) (hA : A.PosDef)
    (b : ℂ) (hb : 0 < b.re) (c : ℂ) (w : n → ℝ) :
    Integrable (fun x : n → ℝ =>
      𝒩           (-b * (quadratic A x : ℂ) + c * (w ⬝ᵥ x : ℝ))) := by
  let d := (CFC.sqrt A)⁻¹ *ᵥ w
  have hi := GaussianFourier.integrable_cexp_neg_mul_sum_add hb
    (fun i => c * (d i : ℂ))
  have ht := (integrable_mulVec_iff (CFC.sqrt A) (sqrt_det_ne_zero A hA)
    (fun y : n → ℝ => 𝒩          
      (-b * ∑ i, (y i : ℂ)^2 + ∑ i, (c * (d i : ℂ)) * y i))).2 hi
  convert (preTransparency := .default) (postTransparency := .default) ht using 1
  funext x
  congr 1
  exact gaussian_sqrt_coordinates A hA b c w x

set_option maxHeartbeats 800000 in
/-- The determinant factor is computed in coordinate Lebesgue measure. -/
theorem integral_gaussian_linear (A : Matrix n n ℝ) (hA : A.PosDef)
    (b : ℂ) (hb : 0 < b.re) (c : ℂ) (w : n → ℝ) :
    (∫ x : n → ℝ, 𝒩          
      (-b * (quadratic A x : ℂ) + c * (w ⬝ᵥ x : ℝ))) =
      (𝒞         A.det : ℂ)⁻¹ * (Real.pi / b) ^ ((Fintype.card n : ℂ) / 2) *
        𝒩           (c ^ 2 * (quadratic A⁻¹ w : ℂ) / (4 * b)) := by
  let d := (CFC.sqrt A)⁻¹ *ᵥ w
  let f := fun y : n → ℝ => 𝒩          
    (-b * ∑ i, (y i : ℂ)^2 + ∑ i, (c * (d i : ℂ)) * y i)
  have he (x : n → ℝ) : 𝒩          
      (-b * (quadratic A x : ℂ) + c * (w ⬝ᵥ x : ℝ)) = f (CFC.sqrt A *ᵥ x) := by
    congr 1
    exact gaussian_sqrt_coordinates A hA b c w x
  simp_rw [he]
  rw [integral_mulVec (CFC.sqrt A) (sqrt_det_ne_zero A hA) f]
  dsimp [f]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb]
  rw [sqrt_det A hA, abs_of_pos (𝓇.2             hA.det_pos)]
  simp only [𝔱                , 𝔹                 , mul_assoc]
  congr 2
  simp_rw [mul_pow, ← 𝓘             , ← 𝔈                 , ← 𝓗                 ]
  rw [show (∑ i, d i ^ 2) = quadratic A⁻¹ w from sqrt_inverse_quadratic A hA w]

set_option maxHeartbeats 800000 in
/-- The coordinate Fourier kernel has the inverse quadratic form and the principal
complex power in every finite dimension, including dimension zero. -/
theorem integral_fourier_gaussian (A : Matrix n n ℝ) (hA : A.PosDef)
    (b : ℂ) (hb : 0 < b.re) (w : n → ℝ) :
    (∫ x : n → ℝ, 𝒩           (-2 * Real.pi * Complex.I * (w ⬝ᵥ x : ℝ)) *
      𝒩           (-Real.pi * b * (quadratic A x : ℂ))) =
      (𝒞         A.det : ℂ)⁻¹ * b ^ (-(Fintype.card n : ℂ) / 2) *
        𝒩           (-Real.pi / b * (quadratic A⁻¹ w : ℂ)) := by
  have hb0 : b ≠ 0 := by intro h; simpa [h] using hb
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : b.arg ≠ Real.pi := by
    intro h
    have := (𝔂.mp                     h).1
    linarith
  have hi := integral_gaussian_linear A hA ((Real.pi : ℂ) * b)
    (by simpa using mul_pos 𝒥           hb) (-2 * Real.pi * Complex.I) w
  have he (x : n → ℝ) :
      𝒩           (-2 * Real.pi * Complex.I * (w ⬝ᵥ x : ℝ)) *
        𝒩           (-Real.pi * b * (quadratic A x : ℂ)) =
      𝒩           (-((Real.pi : ℂ) * b) * (quadratic A x : ℂ) +
        (-2 * Real.pi * Complex.I) * (w ⬝ᵥ x : ℝ)) := by
    rw [← 𝕔              ]
    congr 1
    ring
  simp_rw [he]
  rw [hi, show (Real.pi : ℂ) / (Real.pi * b) = b⁻¹ by field_simp,
    𝔏                _ _ harg, ← 𝔐               ]
  congr 2
  · congr 1
    ring
  · congr 1
    field_simp
    simp [𝓼           ]
    <;> ring


end
end D5.S3.Fourier.MatrixGaussian

end

section

-- Adapted source: Fourier/MatrixGaussianPoisson.lean

/- GID: D5/S3/Fourier/MatrixGaussianPoisson
   generality: G
   mirror-B: D5/B/S3/Fourier/MatrixGaussianPoisson
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate lattice summability and Fourier periodization for positive matrix Gaussians. -/



open MeasureTheory Matrix
open scoped BigOperators

namespace D5.S3.Fourier.MatrixGaussian
noncomputable section

set_option maxHeartbeats 800000 in
private lemma summable_fin_prod {r : ℕ} (f : Fin r → ℤ → ℝ)
    (hf : ∀ i, Summable (f i)) (hn : ∀ i a, 0 ≤ f i a) :
    Summable (fun a : Fin r → ℤ => ∏ i, f i (a i)) := by
  induction r with
  | zero => exact (hasSum_fintype _).summable
  | succ r ih =>
    have hi := ih (fun i => f i.succ) (fun i => hf i.succ) (fun i => hn i.succ)
    have h := (hf 0).mul_of_nonneg hi (hn 0) (fun a => 𝕤                  (fun i _ => hn i.succ _))
    exact (Fin.insertNthEquiv (fun _ : Fin (r + 1) => ℤ) 0).summable_iff.mp
      (by simpa [𝒽                , Fin.prod_univ_succ, Fin.insertNth_zero] using h)

set_option maxHeartbeats 800000 in
private lemma summable_scalar_gaussian (t : ℝ) (ht : 0 < t) :
    Summable (fun a : ℤ => 𝒜        (-t * (a : ℝ)^2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0
    (div_pos ht 𝒥          ) 0
  convert (preTransparency := .default) (postTransparency := .default) h using 1
  ext a
  congr 1
  simp
  field_simp

set_option maxHeartbeats 800000 in
/-- A positive real matrix controls the squared coordinate norm; the empty
coordinate space is included without using a positive inverse trace. -/
theorem exists_quadratic_lower_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.PosDef) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : Fin r → ℝ, t * (∑ i, x i ^ 2) ≤ quadratic A x := by
  by_cases hr : r = 0
  · subst r
    exact ⟨1, zero_lt_one, fun x => by simp [quadratic, dotProduct]⟩
  haveI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  have ht : 0 < A⁻¹.trace := hA.inv.trace_pos
  refine ⟨A⁻¹.trace⁻¹, inv_pos.mpr ht, fun x => ?_⟩
  have hm : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have hs (i : Fin r) : x i ^ 2 ≤ A⁻¹ i i * quadratic A x := by
    have h := pd_cs A⁻¹ hA.inv (Pi.single i 1) (A *ᵥ x)
    simpa [hm, quadratic, pow_two, dotProduct_comm] using h
  have h := 𝓱                 (fun i (_ : i ∈ 𝓴          ) => hs i)
  rw [← 𝕡             ] at h
  change (∑ i, x i ^ 2) ≤ A⁻¹.trace * quadratic A x at h
  calc
    A⁻¹.trace⁻¹ * (∑ i, x i ^ 2) ≤ A⁻¹.trace⁻¹ * (A⁻¹.trace * quadratic A x) :=
      mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le
    _ = quadratic A x := by field_simp

set_option maxHeartbeats 800000 in
/-- The integer-vector Gaussian is absolutely summable in every finite rank. -/
theorem summable_norm_gaussian {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.PosDef) (b : ℂ) (hb : 0 < b.re) :
    Summable (fun a : Fin r → ℤ =>
      ‖𝒩           (-Real.pi * b * (quadratic A (fun i => (a i : ℝ)) : ℂ))‖) := by
  obtain ⟨t, ht, hq⟩ := exists_quadratic_lower_bound A hA
  have h := summable_fin_prod (fun _ : Fin r =>
    fun a : ℤ => 𝒜        (-(Real.pi * b.re * t) * (a : ℝ)^2))
    (fun _ => summable_scalar_gaussian _ (by positivity)) (fun _ _ => (𝒢            _).le)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
  rw [← 𝔡           , 𝓢               ]
  simp only [𝓧             , 𝓶             , 𝔔             , 𝓀                , 𝓚                ,
    mul_zero, sub_zero, zero_mul]
  apply 𝒯.mpr              
  simp only [← 𝓘             ]
  nlinarith [hq (fun i => (a i : ℝ)), mul_pos 𝒥           hb]


/-- The Gaussian as a continuous function on its real coordinate space. -/
def gaussianMap {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (b : ℂ) :
    C(Fin r → ℝ, ℂ) where
  toFun x := 𝒩           (-Real.pi * b * (quadratic A x : ℂ))
  continuous_toFun := by unfold quadratic dotProduct 𝕚            ; fun_prop

set_option maxHeartbeats 800000 in
/-- Integer translates have summable compact sup norms, so their periodization
converges locally uniformly in the original real coordinates. -/
theorem locally_summable_norm_gaussian {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.PosDef) (b : ℂ) (hb : 0 < b.re) (K : TopologicalSpace.Compacts (Fin r → ℝ)) :
    Summable (fun a : Fin r → ℤ =>
      ‖((gaussianMap A b).comp (ContinuousMap.addRight (fun i => (a i : ℝ)))).restrict K‖) := by
  obtain ⟨t, ht, hq⟩ := exists_quadratic_lower_bound A hA
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  let s := Real.pi * b.re * t
  have hs : 0 < s := by dsimp [s]; positivity
  let u := fun a : Fin r → ℤ =>
    𝒜        (s * (r : ℝ) * R ^ 2) * ∏ i, 𝒜        (-(s / 2) * (a i : ℝ)^2)
  have hu : Summable u := (summable_fin_prod
    (fun _ : Fin r => fun a : ℤ => 𝒜        (-(s / 2) * (a : ℝ)^2))
    (fun _ => summable_scalar_gaussian _ (by positivity))
    (fun _ _ => (𝒢            _).le)).mul_left _
  refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
  apply (ContinuousMap.norm_le _ (by dsimp [u]; positivity)).mpr
  intro x
  have hx : ‖(x : Fin r → ℝ)‖ ≤ R := by simpa using hR x.property
  have hxx : (∑ i, (x : Fin r → ℝ) i ^ 2) ≤ (r : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin r, R ^ 2 := by
        apply 𝓱                
        intro i _
        have hi : |(x : Fin r → ℝ) i| ≤ R := (norm_le_pi_norm _ i).trans hx
        have hr0 : 0 ≤ R := (norm_nonneg _).trans hx
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr0).mpr hi
      _ = _ := by simp
  have hss : (∑ i, ((x : Fin r → ℝ) i + (a i : ℝ)) ^ 2) ≥
      (∑ i, (a i : ℝ) ^ 2) / 2 - ∑ i, (x : Fin r → ℝ) i ^ 2 := by
    have h := 𝓱                 (s := 𝓴          ) (fun i (_ : i ∈ 𝓴          ) =>
      show (a i : ℝ)^2 / 2 - (x : Fin r → ℝ) i ^ 2 ≤
        ((x : Fin r → ℝ) i + (a i : ℝ)) ^ 2 by
        nlinarith [sq_nonneg ((a i : ℝ) + 2 * (x : Fin r → ℝ) i)])
    simpa only [𝕟                     , 𝕢             ] using h
  change ‖𝒩           (-Real.pi * b *
    (quadratic A (fun i => (x : Fin r → ℝ) i + (a i : ℝ)) : ℂ))‖ ≤ u a
  rw [𝓢               ]
  dsimp [u]
  rw [← 𝔡           , ← 𝒬           ]
  simp only [𝓧             , 𝓶             , 𝔔             , 𝓀                ,
    𝓚                , mul_zero, zero_mul, sub_zero, neg_zero]
  apply 𝒯.mpr              
  rw [← 𝓘             ]
  have hquad := hq (fun i => (x : Fin r → ℝ) i + (a i : ℝ))
  have h1 := mul_le_mul_of_nonneg_left hquad (mul_pos 𝒥           hb).le
  have h2 := mul_le_mul_of_nonneg_left hss hs.le
  have h3 := mul_le_mul_of_nonneg_left hxx hs.le
  dsimp [s] at *
  nlinarith


set_option maxHeartbeats 800000 in
/-- Poisson summation for every real positive definite coordinate matrix and
every complex Gaussian parameter in the right half-plane. -/
theorem poisson_gaussian {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.PosDef)
    (b : ℂ) (hb : 0 < b.re) :
    Summable (fun a : Fin r → ℤ => ‖𝒩          
      (-Real.pi * b * (quadratic A (fun i => (a i : ℝ)) : ℂ))‖) ∧
    Summable (fun k : Fin r → ℤ => ‖𝒩          
      (-Real.pi / b * (quadratic A⁻¹ (fun i => (k i : ℝ)) : ℂ))‖) ∧
    (∑' a : Fin r → ℤ, 𝒩          
      (-Real.pi * b * (quadratic A (fun i => (a i : ℝ)) : ℂ))) =
      (𝒞         A.det : ℂ)⁻¹ * b ^ (-(r : ℂ) / 2) *
        ∑' k : Fin r → ℤ, 𝒩          
          (-Real.pi / b * (quadratic A⁻¹ (fun i => (k i : ℝ)) : ℂ)) := by
  have hb0 : b ≠ 0 := by intro h; simpa [h] using hb
  have hbi : 0 < (b⁻¹).re := by
    rw [𝔗             ]
    exact div_pos hb (𝓭.mpr                  hb0)
  refine ⟨summable_norm_gaussian A hA b hb, ?_, ?_⟩
  · simpa [div_eq_mul_inv, neg_mul] using summable_norm_gaussian A⁻¹ hA.inv b⁻¹ hbi
  ·
    have hf : Integrable (gaussianMap A b) := by
      convert (preTransparency := .default) (postTransparency := .default) integrable_gaussian_linear A hA ((Real.pi : ℂ) * b)
        (by simpa using mul_pos 𝒥           hb) 0 0 using 1
      funext x
      simp [gaussianMap, neg_mul]
    have hFT (k : Fin r → ℤ) :
        (∫ x : Fin r → ℝ, 𝒩           (-2 * Real.pi * Complex.I *
          (∑ i, (k i : ℝ) * x i : ℝ)) * gaussianMap A b x) =
        (𝒞         A.det : ℂ)⁻¹ * b ^ (-(r : ℂ) / 2) *
          𝒩           (-Real.pi / b * (quadratic A⁻¹ (fun i => (k i : ℝ)) : ℂ)) := by
      simpa [gaussianMap, dotProduct] using
        integral_fourier_gaussian A hA b hb (fun i => (k i : ℝ))
    have hs : Summable (fun k : Fin r → ℤ => 𝒩          
        (-Real.pi / b * (quadratic A⁻¹ (fun i => (k i : ℝ)) : ℂ))) := by
      simpa [div_eq_mul_inv, neg_mul] using (summable_norm_gaussian A⁻¹ hA.inv b⁻¹ hbi).of_norm
    have hsf := hs.mul_left ((𝒞         A.det : ℂ)⁻¹ * b ^ (-(r : ℂ) / 2))
    have hp := CoordinatePoisson.tsum_eq_tsum_integral hf
      (locally_summable_norm_gaussian A hA b hb) (hsf.congr (fun k => (hFT k).symm))
    calc
      _ = ∑' k : Fin r → ℤ, ∫ x : Fin r → ℝ, 𝒩           (-2 * Real.pi * Complex.I *
          (∑ i, (k i : ℝ) * x i : ℝ)) * gaussianMap A b x := hp
      _ = ∑' k : Fin r → ℤ, (𝒞         A.det : ℂ)⁻¹ * b ^ (-(r : ℂ) / 2) *
          𝒩           (-Real.pi / b * (quadratic A⁻¹ (fun i => (k i : ℝ)) : ℂ)) :=
        tsum_congr hFT
      _ = _ := tsum_mul_left


-- Example omitted.
/-
example (b : ℂ) (hb : 0 < b.re) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    A.det = 3 ∧ A.PosDef ∧
      Summable (fun a : Fin 2 → ℤ =>
        ‖Complex.exp (-Real.pi * b * (quadratic A (fun i => (a i : ℝ)) : ℂ))‖) := by
  dsimp
  have hA : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose]
    · intro x hx
      have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push_neg at h
        exact hx (by ext i; fin_cases i <;> simp [h])
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rcases hn with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  refine ⟨by norm_num [Matrix.det_fin_two], hA, summable_norm_gaussian _ hA b hb⟩

-/

end
end D5.S3.Fourier.MatrixGaussian

end

section

-- Adapted source: Fourier/MatrixGaussianTheta.lean

/- GID: D5/S3/Fourier/MatrixGaussianTheta
   generality: G
   mirror-B: D5/B/S3/Fourier/MatrixGaussianTheta
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Principal-branch theta inversion for real positive definite matrices. -/


/-! # Theta inversion in fixed real coordinates -/


open scoped BigOperators
open Matrix

namespace D5.S3.Fourier.MatrixGaussian
noncomputable section

/-- The theta series of a real coordinate Gram matrix. -/
def theta {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (τ : ℂ) : ℂ :=
  ∑' a : Fin r → ℤ, 𝒩          
    (Real.pi * Complex.I * τ * (quadratic A (fun i => (a i : ℝ)) : ℂ))

/-- Upper half-plane convergence of the actual integer-coordinate theta series. -/
theorem summable_norm_theta {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.PosDef) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun a : Fin r → ℤ => ‖𝒩          
      (Real.pi * Complex.I * τ * (quadratic A (fun i => (a i : ℝ)) : ℂ))‖) := by
  convert (preTransparency := .default) (postTransparency := .default) summable_norm_gaussian A hA (-Complex.I * τ) (by simpa using hτ) using 1
  funext a
  congr 2
  ring

/-- Inversion exchanges a positive matrix theta series with the inverse-form
series. The power is on the principal branch and dimension zero is included. -/
theorem theta_inversion {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.PosDef)
    (τ : ℂ) (hτ : 0 < τ.im) :
    theta A (-1 / τ) = (-Complex.I * τ) ^ ((r : ℂ) / 2) /
      (𝒞         A.det : ℂ) * theta A⁻¹ τ := by
  let z := -Complex.I * τ
  have hz : 0 < z.re := by simpa [z] using hτ
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  have hτ0 : τ ≠ 0 := by intro h; simpa [h] using hτ
  have hzi : 0 < (z⁻¹).re := by
    rw [𝔗             ]
    exact div_pos hz (𝓭.mpr                  hz0)
  have harg : z.arg ≠ Real.pi := by
    intro h
    have := (𝔂.mp                     h).1
    linarith
  have h := (poisson_gaussian A hA z⁻¹ hzi).2.2
  have hleft : -(Real.pi : ℂ) * z⁻¹ = Real.pi * Complex.I * (-1 / τ) := by
    dsimp [z]
    field_simp
    simp [𝓼           ]
    <;> ring
  have hright : -(Real.pi : ℂ) / z⁻¹ = Real.pi * Complex.I * τ := by
    dsimp [z]
    rw [div_inv_eq_mul]
    ring
  rw [hleft, hright, 𝔏                _ _ harg, ← 𝔐               ] at h
  have he : -(-(r : ℂ) / 2) = (r : ℂ) / 2 := by ring
  rw [he] at h
  simpa only [theta, div_eq_mul_inv, mul_comm (𝒞         A.det : ℂ)⁻¹] using h


end
end D5.S3.Fourier.MatrixGaussian

end

section

-- Adapted source: Fourier/PlanarThetaFoundation.lean

/- GID: D5/S3/Fourier/PlanarThetaFoundation
   generality: G
   mirror-B: D5/B/S3/Fourier/PlanarThetaFoundation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gaussian convergence and coordinate symmetries of unit-area planar theta series. -/


/-! # Unit-area planar theta series in real coordinates -/


open scoped BigOperators Matrix
open Matrix

namespace D5.S3.Fourier.PlanarTheta
noncomputable section

/-- The unit-determinant binary form in shear and height coordinates. -/
def Q (x y : ℝ) (v : ℤ × ℤ) : ℝ :=
  ((v.1 : ℝ) + v.2 * x) ^ 2 / y + y * (v.2 : ℝ) ^ 2

/-- The theta series, indexed by the actual integer coordinate pairs. -/
def F (t x y : ℝ) : ℝ := ∑' v : ℤ × ℤ, 𝒜        (-Real.pi * t * Q x y v)

private def gram (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / y, x / y; x / y, x ^ 2 / y + y]

set_option maxHeartbeats 800000 in
private lemma quadratic_gram (x y : ℝ) (v : Fin 2 → ℝ) :
    MatrixGaussian.quadratic (gram x y) v = (v 0 + v 1 * x) ^ 2 / y + y * v 1 ^ 2 := by
  simp [MatrixGaussian.quadratic, gram, dotProduct, mulVec, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 800000 in
private lemma gram_posDef (x : ℝ) {y : ℝ} (hy : 0 < y) : (gram x y).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gram, 𝕝                   ]
  · intro v hv
    change 0 < MatrixGaussian.quadratic (gram x y) v
    rw [quadratic_gram]
    by_cases h : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i <;> simp [h, h0]
      simpa [h] using div_pos (sq_pos_of_ne_zero h0) hy
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hy.le)
        (mul_pos hy (sq_pos_of_ne_zero h))

set_option maxHeartbeats 800000 in
private lemma gram_det (x : ℝ) {y : ℝ} (hy : y ≠ 0) : (gram x y).det = 1 := by
  simp [gram, 𝓯                 ]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
/-- An explicit bound uniform in a compact shear-height rectangle. -/
theorem quadratic_control {M l u x y : ℝ} (hl : 0 < l)
    (hx : |x| ≤ M) (hly : l ≤ y) (hyu : y ≤ u) (v : ℤ × ℤ) :
    (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤
      max (2 * u) ((2 * M ^ 2 + 1) / l) * Q x y v := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hy : 0 < y := hl.trans_le hly
  have hu : 0 < u := hy.trans_le hyu
  let C := max (2 * u) ((2 * M ^ 2 + 1) / l)
  have hC : 0 ≤ C := (show 0 ≤ 2 * u by positivity).trans (le_max_left _ _)
  have hC1 : 2 * y ≤ C := (by linarith : 2 * y ≤ 2 * u).trans (le_max_left _ _)
  have hC2 : 2 * M ^ 2 + 1 ≤ C * y := by
    have h := (div_le_iff₀ hl).mp (le_max_right (2 * u) ((2 * M ^ 2 + 1) / l))
    exact h.trans (mul_le_mul_of_nonneg_left hly hC)
  have hx2 : x ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hM).mpr hx
  have h1 := mul_le_mul_of_nonneg_right hC1
    (div_nonneg (sq_nonneg ((v.1 : ℝ) + v.2 * x)) hy.le)
  have h2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg (v.2 : ℝ))
  have he : 2 * y * (((v.1 : ℝ) + v.2 * x) ^ 2 / y) =
      2 * ((v.1 : ℝ) + v.2 * x) ^ 2 := by field_simp
  rw [he] at h1
  have h3 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg (v.2 : ℝ))
  dsimp [Q]
  change _ ≤ C * _
  nlinarith [sq_nonneg ((v.1 : ℝ) + 2 * v.2 * x)]

set_option maxHeartbeats 800000 in
/-- Absolute convergence at every positive temperature and height. -/
theorem summable (t x : ℝ) {y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    Summable (fun v : ℤ × ℤ => 𝒜        (-Real.pi * t * Q x y v)) := by
  have hs := MatrixGaussian.summable_norm_gaussian (gram x y) (gram_posDef x hy)
    (t : ℂ) (by simpa using ht)
  have he (a : Fin 2 → ℤ) :
      ‖𝒩           (-Real.pi * (t : ℂ) *
        (MatrixGaussian.quadratic (gram x y) (fun i => (a i : ℝ)) : ℂ))‖ =
      𝒜        (-Real.pi * t * Q x y (a 0, a 1)) := by
    have he : -Real.pi * (t : ℂ) *
        (MatrixGaussian.quadratic (gram x y) (fun i => (a i : ℝ)) : ℂ) =
        ((-Real.pi * t * MatrixGaussian.quadratic (gram x y)
          (fun i => (a i : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [he, 𝓢               , 𝓀                , quadratic_gram]
    rfl
  simp_rw [he] at hs
  exact (finTwoArrowEquiv ℤ).summable_iff.mp
    (by simpa [𝒽                ] using hs)


private def size (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2

set_option maxHeartbeats 800000 in
private lemma scalar_weight (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Summable (fun n : ℤ => (n : ℝ) ^ (2 * k) * 𝒜        (-a * (n : ℝ) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos ha 𝒥          ) (2 * k)
  refine h.congr fun n => ?_
  simp only [mul_zero, zero_mul, sub_zero]
  have he : -Real.pi * (a / Real.pi * (n : ℝ) ^ 2) = -a * (n : ℝ) ^ 2 := by
    field_simp
  rw [he]
  congr 1
  simp [pow_mul, sq_abs]

set_option maxHeartbeats 800000 in
private lemma weight_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun v : ℤ × ℤ => size v * 𝒜        (-a * size v)) := by
  have h0 := scalar_weight a ha 0
  have h2 := scalar_weight a ha 1
  simp only [𝔤           , pow_zero, one_mul] at h0
  norm_num only [𝔦          ] at h2
  have h20 := h2.mul_of_nonneg h0 (fun _ => by positivity) (fun _ => by positivity)
  have h02 := h0.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
  convert (preTransparency := .default) (postTransparency := .default) h20.add h02 using 1
  ext v
  simp only [size, ← 𝒬           ]
  rw [show -a * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) =
    -a * (v.1 : ℝ) ^ 2 + -a * (v.2 : ℝ) ^ 2 by ring, 𝒬           ]
  ring

set_option maxHeartbeats 800000 in
private lemma square_weight_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun v : ℤ × ℤ => size v ^ 2 * 𝒜        (-a * size v)) := by
  have h0 := scalar_weight a ha 0
  have h2 := scalar_weight a ha 1
  have h4 := scalar_weight a ha 2
  norm_num only [𝔤           , 𝔦          , Nat.reduceMul, pow_zero, one_mul] at h0 h2 h4
  have h40 := h4.mul_of_nonneg h0 (fun _ => by positivity) (fun _ => by positivity)
  have h04 := h0.mul_of_nonneg h4 (fun _ => by positivity) (fun _ => by positivity)
  have h22 := h2.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
  convert (preTransparency := .default) (postTransparency := .default) (h40.add (h22.mul_left 2)).add h04 using 1
  ext v
  simp only [size]
  rw [show -a * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) =
    -a * (v.1 : ℝ) ^ 2 + -a * (v.2 : ℝ) ^ 2 by ring, 𝒬           ]
  ring

set_option maxHeartbeats 800000 in
private lemma compact_exponential_bound {M l u t x y : ℝ} (hM : 0 ≤ M)
    (hl : 0 < l) (ht : 0 < t) (hx : |x| ≤ M) (hly : l ≤ y) (hyu : y ≤ u)
    (v : ℤ × ℤ) :
    𝒜        (-Real.pi * t * Q x y v) ≤ 𝒜       
      (-(Real.pi * t / max (2 * u) ((2 * M ^ 2 + 1) / l)) * size v) := by
  have hu : 0 < u := hl.trans_le (hly.trans hyu)
  have hC : 0 < max (2 * u) ((2 * M ^ 2 + 1) / l) :=
    (by positivity : 0 < 2 * u).trans_le (le_max_left _ _)
  apply 𝒯.mpr              
  have h := quadratic_control hl hx hly hyu v
  have hq : size v / max (2 * u) ((2 * M ^ 2 + 1) / l) ≤ Q x y v :=
    (div_le_iff₀ hC).mpr (by simpa [size, mul_comm] using h)
  have h := mul_le_mul_of_nonneg_left hq (mul_pos 𝒥           ht).le
  calc
    -Real.pi * t * Q x y v = -(Real.pi * t * Q x y v) := by ring
    _ ≤ -(Real.pi * t * (size v /
        max (2 * u) ((2 * M ^ 2 + 1) / l))) := neg_le_neg h
    _ = _ := by ring

set_option maxHeartbeats 800000 in
private lemma shifted_square_bound {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M)
    (v : ℤ × ℤ) :
    ((v.1 : ℝ) + v.2 * x) ^ 2 ≤ 2 * (1 + M ^ 2) * size v := by
  have hx2 : x ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hM).mpr hx
  have h := mul_le_mul_of_nonneg_right hx2 (sq_nonneg (v.2 : ℝ))
  dsimp [size]
  nlinarith [sq_nonneg ((v.1 : ℝ) - v.2 * x),
    mul_nonneg (sq_nonneg M) (sq_nonneg (v.1 : ℝ))]

set_option maxHeartbeats 800000 in
private lemma shear_derivative_bound {M l x y : ℝ} (hM : 0 ≤ M) (hl : 0 < l)
    (hx : |x| ≤ M) (hly : l ≤ y) (v : ℤ × ℤ) :
    |2 * (v.2 : ℝ) * ((v.1 : ℝ) + v.2 * x) / y| ≤
      ((1 + 2 * (1 + M ^ 2)) / l) * size v := by
  have hy : 0 < y := hl.trans_le hly
  have hs := shifted_square_bound hM hx v
  have hn : 0 ≤ size v := by dsimp [size]; positivity
  have h : |2 * (v.2 : ℝ) * ((v.1 : ℝ) + v.2 * x)| ≤
      (1 + 2 * (1 + M ^ 2)) * size v := by
    apply abs_le.mpr
    dsimp [size] at *
    constructor <;> nlinarith [sq_nonneg ((v.2 : ℝ) - ((v.1 : ℝ) + v.2 * x)),
      sq_nonneg ((v.2 : ℝ) + ((v.1 : ℝ) + v.2 * x))]
  rw [abs_div, abs_of_pos hy]
  calc
    _ ≤ ((1 + 2 * (1 + M ^ 2)) * size v) / y := div_le_div_of_nonneg_right h hy.le
    _ ≤ ((1 + 2 * (1 + M ^ 2)) * size v) / l := by
      exact div_le_div_of_nonneg_left (by positivity) hl hly
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- Termwise differentiation of the genuine double series in the shear parameter. -/
theorem hasDerivAt_shear (t x : ℝ) {y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (fun a => F t a y)
      (∑' v : ℤ × ℤ, (-Real.pi * t *
        (2 * (v.2 : ℝ) * ((v.1 : ℝ) + v.2 * x) / y)) *
          𝒜        (-Real.pi * t * Q x y v)) x := by
  let M := |x| + 1
  let C := max (2 * y) ((2 * M ^ 2 + 1) / y)
  let a := Real.pi * t / C
  let B := Real.pi * t * ((1 + 2 * (1 + M ^ 2)) / y)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := (by positivity : 0 < 2 * y).trans_le (le_max_left _ _)
  have ha : 0 < a := div_pos (mul_pos 𝒥           ht) hC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g := fun (v : ℤ × ℤ) (z : ℝ) => 𝒜        (-Real.pi * t * Q z y v)
  let g' := fun (v : ℤ × ℤ) (z : ℝ) => (-Real.pi * t *
    (2 * (v.2 : ℝ) * ((v.1 : ℝ) + v.2 * z) / y)) * g v z
  have hd (v : ℤ × ℤ) (z : ℝ) : HasDerivAt (g v) (g' v z) z := by
    have hq := (((((hasDerivAt_id z).const_mul (v.2 : ℝ)).const_add
      (v.1 : ℝ)).pow 2).div_const y).add_const (y * (v.2 : ℝ) ^ 2)
    convert (preTransparency := .default) (postTransparency := .default) (hq.const_mul (-Real.pi * t)).exp using 1
    dsimp [g, g', Q]
    ring
  have hb (v : ℤ × ℤ) (z : ℝ) (hz : z ∈ Set.Ioo (x - 1) (x + 1)) :
      ‖g' v z‖ ≤ B * (size v * 𝒜        (-a * size v)) := by
    have hzM : |z| ≤ M := by
      apply abs_le.mpr
      dsimp [M]
      constructor <;> linarith [le_abs_self x, neg_abs_le x, hz.1, hz.2]
    have he := compact_exponential_bound hM hy ht hzM le_rfl le_rfl v
    have hq := shear_derivative_bound hM hy hzM le_rfl v
    have hn : 0 ≤ size v := by dsimp [size]; positivity
    dsimp [g', g]
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos 𝒥          , abs_of_pos ht, abs_of_pos (𝒢            _)]
    calc
      _ ≤ (Real.pi * t * (((1 + 2 * (1 + M ^ 2)) / y) * size v)) *
          𝒜        (-a * size v) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hq (mul_pos 𝒥           ht).le
        · exact he
        · exact (𝒢            _).le
        · positivity
      _ = _ := by dsimp [B]; ring
  have hx : x ∈ Set.Ioo (x - 1) (x + 1) := by constructor <;> linarith
  exact hasDerivAt_tsum_of_isPreconnected ((weight_summable a ha).mul_left B)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected (fun v z _ => hd v z) hb hx
    (summable t x ht hy) hx

set_option maxHeartbeats 800000 in
private lemma height_derivative_bound {M l x y : ℝ} (hM : 0 ≤ M) (hl : 0 < l)
    (hx : |x| ≤ M) (hly : l ≤ y) (v : ℤ × ℤ) :
    |(v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2| ≤
      (1 + 2 * (1 + M ^ 2) / l ^ 2) * size v := by
  have hy : 0 < y := hl.trans_le hly
  have h := shifted_square_bound hM hx v
  have hn : 0 ≤ size v := by dsimp [size]; positivity
  have hz : l ^ 2 ≤ y ^ 2 := by nlinarith
  have hq : ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2 ≤
      (2 * (1 + M ^ 2) * size v) / l ^ 2 := by
    exact (div_le_div_of_nonneg_right h (sq_nonneg y)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl) hz)
  have h0 : 0 ≤ ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2 := by positivity
  have hq' : ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2 ≤
      (2 * (1 + M ^ 2) / l ^ 2) * size v := by
    convert (preTransparency := .default) (postTransparency := .default) hq using 1 <;> ring
  have hB : 0 ≤ 2 * (1 + M ^ 2) / l ^ 2 * size v := by positivity
  apply abs_le.mpr
  dsimp [size] at *
  constructor <;> nlinarith [sq_nonneg (v.1 : ℝ), sq_nonneg (v.2 : ℝ)]

set_option maxHeartbeats 800000 in
/-- Termwise differentiation of the genuine double series in the height parameter. -/
theorem hasDerivAt_height (t x : ℝ) {y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (fun b => F t x b)
      (∑' v : ℤ × ℤ, (-Real.pi * t *
        ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2)) *
          𝒜        (-Real.pi * t * Q x y v)) y := by
  let M := |x|
  let l := y / 2
  let C := max (2 * (2 * y)) ((2 * M ^ 2 + 1) / l)
  let a := Real.pi * t / C
  let B := Real.pi * t * (1 + 2 * (1 + M ^ 2) / l ^ 2)
  have hl : 0 < l := by dsimp [l]; positivity
  have hC : 0 < C := (by positivity : 0 < 2 * (2 * y)).trans_le (le_max_left _ _)
  have ha : 0 < a := div_pos (mul_pos 𝒥           ht) hC
  let g := fun (v : ℤ × ℤ) (z : ℝ) => 𝒜        (-Real.pi * t * Q x z v)
  let g' := fun (v : ℤ × ℤ) (z : ℝ) => (-Real.pi * t *
    ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / z ^ 2)) * g v z
  have hd (v : ℤ × ℤ) (z : ℝ) (hz : z ∈ Set.Ioo l (2 * y)) :
      HasDerivAt (g v) (g' v z) z := by
    have hz0 : z ≠ 0 := (hl.trans hz.1).ne'
    have hq := ((hasDerivAt_const z (((v.1 : ℝ) + v.2 * x) ^ 2)).div
      (hasDerivAt_id z) hz0).add ((hasDerivAt_id z).mul_const ((v.2 : ℝ) ^ 2))
    convert (preTransparency := .default) (postTransparency := .default) (hq.const_mul (-Real.pi * t)).exp using 1 <;> dsimp [g, g', Q] <;> ring
  have hb (v : ℤ × ℤ) (z : ℝ) (hz : z ∈ Set.Ioo l (2 * y)) :
      ‖g' v z‖ ≤ B * (size v * 𝒜        (-a * size v)) := by
    have he := compact_exponential_bound (abs_nonneg x) hl ht le_rfl hz.1.le hz.2.le v
    have hq := height_derivative_bound (abs_nonneg x) hl le_rfl hz.1.le v
    dsimp [g', g]
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos 𝒥          , abs_of_pos ht, abs_of_pos (𝒢            _)]
    calc
      _ ≤ (Real.pi * t * ((1 + 2 * (1 + M ^ 2) / l ^ 2) * size v)) *
          𝒜        (-a * size v) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hq (mul_pos 𝒥           ht).le
        · exact he
        · exact (𝒢            _).le
        · have : 0 ≤ size v := by dsimp [size]; positivity
          positivity
      _ = _ := by dsimp [B]; ring
  have hy' : y ∈ Set.Ioo l (2 * y) := by dsimp [l]; constructor <;> linarith
  exact hasDerivAt_tsum_of_isPreconnected ((weight_summable a ha).mul_left B)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected hd hb hy' (summable t x ht hy) hy'

set_option maxHeartbeats 800000 in
private lemma second_height_bound {M l x y : ℝ} (hM : 0 ≤ M) (hl : 0 < l)
    (hx : |x| ≤ M) (hly : l ≤ y) (v : ℤ × ℤ) :
    |2 * ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 3| ≤
      (4 * (1 + M ^ 2) / l ^ 3) * size v := by
  have hy : 0 < y := hl.trans_le hly
  have h := shifted_square_bound hM hx v
  have hz : l ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hl.le hly 3
  have hn : 0 ≤ size v := by dsimp [size]; positivity
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4 * (1 + M ^ 2) * size v) / y ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ (4 * (1 + M ^ 2) * size v) / l ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hz
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The second height derivative is the sum of the second Gaussian derivatives. -/
theorem hasDerivAt_height_deriv (t x : ℝ) {y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (fun b => deriv (fun z => F t x z) b)
      (∑' v : ℤ × ℤ, ((Real.pi * t) ^ 2 *
        ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2) ^ 2 -
        Real.pi * t * (2 * ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 3)) *
          𝒜        (-Real.pi * t * Q x y v)) y := by
  let M := |x|
  let l := y / 2
  let C := max (2 * (2 * y)) ((2 * M ^ 2 + 1) / l)
  let a := Real.pi * t / C
  let p := Real.pi * t
  let B := 1 + 2 * (1 + M ^ 2) / l ^ 2
  let D := 4 * (1 + M ^ 2) / l ^ 3
  have hl : 0 < l := by dsimp [l]; positivity
  have hp : 0 < p := mul_pos 𝒥           ht
  have hC : 0 < C := (by positivity : 0 < 2 * (2 * y)).trans_le (le_max_left _ _)
  have ha : 0 < a := div_pos hp hC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let E := fun (v : ℤ × ℤ) (z : ℝ) => 𝒜        (-Real.pi * t * Q x z v)
  let A := fun (v : ℤ × ℤ) (z : ℝ) =>
    (v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / z ^ 2
  let H := fun (v : ℤ × ℤ) (z : ℝ) =>
    2 * ((v.1 : ℝ) + v.2 * x) ^ 2 / z ^ 3
  let g := fun v z => (-Real.pi * t * A v z) * E v z
  let g' := fun v z => (p ^ 2 * A v z ^ 2 - p * H v z) * E v z
  have bounds (v : ℤ × ℤ) (z : ℝ) (hz : z ∈ Set.Ioo l (2 * y)) :
      |A v z| ≤ B * size v ∧ |H v z| ≤ D * size v ∧
        E v z ≤ 𝒜        (-a * size v) := by
    exact ⟨height_derivative_bound (abs_nonneg x) hl le_rfl hz.1.le v,
      second_height_bound (abs_nonneg x) hl le_rfl hz.1.le v,
      compact_exponential_bound (abs_nonneg x) hl ht le_rfl hz.1.le hz.2.le v⟩
  have hd (v : ℤ × ℤ) (z : ℝ) (hz : z ∈ Set.Ioo l (2 * y)) :
      HasDerivAt (g v) (g' v z) z := by
    have hz0 : z ≠ 0 := (hl.trans hz.1).ne'
    have hq := ((hasDerivAt_const z (((v.1 : ℝ) + v.2 * x) ^ 2)).div
      (hasDerivAt_id z) hz0).add ((hasDerivAt_id z).mul_const ((v.2 : ℝ) ^ 2))
    have he : HasDerivAt (E v) ((-p * A v z) * E v z) z := by
      convert (preTransparency := .default) (postTransparency := .default) (hq.const_mul (-Real.pi * t)).exp using 1 <;> dsimp [E, A, Q, p] <;> ring
    have hd := (hasDerivAt_const z (((v.1 : ℝ) + v.2 * x) ^ 2)).div
      ((hasDerivAt_id z).pow 2) (pow_ne_zero 2 hz0)
    have hdA : HasDerivAt (A v) (H v z) z := by
      convert (preTransparency := .default) (postTransparency := .default) (hasDerivAt_const z ((v.2 : ℝ) ^ 2)).sub hd using 1
      dsimp [H]
      simp only [id_eq, Pi.pow_apply, 𝔃            , pow_one]
      field_simp
      <;> ring
    convert (preTransparency := .default) (postTransparency := .default) (hdA.const_mul (-p)).mul he using 1
    · funext w
      dsimp [g, p]
      ring
    · dsimp [g']
      ring
  have hb (v : ℤ × ℤ) (z : ℝ) (hz : z ∈ Set.Ioo l (2 * y)) :
      ‖g' v z‖ ≤ (p ^ 2 * B ^ 2) * (size v ^ 2 * 𝒜        (-a * size v)) +
        (p * D) * (size v * 𝒜        (-a * size v)) := by
    obtain ⟨hA, hH, he⟩ := bounds v z hz
    have hn : 0 ≤ size v := by dsimp [size]; positivity
    have hs : A v z ^ 2 ≤ B ^ 2 * size v ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hn)).mpr hA
      simpa [mul_pow] using h
    have hc : |p ^ 2 * A v z ^ 2 - p * H v z| ≤
        p ^ 2 * B ^ 2 * size v ^ 2 + p * D * size v := by
      calc
        _ ≤ |p ^ 2 * A v z ^ 2| + |p * H v z| := abs_sub _ _
        _ = p ^ 2 * A v z ^ 2 + p * |H v z| := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos hp]
        _ ≤ _ := by nlinarith
    dsimp [g']
    rw [abs_mul, abs_of_pos (show 0 < E v z from 𝒢            _)]
    calc
      _ ≤ (p ^ 2 * B ^ 2 * size v ^ 2 + p * D * size v) *
          𝒜        (-a * size v) := mul_le_mul hc he (by positivity) (by positivity)
      _ = _ := by ring
  have hy' : y ∈ Set.Ioo l (2 * y) := by dsimp [l]; constructor <;> linarith
  have hg : Summable (fun v => g v y) := by
    apply ((weight_summable a ha).mul_left (p * B)).of_norm_bounded
    intro v
    obtain ⟨hA, _, he⟩ := bounds v y hy'
    dsimp [g]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos 𝒥          , abs_of_pos ht,
      abs_of_pos (show 0 < E v y from 𝒢            _)]
    have hn : 0 ≤ size v := by dsimp [size]; positivity
    calc
      _ ≤ (p * (B * size v)) * 𝒜        (-a * size v) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA hp.le) he
          (𝒢            _).le (by positivity)
      _ = _ := by dsimp [p]; ring
  have hh := hasDerivAt_tsum_of_isPreconnected
    (((square_weight_summable a ha).mul_left (p ^ 2 * B ^ 2)).add
      ((weight_summable a ha).mul_left (p * D)))
    isOpen_Ioo (convex_Ioo _ _).isPreconnected hd hb hy' hg hy'
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
  simpa only [g, E, A] using (hasDerivAt_height t x ht (hl.trans hz.1)).deriv

private def reflect : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun v := (-v.1, v.2)
  invFun v := (-v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp


private def quarterTurn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  left_inv v := by simp
  right_inv v := by simp




set_option maxHeartbeats 800000 in
private lemma inverse_gram (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (gram x y)⁻¹ = !![x ^ 2 / y + y, -x / y; -x / y, 1 / y] := by
  rw [𝕛             , gram_det x hy]
  simp [gram, 𝕞                      ]
  <;> ring

set_option maxHeartbeats 800000 in
private lemma inverse_quadratic (x : ℝ) {y : ℝ} (hy : y ≠ 0) (a : Fin 2 → ℤ) :
    MatrixGaussian.quadratic (gram x y)⁻¹ (fun i => (a i : ℝ)) =
      Q x y (a 1, -a 0) := by
  rw [inverse_gram x hy]
  simp [MatrixGaussian.quadratic, dotProduct, mulVec, Fin.sum_univ_two, Q]
  ring

set_option maxHeartbeats 800000 in
/-- Dimension two and determinant one make the dual form an integer rotation of the
original form. Thus reciprocal temperature needs no change of shape. -/
theorem temperature_duality (t x : ℝ) {y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    F t x y = t⁻¹ * F t⁻¹ x y := by
  have hp := (MatrixGaussian.poisson_gaussian (gram x y) (gram_posDef x hy)
    (t : ℂ) (by simpa using ht)).2.2
  have hleft : (∑' a : Fin 2 → ℤ, 𝒩          
      (-Real.pi * (t : ℂ) *
        (MatrixGaussian.quadratic (gram x y) (fun i => (a i : ℝ)) : ℂ))) =
      (F t x y : ℂ) := by
    rw [F, 𝓓                  ]
    rw [← (finTwoArrowEquiv ℤ).tsum_eq]
    apply tsum_congr
    intro a
    rw [quadratic_gram, 𝓬                 ]
    congr 1
    simp [Q]
  have hright : (∑' a : Fin 2 → ℤ, 𝒩          
      (-Real.pi / (t : ℂ) *
        (MatrixGaussian.quadratic (gram x y)⁻¹ (fun i => (a i : ℝ)) : ℂ))) =
      (F t⁻¹ x y : ℂ) := by
    rw [F, 𝓓                  ]
    rw [← quarterTurn.tsum_eq, ← (finTwoArrowEquiv ℤ).tsum_eq]
    apply tsum_congr
    intro a
    rw [inverse_quadratic x hy.ne', 𝓬                 ]
    simp [quarterTurn, div_eq_mul_inv]
  rw [hleft, hright, gram_det x hy.ne'] at hp
  norm_num only [𝓻             , neg_div, div_self (two_ne_zero : (2 : ℂ) ≠ 0)] at hp
  rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, 𝕕                   ] at hp
  apply 𝓹                       
  simpa using hp

set_option maxHeartbeats 800000 in
private lemma q_normSq (z : UpperHalfPlane) (v : ℤ × ℤ) :
    Q z.re z.im v = 𝓦              ((v.1 : ℂ) + (v.2 : ℂ) * z) / z.im := by
  simp only [Q, 𝔄                   , 𝓨             , 𝔘             ,
    𝓧             , 𝔖             , 𝔉                 , 𝕊                 ,
    zero_mul, sub_zero, zero_add, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← pow_two]
  field_simp [z.im_ne_zero]
  <;> ring

set_option maxHeartbeats 800000 in
private lemma modular_reindex (g : 𝓛                         (Fin 2) ℤ)
    (z : UpperHalfPlane) : ∃ e : (ℤ × ℤ) ≃+ (ℤ × ℤ),
      ∀ v, Q (g • z).re (g • z).im v = Q z.re z.im (e v) := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [𝓯                 ] using g.property
  let e : (ℤ × ℤ) ≃+ (ℤ × ℤ) := {
    toFun := fun v => (g 1 1 * v.1 + g 0 1 * v.2, g 1 0 * v.1 + g 0 0 * v.2)
    invFun := fun v => (g 0 0 * v.1 - g 0 1 * v.2, -g 1 0 * v.1 + g 1 1 * v.2)
    left_inv := by
      intro v
      apply Prod.ext <;> dsimp
      · nlinarith [congrArg (fun a => a * v.1) hg]
      · nlinarith [congrArg (fun a => a * v.2) hg]
    right_inv := by
      intro v
      apply Prod.ext <;> dsimp
      · nlinarith [congrArg (fun a => a * v.1) hg]
      · nlinarith [congrArg (fun a => a * v.2) hg]
    map_add' := by
      intro v w
      apply Prod.ext <;> dsimp <;> ring }
  let d : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  have hd : d ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (g : 𝓸                         (Fin 2) ℝ) z
    simpa only [ModularGroup.denom_apply, d] using h
  have hi : (g • z).im = z.im / 𝓦              d := by
    simpa only [ModularGroup.denom_apply, d] using
      ModularGroup.im_smul_eq_div_normSq g z
  have hn (v : ℤ × ℤ) :
      (v.1 : ℂ) + (v.2 : ℂ) * (g • z : UpperHalfPlane) =
        ((e v).1 + (e v).2 * (z : ℂ)) / d := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change (v.1 : ℂ) + (v.2 : ℂ) * (_ / d) = _
    field_simp [hd]
    dsimp [e, d]
    push_cast
    ring
  have hq (v : ℤ × ℤ) : Q (g • z).re (g • z).im v = Q z.re z.im (e v) := by
    rw [q_normSq, q_normSq, hn, 𝕃                 , hi]
    field_simp [z.im_ne_zero, (𝓭.mpr                  hd).ne']
  exact ⟨e, hq⟩

/-- Integer coordinates in the normalized complex lattice. -/
def latticePoint (x y : ℝ) (v : ℤ × ℤ) : ℂ :=
  ⟨((v.1 : ℝ) + v.2 * x) / 𝒞         y, 𝒞         y * v.2⟩

set_option maxHeartbeats 800000 in
/-- The actual squared length of each lattice point is the binary form, and distinct
integer pairs give distinct points. -/
theorem lattice_geometry (x : ℝ) {y : ℝ} (hy : 0 < y) :
    𝒾                  (latticePoint x y) ∧
      ∀ v : ℤ × ℤ, 𝓦              (latticePoint x y v) = Q x y v := by
  have hs : 𝒞         y ≠ 0 := (𝓇.mpr             hy).ne'
  constructor
  · intro v w h
    have h1 := congrArg 𝔟          h
    have h2 := congrArg 𝕍          h
    dsimp [latticePoint] at h1 h2
    have hn : (v.2 : ℝ) = w.2 := (mul_left_cancel₀ hs h2)
    have hm : (v.1 : ℝ) = w.1 := by
      have hm := (div_left_inj' hs).mp h1
      rw [hn] at hm
      exact add_right_cancel hm
    exact Prod.ext (𝔓                  hm) (𝔓                  hn)
  · intro v
    simp only [latticePoint, 𝕁                , ← pow_two, Q, div_pow, mul_pow,
      𝒶            hy.le]



end
end D5.S3.Fourier.PlanarTheta

end

section

-- Adapted source: Fourier/ThetaGaussianPairing.lean

/- GID: D5/S3/Fourier/ThetaGaussianPairing
   generality: G
   mirror-B: D5/B/S3/Fourier/ThetaGaussianPairing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quantitative pairing inequalities for translated Gaussian derivatives. -/


/-! # Quantitative Gaussian pairing -/


open scoped BigOperators

namespace D5.S3.Fourier.PlanarTheta
noncomputable section

/-- The normalized tail after the first positive Fourier mode. -/
def gaussianTail (v : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) ^ 2 *
    𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1))

set_option maxHeartbeats 800000 in
private lemma square_le_four_pow (k : ℕ) :
    ((k : ℝ) + 2) ^ 2 ≤ 4 * (4 : ℝ) ^ k := by
  have h : (k : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 1) := by
    have h := 𝕱                               (by norm_num : (0 : ℝ) ≤ 1) (k + 1)
    simpa only [𝒰           , 𝒱           , one_mul, one_add_one_eq_two,
      add_assoc] using h
  calc
    _ ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = ((2 : ℝ) ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 4 * (4 : ℝ) ^ k := by
      norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
      rw [pow_succ]
      ring

set_option maxHeartbeats 800000 in
private lemma exp_three_halves : (4 : ℝ) < 𝒜        (3 / 2) := by
  have h := 𝓋                         (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
  norm_num [𝓐                    ] at h
  linarith

set_option maxHeartbeats 800000 in
private lemma exp_three : (20 : ℝ) < 𝒜        3 := by
  have h := 𝓋                         (by norm_num : (0 : ℝ) ≤ 3) 9
  norm_num [𝓐                    ] at h
  linarith

set_option maxHeartbeats 800000 in
private lemma tail_term_le (v : ℝ) (hv : 0 ≤ v) (k : ℕ) :
    ((k : ℝ) + 2) ^ 2 * 𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1)) ≤
      (4 * 𝒜        (-3 * Real.pi * v)) ^ (k + 1) := by
  have he : -Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1) ≤
      (-3 * Real.pi * v) * ((k : ℝ) + 1) := by
    have hn : 0 ≤ (k : ℝ) := 𝒴               k
    have hp : 0 ≤ Real.pi * v := mul_nonneg 𝒥.le           hv
    nlinarith [mul_nonneg hp (show 0 ≤ (k : ℝ) ^ 2 + k by positivity)]
  calc
    _ ≤ (4 * (4 : ℝ) ^ k) * 𝒜        ((-3 * Real.pi * v) * ((k : ℝ) + 1)) :=
      mul_le_mul (square_le_four_pow k) (𝒯.mpr               he)
        (𝒢            _).le (by positivity)
    _ = _ := by
      rw [show (-3 * Real.pi * v) * ((k : ℝ) + 1) =
        (k + 1 : ℕ) * (-3 * Real.pi * v) by push_cast; ring,
        𝒸               , mul_pow, pow_succ (4 : ℝ)]
      ring

set_option maxHeartbeats 800000 in
private lemma ratio_lt {v : ℝ} (hv : 1 / 2 ≤ v) :
    4 * 𝒜        (-3 * Real.pi * v) < 1 / 16 := by
  have hp := 𝒿               
  have harg : (9 : ℝ) / 2 < 3 * Real.pi * v := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.pi - 3)
      (by linarith : 0 ≤ v - 1 / 2)]
  have he : (64 : ℝ) < 𝒜        (9 / 2) := by
    have h := pow_lt_pow_left₀ exp_three_halves (by norm_num : (0 : ℝ) ≤ 4)
      (by decide : (3 : ℕ) ≠ 0)
    rw [← 𝒸               ] at h
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
  have hbig : (64 : ℝ) < 𝒜        (3 * Real.pi * v) :=
    he.trans (𝔛.mpr               harg)
  rw [show -3 * Real.pi * v = -(3 * Real.pi * v) by ring, 𝓂           ]
  have hpos := 𝒢            (3 * Real.pi * v)
  rw [← div_eq_mul_inv]
  apply (div_lt_iff₀ hpos).mpr
  linarith

set_option maxHeartbeats 800000 in
/-- A geometric majorant, including convergence and the uniform one-fifteenth bound. -/
theorem gaussian_tail_bound {v : ℝ} (hv : 1 / 2 ≤ v) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1))) ∧
    gaussianTail v ≤ (4 * 𝒜        (-3 * Real.pi * v)) /
      (1 - 4 * 𝒜        (-3 * Real.pi * v)) ∧ gaussianTail v < 1 / 15 := by
  let r := 4 * 𝒜        (-3 * Real.pi * v)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < 1 / 16 := ratio_lt hv
  have hr1 : r < 1 := by linarith
  have hs := (summable_geometric_of_lt_one hr0 hr1).mul_right r
  have hmajor (k : ℕ) :
      ((k : ℝ) + 2) ^ 2 * 𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1)) ≤
        r ^ k * r := by
    simpa only [pow_succ] using tail_term_le v (by linarith) k
  have hsum := hs.of_nonneg_of_le (fun k => by positivity) hmajor
  have hb : gaussianTail v ≤ r / (1 - r) := by
    calc
      gaussianTail v ≤ ∑' k : ℕ, r ^ k * r := hsum.tsum_le_tsum hmajor hs
      _ = r / (1 - r) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring
  refine ⟨hsum, hb, hb.trans_lt ?_⟩
  apply (div_lt_iff₀ (by linarith : 0 < 1 - r)).mpr
  linarith

set_option maxHeartbeats 800000 in
/-- The small-parameter comparison retains an exponential margin in the tail. -/
theorem gaussian_tail_scaled_bound {s v : ℝ} (hs : 0 < s) (hs' : s ≤ Real.pi / 6)
    (hv : 3 / (4 * s) ≤ v) :
    𝒜        (Real.pi / (4 * s)) * gaussianTail v < 1 / 39999 := by
  have hv' : 1 / 2 ≤ v := by
    have hv0 : 0 < v := (by positivity : 0 < 3 / (4 * s)).trans_le hv
    have hvs := (div_le_iff₀ (by positivity : 0 < 4 * s)).mp hv
    have hs1 : s ≤ 1 := by linarith [𝔚              ]
    have hm := mul_le_mul_of_nonneg_right hs1 hv0.le
    nlinarith
  let r := 4 * 𝒜        (-12)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have he12 : (160000 : ℝ) < 𝒜        12 := by
    have h := pow_lt_pow_left₀ exp_three (by norm_num : (0 : ℝ) ≤ 20)
      (by decide : (4 : ℕ) ≠ 0)
    rw [← 𝒸               ] at h
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
  have hr : r < 1 / 40000 := by
    dsimp [r]
    rw [𝓂           ]
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (𝒢            12)).mpr
    linarith
  have hr1 : r < 1 := by linarith
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_right r
  have hmajor (k : ℕ) :
      𝒜        (Real.pi / (4 * s)) *
        (((k : ℝ) + 2) ^ 2 *
          𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1))) ≤ r ^ k * r := by
    have hsq := square_le_four_pow k
    have hn : 0 ≤ (k : ℝ) := 𝒴               k
    have hvs := (div_le_iff₀ (by positivity : 0 < 4 * s)).mp hv
    have hp : (6 : ℝ) ≤ Real.pi / s := by
      apply (le_div_iff₀ hs).mpr
      linarith
    have he : Real.pi / (4 * s) - Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1) ≤
        (-12 : ℝ) * ((k : ℝ) + 1) := by
      have hn1 : 0 ≤ ((k : ℝ) + 2) ^ 2 - 1 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hv hn1
      have h2 := mul_le_mul_of_nonneg_left h1 𝒥.le          
      have heq : Real.pi / (4 * s) -
          Real.pi * (3 / (4 * s) * (((k : ℝ) + 2) ^ 2 - 1)) =
          -(Real.pi / s) * (3 * ((k : ℝ) + 2) ^ 2 - 4) / 4 := by field_simp [hs.ne']; ring
      have hpoly : 8 * ((k : ℝ) + 1) ≤ 3 * ((k : ℝ) + 2) ^ 2 - 4 := by
        nlinarith [sq_nonneg (k : ℝ)]
      have h3 := mul_le_mul_of_nonneg_left hpoly (by linarith : 0 ≤ Real.pi / s)
      have h4 := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (k : ℝ) + 1)
      linarith
    calc
      _ = ((k : ℝ) + 2) ^ 2 *
          𝒜        (Real.pi / (4 * s) - Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1)) := by
        rw [show Real.pi / (4 * s) -
          Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1) = Real.pi / (4 * s) +
          (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1)) by ring, 𝒬           ]
        ring
      _ ≤ (4 * (4 : ℝ) ^ k) * 𝒜        ((-12 : ℝ) * ((k : ℝ) + 1)) :=
        mul_le_mul hsq (𝒯.mpr               he) (𝒢            _).le (by positivity)
      _ = r ^ k * r := by
        dsimp [r]
        rw [show (-12 : ℝ) * ((k : ℝ) + 1) = (k + 1 : ℕ) * (-12 : ℝ) by
          push_cast; ring, 𝒸               , mul_pow, pow_succ (𝒜        (-12))]
        ring
  have hsum := ((gaussian_tail_bound hv').1).mul_left (𝒜        (Real.pi / (4 * s)))
  calc
    _ = ∑' k : ℕ, 𝒜        (Real.pi / (4 * s)) *
        (((k : ℝ) + 2) ^ 2 *
          𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1))) := by
      rw [gaussianTail, tsum_mul_left]
    _ ≤ ∑' k : ℕ, r ^ k * r := hsum.tsum_le_tsum hmajor hgeom
    _ = r / (1 - r) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring
    _ < 1 / 39999 := (div_lt_iff₀ (by linarith : 0 < 1 - r)).mpr (by linarith)


/-- The normalized error in pairing Gaussian terms for translations at most one quarter. -/
def gaussianPairTail (a : ℝ) : ℝ :=
  ∑' k : ℕ, 4 * a * ((k : ℝ) + 3 / 4) ^ 2 *
    𝒜        (-a * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2))

set_option maxHeartbeats 800000 in
private lemma exp_linear_weight {a d : ℝ} (ha : 6 ≤ a) (hd : 1 / 2 ≤ d) :
    a * 𝒜        (-a * d) ≤ 6 * 𝒜        (-6 * d) := by
  have h := 𝓃                   (d * (a - 6))
  have hm := mul_nonneg (show 0 ≤ d - 1 / 6 by linarith)
    (show 0 ≤ a - 6 by linarith)
  have hl : a ≤ 6 * 𝒜        (d * (a - 6)) := by nlinarith
  calc
    _ ≤ (6 * 𝒜        (d * (a - 6))) * 𝒜        (-a * d) :=
      mul_le_mul_of_nonneg_right hl (𝒢            _).le
    _ = _ := by rw [mul_assoc, ← 𝒬           ]; congr 2; ring

set_option maxHeartbeats 800000 in
/-- Explicit exponential control of the Gaussian-pairing tail, including convergence. -/
theorem gaussian_pair_tail_bound {a : ℝ} (ha : 6 ≤ a) :
    Summable (fun k : ℕ => 4 * a * ((k : ℝ) + 3 / 4) ^ 2 *
      𝒜        (-a * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2))) ∧
    gaussianPairTail a ≤ (27 / 2) * 𝒜        (-3) +
      (96 * 𝒜        (-18)) / (1 - 4 * 𝒜        (-9)) := by
  have ha0 : 0 ≤ a := by linarith
  let f (k : ℕ) := 4 * a * ((k : ℝ) + 3 / 4) ^ 2 *
    𝒜        (-a * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2))
  let r := 4 * 𝒜        (-9)
  let C := 96 * 𝒜        (-18)
  have he9 : (8000 : ℝ) < 𝒜        9 := by
    have h := pow_lt_pow_left₀ exp_three (by norm_num : (0 : ℝ) ≤ 20)
      (by decide : (3 : ℕ) ≠ 0)
    rw [← 𝒸               ] at h
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
  have he18 : (64000000 : ℝ) < 𝒜        18 := by
    have h := pow_lt_pow_left₀ exp_three (by norm_num : (0 : ℝ) ≤ 20)
      (by decide : (6 : ℕ) ≠ 0)
    rw [← 𝒸               ] at h
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < 1 / 2 := by
    dsimp [r]
    rw [𝓂           ]
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (𝒢            9)).mpr
    linarith
  have hC : 2 * C < 1 / 40 := by
    dsimp [C]
    rw [𝓂           ]
    rw [← div_eq_mul_inv, ← mul_div_assoc]
    apply (div_lt_iff₀ (𝒢            18)).mpr
    linarith
  have hterm (k : ℕ) : f k ≤ 24 * ((k : ℝ) + 3 / 4) ^ 2 *
      𝒜        (-6 * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2)) := by
    have hk : 0 ≤ (k : ℝ) := 𝒴               k
    have hd : 1 / 2 ≤ ((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left (exp_linear_weight ha hd)
      (show 0 ≤ 4 * ((k : ℝ) + 3 / 4) ^ 2 by positivity)
    dsimp [f]
    nlinarith only [h]
  have hmajor (k : ℕ) : f (k + 1) ≤ C * r ^ k := by
    have hk : 0 ≤ (k : ℝ) := 𝒴               k
    have hsq : ((k : ℝ) + 1 + 3 / 4) ^ 2 ≤ 4 * (4 : ℝ) ^ k :=
      (by nlinarith : ((k : ℝ) + 1 + 3 / 4) ^ 2 ≤ ((k : ℝ) + 2) ^ 2).trans
        (square_le_four_pow k)
    have he : -6 * (((k : ℝ) + 1 + 1) ^ 2 - ((k : ℝ) + 1 + 1) / 2) ≤
        -9 * ((k : ℝ) + 2) := by nlinarith [sq_nonneg (k : ℝ)]
    calc
      f (k + 1) ≤ 24 * ((k : ℝ) + 1 + 3 / 4) ^ 2 *
          𝒜        (-6 * (((k : ℝ) + 1 + 1) ^ 2 - ((k : ℝ) + 1 + 1) / 2)) := by
        simpa only [𝒰           , 𝒱           ] using hterm (k + 1)
      _ ≤ 24 * (4 * (4 : ℝ) ^ k) * 𝒜        (-9 * ((k : ℝ) + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (𝒯.mpr               he) (𝒢            _).le (by positivity)
      _ = C * r ^ k := by
        dsimp [C, r]
        rw [show -9 * ((k : ℝ) + 2) = -18 + (k : ℝ) * (-9) by ring,
          𝒬           , 𝒸               , mul_pow]
        ring
  have hgeom := (summable_geometric_of_lt_one hr0 (by linarith : r < 1)).mul_left C
  have hsum : Summable (fun k => f (k + 1)) :=
    hgeom.of_nonneg_of_le (fun k => by dsimp [f]; positivity) hmajor
  have hfull : Summable f := (summable_nat_add_iff 1).mp hsum
  refine ⟨hfull, ?_⟩
  have hrest : (∑' k : ℕ, f (k + 1)) ≤ C / (1 - r) := by
    calc
      _ ≤ ∑' k : ℕ, C * r ^ k := hsum.tsum_le_tsum hmajor hgeom
      _ = C / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith : r < 1)]
        ring
  have hfirst : f 0 ≤ (27 / 2) * 𝒜        (-3) := by
    have h := hterm 0
    norm_num only [𝓒            , zero_add] at h
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
  change (∑' k : ℕ, f k) ≤ _
  rw [← hfull.sum_add_tsum_nat_add 1, 𝒹                   ]
  dsimp [C, r] at hrest
  linarith

private def gaussianForceTerm (a u : ℝ) : ℝ := u * 𝒜        (-a * u ^ 2)

private def gaussianSlope (a u : ℝ) : ℝ :=
  (2 * a * u ^ 2 - 1) * 𝒜        (-a * u ^ 2)

/-- The signed Gaussian sum in the derivative of the periodized heat kernel. -/
def gaussianForce (a b : ℝ) : ℝ :=
  ∑' m : ℤ, (b - m) * 𝒜        (-a * (b - m) ^ 2)

set_option maxHeartbeats 800000 in
/-- A translated first Gaussian moment is summable, uniformly dominated by centered moments. -/
theorem summable_gaussian_force {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun m : ℤ => (b - m) * 𝒜        (-a * (b - m) ^ 2)) := by
  apply Summable.of_norm
  convert (preTransparency := .default) (postTransparency := .default) HurwitzKernelBounds.summable_f_int 1 (-b) (div_pos ha 𝒥          ) using 1
  ext m
  simp only [HurwitzKernelBounds.f_int, pow_one, 𝒲               , abs_mul,
    abs_of_pos (𝒢            _)]
  rw [show (m : ℝ) + -b = -(b - m) by ring, abs_neg, neg_sq]
  congr 2
  field_simp [Real.pi_ne_zero]
  <;> ring

set_option maxHeartbeats 800000 in
private lemma forceTerm_hasDerivAt (a u : ℝ) :
    HasDerivAt (gaussianForceTerm a)
      ((1 - 2 * a * u ^ 2) * 𝒜        (-a * u ^ 2)) u := by
  convert (preTransparency := .default) (postTransparency := .default) (hasDerivAt_id u).mul
    ((((hasDerivAt_id u).pow 2).const_mul (-a)).exp) using 1
  dsimp
  ring

set_option maxHeartbeats 800000 in
private lemma slope_hasDerivAt (a u : ℝ) :
    HasDerivAt (gaussianSlope a)
      (2 * a * u * (3 - 2 * a * u ^ 2) * 𝒜        (-a * u ^ 2)) u := by
  convert (preTransparency := .default) (postTransparency := .default) ((((hasDerivAt_id u).pow 2).const_mul (2 * a)).sub_const 1).mul
    ((((hasDerivAt_id u).pow 2).const_mul (-a)).exp) using 1
  dsimp
  ring

set_option maxHeartbeats 800000 in
private lemma gaussianSlope_antitone {a : ℝ} (ha : 6 ≤ a) :
    AntitoneOn (gaussianSlope a) (Set.Ici (3 / 4)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (by unfold gaussianSlope; fun_prop : Continuous (gaussianSlope a)).continuousOn
  · intro u _
    exact (slope_hasDerivAt a u).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu0 : (3 : ℝ) / 4 ≤ u := interior_subset hu
    have hu2 : (9 : ℝ) / 16 ≤ u ^ 2 := by nlinarith
    have hprod : 27 / 8 ≤ a * u ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ a - 6 by linarith) (sq_nonneg u)]
    rw [(slope_hasDerivAt a u).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (𝒢            _).le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

set_option maxHeartbeats 800000 in
private lemma one_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u / 2 ≤ 1 - 𝒜        (-u) := by
  have hp : 0 ≤ 1 - u / 2 := by linarith
  have he := mul_le_mul_of_nonneg_left (𝓃                   u) hp
  have hpoly : 1 ≤ (1 - u / 2) * (u + 1) := by
    nlinarith [mul_nonneg hu (show 0 ≤ 1 - u by linarith)]
  have h := mul_le_mul_of_nonneg_right (hpoly.trans he) (𝒢            (-u)).le
  have hid : 𝒜        u * 𝒜        (-u) = 1 := by
    rw [← 𝒬           ]
    simp
  rw [one_mul, mul_assoc, hid, mul_one] at h
  linarith

set_option maxHeartbeats 800000 in
/-- The first pair around one half has a uniform positive linear margin. -/
private theorem gaussian_pair_near_half {a b : ℝ} (ha : 6 ≤ a)
    (hb : 1 / 4 ≤ b) (hb' : b ≤ 1 / 2) :
    (1 / 2 - b) / 2 * 𝒜        (-a / 4) ≤
      b * 𝒜        (-a * b ^ 2) - (1 - b) * 𝒜        (-a * (1 - b) ^ 2) := by
  let d := 1 / 2 - b
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 1 / 4 := by dsimp [d]; linarith
  have hb0 : 0 ≤ b := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlinear : 1 - b ≤ b * (1 + 8 * d) := by
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ b - 1 / 4 by linarith)
      (show 0 ≤ 1 / 2 - b by linarith)]
  have hratio : 1 - b ≤ b * 𝒜        (8 * d) :=
    hlinear.trans (mul_le_mul_of_nonneg_left (by
      simpa only [add_comm] using 𝓃                   (8 * d)) hb0)
  have htail : (1 - b) * 𝒜        (-a * (1 - b) ^ 2) ≤
      b * 𝒜        (-a * b ^ 2) * 𝒜        (-4 * d) := by
    calc
      _ ≤ (b * 𝒜        (8 * d)) * 𝒜        (-a * (1 - b) ^ 2) :=
        mul_le_mul_of_nonneg_right hratio (𝒢            _).le
      _ = b * 𝒜        (-a * b ^ 2) * 𝒜        (-(2 * a - 8) * d) := by
        rw [mul_assoc, ← 𝒬           , mul_assoc, ← 𝒬           ]
        congr 1
        congr 1
        dsimp [d]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply 𝒯.mpr              
        nlinarith [mul_nonneg (show 0 ≤ a - 6 by linarith) hd]
  have hgap : 2 * d ≤ 1 - 𝒜        (-4 * d) := by
    have h := one_sub_exp_neg (u := 4 * d) (by positivity) (by linarith)
    simpa only [show 4 * d / 2 = 2 * d by ring,
      show -(4 * d) = -4 * d by ring] using h
  have hexp : 𝒜        (-a / 4) ≤ 𝒜        (-a * b ^ 2) := by
    apply 𝒯.mpr              
    have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 / 4 - b ^ 2 by linarith)]
  have hmain := mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ b * 𝒜        (-a * b ^ 2) by positivity)
  have hmargin := mul_le_mul_of_nonneg_left hexp (show 0 ≤ d / 2 by positivity)
  have hcoeff : d / 2 * 𝒜        (-a * b ^ 2) ≤
      b * 𝒜        (-a * b ^ 2) * (2 * d) := by
    have h := mul_nonneg (show 0 ≤ b - 1 / 4 by linarith) hd
    nlinarith [mul_nonneg h (𝒢            (-a * b ^ 2)).le]
  change d / 2 * 𝒜        (-a / 4) ≤ _
  nlinarith [hmargin.trans hcoeff]

set_option maxHeartbeats 800000 in
/-- For translations at most one quarter, each noncentral pair is bounded by the
corresponding summand of the normalized pairing tail. -/
private theorem gaussian_pair_near_zero {a b n : ℝ} (ha : 6 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 4) (hn : 1 ≤ n) :
    (n - b) * 𝒜        (-a * (n - b) ^ 2) -
        (n + b) * 𝒜        (-a * (n + b) ^ 2) ≤
      b * 𝒜        (-a * b ^ 2) *
        (4 * a * (n - 1 / 4) ^ 2 * 𝒜        (-a * (n ^ 2 - n / 2))) := by
  have ha0 : 0 ≤ a := by linarith
  have hbase : (3 : ℝ) / 4 ≤ n - 1 / 4 := by linarith
  have hd : ∀ u : ℝ, HasDerivAt (fun v => -gaussianForceTerm a v)
      (gaussianSlope a u) u := by
    intro u
    convert (preTransparency := .default) (postTransparency := .default) (forceTerm_hasDerivAt a u).neg using 1 <;> dsimp [gaussianSlope] <;> ring
  have hslope : ∀ u ∈ interior (Set.Icc (n - b) (n + b)),
      deriv (fun v => -gaussianForceTerm a v) u ≤ gaussianSlope a (n - 1 / 4) := by
    intro u hu
    have hu' : u ∈ Set.Icc (n - b) (n + b) := interior_subset hu
    rw [(hd u).deriv]
    have huBase : (3 : ℝ) / 4 ≤ u := by linarith [hu'.1]
    have horder : n - 1 / 4 ≤ u := by linarith [hu'.1]
    exact gaussianSlope_antitone ha hbase huBase horder
  have hm := (convex_Icc (n - b) (n + b)).image_sub_le_mul_sub_of_deriv_le
    (show ContinuousOn (fun v => -gaussianForceTerm a v) _ from
      (by unfold gaussianForceTerm
          fun_prop : Continuous (fun v => -gaussianForceTerm a v)).continuousOn)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt) hslope
    (n - b) (by constructor <;> linarith) (n + b)
      (by constructor <;> linarith)
    (by linarith)
  have hdrop : gaussianSlope a (n - 1 / 4) ≤
      2 * a * (n - 1 / 4) ^ 2 * 𝒜        (-a * (n - 1 / 4) ^ 2) := by
    dsimp [gaussianSlope]
    nlinarith [𝒢            (-a * (n - 1 / 4) ^ 2)]
  have hexp : 𝒜        (-a * (n - 1 / 4) ^ 2) ≤
      𝒜        (-a * b ^ 2) * 𝒜        (-a * (n ^ 2 - n / 2)) := by
    rw [← 𝒬           ]
    apply 𝒯.mpr              
    have hb2 : b ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 / 16 - b ^ 2 by linarith)]
  have hprod := mul_le_mul_of_nonneg_left hexp
    (show 0 ≤ 4 * a * b * (n - 1 / 4) ^ 2 by positivity)
  have hm' := mul_le_mul_of_nonneg_right hdrop (show 0 ≤ 2 * b by positivity)
  dsimp [gaussianForceTerm] at hm
  nlinarith only [hm, hm', hprod]

set_option maxHeartbeats 800000 in
private lemma natForce_summable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun k : ℕ => gaussianForceTerm a ((k : ℝ) + b)) := by
  have hs := (summable_gaussian_force ha (-b)).neg.comp_injective
    (show 𝒾                  (fun k : ℕ => (k : ℤ)) from 𝔒                 )
  convert (preTransparency := .default) (postTransparency := .default) hs using 1
  ext k
  dsimp [gaussianForceTerm]
  simp only [𝒳               ]
  rw [show -b - (k : ℝ) = -((k : ℝ) + b) by ring, neg_sq]
  ring

set_option maxHeartbeats 800000 in
private lemma forceTerm_antitone {a : ℝ} (ha : 6 ≤ a) :
    AntitoneOn (gaussianForceTerm a) (Set.Ici (3 / 4)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (by unfold gaussianForceTerm; fun_prop : Continuous (gaussianForceTerm a)).continuousOn
  · intro u _
    exact (forceTerm_hasDerivAt a u).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu0 : (3 : ℝ) / 4 ≤ u := interior_subset hu
    have hu2 : (9 : ℝ) / 16 ≤ u ^ 2 := by nlinarith
    have hprod : 27 / 8 ≤ a * u ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ a - 6 by linarith) (sq_nonneg u)]
    rw [(forceTerm_hasDerivAt a u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (𝒢            _).le

set_option maxHeartbeats 800000 in
private lemma gaussianForce_pair_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    gaussianForce a b = b * 𝒜        (-a * b ^ 2) -
      ∑' k : ℕ, (gaussianForceTerm a ((k : ℝ) + 1 - b) -
        gaussianForceTerm a ((k : ℝ) + 1 + b)) := by
  let f : ℤ → ℝ := fun m => (b - (m : ℝ)) * 𝒜        (-a * (b - (m : ℝ)) ^ 2)
  have hf : Summable f := summable_gaussian_force ha b
  have h1 : Summable (fun k : ℕ => f ((k : ℤ) + 1)) :=
    hf.comp_injective (show 𝒾                  (fun k : ℕ => (k : ℤ) + 1) from by
      intro i j h
      exact 𝓥.mp             (add_right_cancel h))
  have h2 : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) :=
    hf.comp_injective (show 𝒾                  (fun k : ℕ => -((k : ℤ) + 1)) from by
      intro i j h
      exact 𝓥.mp             (add_right_cancel (neg_injective h)))
  have hm : Summable (fun k : ℕ => gaussianForceTerm a ((k : ℝ) + 1 - b)) := by
    have h := (summable_nat_add_iff 1).mpr (natForce_summable ha (-b))
    convert (preTransparency := .default) (postTransparency := .default) h using 1
    ext k
    simp only [𝒰           , 𝒱           , sub_eq_add_neg]
  have hp : Summable (fun k : ℕ => gaussianForceTerm a ((k : ℝ) + 1 + b)) := by
    simpa only [𝒰           , 𝒱           ] using
      (summable_nat_add_iff 1).mpr (natForce_summable ha b)
  have he1 : (∑' k : ℕ, f ((k : ℤ) + 1)) =
      -(∑' k : ℕ, gaussianForceTerm a ((k : ℝ) + 1 - b)) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro k
    dsimp [f, gaussianForceTerm]
    push_cast
    rw [show b - ((k : ℝ) + 1) = -((k : ℝ) + 1 - b) by ring, neg_sq]
    ring
  have he2 : (∑' k : ℕ, f (-((k : ℤ) + 1))) =
      ∑' k : ℕ, gaussianForceTerm a ((k : ℝ) + 1 + b) := by
    apply tsum_congr
    intro k
    dsimp [f, gaussianForceTerm]
    push_cast
    rw [show b - -((k : ℝ) + 1) = (k : ℝ) + 1 + b by ring]
  change (∑' m : ℤ, f m) = _
  rw [tsum_of_add_one_of_neg_add_one (f := f) h1 h2, he1, he2, hm.tsum_sub hp]
  dsimp [f]
  simp only [𝓰            , sub_zero]
  ring

set_option maxHeartbeats 800000 in
/-- The full periodized Gaussian force has a positive margin on the first quarter. -/
private theorem gaussian_force_near_zero {a b : ℝ} (ha : 6 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 4) :
    3 / 10 * b * 𝒜        (-a * b ^ 2) ≤ gaussianForce a b := by
  have ha0 : 0 < a := by linarith
  let f (k : ℕ) := gaussianForceTerm a ((k : ℝ) + 1 - b) -
    gaussianForceTerm a ((k : ℝ) + 1 + b)
  let c := b * 𝒜        (-a * b ^ 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hn (k : ℕ) : 1 ≤ (k : ℝ) + 1 := by
    have hk := 𝒴               (α := ℝ) k
    linarith
  have hnonneg (k : ℕ) : 0 ≤ f k := by
    have h := forceTerm_antitone ha
      (show (3 : ℝ) / 4 ≤ (k : ℝ) + 1 - b by
        have hk := 𝒴               (α := ℝ) k
        linarith)
      (show (3 : ℝ) / 4 ≤ (k : ℝ) + 1 + b by
        have hk := 𝒴               (α := ℝ) k
        linarith)
      (show (k : ℝ) + 1 - b ≤ (k : ℝ) + 1 + b by linarith)
    dsimp [f]
    linarith
  have hmajor (k : ℕ) : f k ≤ c *
      (4 * a * ((k : ℝ) + 3 / 4) ^ 2 *
        𝒜        (-a * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2))) := by
    dsimp [f, c, gaussianForceTerm]
    convert (preTransparency := .default) (postTransparency := .default) gaussian_pair_near_zero ha hb hb' (hn k) using 1 <;> ring
  have hs := (gaussian_pair_tail_bound ha).1.mul_left c
  have hf := hs.of_nonneg_of_le hnonneg hmajor
  have hle : (∑' k : ℕ, f k) ≤ c * gaussianPairTail a := by
    calc
      _ ≤ ∑' k : ℕ, c * (4 * a * ((k : ℝ) + 3 / 4) ^ 2 *
          𝒜        (-a * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) / 2))) :=
        hf.tsum_le_tsum hmajor hs
      _ = _ := by rw [tsum_mul_left]; rfl
  have hcoarse : (27 / 2) * 𝒜        (-3) +
      (96 * 𝒜        (-18)) / (1 - 4 * 𝒜        (-9)) < (7 : ℝ) / 10 := by
    have he9 : (8000 : ℝ) < 𝒜        9 := by
      have h := pow_lt_pow_left₀ exp_three (by norm_num : (0 : ℝ) ≤ 20)
        (by decide : (3 : ℕ) ≠ 0)
      rw [← 𝒸               ] at h
      convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
    have he18 : (64000000 : ℝ) < 𝒜        18 := by
      have h := pow_lt_pow_left₀ exp_three (by norm_num : (0 : ℝ) ≤ 20)
        (by decide : (6 : ℕ) ≠ 0)
      rw [← 𝒸               ] at h
      convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> norm_num
    have h3 : 𝒜        (-3) < (1 : ℝ) / 20 := by
      rw [𝓂           , inv_eq_one_div]
      exact (div_lt_iff₀ (𝒢            3)).mpr (by linarith [exp_three])
    have h9 : 4 * 𝒜        (-9) < (1 : ℝ) / 2 := by
      rw [𝓂           , ← div_eq_mul_inv]
      exact (div_lt_iff₀ (𝒢            9)).mpr (by linarith)
    have h18 : 2 * (96 * 𝒜        (-18)) < (1 : ℝ) / 40 := by
      rw [𝓂           , ← div_eq_mul_inv, ← mul_div_assoc]
      exact (div_lt_iff₀ (𝒢            18)).mpr (by linarith)
    have hr : (96 * 𝒜        (-18)) / (1 - 4 * 𝒜        (-9)) ≤
        2 * (96 * 𝒜        (-18)) := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - 4 * 𝒜        (-9))).mpr
      nlinarith [mul_nonneg (by positivity : 0 ≤ 96 * 𝒜        (-18))
        (show 0 ≤ 1 / 2 - 4 * 𝒜        (-9) by linarith)]
    linarith
  have htail := mul_le_mul_of_nonneg_left
    ((gaussian_pair_tail_bound ha).2.trans_lt hcoarse).le hc
  rw [gaussianForce_pair_zero ha0 b]
  change 3 / 10 * b * 𝒜        (-a * b ^ 2) ≤ c - ∑' k : ℕ, f k
  dsimp [c] at hle htail ⊢
  nlinarith

set_option maxHeartbeats 800000 in
private lemma gaussianForce_pair_half {a : ℝ} (ha : 0 < a) (b : ℝ) :
    gaussianForce a b = ∑' k : ℕ, (gaussianForceTerm a ((k : ℝ) + b) -
      gaussianForceTerm a ((k : ℝ) + 1 - b)) := by
  let f : ℤ → ℝ := fun m => gaussianForceTerm a ((m : ℝ) + b)
  have hf : Summable f := by
    convert (preTransparency := .default) (postTransparency := .default) (summable_gaussian_force ha b).comp_injective (Equiv.neg ℤ).injective using 1
    ext m
    dsimp [f, gaussianForceTerm]
    simp only [Equiv.neg_apply, 𝓅           ]
    rw [show b - -(m : ℝ) = (m : ℝ) + b by ring]
  have h1 : Summable (fun k : ℕ => f (k : ℤ)) :=
    hf.comp_injective 𝔒                 
  have h2 : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) :=
    hf.comp_injective (show 𝒾                  (fun k : ℕ => -((k : ℤ) + 1)) from by
      intro i j h
      exact 𝓥.mp             (add_right_cancel (neg_injective h)))
  have hp := natForce_summable ha b
  have hm : Summable (fun k : ℕ => gaussianForceTerm a ((k : ℝ) + 1 - b)) := by
    have h := (summable_nat_add_iff 1).mpr (natForce_summable ha (-b))
    convert (preTransparency := .default) (postTransparency := .default) h using 1
    ext k
    simp only [𝒰           , 𝒱           , sub_eq_add_neg]
  have he1 : (∑' k : ℕ, f (k : ℤ)) =
      ∑' k : ℕ, gaussianForceTerm a ((k : ℝ) + b) := by
    apply tsum_congr
    intro k
    simp only [f, 𝒳               ]
  have he2 : (∑' k : ℕ, f (-((k : ℤ) + 1))) =
      -(∑' k : ℕ, gaussianForceTerm a ((k : ℝ) + 1 - b)) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro k
    dsimp [f, gaussianForceTerm]
    push_cast
    rw [show -((k : ℝ) + 1) + b = -((k : ℝ) + 1 - b) by ring, neg_sq]
    ring
  calc
    gaussianForce a b = ∑' m : ℤ, f m := by
      rw [gaussianForce, ← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro m
      dsimp [f, gaussianForceTerm]
      simp only [Equiv.neg_apply, 𝓅           ]
      rw [show b - -(m : ℝ) = (m : ℝ) + b by ring]
    _ = _ := by
      rw [tsum_of_nat_of_neg_add_one (f := f) h1 h2, he1, he2, hp.tsum_sub hm]
      ring

set_option maxHeartbeats 800000 in
private theorem gaussian_force_near_half {a b : ℝ} (ha : 6 ≤ a)
    (hb : 1 / 4 ≤ b) (hb' : b ≤ 1 / 2) :
    (1 / 2 - b) / 2 * 𝒜        (-a / 4) ≤ gaussianForce a b := by
  have ha0 : 0 < a := by linarith
  let f (k : ℕ) := gaussianForceTerm a ((k : ℝ) + b) -
    gaussianForceTerm a ((k : ℝ) + 1 - b)
  have hp := natForce_summable ha0 b
  have hm : Summable (fun k : ℕ => gaussianForceTerm a ((k : ℝ) + 1 - b)) := by
    convert (preTransparency := .default) (postTransparency := .default) (summable_nat_add_iff 1).mpr (natForce_summable ha0 (-b)) using 1
    ext k
    simp only [𝒰           , 𝒱           , sub_eq_add_neg]
  have hs : Summable f := hp.sub hm
  have hn (k : ℕ) : 0 ≤ f (k + 1) := by
    have hk := 𝒴               (α := ℝ) k
    have h := forceTerm_antitone ha
      (show (3 : ℝ) / 4 ≤ (k : ℝ) + 1 + b by linarith)
      (show (3 : ℝ) / 4 ≤ (k : ℝ) + 1 + 1 - b by linarith)
      (show (k : ℝ) + 1 + b ≤ (k : ℝ) + 1 + 1 - b by linarith)
    dsimp [f]
    push_cast
    linarith
  have ht : 0 ≤ ∑' k : ℕ, f (k + 1) := tsum_nonneg hn
  have he := hs.sum_add_tsum_nat_add 1
  simp only [𝒹                   ] at he
  have hfirst : (1 / 2 - b) / 2 * 𝒜        (-a / 4) ≤ f 0 := by
    simpa only [f, gaussianForceTerm, 𝓒            , zero_add] using
      gaussian_pair_near_half ha hb hb'
  rw [gaussianForce_pair_half ha0 b]
  change _ ≤ ∑' k : ℕ, f k
  linarith

set_option maxHeartbeats 800000 in
/-- The Gaussian representation supplies a sine-shaped nonnegative lower bound throughout
a closed half-period, including the difficult small-temperature regime. -/
theorem gaussian_force_lower {a b : ℝ} (ha : 6 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    (3 / (20 * Real.pi)) * 𝒜        (-a / 4) * 𝒪        (2 * Real.pi * b) ≤
      gaussianForce a b := by
  have ha0 : 0 ≤ a := by linarith
  by_cases hquarter : b ≤ 1 / 4
  · have hsin := 𝔣           (show 0 ≤ 2 * Real.pi * b by positivity)
    have hexp : 𝒜        (-a / 4) ≤ 𝒜        (-a * b ^ 2) := by
      apply 𝒯.mpr              
      have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [mul_nonneg ha0 (show 0 ≤ 1 / 4 - b ^ 2 by linarith)]
    calc
      _ ≤ (3 / (20 * Real.pi)) * 𝒜        (-a / 4) * (2 * Real.pi * b) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = (3 / 10) * b * 𝒜        (-a / 4) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (3 / 10) * b * 𝒜        (-a * b ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (3 / 10) * b * 𝒜        (-a * b ^ 2) := by
        nlinarith [mul_nonneg hb (𝒢            (-a * b ^ 2)).le]
      _ ≤ _ := gaussian_force_near_zero ha hb hquarter
  · let d := 1 / 2 - b
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hsin : 𝒪        (2 * Real.pi * b) ≤ 2 * Real.pi * d := by
      rw [show 2 * Real.pi * b = Real.pi - 2 * Real.pi * d by dsimp [d]; ring,
        𝕪              ]
      exact 𝔣           (by positivity)
    calc
      _ ≤ (3 / (20 * Real.pi)) * 𝒜        (-a / 4) * (2 * Real.pi * d) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = (3 * d / 10) * 𝒜        (-a / 4) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ d / 2 * 𝒜        (-a / 4) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (𝒢            _).le
      _ ≤ _ := gaussian_force_near_half ha (by linarith) hb'

end
end D5.S3.Fourier.PlanarTheta

end

section

-- Adapted source: Analytic/Polynomial/DiagonalPadeWindow.lean

namespace D5.S3.Analytic.Polynomial.DiagonalPadeWindow

theorem gaussian_poisson {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    (∑' j : ℤ, 𝒩           ((↑(-α * (j : ℝ) ^ 2) : ℂ) +
        (↑((j : ℝ) * θ) : ℂ) * Complex.I)) =
      (↑((1 / 𝒞         (α / Real.pi)) * ∑' j : ℤ,
        𝒜        (-(Real.pi / (α / Real.pi)) * ((j : ℝ) - θ / (2 * Real.pi)) ^ 2)) : ℂ) := by
  let a : ℝ := α / Real.pi
  let x : ℝ := θ / (2 * Real.pi)
  have ha : 0 < a := div_pos hα 𝒥          
  have hlinear : (2 * Real.pi * x : ℝ) = θ := by
    dsimp [x]
    field_simp
  have hquad : Real.pi * a = α := by dsimp [a]; field_simp
  have hI : Complex.I * ((x : ℂ) * Complex.I) = ↑(-x) := by
    rw [← mul_assoc, mul_comm Complex.I (x : ℂ), mul_assoc, 𝕗              ]
    simp
  have hscale : (↑(1 / 𝒞         a) : ℂ) = 1 / (a : ℂ) ^ (1 / 2 : ℂ) := by
    rw [𝕧                ]
    push_cast [𝓔                   ha.le]
    norm_num
  have h := 𝔯                             
    (a := (a : ℂ)) (by simpa using ha) ((x : ℂ) * Complex.I)
  calc
    _ = ∑' j : ℤ, 𝒩           (-↑Real.pi * (a : ℂ) * (j : ℂ) ^ 2 +
        2 * ↑Real.pi * ((x : ℂ) * Complex.I) * j) := by
      apply tsum_congr
      intro j
      congr 1
      rw [← hquad, ← hlinear]
      push_cast
      ring
    _ = _ := by
      change _ = (↑((1 / 𝒞         a) * ∑' j : ℤ,
        𝒜        (-(Real.pi / a) * ((j : ℝ) - x) ^ 2)) : ℂ)
      rw [h, hI, 𝓌                 , hscale, 𝓓                  ]
      congr 1
      apply tsum_congr
      intro j
      rw [𝓬                 ]
      congr 1
      push_cast
      ring


end D5.S3.Analytic.Polynomial.DiagonalPadeWindow

end

section

-- Adapted source: Fourier/ThetaDerivativeBounds.lean

/- GID: D5/S3/Fourier/ThetaDerivativeBounds
   generality: G
   mirror-B: D5/B/S3/Fourier/ThetaDerivativeBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Small-parameter theta derivative bounds by Fourier moments and Gaussian pairing. -/


/-! # Small-parameter theta derivative bounds -/

open scoped BigOperators
namespace D5.S3.Fourier.PlanarTheta
noncomputable section

/-- The real Fourier expansion of the one-dimensional theta function. -/
def thetaFourier (s b : ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
    𝓙        (2 * Real.pi * ((k : ℝ) + 1) * b)

/-- The positive-frequency sine series in the theta derivative. -/
def thetaSine (s b : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
    𝒪        (2 * Real.pi * ((k : ℝ) + 1) * b)

set_option maxHeartbeats 800000 in
/-- Every positive-frequency polynomial Gaussian moment converges. -/
lemma gaussian_moment {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ j *
      𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2)) := by
  have h := HurwitzKernelBounds.summable_f_nat j 1 hs
  convert (preTransparency := .default) (postTransparency := .default) h using 1
  ext k
  dsimp [HurwitzKernelBounds.f_nat]
  congr 2
  ring

set_option maxHeartbeats 800000 in
/-- The positive cosine Gaussian series converges at every real translation. -/
lemma cos_summable {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Summable (fun k : ℕ => 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
      𝓙        (2 * Real.pi * ((k : ℝ) + 1) * b)) := by
  have h := gaussian_moment hs 0
  simp only [pow_zero, one_mul] at h
  apply h.of_norm_bounded
  intro k
  simp only [𝒲               , abs_mul, abs_of_pos (𝒢            _)]
  exact mul_le_of_le_one_right (𝒢            _).le (𝓖                   _)

set_option maxHeartbeats 800000 in
private lemma sine_summable {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) *
      𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
      𝒪        (2 * Real.pi * ((k : ℝ) + 1) * b)) := by
  have h := gaussian_moment hs 1
  simp only [pow_one] at h
  apply h.of_norm_bounded
  intro k
  simp only [𝒲               , abs_mul, abs_of_pos (𝒢            _),
    abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]
  exact mul_le_of_le_one_right (by positivity) (𝓮                   _)

set_option maxHeartbeats 800000 in
/-- Differentiation is justified by a summable uniform first Gaussian moment. -/
theorem hasDerivAt_thetaFourier {s : ℝ} (hs : 0 < s) (b : ℝ) :
    HasDerivAt (thetaFourier s) (-4 * Real.pi * thetaSine s b) b := by
  let g (k : ℕ) (z : ℝ) := 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
    𝓙        (2 * Real.pi * ((k : ℝ) + 1) * z)
  let g' (k : ℕ) (z : ℝ) := (-2 * Real.pi) * (((k : ℝ) + 1) *
    𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
    𝒪        (2 * Real.pi * ((k : ℝ) + 1) * z))
  have hd (k : ℕ) (z : ℝ) : HasDerivAt (g k) (g' k z) z := by
    convert (preTransparency := .default) (postTransparency := .default) (((hasDerivAt_id z).const_mul (2 * Real.pi * ((k : ℝ) + 1))).cos).const_mul
      (𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2)) using 1 <;> dsimp [g, g'] <;> ring
  have hm : Summable (fun k : ℕ => (2 * Real.pi) *
      (((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2))) := by
    simpa only [pow_one] using (gaussian_moment hs 1).mul_left (2 * Real.pi)
  have hb (k : ℕ) (z : ℝ) : ‖g' k z‖ ≤ (2 * Real.pi) *
      (((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2)) := by
    dsimp [g']
    simp only [𝒲               , abs_mul, abs_neg, abs_of_pos 𝒥          ,
      abs_of_pos (𝒢            _), abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left (𝓮                  
      (2 * Real.pi * ((k : ℝ) + 1) * z))
      (show 0 ≤ 2 * Real.pi * (((k : ℝ) + 1) *
        𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2)) by positivity)]
  have h := hasDerivAt_tsum hm hd hb (cos_summable hs b) b
  convert (preTransparency := .default) (postTransparency := .default) (h.const_mul 2).const_add 1 using 1
  dsimp [g']
  rw [tsum_mul_left]
  dsimp [thetaSine]
  ring

set_option maxHeartbeats 800000 in
private lemma tail_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * s * (((k : ℝ) + 2) ^ 2 - 1))) := by
  have h := (summable_nat_add_iff 1).mpr (gaussian_moment hs 2)
  convert (preTransparency := .default) (postTransparency := .default) h.mul_right (𝒜        (Real.pi * s)) using 1
  ext k
  simp only [𝒰           , 𝒱           ]
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  conv_rhs => rw [mul_assoc, ← 𝒬           ]
  congr 2
  ring

set_option maxHeartbeats 800000 in
/-- The entire deviation from the first sine mode is controlled by the normalized tail. -/
theorem thetaSine_first_mode {s : ℝ} (hs : 0 < s) (b : ℝ) :
    |thetaSine s b - 𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b)| ≤
      𝒜        (-Real.pi * s) * |𝒪        (2 * Real.pi * b)| * gaussianTail s := by
  have hs0 : 0 < s := by linarith
  let a := 𝒜        (-Real.pi * s) * |𝒪        (2 * Real.pi * b)|
  let term (k : ℕ) := ((k : ℝ) + 2) *
    𝒜        (-Real.pi * s * ((k : ℝ) + 2) ^ 2) *
    𝒪        (2 * Real.pi * ((k : ℝ) + 2) * b)
  have hsin (k : ℕ) : |𝒪        (2 * Real.pi * ((k : ℝ) + 2) * b)| ≤
      ((k : ℝ) + 2) * |𝒪        (2 * Real.pi * b)| := by
    have h := Real.abs_sin_sum_bound_OMA428494 (𝔀            (k + 2))
      (fun _ : ℕ => 2 * Real.pi * b)
    simpa only [𝓳               , 𝓲                , nsmul_eq_mul, 𝒰           ,
      𝓻             , mul_assoc, mul_left_comm, mul_comm] using h
  have he (k : ℕ) : 𝒜        (-Real.pi * s * ((k : ℝ) + 2) ^ 2) =
      𝒜        (-Real.pi * s) *
        𝒜        (-Real.pi * s * (((k : ℝ) + 2) ^ 2 - 1)) := by
    rw [← 𝒬           ]
    congr 1
    ring
  have hb (k : ℕ) : ‖term k‖ ≤ a * (((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * s * (((k : ℝ) + 2) ^ 2 - 1))) := by
    dsimp [term]
    simp only [𝒲               , abs_mul, abs_of_pos (𝒢            _),
      abs_of_nonneg (show 0 ≤ (k : ℝ) + 2 by positivity)]
    calc
      _ ≤ (((k : ℝ) + 2) * 𝒜        (-Real.pi * s * ((k : ℝ) + 2) ^ 2)) *
          (((k : ℝ) + 2) * |𝒪        (2 * Real.pi * b)|) :=
        mul_le_mul_of_nonneg_left (hsin k) (by positivity)
      _ = _ := by rw [he]; dsimp [a]; ring
  have hmajor := (tail_summable hs).mul_left a
  have hnorm : Summable (fun k => ‖term k‖) :=
    hmajor.of_nonneg_of_le (fun k => norm_nonneg _) hb
  have hsplit : thetaSine s b - 𝒜        (-Real.pi * s) *
      𝒪        (2 * Real.pi * b) = ∑' k : ℕ, term k := by
    have h := (sine_summable hs0 b).sum_add_tsum_nat_add 1
    simp only [𝒹                   , 𝓒            , zero_add, one_mul,
      one_pow] at h
    dsimp [thetaSine]
    rw [← h]
    simp only [𝒰           , 𝒱           , add_assoc, one_add_one_eq_two, mul_one]
    change (𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b) +
      ∑' k : ℕ, term k) - 𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b) = _
    ring
  rw [hsplit]
  calc
    _ ≤ ∑' k : ℕ, ‖term k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, a * (((k : ℝ) + 2) ^ 2 *
        𝒜        (-Real.pi * s * (((k : ℝ) + 2) ^ 2 - 1))) :=
      hnorm.tsum_le_tsum hb hmajor
    _ = _ := by rw [tsum_mul_left]; rfl

set_option maxHeartbeats 800000 in
/-- The first mode controls the derivative for every translation, with its sign on the
open half-period. -/
theorem thetaFourier_derivative_bounds {s : ℝ} (hs : 0 < s) (b : ℝ) :
    |deriv (thetaFourier s) b| ≤
      4 * Real.pi * 𝒜        (-Real.pi * s) * |𝒪        (2 * Real.pi * b)| *
        (1 + gaussianTail s) ∧
    (0 ≤ b → b ≤ 1 / 2 →
      4 * Real.pi * 𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b) *
        (1 - gaussianTail s) ≤ -deriv (thetaFourier s) b) := by
  have hs0 : 0 < s := hs
  have he := thetaSine_first_mode hs b
  rw [(hasDerivAt_thetaFourier hs0 b).deriv]
  constructor
  · have htri : |thetaSine s b| ≤
        |thetaSine s b - 𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b)| +
          |𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b)| := by
      simpa using abs_add_le
        (thetaSine s b - 𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b))
        (𝒜        (-Real.pi * s) * 𝒪        (2 * Real.pi * b))
    rw [abs_mul, abs_of_pos (𝒢            _)] at htri
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos 𝒥          ,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_le_mul_of_nonneg_left (he.trans (le_refl _)) 𝒥.le          ,
      mul_le_mul_of_nonneg_left htri 𝒥.le          ]
  · intro hb hb'
    have hsin : 0 ≤ 𝒪        (2 * Real.pi * b) :=
      𝕬                                  (by positivity) (by nlinarith [𝒥          ])
    rw [abs_of_nonneg hsin] at he
    have hlo := (abs_le.mp he).1
    nlinarith [mul_le_mul_of_nonneg_left hlo 𝒥.le          ]

set_option maxHeartbeats 800000 in
private lemma gaussian_moment_comparison (u : ℝ) :
    u * 𝒜        (-u) ≤ (2 * 𝒜        (-1)) * 𝒜        (-u / 2) := by
  have h := mul_le_mul_of_nonneg_right
    (𝓵                               (u / 2))
    (show 0 ≤ 2 * 𝒜        (-u / 2) by positivity)
  have he : 𝒜        (-u / 2) * 𝒜        (-u / 2) = 𝒜        (-u) := by
    rw [← 𝒬           ]
    congr 1
    ring
  calc
    _ = (u / 2) * (𝒜        (-u / 2) * 𝒜        (-u / 2)) * 2 := by rw [he]; ring
    _ = (u / 2 * 𝒜        (-(u / 2))) * (2 * 𝒜        (-u / 2)) := by
      rw [neg_div]
      ring
    _ ≤ 𝒜        (-1) * (2 * 𝒜        (-u / 2)) := h
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The translation derivative is controlled by a theta value at half the parameter. -/
theorem thetaFourier_derivative_control {s : ℝ} (hs : 0 < s) (b : ℝ) :
    |deriv (thetaFourier s) b| ≤
      (4 * 𝒜        (-1) / s) * (thetaFourier (s / 2) 0 - 1) * |𝒪        (2 * Real.pi * b)| := by
  let f (k : ℕ) := ((k : ℝ) + 1) ^ 2 *
    𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2)
  let g (k : ℕ) := 𝒜        (-Real.pi * (s / 2) * ((k : ℝ) + 1) ^ 2)
  have hp : 0 < Real.pi * s := mul_pos 𝒥           hs
  have hf : Summable f := gaussian_moment hs 2
  have hg : Summable g := by
    simpa only [pow_zero, one_mul] using gaussian_moment (by positivity : 0 < s / 2) 0
  have hm (k : ℕ) : f k ≤ (2 * 𝒜        (-1) * (Real.pi * s)⁻¹) * g k := by
    have h := gaussian_moment_comparison (Real.pi * s * ((k : ℝ) + 1) ^ 2)
    have he : -(Real.pi * s * ((k : ℝ) + 1) ^ 2) / 2 =
        -Real.pi * (s / 2) * ((k : ℝ) + 1) ^ 2 := by ring
    rw [he, show -(Real.pi * s * ((k : ℝ) + 1) ^ 2) =
      -Real.pi * s * ((k : ℝ) + 1) ^ 2 by ring] at h
    apply (mul_le_mul_iff_right₀ hp).mp
    dsimp [f, g]
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> field_simp <;> ring
  have hm' := hf.tsum_le_tsum hm (hg.mul_left (2 * 𝒜        (-1) * (Real.pi * s)⁻¹))
  rw [tsum_mul_left] at hm'
  have hb (k : ℕ) :
      ‖((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
        𝒪        (2 * Real.pi * ((k : ℝ) + 1) * b)‖ ≤
      |𝒪        (2 * Real.pi * b)| * f k := by
    rw [𝒲               , abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity),
      abs_of_pos (𝒢            _)]
    have hsin : |𝒪        (2 * Real.pi * ((k : ℝ) + 1) * b)| ≤
        ((k : ℝ) + 1) * |𝒪        (2 * Real.pi * b)| := by
      have h := Real.abs_sin_sum_bound_OMA428494 (𝔀            (k + 1))
        (fun _ : ℕ => 2 * Real.pi * b)
      simpa only [𝓳               , 𝓲                , nsmul_eq_mul,
        𝒰           , 𝒱           , mul_assoc, mul_left_comm, mul_comm] using h
    calc
      _ ≤ (((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2)) *
          (((k : ℝ) + 1) * |𝒪        (2 * Real.pi * b)|) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = _ := by dsimp [f]; ring
  have hnorm : Summable (fun k : ℕ =>
      ‖((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
        𝒪        (2 * Real.pi * ((k : ℝ) + 1) * b)‖) :=
    (hf.mul_left |𝒪        (2 * Real.pi * b)|).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hsum : |thetaSine s b| ≤ |𝒪        (2 * Real.pi * b)| * ∑' k : ℕ, f k := by
    calc
      _ ≤ ∑' k : ℕ,
          ‖((k : ℝ) + 1) * 𝒜        (-Real.pi * s * ((k : ℝ) + 1) ^ 2) *
            𝒪        (2 * Real.pi * ((k : ℝ) + 1) * b)‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' k : ℕ, |𝒪        (2 * Real.pi * b)| * f k :=
        hnorm.tsum_le_tsum hb (hf.mul_left _)
      _ = _ := tsum_mul_left
  have he : thetaFourier (s / 2) 0 = 1 + 2 * ∑' k : ℕ, g k := by
    simp [thetaFourier, g]
  rw [(hasDerivAt_thetaFourier hs b).deriv, abs_mul, abs_mul, abs_neg,
    abs_of_pos 𝒥          , abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * Real.pi by positivity)
  have h2 := mul_le_mul_of_nonneg_left hm'
    (show 0 ≤ 4 * Real.pi * |𝒪        (2 * Real.pi * b)| by positivity)
  have hid : 4 * Real.pi * (2 * 𝒜        (-1) * (Real.pi * s)⁻¹) = 8 * 𝒜        (-1) / s := by
    field_simp [hs.ne', Real.pi_ne_zero]
    <;> ring
  rw [show 4 * Real.pi * |𝒪        (2 * Real.pi * b)| *
    ((2 * 𝒜        (-1) * (Real.pi * s)⁻¹) * ∑' k : ℕ, g k) =
    (8 * 𝒜        (-1) / s) * |𝒪        (2 * Real.pi * b)| * ∑' k : ℕ, g k by
      rw [← hid]; ring] at h2
  rw [he]
  calc
    _ ≤ 4 * Real.pi * |𝒪        (2 * Real.pi * b)| * ∑' k : ℕ, f k := by
      convert (preTransparency := .default) (postTransparency := .default) h1 using 1 <;> ring
    _ ≤ (8 * 𝒜        (-1) / s) * |𝒪        (2 * Real.pi * b)| * ∑' k : ℕ, g k := h2
    _ = _ := by ring

set_option maxHeartbeats 800000 in
private lemma complex_gaussian_term (s b : ℝ) (n : ℤ) :
    -(Real.pi : ℂ) * s * (n : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I * b) * n =
    ((-Real.pi * s * (n : ℝ) ^ 2 : ℝ) : ℂ) +
      ((2 * Real.pi * (n : ℝ) * b : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

set_option maxHeartbeats 800000 in
private lemma summable_complex_gaussian {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Summable (fun n : ℤ => 𝒩           (-(Real.pi : ℂ) * s * (n : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I * b) * n)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hs 0
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero] at h
  apply h.of_norm_bounded
  intro n
  rw [complex_gaussian_term, 𝓢               ]
  simp only [𝓨             , 𝓀                , 𝔎               ,
    𝓚                , neg_zero, add_zero]
  apply le_of_eq
  congr 1
  ring

set_option maxHeartbeats 800000 in
/-- Pairing integer Fourier frequencies gives the positive-frequency theta expansion. -/
lemma real_fourier_int {s : ℝ} (hs : 0 < s) (b : ℝ) :
    (∑' n : ℤ, 𝒜        (-Real.pi * s * (n : ℝ) ^ 2) *
      𝓙        (2 * Real.pi * (n : ℝ) * b)) = thetaFourier s b := by
  let f (n : ℤ) := 𝒜        (-Real.pi * s * (n : ℝ) ^ 2) *
    𝓙        (2 * Real.pi * (n : ℝ) * b)
  have hpos : Summable (fun n : ℕ => f (n + 1)) := by
    have hshift : Summable (fun n : ℕ =>
        𝒜        (-Real.pi * s * ((n : ℝ) + 1) ^ 2)) := by
      simpa only [pow_zero, one_mul] using gaussian_moment hs 0
    apply hshift.of_norm_bounded
    intro n
    dsimp [f]
    rw [abs_mul, abs_of_pos (𝒢            _)]
    simp only [𝓏           , 𝒳               , 𝒻           , 𝒰           , 𝒱           ]
    exact mul_le_of_le_one_right (𝒢            _).le (𝓖                   _)
  have hneg : (fun n : ℕ => f (-(n + 1))) = (fun n : ℕ => f (n + 1)) := by
    funext n
    dsimp [f]
    simp only [𝓅           , neg_sq, mul_neg, neg_mul, 𝔢           ]
  change (∑' n : ℤ, f n) = _
  rw [tsum_of_add_one_of_neg_add_one hpos (hneg.symm ▸ hpos), hneg]
  have hnat : (∑' n : ℕ, f (n + 1)) =
      ∑' n : ℕ, 𝒜        (-Real.pi * s * ((n : ℝ) + 1) ^ 2) *
        𝓙        (2 * Real.pi * ((n : ℝ) + 1) * b) := by
    apply tsum_congr
    intro n
    simp only [f, 𝓏           , 𝒳               , 𝒻           ]
  rw [hnat, show f 0 = 1 by simp [f], thetaFourier]
  ring

set_option maxHeartbeats 800000 in
/-- The positive-frequency Fourier series is the positive real translated Gaussian sum. -/
theorem thetaFourier_poisson {s : ℝ} (hs : 0 < s) (b : ℝ) :
    thetaFourier s b = (𝒞         s)⁻¹ *
      ∑' n : ℤ, 𝒜        (-Real.pi / s * ((n : ℝ) - b) ^ 2) := by
  have h := D5.S3.Analytic.Polynomial.DiagonalPadeWindow.gaussian_poisson
    (mul_pos 𝒥           hs) (2 * Real.pi * b)
  have he : (fun n : ℤ => 𝒩          
      (↑(-(Real.pi * s) * (n : ℝ) ^ 2) + ↑((n : ℝ) * (2 * Real.pi * b)) *
        Complex.I)) = (fun n : ℤ => 𝒩           (-(Real.pi : ℂ) * s * (n : ℂ) ^ 2 +
          2 * Real.pi * (Complex.I * b) * n)) := by
    funext n
    rw [complex_gaussian_term]
    congr 1 <;> push_cast <;> ring
  rw [he] at h
  have hleft : (∑' n : ℤ, 𝒩           (-(Real.pi : ℂ) * s * (n : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I * b) * n)).re = thetaFourier s b := by
    rw [𝔲               (summable_complex_gaussian hs b)]
    convert (preTransparency := .default) (postTransparency := .default) real_fourier_int hs b using 1
    apply tsum_congr
    intro n
    rw [complex_gaussian_term, 𝕐             ]
    simp only [𝓨             , 𝓀                , 𝔎               ,
      𝓚                , neg_zero, add_zero, 𝔘             , 𝕄               , zero_add]
  have hh := congrArg 𝔟          h
  rw [hleft, 𝓀                ] at hh
  have hr : Real.pi * s / Real.pi = s := by field_simp
  have hb : 2 * Real.pi * b / (2 * Real.pi) = b := by field_simp
  rw [hr, hb, one_div] at hh
  simpa only [neg_div] using hh

set_option maxHeartbeats 800000 in
/-- At zero translation the reciprocal parameter exchanges the two Gaussian sums. -/
theorem thetaFourier_zero_duality {s : ℝ} (hs : 0 < s) :
    thetaFourier s 0 = (𝒞         s)⁻¹ * thetaFourier s⁻¹ 0 := by
  have h := real_fourier_int (inv_pos.mpr hs) 0
  simp only [mul_zero, 𝓉            , mul_one] at h
  rw [thetaFourier_poisson hs 0, ← h]
  congr 1
  apply tsum_congr
  intro n
  simp only [sub_zero]
  congr 1

set_option maxHeartbeats 800000 in
/-- A translated Gaussian sum can be differentiated term by term on the whole real line. -/
theorem hasDerivAt_gaussianTranslate {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun z => ∑' n : ℤ, 𝒜        (-a * (z - n) ^ 2))
      (∑' n : ℤ, (-2 * a * (b - n)) * 𝒜        (-a * (b - n) ^ 2)) b := by
  let M := |b| + 1
  let A (n : ℤ) := 𝒜        (-Real.pi *
    (a / Real.pi * (n : ℝ) ^ 2 - 2 * (a * M / Real.pi) * |(n : ℝ)|))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 < a / Real.pi := div_pos ha 𝒥          
  have h0 : Summable A := by
    simpa only [pow_zero, one_mul, 𝔅           ] using
      summable_pow_mul_jacobiTheta₂_term_bound (a * M / Real.pi) hT 0
  have h1 : Summable (fun n : ℤ => |(n : ℝ)| * A n) := by
    simpa only [pow_one, 𝔅           ] using
      summable_pow_mul_jacobiTheta₂_term_bound (a * M / Real.pi) hT 1
  have hu : Summable (fun n : ℤ => 2 * a * (|(n : ℝ)| + M) * A n) := by
    convert (preTransparency := .default) (postTransparency := .default) (h1.add (h0.mul_left M)).mul_left (2 * a) using 1
    ext n
    ring
  have he (n : ℤ) (z : ℝ) (hz : |z| ≤ M) :
      𝒜        (-a * (z - n) ^ 2) ≤ A n := by
    have hnz : (n : ℝ) * z ≤ |(n : ℝ)| * M := by
      calc
        _ ≤ |(n : ℝ) * z| := le_abs_self _
        _ = |(n : ℝ)| * |z| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    apply 𝒯.mpr              
    have heq : -Real.pi * (a / Real.pi * (n : ℝ) ^ 2 -
        2 * (a * M / Real.pi) * |(n : ℝ)|) =
        -a * ((n : ℝ) ^ 2 - 2 * M * |(n : ℝ)|) := by
      field_simp
      <;> ring
    rw [heq]
    have hsq : (n : ℝ) ^ 2 - 2 * M * |(n : ℝ)| ≤ (z - n) ^ 2 := by
      nlinarith [sq_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
  let g (n : ℤ) (z : ℝ) := 𝒜        (-a * (z - n) ^ 2)
  let g' (n : ℤ) (z : ℝ) := (-2 * a * (z - n)) * g n z
  have hd (n : ℤ) (z : ℝ) : HasDerivAt (g n) (g' n z) z := by
    convert (preTransparency := .default) (postTransparency := .default) ((((hasDerivAt_id z).sub_const (n : ℝ)).pow 2).const_mul (-a)).exp using 1
    dsimp [g, g']
    ring
  have hb (n : ℤ) (z : ℝ) (hz : z ∈ Set.Ioo (b - 1) (b + 1)) :
      ‖g' n z‖ ≤ 2 * a * (|(n : ℝ)| + M) * A n := by
    have hzM : |z| ≤ M := by
      apply abs_le.mpr
      dsimp [M]
      constructor <;> linarith [hz.1, hz.2, le_abs_self b, neg_abs_le b]
    have habs : |z - (n : ℝ)| ≤ |(n : ℝ)| + M := by
      have ht := abs_add_le z (-(n : ℝ))
      simp only [abs_neg] at ht
      change |z - (n : ℝ)| ≤ _ at ht
      linarith
    dsimp [g', g]
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (𝒢            _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity))
      (he n z hzM) (𝒢            _).le (by positivity)
  have hbm : b ∈ Set.Ioo (b - 1) (b + 1) := by constructor <;> linarith
  have hg : Summable (fun n : ℤ => g n b) :=
    h0.of_nonneg_of_le (fun n => (𝒢            _).le)
      (fun n => he n b (by dsimp [M]; linarith))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n z _ => hd n z) hb hbm hg hbm

set_option maxHeartbeats 800000 in
/-- The derivative of the Fourier theta function equals the signed Gaussian force sum. -/
theorem thetaFourier_derivative_gaussian {s : ℝ} (hs : 0 < s) (b : ℝ) :
    deriv (thetaFourier s) b = -(2 * Real.pi / (s * 𝒞         s)) *
      ∑' n : ℤ, (b - n) * 𝒜        (-Real.pi / s * (b - n) ^ 2) := by
  have hd := (hasDerivAt_gaussianTranslate (div_pos 𝒥           hs) b).const_mul
    ((𝒞         s)⁻¹)
  have hf : (fun z => (𝒞         s)⁻¹ *
      ∑' n : ℤ, 𝒜        (-(Real.pi / s) * (z - n) ^ 2)) = thetaFourier s := by
    funext z
    rw [thetaFourier_poisson hs z]
    congr 1
    apply tsum_congr
    intro n
    congr 1
    ring
  rw [hf] at hd
  rw [hd.deriv]
  have he : (∑' n : ℤ, (-2 * (Real.pi / s) * (b - n)) *
      𝒜        (-(Real.pi / s) * (b - n) ^ 2)) = (-2 * Real.pi / s) *
      ∑' n : ℤ, (b - n) * 𝒜        (-Real.pi / s * (b - n) ^ 2) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [neg_div]
    ring
  rw [he]
  ring

set_option maxHeartbeats 800000 in
private lemma thetaFourier_zero_le_two {r : ℝ} (hr : 1 ≤ r) :
    thetaFourier r 0 ≤ 2 := by
  have hr0 : 0 < r := by linarith
  let q := 𝒜        (-Real.pi * r)
  have hq0 : 0 ≤ q := (𝒢            _).le
  have hpr : 3 < Real.pi * r := by
    have h := mul_le_mul_of_nonneg_left hr 𝒥.le          
    nlinarith [𝒿               ]
  have hq : q < 1 / 4 := by
    have he := 𝓃                   (Real.pi * r)
    dsimp [q]
    rw [show -Real.pi * r = -(Real.pi * r) by ring, 𝓂           , inv_eq_one_div]
    apply (div_lt_iff₀ (𝒢            _)).mpr
    linarith
  have hb := HurwitzKernelBounds.F_nat_zero_le (a := 1) (by norm_num) hr0
  have he : HurwitzKernelBounds.F_nat 0 1 r =
      ∑' k : ℕ, 𝒜        (-Real.pi * ((k : ℝ) + 1) ^ 2 * r) := by
    unfold HurwitzKernelBounds.F_nat
    apply tsum_congr
    intro k
    simp only [HurwitzKernelBounds.f_nat, pow_zero, one_mul]
  rw [he, 𝒲               , abs_of_nonneg (tsum_nonneg (fun _ => (𝒢            _).le))] at hb
  norm_num only [one_pow, mul_one] at hb
  have hsum : (∑' k : ℕ, 𝒜        (-Real.pi * r * ((k : ℝ) + 1) ^ 2)) ≤
      q / (1 - q) := by
    simpa only [mul_right_comm (-Real.pi)] using hb
  have hfrac : q / (1 - q) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - q)).mpr
    linarith
  simp only [thetaFourier, mul_zero, 𝓉            , mul_one]
  linarith

set_option maxHeartbeats 800000 in
/-- Uniform upper control at every translation and a positive lower control on a half-period. -/
theorem thetaFourier_small_derivative_bounds {s : ℝ} (hs : 0 < s) (hs' : s ≤ Real.pi / 6)
    (b : ℝ) :
    |deriv (thetaFourier s) b| ≤ 6 / (s * 𝒞         s) * |𝒪        (2 * Real.pi * b)| ∧
    (0 ≤ b → b ≤ 1 / 2 →
      (3 / (10 * s * 𝒞         s)) * 𝒜        (-Real.pi / (4 * s)) *
        𝒪        (2 * Real.pi * b) ≤ -deriv (thetaFourier s) b) := by
  have hsr : 0 < 𝒞         s := 𝓇.mpr             hs
  have hhalf : 0 < s / 2 := by positivity
  have hr : 1 ≤ (s / 2)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hhalf).mpr
    linarith [𝔚              ]
  have hz := thetaFourier_zero_le_two hr
  have hroot : (𝒞         (s / 2))⁻¹ ≤ (3 / 2) / 𝒞         s := by
    rw [𝕨             hs.le, inv_div]
    apply div_le_div_of_nonneg_right _ hsr.le
    have h := 𝒶            (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [𝒷                (2 : ℝ)]
  have hzero : thetaFourier (s / 2) 0 ≤ 3 / 𝒞         s := by
    rw [thetaFourier_zero_duality hhalf]
    calc
      _ ≤ (𝒞         (s / 2))⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ ((3 / 2) / 𝒞         s) * 2 := mul_le_mul_of_nonneg_right hroot (by norm_num)
      _ = _ := by ring
  have hzero' : thetaFourier (s / 2) 0 - 1 ≤ 3 / 𝒞         s := by linarith
  constructor
  · have hnonneg : 0 ≤ thetaFourier (s / 2) 0 - 1 := by
      have hn : 0 ≤ ∑' k : ℕ, 𝒜        (-Real.pi * (s / 2) * ((k : ℝ) + 1) ^ 2) :=
        tsum_nonneg (fun k => (𝒢            _).le)
      simp only [thetaFourier, mul_zero, 𝓉            , mul_one]
      linarith
    have hcoef : 4 * 𝒜        (-1) / s ≤ 2 / s := by
      have he : 𝒜        (-1) ≤ (1 : ℝ) / 2 := by
        rw [𝓂           , inv_eq_one_div]
        exact (div_le_iff₀ (𝒢            1)).mpr
          (by linarith [𝓃                   (1 : ℝ)])
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    have h := (thetaFourier_derivative_control hs b).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hcoef hnonneg).trans
          (mul_le_mul_of_nonneg_left hzero' (by positivity : 0 ≤ 2 / s)))
        (abs_nonneg _))
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> field_simp <;> ring
  · intro hb hb'
    have ha : 6 ≤ Real.pi / s := by
      apply (le_div_iff₀ hs).mpr
      linarith
    have hf := gaussian_force_lower ha hb hb'
    have hcoeff : 0 ≤ 2 * Real.pi / (s * 𝒞         s) := by positivity
    have h := mul_le_mul_of_nonneg_left hf hcoeff
    rw [thetaFourier_derivative_gaussian hs b]
    have hforce : (∑' n : ℤ, (b - n) *
        𝒜        (-Real.pi / s * (b - n) ^ 2)) = gaussianForce (Real.pi / s) b := by
      unfold gaussianForce
      apply tsum_congr
      intro n
      congr 2
      ring
    rw [hforce]
    have he : 2 * Real.pi / (s * 𝒞         s) *
        (3 / (20 * Real.pi) * 𝒜        (-(Real.pi / s) / 4) *
          𝒪        (2 * Real.pi * b)) =
        3 / (10 * s * 𝒞         s) * 𝒜        (-Real.pi / (4 * s)) *
          𝒪        (2 * Real.pi * b) := by
      rw [show -(Real.pi / s) / 4 = -Real.pi / (4 * s) by ring]
      field_simp [hs.ne', hsr.ne', Real.pi_ne_zero]
      <;> ring
    rw [he] at h
    nlinarith only [h]

end
end D5.S3.Fourier.PlanarTheta

end

section

-- Adapted source: Fourier/ThetaShearMonotonicity.lean

/- GID: D5/S3/Fourier/ThetaShearMonotonicity
   generality: G
   mirror-B: D5/B/S3/Fourier/ThetaShearMonotonicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict sign of the Fourier shear series by domination of its first row. -/


/-! # Domination of the first shear row -/


open scoped BigOperators

namespace D5.S3.Fourier.PlanarTheta
noncomputable section

private lemma sin_nat_mul_bound (x : ℝ) (k : ℕ) :
    |𝒪        (2 * Real.pi * ((k : ℝ) + 1) * x)| ≤
      ((k : ℝ) + 1) * |𝒪        (2 * Real.pi * x)| := by
  have h := Real.abs_sin_sum_bound_OMA428494 (𝔀            (k + 1))
    (fun _ : ℕ => 2 * Real.pi * x)
  simpa only [𝓳               , 𝓲                , nsmul_eq_mul, 𝒰           ,
    𝒱           , mul_assoc, mul_left_comm, mul_comm] using h

private lemma derivative_uniform_bound {s : ℝ} (hs : 0 < s) (b : ℝ) :
    |deriv (thetaFourier s) b| ≤ |(4 * 𝒜        (-1) / s) * thetaFourier (s / 2) 0| := by
  have h := thetaFourier_derivative_control hs b
  have hc : (4 * 𝒜        (-1) / s) * (thetaFourier (s / 2) 0 - 1) ≤
      (4 * 𝒜        (-1) / s) * thetaFourier (s / 2) 0 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h := h.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  exact h.trans (by
    simpa only [mul_one] using mul_le_mul (le_abs_self ((4 * 𝒜        (-1) / s) *
      thetaFourier (s / 2) 0)) (𝓮                   (2 * Real.pi * b))
        (abs_nonneg _) (abs_nonneg _))

private lemma weighted_derivative_summable {s v : ℝ} (hs : 0 < s)
    (hv : 0 < v) (x : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) *
      𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) *
      deriv (thetaFourier s) (((k : ℝ) + 1) * x)) := by
  let B := |(4 * 𝒜        (-1) / s) * thetaFourier (s / 2) 0|
  apply ((gaussian_moment hv 1).mul_right B).of_norm_bounded
  intro k
  rw [𝒲               , abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity),
    abs_of_pos (𝒢            _)]
  simpa only [pow_one] using mul_le_mul_of_nonneg_left (derivative_uniform_bound hs _)
    (show 0 ≤ ((k : ℝ) + 1) *
      𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) by positivity)

private theorem weighted_derivative_neg {s v x A B : ℝ} (hs : 0 < s)
    (hv : 1 / 2 ≤ v) (hx : 0 < x) (hx' : x < 1 / 2) (hB : 0 ≤ B)
    (hlower : A * 𝒪        (2 * Real.pi * x) ≤ -deriv (thetaFourier s) x)
    (hupper : ∀ b : ℝ, |deriv (thetaFourier s) b| ≤ B * |𝒪        (2 * Real.pi * b)|)
    (hmargin : B * gaussianTail v < A) :
    (∑' k : ℕ, ((k : ℝ) + 1) *
      𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) *
      deriv (thetaFourier s) (((k : ℝ) + 1) * x)) < 0 := by
  have hv0 : 0 < v := by linarith
  have hsin : 0 < 𝒪        (2 * Real.pi * x) :=
    𝕩                            (by positivity) (by nlinarith [𝒥          ])
  let C := 𝒜        (-Real.pi * v) * 𝒪        (2 * Real.pi * x)
  have hC : 0 < C := by dsimp [C]; positivity
  let f (k : ℕ) := ((k : ℝ) + 1) *
    𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) *
    deriv (thetaFourier s) (((k : ℝ) + 1) * x)
  have hf : Summable f := weighted_derivative_summable hs hv0 x
  have hfirst : f 0 ≤ -A * C := by
    have h := mul_le_mul_of_nonneg_left hlower (𝒢            (-Real.pi * v)).le
    dsimp [f, C]
    norm_num only [𝓒            , zero_add, one_pow, mul_one, one_mul]
    nlinarith only [h]
  have hmajor (k : ℕ) : f (k + 1) ≤ B * C * (((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1))) := by
    have hd := hupper (((k : ℝ) + 2) * x)
    have hn := sin_nat_mul_bound x (k + 1)
    simp only [𝒰           , 𝒱           , add_assoc, one_add_one_eq_two,
      abs_of_pos hsin] at hn
    simp only [mul_assoc (2 * Real.pi) ((k : ℝ) + 2) x] at hn
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hn hB)
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd')
      (show 0 ≤ ((k : ℝ) + 2) *
        𝒜        (-Real.pi * v * ((k : ℝ) + 2) ^ 2) by positivity)
    have he : 𝒜        (-Real.pi * v * ((k : ℝ) + 2) ^ 2) =
        𝒜        (-Real.pi * v) *
          𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1)) := by
      rw [← 𝒬           ]
      congr 1
      ring
    dsimp [f]
    simp only [𝒰           , 𝒱           , add_assoc, one_add_one_eq_two]
    convert (preTransparency := .default) (postTransparency := .default) hh using 1 <;> rw [he] <;> dsimp [C] <;> ring
  have htail : (∑' k : ℕ, f (k + 1)) ≤ B * C * gaussianTail v := by
    calc
      _ ≤ ∑' k : ℕ, B * C * (((k : ℝ) + 2) ^ 2 *
          𝒜        (-Real.pi * v * (((k : ℝ) + 2) ^ 2 - 1))) :=
        ((summable_nat_add_iff 1).mpr hf).tsum_le_tsum hmajor
          ((gaussian_tail_bound hv).1.mul_left (B * C))
      _ = _ := by rw [tsum_mul_left]; rfl
  have ht := mul_lt_mul_of_pos_right hmargin hC
  change (∑' k : ℕ, f k) < 0
  rw [← hf.sum_add_tsum_nat_add 1, 𝒹                   ]
  nlinarith only [hfirst, htail, ht]


private lemma thetaFourier_even (s b : ℝ) : thetaFourier s (-b) = thetaFourier s b := by
  simp only [thetaFourier, mul_neg, 𝔢           ]

private lemma poisson_row {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (x : ℝ) (n : ℤ) :
    (∑' m : ℤ, 𝒜        (-Real.pi * t * Q x y (m, n))) =
      𝒞         (y / t) * (𝒜        (-Real.pi * (t * y) * (n : ℝ) ^ 2) *
        thetaFourier (y / t) ((n : ℝ) * x)) := by
  have hs : 0 < y / t := div_pos hy ht
  have hsz : 𝒞         (y / t) ≠ 0 := (𝓇.mpr             hs).ne'
  have hgaussian : (∑' m : ℤ, 𝒜        (-Real.pi / (y / t) *
      ((m : ℝ) + (n : ℝ) * x) ^ 2)) =
      𝒞         (y / t) * thetaFourier (y / t) ((n : ℝ) * x) := by
    rw [← thetaFourier_even (y / t) ((n : ℝ) * x), thetaFourier_poisson hs]
    simp only [sub_neg_eq_add]
    rw [mul_inv_cancel_left₀ hsz]
  calc
    _ = ∑' m : ℤ, 𝒜        (-Real.pi * (t * y) * (n : ℝ) ^ 2) *
        𝒜        (-Real.pi / (y / t) * ((m : ℝ) + (n : ℝ) * x) ^ 2) := by
      apply tsum_congr
      intro m
      rw [← 𝒬           ]
      congr 1
      dsimp [Q]
      field_simp [ht.ne', hy.ne']
      <;> ring
    _ = _ := by rw [tsum_mul_left, hgaussian]; ring

private lemma fourier_rows_summable {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (x : ℝ) :
    Summable (fun n : ℤ => 𝒜        (-Real.pi * (t * y) * (n : ℝ) ^ 2) *
      thetaFourier (y / t) ((n : ℝ) * x)) := by
  have hs : 𝒞         (y / t) ≠ 0 := (𝓇.mpr             (div_pos hy ht)).ne'
  have h := ((summable t x ht hy).prod_symm.prod).mul_left
    (𝒞         (y / t))⁻¹
  convert (preTransparency := .default) (postTransparency := .default) h using 1
  ext n
  change _ = (𝒞         (y / t))⁻¹ *
    ∑' m : ℤ, 𝒜        (-Real.pi * t * Q x y (m, n))
  rw [poisson_row ht hy x n, inv_mul_cancel_left₀ hs]

private lemma positive_rows_summable {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (x : ℝ) :
    Summable (fun k : ℕ => 𝒜        (-Real.pi * (t * y) * ((k : ℝ) + 1) ^ 2) *
      thetaFourier (y / t) (((k : ℝ) + 1) * x)) := by
  have h := (fourier_rows_summable ht hy x).comp_injective
    (show 𝒾                  (fun k : ℕ => (k : ℤ) + 1) from by
      intro a b hab
      exact_mod_cast add_right_cancel hab)
  simpa only [𝒽                , 𝓏           , 𝒳               , 𝒻           ] using h

private lemma fourier_rows {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (x : ℝ) :
    F t x y = 𝒞         (y / t) *
      ∑' n : ℤ, 𝒜        (-Real.pi * (t * y) * (n : ℝ) ^ 2) *
        thetaFourier (y / t) ((n : ℝ) * x) := by
  have h := (summable t x ht hy).prod_symm
  calc
    _ = ∑' p : ℤ × ℤ, 𝒜        (-Real.pi * t * Q x y (p.2, p.1)) := by
      exact ((Equiv.prodComm ℤ ℤ).tsum_eq
        (fun p : ℤ × ℤ => 𝒜        (-Real.pi * t * Q x y p))).symm
    _ = ∑' n : ℤ, ∑' m : ℤ, 𝒜        (-Real.pi * t * Q x y (m, n)) := h.tsum_prod
    _ = _ := by simp_rw [poisson_row ht hy x]; rw [tsum_mul_left]

/-- Pairing the positive and negative Poisson rows isolates the zero row. -/
private theorem shear_positive_rows {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (x : ℝ) :
    F t x y = 𝒞         (y / t) * (thetaFourier (y / t) 0 +
      2 * ∑' k : ℕ, 𝒜        (-Real.pi * (t * y) * ((k : ℝ) + 1) ^ 2) *
        thetaFourier (y / t) (((k : ℝ) + 1) * x)) := by
  let f (n : ℤ) := 𝒜        (-Real.pi * (t * y) * (n : ℝ) ^ 2) *
    thetaFourier (y / t) ((n : ℝ) * x)
  have hp : Summable (fun k : ℕ => f (k + 1)) := by
    simpa only [f, 𝓏           , 𝒳               , 𝒻           ] using
      positive_rows_summable ht hy x
  have heven : (fun k : ℕ => f (-(k + 1))) = (fun k : ℕ => f (k + 1)) := by
    funext k
    dsimp [f]
    simp only [𝓅           , neg_sq, neg_mul, thetaFourier_even]
  rw [fourier_rows ht hy x]
  change 𝒞         (y / t) * (∑' n : ℤ, f n) = _
  have hzero : f 0 = thetaFourier (y / t) 0 := by simp [f]
  have hpositive : (∑' k : ℕ, f (k + 1)) =
      ∑' k : ℕ, 𝒜        (-Real.pi * (t * y) * ((k : ℝ) + 1) ^ 2) *
        thetaFourier (y / t) (((k : ℝ) + 1) * x) := by
    apply tsum_congr
    intro k
    simp only [f, 𝓏           , 𝒳               , 𝒻           ]
  rw [tsum_of_add_one_of_neg_add_one hp (heven.symm ▸ hp), heven, hzero]
  simp_rw [hpositive]
  ring

/-- The shear derivative is the convergent derivative of the positive Poisson rows.
The premise concerns the Fourier parameter, not the temperature alone. -/
private theorem hasDerivAt_shear_fourier {t y : ℝ} (ht : 0 < t) (hy : 0 < y)
    (x : ℝ) :
    HasDerivAt (fun z => F t z y)
      (2 * 𝒞         (y / t) * ∑' k : ℕ, ((k : ℝ) + 1) *
        𝒜        (-Real.pi * (t * y) * ((k : ℝ) + 1) ^ 2) *
        deriv (thetaFourier (y / t)) (((k : ℝ) + 1) * x)) x := by
  let s := y / t
  let v := t * y
  let B := |(4 * 𝒜        (-1) / s) * thetaFourier (s / 2) 0|
  let g (k : ℕ) (z : ℝ) := 𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) *
    thetaFourier s (((k : ℝ) + 1) * z)
  let g' (k : ℕ) (z : ℝ) := ((k : ℝ) + 1) *
    𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) *
    deriv (thetaFourier s) (((k : ℝ) + 1) * z)
  have hs0 : 0 < s := div_pos hy ht
  have hv0 : 0 < v := mul_pos ht hy
  have hd (k : ℕ) (z : ℝ) : HasDerivAt (g k) (g' k z) z := by
    have h := ((hasDerivAt_thetaFourier hs0 (((k : ℝ) + 1) * z)).comp z
      ((hasDerivAt_id z).const_mul ((k : ℝ) + 1))).const_mul
        (𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2))
    rw [← (hasDerivAt_thetaFourier hs0 (((k : ℝ) + 1) * z)).deriv] at h
    convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> dsimp [g, g'] <;> ring
  have hm : Summable (fun k : ℕ => B * (((k : ℝ) + 1) *
      𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2))) := by
    have hn : Summable (fun n : ℕ => (n : ℝ) *
        𝒜        (-Real.pi * (v * (n : ℝ) ^ 2))) := by
      simpa only [𝒽                , pow_one, 𝒳               , Nat.abs_cast, mul_zero,
        zero_mul, sub_zero] using
        (summable_pow_mul_jacobiTheta₂_term_bound 0 hv0 1).comp_injective
          (fun a b : ℕ => 𝓥.mp            )
    have hshift := (summable_nat_add_iff 1).mpr hn
    simpa only [𝒰           , 𝒱           , mul_assoc] using hshift.mul_left B
  have hb (k : ℕ) (z : ℝ) : ‖g' k z‖ ≤ B * (((k : ℝ) + 1) *
      𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2)) := by
    have hB := derivative_uniform_bound hs0 (((k : ℝ) + 1) * z)
    dsimp [g']
    rw [abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity),
      abs_of_pos (𝒢            _)]
    have h := mul_le_mul_of_nonneg_left hB
      (show 0 ≤ ((k : ℝ) + 1) *
        𝒜        (-Real.pi * v * ((k : ℝ) + 1) ^ 2) by positivity)
    simpa only [mul_comm B] using h
  have h := hasDerivAt_tsum hm hd hb (positive_rows_summable ht hy x) x
  convert (preTransparency := .default) (postTransparency := .default) ((h.const_mul 2).const_add (thetaFourier s 0)).const_mul
    (𝒞         (y / t)) using 1
  · funext z
    exact shear_positive_rows ht hy z
  · dsimp [g', s, v]
    ring

private theorem shear_derivative_neg_ge_one {t y x : ℝ} (ht : 1 ≤ t)
    (hy : 𝒞         3 / 2 ≤ y) (hx : 0 < x) (hx' : x < 1 / 2) :
    deriv (fun z => F t z y) x < 0 := by
  have ht0 : 0 < t := by linarith
  have hc : 1 / 2 < 𝒞         3 / 2 := by
    have h := 𝒶            (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [𝒷                (3 : ℝ)]
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < y / t := div_pos hy0 ht0
  have hv : 1 / 2 ≤ t * y := by
    have hm := mul_le_mul_of_nonneg_right ht hy0.le
    linarith
  rw [(hasDerivAt_shear_fourier ht0 hy0 x).deriv]
  apply mul_neg_of_pos_of_neg (by positivity)
  by_cases hs : 1 / 2 ≤ y / t
  · have hsN : 0 ≤ gaussianTail (y / t) := by unfold gaussianTail; positivity
    apply weighted_derivative_neg
      (A := (4 * Real.pi * 𝒜        (-Real.pi * (y / t))) *
        (1 - gaussianTail (y / t)))
      (B := (4 * Real.pi * 𝒜        (-Real.pi * (y / t))) *
        (1 + gaussianTail (y / t))) hs0 hv hx hx' (by positivity)
      (by convert (preTransparency := .default) (postTransparency := .default) (thetaFourier_derivative_bounds hs0 x).2 hx.le hx'.le using 1 <;> ring)
      (fun b => by convert (preTransparency := .default) (postTransparency := .default) (thetaFourier_derivative_bounds hs0 b).1 using 1 <;> ring)
    have hsT := (gaussian_tail_bound hs).2.2
    have hvT := (gaussian_tail_bound hv).2.2
    have hvN : 0 ≤ gaussianTail (t * y) := by unfold gaussianTail; positivity
    have hm : (1 + gaussianTail (y / t)) * gaussianTail (t * y) <
        1 - gaussianTail (y / t) := by
      nlinarith [mul_nonneg (show 0 ≤ 1 / 15 - gaussianTail (y / t) by linarith)
        (show 0 ≤ 1 / 15 - gaussianTail (t * y) by linarith)]
    have h := mul_lt_mul_of_pos_left hm
      (show 0 < 4 * Real.pi * 𝒜        (-Real.pi * (y / t)) by positivity)
    nlinarith only [h]
  · have hs' : y / t ≤ 1 / 2 := (lt_of_not_ge hs).le
    have hysq : 3 / 4 ≤ y ^ 2 := by
      have h := 𝒶            (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [𝒷                (3 : ℝ),
        mul_nonneg (show 0 ≤ y - 𝒞         3 / 2 from sub_nonneg.mpr hy)
          (show 0 ≤ y + 𝒞         3 / 2 by positivity)]
    have hvs : 3 / (4 * (y / t)) ≤ t * y := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * (y / t))).mpr
      have he : t * y * (4 * (y / t)) = 4 * y ^ 2 := by
        field_simp [ht0.ne']
        <;> ring
      linarith
    have hsPi : y / t ≤ Real.pi / 6 := by linarith [𝒿               ]
    apply weighted_derivative_neg hs0 hv hx hx' (by positivity)
      ((thetaFourier_small_derivative_bounds hs0 hsPi x ).2 hx.le hx'.le)
      (fun b => (thetaFourier_small_derivative_bounds hs0 hsPi b).1)
    have htail := gaussian_tail_scaled_bound hs0 hsPi hvs
    have hexp : 𝒜        (Real.pi / (4 * (y / t))) * gaussianTail (t * y) < 1 / 32 :=
      htail.trans (by norm_num)
    have he := mul_lt_mul_of_pos_right hexp
      (𝒢            (-Real.pi / (4 * (y / t))))
    have hcancel : 𝒜        (Real.pi / (4 * (y / t))) *
        𝒜        (-Real.pi / (4 * (y / t))) = 1 := by
      rw [← 𝒬           ]
      convert (preTransparency := .default) (postTransparency := .default) 𝓾             using 1 <;> ring
    have hnorm : gaussianTail (t * y) <
        1 / 32 * 𝒜        (-Real.pi / (4 * (y / t))) := by
      calc
        _ = (𝒜        (Real.pi / (4 * (y / t))) * gaussianTail (t * y)) *
            𝒜        (-Real.pi / (4 * (y / t))) := by rw [mul_right_comm, hcancel]; ring
        _ < _ := he
    have hm := mul_lt_mul_of_pos_left hnorm
      (show 0 < 6 / ((y / t) * 𝒞         (y / t)) by positivity)
    have hc : 6 / ((y / t) * 𝒞         (y / t)) *
        (1 / 32 * 𝒜        (-Real.pi / (4 * (y / t)))) <
        3 / (10 * (y / t) * 𝒞         (y / t)) *
          𝒜        (-Real.pi / (4 * (y / t))) := by
      have hpos : 0 < 𝒜        (-Real.pi / (4 * (y / t))) /
          ((y / t) * 𝒞         (y / t)) := by positivity
      field_simp
      nlinarith
    exact hm.trans hc

/-- The shear derivative is strictly negative throughout the open reduced half-strip. -/
theorem shear_derivative_neg {t y x : ℝ} (ht : 0 < t)
    (hy : 𝒞         3 / 2 ≤ y) (hx : 0 < x) (hx' : x < 1 / 2) :
    deriv (fun z => F t z y) x < 0 := by
  by_cases ht1 : 1 ≤ t
  · exact shear_derivative_neg_ge_one ht1 hy hx hx'
  · have hc : 0 < 𝒞         3 / 2 := by positivity
    have hy0 : 0 < y := hc.trans_le hy
    have hinv : 1 ≤ t⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ ht).mpr
      linarith
    have hd := (hasDerivAt_shear t⁻¹ x (inv_pos.mpr ht) hy0).differentiableAt.hasDerivAt
    have he : (fun z => t⁻¹ * F t⁻¹ z y) = (fun z => F t z y) := by
      funext z
      exact (temperature_duality t z ht hy0).symm
    have h := hd.const_mul t⁻¹
    rw [he] at h
    rw [h.deriv]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ht)
      (shear_derivative_neg_ge_one hinv hy hx hx')

/-- The right edge minimizes theta on every horizontal reduced half-strip, uniquely. -/
theorem shear_minimum {t y x : ℝ} (ht : 0 < t) (hy : 𝒞         3 / 2 ≤ y)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    F t (1 / 2) y ≤ F t x y ∧
      (F t x y = F t (1 / 2) y ↔ x = 1 / 2) := by
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  have ha : StrictAntiOn (fun z => F t z y) (Set.Icc 0 (1 / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro z hz
      exact (hasDerivAt_shear t z ht hy0).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact shear_derivative_neg ht hy hz.1 hz.2
  have hright : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) := by constructor <;> norm_num
  have hleft : x ∈ Set.Icc 0 (1 / 2) := ⟨hx, hx'⟩
  constructor
  · rcases lt_or_eq_of_le hx' with h | h
    · exact (ha hleft hright h).le
    · rw [h]
  · constructor
    · intro he
      by_contra hn
      have hlt : x < 1 / 2 := lt_of_le_of_ne hx' hn
      have h := ha hleft hright hlt
      linarith
    · intro h
      rw [h]

end
end D5.S3.Fourier.PlanarTheta

end

section

-- Adapted source: Fourier/ThetaVerticalPositive.lean

/- GID: D5/S3/Fourier/ThetaVerticalPositive
   generality: G
   mirror-B: D5/B/S3/Fourier/ThetaVerticalPositive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hexagonal stationarity and a quantitative lower bound for the vertical square sum. -/


/-! # Hexagonal stationarity and the vertical square contribution -/


open scoped BigOperators

namespace D5.S3.Fourier.PlanarTheta
noncomputable section

/-- The negative part of the height differential expression. -/
def verticalNegative (t y : ℝ) : ℝ :=
  (2 * Real.pi * t / y) * ∑' p : ℤ × ℤ, (p.2 : ℝ) ^ 2 *
    𝒜        (-Real.pi * t * Q (1 / 2) y p)

/-- Convergence of the weighted height series. -/
theorem weighted_gaussian_summable_at {t x y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    Summable (fun p : ℤ × ℤ => (p.2 : ℝ) ^ 2 *
      𝒜        (-Real.pi * t * Q x y p)) := by
  let c := Real.pi * t / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase := (summable (t / 2) x (by positivity) hy).mul_left (1 / (c * y))
  apply hbase.of_nonneg_of_le (fun p => by positivity)
  intro p
  have hq : y * (p.2 : ℝ) ^ 2 ≤ Q x y p := by
    dsimp [Q]
    exact le_add_of_nonneg_left (by positivity)
  have hu := (𝓵                               (c * Q x y p)).trans
    (𝕴.mpr                   (by norm_num : (-1 : ℝ) ≤ 0))
  have hmul := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ c * 𝒜        (-(c * Q x y p)) by positivity)
  have hn : (p.2 : ℝ) ^ 2 * 𝒜        (-c * Q x y p) ≤ 1 / (c * y) := by
    apply (le_div_iff₀ (mul_pos hc hy)).mpr
    rw [show -c * Q x y p = -(c * Q x y p) by ring]
    nlinarith only [hu, hmul]
  have h := mul_le_mul_of_nonneg_right hn (𝒢            (-c * Q x y p)).le
  have he : 𝒜        (-Real.pi * t * Q x y p) =
      𝒜        (-c * Q x y p) * 𝒜        (-c * Q x y p) := by
    rw [← 𝒬           ]
    congr 1
    dsimp [c]
    ring
  have hehalf : 𝒜        (-Real.pi * (t / 2) * Q x y p) =
      𝒜        (-c * Q x y p) := by
    congr 1
    dsimp [c]
    ring
  rw [he, hehalf]
  convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> ring

theorem weighted_gaussian_summable {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    Summable (fun p : ℤ × ℤ => (p.2 : ℝ) ^ 2 *
      𝒜        (-Real.pi * t * Q (1 / 2) y p)) := weighted_gaussian_summable_at ht hy

private def heightTerm (t x y : ℝ) (v : ℤ × ℤ) : ℝ :=
  (-Real.pi * t *
    ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2)) *
      𝒜        (-Real.pi * t * Q x y v)

private lemma heightQuadratic_bound (x : ℝ) {y : ℝ} (hy : 0 < y) (v : ℤ × ℤ) :
    |(v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2| ≤
    Q x y v / y := by
  have hU : 0 ≤ ((v.1 : ℝ) + v.2 * x) ^ 2 / y := by positivity
  have hV : 0 ≤ y * (v.2 : ℝ) ^ 2 := by positivity
  have he : (v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2 =
      (y * (v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y) / y := by
    field_simp [hy.ne']
    <;> ring
  rw [he, abs_div, abs_of_pos hy]
  apply div_le_div_of_nonneg_right _ hy.le
  change |y * (v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y| ≤
    ((v.1 : ℝ) + v.2 * x) ^ 2 / y + y * (v.2 : ℝ) ^ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma heightTerm_summable (t x : ℝ) {y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    Summable (heightTerm t x y) := by
  have hb (v : ℤ × ℤ) :
      ‖heightTerm t x y v‖ ≤ (2 / y) * 𝒜        (-Real.pi * (t / 2) * Q x y v) := by
    have hA := heightQuadratic_bound x hy v
    have hE : (Real.pi * t / 2) * Q x y v ≤
        𝒜        ((Real.pi * t / 2) * Q x y v) := by
      linarith [𝓃                   ((Real.pi * t / 2) * Q x y v)]
    change |(-Real.pi * t *
      ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2)) *
        𝒜        (-Real.pi * t * Q x y v)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos 𝒥          , abs_of_pos ht, abs_of_pos (𝒢            _)]
    calc
      _ ≤ (Real.pi * t * (Q x y v / y)) *
          𝒜        (-Real.pi * t * Q x y v) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA (by positivity)) (𝒢            _).le
      _ = (2 / y) * (((Real.pi * t / 2) * Q x y v) *
          𝒜        (-Real.pi * t * Q x y v)) := by ring
      _ ≤ (2 / y) * (𝒜        ((Real.pi * t / 2) * Q x y v) *
          𝒜        (-Real.pi * t * Q x y v)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hE (𝒢            _).le) (by positivity)
      _ = _ := by rw [← 𝒬           ]; congr 1; congr 1; ring
  exact ((summable (t / 2) x (by positivity) hy).mul_left (2 / y)).of_norm_bounded hb

def hexTurn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun v := (v.2, -v.1 - v.2)
  invFun v := (-v.1 - v.2, v.1)
  left_inv v := by apply Prod.ext <;> dsimp <;> ring
  right_inv v := by apply Prod.ext <;> dsimp <;> ring

private lemma hex_height_pos : 0 < 𝒞         3 / 2 := by positivity

private lemma hex_height_square : (𝒞         3 / 2) ^ 2 = (3 : ℝ) / 4 := by
  rw [div_pow, 𝒶            (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma hex_q_turn (v : ℤ × ℤ) :
    Q (1 / 2) (𝒞         3 / 2) (hexTurn v) =
      Q (1 / 2) (𝒞         3 / 2) v := by
  have hc0 := hex_height_pos.ne'
  have hscale (w : ℤ × ℤ) : Q (1 / 2) (𝒞         3 / 2) w * (𝒞         3 / 2) =
      (w.1 : ℝ) ^ 2 + (w.1 : ℝ) * w.2 + (w.2 : ℝ) ^ 2 := by
    dsimp [Q]
    rw [add_mul, div_mul_cancel₀ _ hc0]
    calc
      _ = ((w.1 : ℝ) + w.2 * (1 / 2)) ^ 2 +
          (𝒞         3 / 2) ^ 2 * (w.2 : ℝ) ^ 2 := by ring
      _ = _ := by rw [hex_height_square]; ring
  apply (mul_left_inj' hc0).mp
  rw [hscale, hscale]
  dsimp [hexTurn]
  push_cast
  ring

private lemma heightTerm_hex_orbit (t : ℝ) (v : ℤ × ℤ) :
    heightTerm t (1 / 2) (𝒞         3 / 2) v +
      heightTerm t (1 / 2) (𝒞         3 / 2) (hexTurn v) +
      heightTerm t (1 / 2) (𝒞         3 / 2) (hexTurn (hexTurn v)) = 0 := by
  simp only [heightTerm, hex_q_turn, hex_height_square]
  dsimp [hexTurn]
  push_cast
  ring

/-- The threefold integer rotation of the hexagonal form annihilates its height derivative. -/
theorem hexagonal_height_stationary {t : ℝ} (ht : 0 < t) :
    deriv (fun y => F t (1 / 2) y) (𝒞         3 / 2) = 0 := by
  let f := heightTerm t (1 / 2) (𝒞         3 / 2)
  have hs : Summable f := heightTerm_summable t (1 / 2) ht hex_height_pos
  have hs1 : Summable (fun v => f (hexTurn v)) := hexTurn.summable_iff.mpr hs
  have hs2 : Summable (fun v => f (hexTurn (hexTurn v))) :=
    hexTurn.summable_iff.mpr hs1
  have hsum : (∑' v, f v) + (∑' v, f (hexTurn v)) +
      (∑' v, f (hexTurn (hexTurn v))) = 0 := by
    rw [← hs.tsum_add hs1, ← (hs.add hs1).tsum_add hs2]
    simp only [f, heightTerm_hex_orbit, tsum_zero]
  have hsTurn : (∑' v, f (hexTurn (hexTurn v))) = ∑' v, f (hexTurn v) :=
    hexTurn.tsum_eq (fun v => f (hexTurn v))
  have hsOnce : (∑' v, f (hexTurn v)) = ∑' v, f v := hexTurn.tsum_eq f
  rw [hsTurn] at hsum
  simp only [hsOnce] at hsum
  have hz : (∑' v, f v) = 0 := by linarith
  rw [(hasDerivAt_height t (1 / 2) ht hex_height_pos).deriv]
  exact hz

/-- The nonnegative square contribution to the vertical differential expression. -/
def verticalPositive (t y : ℝ) : ℝ :=
  (Real.pi * t) ^ 2 * ∑' v : ℤ × ℤ,
    ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * (1 / 2)) ^ 2 / y ^ 2) ^ 2 *
      𝒜        (-Real.pi * t * Q (1 / 2) y v)

/-- The positive Gaussian scale of the four shortest directions. -/
def verticalScale (t y : ℝ) : ℝ :=
  2 * Real.pi * t * 𝒜        (-Real.pi * t * (y + 1 / (4 * y)))

private lemma vertical_square_summable_at {t x y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    Summable (fun v : ℤ × ℤ =>
      ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2) ^ 2 *
        𝒜        (-Real.pi * t * Q x y v)) := by
  let p := Real.pi * t
  have hp : 0 < p := mul_pos 𝒥           ht
  have hmajor (v : ℤ × ℤ) :
      ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2) ^ 2 *
        𝒜        (-Real.pi * t * Q x y v) ≤
      (8 / (p ^ 2 * y ^ 2)) * 𝒜        (-Real.pi * (t / 2) * Q x y v) := by
    let q := Q x y v
    have hq : 0 ≤ q := by dsimp [q, Q]; positivity
    have hA := heightQuadratic_bound x hy v
    have hsq :
        ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2) ^ 2 ≤
          q ^ 2 / y ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ q / y)).mpr hA
      simpa only [sq_abs, div_pow] using h
    have hE : (p * q) ^ 2 ≤ 8 * 𝒜        (p * q / 2) := by
      have h := 𝓋                         (by positivity : 0 ≤ p * q / 2) 3
      norm_num [𝓐                    ] at h
      nlinarith [mul_nonneg hp.le hq]
    rw [show -Real.pi * t * Q x y v = -p * q by dsimp [p, q]; ring,
      show -Real.pi * (t / 2) * Q x y v = -p * q / 2 by dsimp [p, q]; ring]
    calc
      _ ≤ (q ^ 2 / y ^ 2) * 𝒜        (-p * q) :=
        mul_le_mul_of_nonneg_right hsq (𝒢            _).le
      _ = (1 / (p ^ 2 * y ^ 2)) * ((p * q) ^ 2 * 𝒜        (-p * q)) := by
        field_simp [hp.ne', hy.ne']
        <;> ring
      _ ≤ (1 / (p ^ 2 * y ^ 2)) *
          ((8 * 𝒜        (p * q / 2)) * 𝒜        (-p * q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hE (𝒢            _).le) (by positivity)
      _ = (8 / (p ^ 2 * y ^ 2)) * 𝒜        (-p * q / 2) := by
        rw [show 8 * 𝒜        (p * q / 2) * 𝒜        (-p * q) =
          8 * 𝒜        (-p * q / 2) by
            rw [mul_assoc, ← 𝒬           ]; congr 1; congr 1; ring]
        ring
  exact ((summable (t / 2) x (by positivity) hy).mul_left
    (8 / (p ^ 2 * y ^ 2))).of_nonneg_of_le (fun _ => by positivity) hmajor

private lemma vertical_square_summable {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    Summable (fun v : ℤ × ℤ =>
      ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * (1 / 2)) ^ 2 / y ^ 2) ^ 2 *
        𝒜        (-Real.pi * t * Q (1 / 2) y v)) := vertical_square_summable_at ht hy

private def leadingVertical (p y : ℝ) : ℝ :=
  p / y ^ 4 * 𝒜        (p * (y - 3 / (4 * y)))

private lemma leadingVertical_hasDeriv (p : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (leadingVertical p)
      (p * 𝒜        (p * (y - 3 / (4 * y))) / y ^ 6 *
        (p * (y ^ 2 + 3 / 4) - 4 * y)) y := by
  have hq := (hasDerivAt_const y p).div ((hasDerivAt_id y).pow 4)
    (pow_ne_zero 4 hy.ne')
  have he := ((hasDerivAt_id y).sub ((hasDerivAt_const y 3).div
    ((hasDerivAt_id y).const_mul 4) (by positivity : (4 : ℝ) * y ≠ 0))).const_mul p
  convert (preTransparency := .default) (postTransparency := .default) hq.mul he.exp using 1
  dsimp
  field_simp [hy.ne']
  <;> ring


private lemma leadingVertical_at_hex (p : ℝ) :
    leadingVertical p (𝒞         3 / 2) = 16 * p / 9 := by
  have hc := hex_height_square
  have hc0 := hex_height_pos.ne'
  have he : 𝒞         3 / 2 - 3 / (4 * (𝒞         3 / 2)) = 0 := by
    field_simp [hc0]
    nlinarith [hc]
  have hc4 : (𝒞         3 / 2) ^ 4 = (9 : ℝ) / 16 := by
    rw [show (𝒞         3 / 2) ^ 4 = ((𝒞         3 / 2) ^ 2) ^ 2 by ring, hc]
    norm_num
  rw [leadingVertical, he, mul_zero, 𝓾            , mul_one, hc4]
  ring


private lemma vertical_four_terms {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    verticalScale t y * (leadingVertical (Real.pi * t) y +
      Real.pi * t * (1 - 1 / (4 * y ^ 2)) ^ 2) ≤ verticalPositive t y := by
  let p := Real.pi * t
  let f (v : ℤ × ℤ) :=
    ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * (1 / 2)) ^ 2 / y ^ 2) ^ 2 *
      𝒜        (-Real.pi * t * Q (1 / 2) y v)
  have hs : Summable f := vertical_square_summable ht hy
  have hf0 : f (1, 0) = (1 / y ^ 4) * 𝒜        (-p / y) := by
    dsimp [f, Q, p]
    norm_num only [𝓰            , 𝒻           , zero_pow (by decide : (2 : ℕ) ≠ 0),
      one_pow, zero_mul, mul_zero, zero_add, add_zero, zero_sub, neg_sq]
    congr 1
    · field_simp [hy.ne']
      <;> ring
    · congr 1
      ring
  have hfn0 : f (-1, 0) = f (1, 0) := by
    simp [f, Q]
  have hf1 : f (0, 1) = (1 - 1 / (4 * y ^ 2)) ^ 2 *
      𝒜        (-p * (y + 1 / (4 * y))) := by
    dsimp [f, Q, p]
    norm_num only [𝓰            , 𝒻           , zero_pow (by decide : (2 : ℕ) ≠ 0),
      one_pow, zero_mul, mul_zero, zero_add, add_zero]
    congr 1
    · congr 1
      field_simp [hy.ne']
      <;> ring
    · congr 1
      ring
  have hfn1 : f (0, -1) = f (0, 1) := by
    simp [f, Q]
  have hpart := hs.sum_le_tsum ({(1, 0), (-1, 0), (0, 1), (0, -1)} :
    Finset (ℤ × ℤ)) (fun _ _ => by dsimp [f]; positivity)
  have hmul := mul_le_mul_of_nonneg_left hpart (sq_nonneg p)
  change p ^ 2 * _ ≤ verticalPositive t y at hmul
  have hfinite : p ^ 2 * (∑ v ∈
      ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)), f v) =
      2 * p ^ 2 / y ^ 4 * 𝒜        (-p / y) +
        2 * p ^ 2 * (1 - 1 / (4 * y ^ 2)) ^ 2 *
          𝒜        (-p * (y + 1 / (4 * y))) := by
    norm_num [hfn0, hfn1, hf0, hf1] <;> ring
  rw [hfinite] at hmul
  have hexp : 𝒜        (-p * (y + 1 / (4 * y))) *
      𝒜        (p * (y - 3 / (4 * y))) = 𝒜        (-p / y) := by
    rw [← 𝒬           ]
    congr 1
    ring
  have hfirst : 2 * p * 𝒜        (-p * (y + 1 / (4 * y))) *
      (p / y ^ 4 * 𝒜        (p * (y - 3 / (4 * y)))) =
      2 * p ^ 2 / y ^ 4 * 𝒜        (-p / y) := by
    calc
      _ = 2 * p ^ 2 / y ^ 4 *
          (𝒜        (-p * (y + 1 / (4 * y))) *
            𝒜        (p * (y - 3 / (4 * y)))) := by ring
      _ = _ := by rw [hexp]
  have hscale : verticalScale t y = 2 * p *
      𝒜        (-p * (y + 1 / (4 * y))) := by
    unfold verticalScale
    rw [show -Real.pi * t * (y + 1 / (4 * y)) =
      -p * (y + 1 / (4 * y)) by dsimp [p]; ring]
    dsimp [p]
    ring
  calc
    _ = 2 * p ^ 2 / y ^ 4 * 𝒜        (-p / y) +
        2 * p ^ 2 * (1 - 1 / (4 * y ^ 2)) ^ 2 *
          𝒜        (-p * (y + 1 / (4 * y))) := by
      rw [hscale]
      unfold leadingVertical
      change (2 * p * 𝒜        (-p * (y + 1 / (4 * y)))) *
        (p / y ^ 4 * 𝒜        (p * (y - 3 / (4 * y))) +
          p * (1 - 1 / (4 * y ^ 2)) ^ 2) = _
      rw [mul_add, hfirst]
      ring
    _ ≤ _ := hmul

/-- Four explicitly retained terms give a uniform lower bound for the square contribution. -/
theorem verticalPositive_lower {t y : ℝ} (ht : 4 / 𝒞         3 ≤ Real.pi * t)
    (hy : 𝒞         3 / 2 ≤ y) :
    verticalScale t y * (20 * Real.pi * t / 9) ≤ verticalPositive t y := by
  have hs : 0 < 𝒞         3 := by positivity
  have hs2 := 𝒶            (show (0 : ℝ) ≤ 3 by norm_num)
  have ht0 : 0 < t := by
    have hp : 0 < Real.pi * t := lt_of_lt_of_le (by positivity) ht
    exact (mul_pos_iff_of_pos_left 𝒥          ).mp hp
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  have hmul : 4 ≤ Real.pi * t * 𝒞         3 := (div_le_iff₀ hs).mp ht
  have hleadmono : MonotoneOn (leadingVertical (Real.pi * t)) (Set.Ici (𝒞         3 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro z hz
      exact (leadingVertical_hasDeriv (Real.pi * t)
        ((by positivity : 0 < 𝒞         3 / 2).trans_le hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact (leadingVertical_hasDeriv (Real.pi * t)
        ((by positivity : 0 < 𝒞         3 / 2).trans hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := (by positivity : 0 < 𝒞         3 / 2).trans hz
      rw [(leadingVertical_hasDeriv (Real.pi * t) hz0).deriv]
      have hp : 0 < Real.pi * t := mul_pos 𝒥           ht0
      have hpoly : 0 ≤ Real.pi * t * (z ^ 2 + 3 / 4) - 4 * z := by
        have hm := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ z ^ 2 + 3 / 4)
        have hsq := sq_nonneg (z - 𝒞         3 / 2)
        have hh : 0 ≤ 𝒞         3 * (Real.pi * t * (z ^ 2 + 3 / 4) - 4 * z) := by
          nlinarith
        exact (mul_nonneg_iff_of_pos_left hs).mp hh
      exact mul_nonneg
        (div_nonneg (mul_nonneg hp.le (𝒢            _).le) (pow_nonneg hz0.le 6)) hpoly
  have hlead : 16 * (Real.pi * t) / 9 ≤ leadingVertical (Real.pi * t) y := by
    rw [← leadingVertical_at_hex (Real.pi * t)]
    exact hleadmono (a := 𝒞         3 / 2) (b := y) (by simp) hy hy
  have hy2 : (3 : ℝ) / 4 ≤ y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y + 𝒞         3 / 2 by positivity)]
  have hfrac : 1 / (4 * y ^ 2) ≤ (1 : ℝ) / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * y ^ 2)).mpr
    nlinarith
  have hsq : (4 : ℝ) / 9 ≤ (1 - 1 / (4 * y ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (1 - 1 / (4 * y ^ 2) - 2 / 3)]
  have hp2 := mul_le_mul_of_nonneg_left hsq (mul_pos 𝒥           ht0).le
  have hcombined : 20 * Real.pi * t / 9 ≤ leadingVertical (Real.pi * t) y +
      Real.pi * t * (1 - 1 / (4 * y ^ 2)) ^ 2 := by linarith
  exact (mul_le_mul_of_nonneg_left hcombined
    (by dsimp [verticalScale]; positivity)).trans (vertical_four_terms ht0 hy0)

/-- Cancellation of the first-derivative terms leaves precisely the positive and negative sums. -/
private theorem vertical_differential_identity_at {t x y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    deriv (fun b => deriv (fun z => F t x z) b) y +
      (2 / y) * deriv (fun z => F t x z) y =
        (Real.pi * t) ^ 2 * (∑' v : ℤ × ℤ,
          ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + (v.2 : ℝ) * x) ^ 2 / y ^ 2) ^ 2 *
            𝒜        (-Real.pi * t * Q x y v)) -
        (2 * Real.pi * t / y) * (∑' v : ℤ × ℤ, (v.2 : ℝ) ^ 2 *
          𝒜        (-Real.pi * t * Q x y v)) := by
  let p := Real.pi * t
  let U (v : ℤ × ℤ) :=
    ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2) ^ 2 *
      𝒜        (-Real.pi * t * Q x y v)
  let N (v : ℤ × ℤ) := (v.2 : ℝ) ^ 2 *
    𝒜        (-Real.pi * t * Q x y v)
  let V := heightTerm t x y
  let W (v : ℤ × ℤ) := p ^ 2 * U v - (2 * p / y) * N v - (2 / y) * V v
  have hU : Summable U := vertical_square_summable_at ht hy
  have hN : Summable N := weighted_gaussian_summable_at ht hy
  have hV : Summable V := heightTerm_summable t x ht hy
  have hterm (v : ℤ × ℤ) :
      ((Real.pi * t) ^ 2 *
        ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 2) ^ 2 -
        Real.pi * t * (2 * ((v.1 : ℝ) + v.2 * x) ^ 2 / y ^ 3)) *
          𝒜        (-Real.pi * t * Q x y v) = W v := by
    dsimp [W, U, N, V, p, heightTerm]
    field_simp [hy.ne']
    <;> ring
  have hsum : (∑' v : ℤ × ℤ, W v) = p ^ 2 * (∑' v, U v) -
      (2 * p / y) * (∑' v, N v) - (2 / y) * (∑' v, V v) := by
    dsimp [W]
    rw [((hU.mul_left (p ^ 2)).sub (hN.mul_left (2 * p / y))).tsum_sub
      (hV.mul_left (2 / y)), (hU.mul_left (p ^ 2)).tsum_sub (hN.mul_left (2 * p / y)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rw [(hasDerivAt_height_deriv t x ht hy).deriv,
    (hasDerivAt_height t x ht hy).deriv]
  simp_rw [hterm]
  rw [hsum]
  change p ^ 2 * (∑' v, U v) - (2 * p / y) * (∑' v, N v) -
    (2 / y) * (∑' v, V v) + (2 / y) *
      (∑' v, heightTerm t x y v) =
        p ^ 2 * (∑' v, U v) - (2 * Real.pi * t / y) * (∑' v, N v)
  have hcoeff : 2 * Real.pi * t / y = 2 * p / y := by dsimp [p]; ring
  rw [hcoeff]
  change p ^ 2 * (∑' v, U v) - (2 * p / y) * (∑' v, N v) -
    (2 / y) * (∑' v, V v) + (2 / y) * (∑' v, V v) = _
  ring

theorem vertical_differential_identity {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    deriv (fun b => deriv (fun z => F t (1 / 2) z) b) y +
      (2 / y) * deriv (fun z => F t (1 / 2) z) y =
        verticalPositive t y - verticalNegative t y := by
  exact vertical_differential_identity_at ht hy

end
end D5.S3.Fourier.PlanarTheta

end

section

-- Adapted source: Fourier/HexagonalThetaMinimum.lean

/- GID: D5/S3/Fourier/HexagonalThetaMinimum
   generality: G
   mirror-B: D5/B/S3/Fourier/HexagonalThetaMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict height monotonicity and the unique reduced minimum of planar theta. -/


/-! # The unique minimum on the reduced theta strip -/


open scoped BigOperators Topology
open Filter

namespace D5.S3.Fourier.PlanarTheta
noncomputable section

private def verticalTail (y : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) ^ 2 *
    𝒜        (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3))

private def verticalRow (t y : ℝ) (n : ℤ) : ℝ :=
  ∑' m : ℤ, 𝒜        (-Real.pi * (t / y) * ((m : ℝ) + (n : ℝ) / 2) ^ 2)

set_option maxHeartbeats 800000 in
private lemma height_bounds {y : ℝ} (hy : 𝒞         3 / 2 ≤ y) :
    5 / 6 < y ∧ 4 / 5 < y ∧ 4 / 5 < 𝒞         y ∧ 3 / 4 ≤ y ^ 2 := by
  have hc := 𝒶            (show (0 : ℝ) ≤ 3 by norm_num)
  have hc0 := 𝒷                (3 : ℝ)
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  have hs := 𝒶            hy0.le
  have hs0 := 𝒷                y
  have hysq : 3 / 4 ≤ y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ y + 𝒞         3 / 2 by positivity)]
  have hylarge : 4 / 5 < y := by nlinarith
  refine ⟨by nlinarith, hylarge, ?_, hysq⟩
  by_contra h
  have hle : 𝒞         y ≤ 4 / 5 := not_lt.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 4 / 5 + 𝒞         y by positivity)]

set_option maxHeartbeats 800000 in
private lemma nat_gaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ => 𝒜        (-Real.pi * a * ((k : ℝ) + 1) ^ 2)) := by
  simpa only [pow_zero, one_mul] using gaussian_moment ha 0

set_option maxHeartbeats 800000 in
private lemma theta_zero_int {a : ℝ} (ha : 0 < a) :
    thetaFourier a 0 = ∑' m : ℤ, 𝒜        (-Real.pi * a * (m : ℝ) ^ 2) := by
  simpa only [mul_zero, 𝓉            , mul_one] using (real_fourier_int ha 0).symm

set_option maxHeartbeats 800000 in
private lemma theta_le_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    thetaFourier a b ≤ thetaFourier a 0 := by
  have h := nat_gaussian_summable ha
  have hc := cos_summable ha b
  have hm : (∑' k : ℕ, 𝒜        (-Real.pi * a * ((k : ℝ) + 1) ^ 2) *
      𝓙        (2 * Real.pi * ((k : ℝ) + 1) * b)) ≤
      ∑' k : ℕ, 𝒜        (-Real.pi * a * ((k : ℝ) + 1) ^ 2) := by
    apply hc.tsum_le_tsum _ h
    intro k
    exact mul_le_of_le_one_right (𝒢            _).le (𝕶               _)
  simp only [thetaFourier, mul_zero, 𝓉            , mul_one]
  linarith

set_option maxHeartbeats 800000 in
private lemma theta_zero_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    thetaFourier b 0 ≤ thetaFourier a 0 := by
  have hb : 0 < b := ha.trans_le hab
  have hm : (∑' k : ℕ, 𝒜        (-Real.pi * b * ((k : ℝ) + 1) ^ 2)) ≤
      ∑' k : ℕ, 𝒜        (-Real.pi * a * ((k : ℝ) + 1) ^ 2) := by
    apply (nat_gaussian_summable hb).tsum_le_tsum _ (nat_gaussian_summable ha)
    intro k
    apply 𝒯.mpr              
    have h := mul_le_mul_of_nonneg_right hab
      (show 0 ≤ Real.pi * ((k : ℝ) + 1) ^ 2 by positivity)
    nlinarith only [h]
  simp only [thetaFourier, mul_zero, 𝓉            , mul_one]
  linarith

set_option maxHeartbeats 800000 in
private lemma theta_zero_pos {a : ℝ} (ha : 0 < a) : 0 < thetaFourier a 0 := by
  rw [theta_zero_int ha]
  have hs : Summable (fun m : ℤ => 𝒜        (-Real.pi * a * (m : ℝ) ^ 2)) := by
    simpa only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, mul_assoc] using
      summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0
  exact hs.tsum_pos (fun _ => (𝒢            _).le) 0 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma theta_height_bound {y : ℝ} (hy : 𝒞         3 / 2 ≤ y) :
    thetaFourier y 0 < 4 / 3 := by
  have hys := height_bounds hy
  have hy0 : 0 < y := by linarith [hys.1]
  let q := 𝒜        (-Real.pi * y)
  have hp : (5 : ℝ) / 2 < Real.pi * y := by
    have h := mul_lt_mul_of_pos_right 𝒿                hy0
    nlinarith [hys.1]
  have he : (8 : ℝ) < 𝒜        (5 / 2) := by
    have h := 𝓋                         (by norm_num : (0 : ℝ) ≤ 5 / 2) 4
    norm_num [𝓐                    ] at h
    linarith
  have hq0 : 0 ≤ q := (𝒢            _).le
  have hq : q < 1 / 8 := by
    have hh := he.trans (𝔛.mpr               hp)
    dsimp [q]
    rw [show -Real.pi * y = -(Real.pi * y) by ring, 𝓂           , inv_eq_one_div]
    apply (div_lt_iff₀ (𝒢            _)).mpr
    linarith
  have hb := HurwitzKernelBounds.F_nat_zero_le (a := 1) (by norm_num) hy0
  have heq : HurwitzKernelBounds.F_nat 0 1 y =
      ∑' k : ℕ, 𝒜        (-Real.pi * ((k : ℝ) + 1) ^ 2 * y) := by
    unfold HurwitzKernelBounds.F_nat
    apply tsum_congr
    intro k
    simp only [HurwitzKernelBounds.f_nat, pow_zero, one_mul]
  rw [heq, 𝒲               , abs_of_nonneg (tsum_nonneg (fun _ => (𝒢            _).le))] at hb
  norm_num only [one_pow, mul_one] at hb
  have hsum : (∑' k : ℕ, 𝒜        (-Real.pi * y * ((k : ℝ) + 1) ^ 2)) ≤
      q / (1 - q) := by
    simpa only [mul_right_comm (-Real.pi)] using hb
  have hfrac : q / (1 - q) < 1 / 6 :=
    (div_lt_iff₀ (by linarith : 0 < 1 - q)).mpr (by linarith)
  simp only [thetaFourier, mul_zero, 𝓉            , mul_one]
  linarith

set_option maxHeartbeats 800000 in
private lemma vertical_tail_bound {y : ℝ} (hy : 𝒞         3 / 2 ≤ y) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3))) ∧ verticalTail y < 1 / 10 := by
  have hys := height_bounds hy
  have hy0 : 0 < y := by linarith [hys.1]
  have hv : 1 / 2 ≤ (8 / 9 : ℝ) * y := by linarith [hys.1]
  have hm (k : ℕ) : ((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3)) ≤
      ((k : ℝ) + 2) ^ 2 *
        𝒜        (-Real.pi * ((8 / 9 : ℝ) * y) * (((k : ℝ) + 2) ^ 2 - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply 𝒯.mpr              
    have hk : 0 ≤ (k : ℝ) := 𝒴               k
    have hpoly : (8 / 9 : ℝ) * (((k : ℝ) + 2) ^ 2 - 1) ≤
        ((k : ℝ) + 2) ^ 2 - 4 / 3 := by nlinarith [sq_nonneg (k : ℝ)]
    have h := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ Real.pi * y by positivity)
    nlinarith only [h]
  have hsum := (gaussian_tail_bound hv).1.of_nonneg_of_le (fun _ => by positivity) hm
  refine ⟨hsum, ?_⟩
  have hbound : verticalTail y ≤ gaussianTail ((8 / 9 : ℝ) * y) :=
    hsum.tsum_le_tsum hm (gaussian_tail_bound hv).1
  exact (hbound.trans_lt (gaussian_tail_bound hv).2.2).trans (by norm_num)

set_option maxHeartbeats 800000 in
private lemma row_summable {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (n : ℤ) :
    Summable (fun m : ℤ => 𝒜        (-Real.pi * (t / y) *
      ((m : ℝ) + (n : ℝ) / 2) ^ 2)) := by
  have hsource : Summable (fun m : ℤ => 𝒜        (-Real.pi * t * Q (1 / 2) y (m, n))) := by
    have h := (summable t (1 / 2) ht hy).prod_symm.prod_factor n
    change Summable (fun m : ℤ => 𝒜        (-Real.pi * t * Q (1 / 2) y (m, n))) at h
    exact h
  have h := hsource.mul_left (𝒜        (Real.pi * t * y * (n : ℝ) ^ 2))
  convert (preTransparency := .default) (postTransparency := .default) h using 1
  ext m
  rw [← 𝒬           ]
  congr 1
  dsimp [Q]
  field_simp [ht.ne', hy.ne']
  <;> ring

set_option maxHeartbeats 800000 in
private lemma row_le_center {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (n : ℤ) :
    verticalRow t y n ≤ thetaFourier (t / y) 0 := by
  have hs : 0 < y / t := div_pos hy ht
  have hsz := (𝓇.mpr             hs).ne'
  have he : verticalRow t y n = 𝒞         (y / t) *
      thetaFourier (y / t) (-(n : ℝ) / 2) := by
    rw [thetaFourier_poisson hs]
    dsimp [verticalRow]
    rw [mul_inv_cancel_left₀ hsz]
    apply tsum_congr
    intro m
    congr 1
    field_simp [ht.ne', hy.ne']
    <;> ring
  have hc : thetaFourier (t / y) 0 =
      𝒞         (y / t) * thetaFourier (y / t) 0 := by
    rw [thetaFourier_zero_duality (div_pos ht hy)]
    simp only [inv_div]
    rw [show t / y = (y / t)⁻¹ by rw [inv_div], 𝓽            , inv_inv]
  rw [he, hc]
  exact mul_le_mul_of_nonneg_left (theta_le_zero hs _) (𝒷                _)

set_option maxHeartbeats 800000 in
private lemma theta_parameter_bound {t y : ℝ} (ht : 1 ≤ t) (hy : 0 < y) :
    thetaFourier (t / y) 0 ≤ 𝒞         y * thetaFourier y 0 := by
  have hab : 1 / y ≤ t / y := div_le_div_of_nonneg_right ht hy.le
  have h := theta_zero_antitone (by positivity : 0 < 1 / y) hab
  have he : thetaFourier (1 / y) 0 = 𝒞         y * thetaFourier y 0 := by
    rw [thetaFourier_zero_duality (by positivity : 0 < 1 / y)]
    simp only [one_div, inv_inv, 𝓽            ]
  rw [he] at h
  exact h

set_option maxHeartbeats 800000 in
private lemma half_row_bound {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    𝒜        (Real.pi * t / (4 * y)) * verticalRow t y 1 ≤
      1 + thetaFourier (t / y) 0 := by
  let a := t / y
  let f (m : ℤ) := 𝒜        (-Real.pi * a * ((m : ℝ) * ((m : ℝ) + 1)))
  have ha : 0 < a := div_pos ht hy
  have hf : Summable f := by
    have h := (row_summable ht hy 1).mul_left (𝒜        (Real.pi * t / (4 * y)))
    convert (preTransparency := .default) (postTransparency := .default) h using 1
    ext m
    rw [← 𝒬           ]
    congr 1
    dsimp [f, a]
    norm_num only [𝒻           ]
    field_simp [ht.ne', hy.ne']
    <;> ring
  have hp : Summable (fun k : ℕ => f k) :=
    hf.comp_injective (fun b c : ℕ => 𝓥.mp            )
  have heven : (fun k : ℕ => f (-(k + 1))) = (fun k : ℕ => f k) := by
    funext k
    dsimp [f]
    push_cast
    congr 1
    ring
  have hg : Summable (fun k : ℕ => 𝒜        (-Real.pi * a * (k : ℝ) ^ 2)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [𝒰           , 𝒱           ] using nat_gaussian_summable ha
  have hm : (∑' k : ℕ, f k) ≤ ∑' k : ℕ, 𝒜        (-Real.pi * a * (k : ℝ) ^ 2) := by
    apply hp.tsum_le_tsum _ hg
    intro k
    apply 𝒯.mpr              
    have hk : 0 ≤ (k : ℝ) := 𝒴               k
    simp only [𝒳               ]
    nlinarith [mul_nonneg (show 0 ≤ Real.pi * a by positivity) hk]
  have hsplit := hg.sum_add_tsum_nat_add 1
  simp only [𝒹                   , 𝓒            , zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, 𝓾            , 𝒰           , 𝒱           ] at hsplit
  have he : 𝒜        (Real.pi * t / (4 * y)) * verticalRow t y 1 =
      ∑' m : ℤ, f m := by
    rw [verticalRow, ← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [← 𝒬           ]
    congr 1
    dsimp [f, a]
    norm_num only [𝒻           ]
    field_simp [ht.ne', hy.ne']
    <;> ring
  rw [he, tsum_of_nat_of_neg_add_one hp (heven.symm ▸ hp), heven]
  have hz : thetaFourier a 0 = 1 + 2 *
      ∑' k : ℕ, 𝒜        (-Real.pi * a * ((k : ℝ) + 1) ^ 2) := by
    simp only [thetaFourier, mul_zero, 𝓉            , mul_one]
  change _ ≤ 1 + thetaFourier a 0
  rw [hz]
  linarith

private def normalizedRow (t y : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 2 *
    𝒜        (-Real.pi * t * y * (((k : ℝ) + 1) ^ 2 - 1) + Real.pi * t / (4 * y)) *
    verticalRow t y (k + 1)

set_option maxHeartbeats 800000 in
private lemma normalized_row_tail {t y : ℝ} (ht : 1 ≤ t)
    (hy : 𝒞         3 / 2 ≤ y) (k : ℕ) :
    normalizedRow t y (k + 1) ≤ thetaFourier (t / y) 0 *
      (((k : ℝ) + 2) ^ 2 *
        𝒜        (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3))) := by
  have hys := height_bounds hy
  have hy0 : 0 < y := by linarith [hys.1]
  have ht0 : 0 < t := by linarith
  have hk : 0 ≤ (k : ℝ) := 𝒴               k
  have hinv : 1 / (4 * y) ≤ y / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * y)).mpr
    nlinarith [hys.2.2.2]
  have he : -Real.pi * t * y * (((k : ℝ) + 2) ^ 2 - 1) + Real.pi * t / (4 * y) ≤
      -Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3) := by
    have h1 : Real.pi * t / (4 * y) ≤ Real.pi * t * y / 3 := by
      convert (preTransparency := .default) (postTransparency := .default) mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ Real.pi * t by positivity) using 1 <;> ring
    have hn : 0 ≤ ((k : ℝ) + 2) ^ 2 - 4 / 3 := by
      nlinarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right ht
      (show 0 ≤ Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3) by positivity)
    nlinarith only [h1, h2]
  have h := mul_le_mul (𝒯.mpr               he)
    (row_le_center ht0 hy0 ((k + 1 : ℕ) + 1))
    (by dsimp [verticalRow]; positivity) (by positivity : 0 ≤ 𝒜        _)
  have h := mul_le_mul_of_nonneg_left h (sq_nonneg ((k : ℝ) + 2))
  norm_num only [𝒰           , 𝒱           ] at h
  dsimp [normalizedRow]
  simp only [𝒰           , 𝒱           , add_assoc, one_add_one_eq_two]
  convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> ring

set_option maxHeartbeats 800000 in
private lemma normalized_rows_bound {t y : ℝ} (ht : 1 ≤ t)
    (hy : 𝒞         3 / 2 ≤ y) : Summable (normalizedRow t y) ∧
    (∑' k : ℕ, normalizedRow t y k) ≤
      1 + thetaFourier (t / y) 0 * (1 + verticalTail y) := by
  have hys := height_bounds hy
  have hy0 : 0 < y := by linarith [hys.1]
  have ht0 : 0 < t := by linarith
  have htθ : 0 < thetaFourier (t / y) 0 := theta_zero_pos (div_pos ht0 hy0)
  have htail : Summable (fun k : ℕ => normalizedRow t y (k + 1)) :=
    ((vertical_tail_bound hy).1.mul_left (thetaFourier (t / y) 0)).of_nonneg_of_le
      (fun k => by dsimp [normalizedRow, verticalRow]; positivity)
      (normalized_row_tail ht hy)
  have hfull : Summable (normalizedRow t y) := (summable_nat_add_iff 1).mp htail
  refine ⟨hfull, ?_⟩
  have hb : (∑' k : ℕ, normalizedRow t y (k + 1)) ≤
      thetaFourier (t / y) 0 * verticalTail y := by
    calc
      _ ≤ ∑' k : ℕ, thetaFourier (t / y) 0 * (((k : ℝ) + 2) ^ 2 *
          𝒜        (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3))) :=
        htail.tsum_le_tsum (normalized_row_tail ht hy)
          ((vertical_tail_bound hy).1.mul_left _)
      _ = _ := by rw [tsum_mul_left]; rfl
  have hfirst : normalizedRow t y 0 ≤ 1 + thetaFourier (t / y) 0 := by
    simpa only [normalizedRow, 𝓒            , zero_add, one_pow, sub_self,
      mul_zero, zero_add, one_mul, Nat.zero_add] using half_row_bound ht0 hy0
  rw [← hfull.sum_add_tsum_nat_add 1, 𝒹                   ]
  nlinarith only [hb, hfirst]

set_option maxHeartbeats 800000 in
private lemma normalized_numeric_bound {t y : ℝ} (ht : 1 ≤ t)
    (hy : 𝒞         3 / 2 ≤ y) :
    (2 / y) * (∑' k : ℕ, normalizedRow t y k) < 91 / 15 := by
  have hys := height_bounds hy
  have hy0 : 0 < y := by linarith [hys.1]
  have hs0 : 0 < 𝒞         y := 𝓇.mpr             hy0
  have htθ : 0 < thetaFourier y 0 := theta_zero_pos hy0
  have hT : 0 ≤ verticalTail y := by
    change 0 ≤ ∑' k : ℕ, ((k : ℝ) + 2) ^ 2 *
      𝒜        (-Real.pi * y * (((k : ℝ) + 2) ^ 2 - 4 / 3))
    exact tsum_nonneg (fun k => by positivity)
  have hbound := (normalized_rows_bound ht hy).2
  have hparameter := theta_parameter_bound ht hy0
  have hsum : (∑' k : ℕ, normalizedRow t y k) ≤
      1 + 𝒞         y * thetaFourier y 0 * (1 + verticalTail y) := by
    have h := mul_le_mul_of_nonneg_right hparameter (show 0 ≤ 1 + verticalTail y by positivity)
    linarith
  have hprod : thetaFourier y 0 * (1 + verticalTail y) < 22 / 15 := by
    calc
      _ < thetaFourier y 0 * (11 / 10) :=
        mul_lt_mul_of_pos_left (by linarith [(vertical_tail_bound hy).2]) htθ
      _ < _ := by nlinarith [theta_height_bound hy]
  have hdivy : 2 / y < 12 / 5 :=
    (div_lt_iff₀ hy0).mpr (by linarith [hys.1])
  have hdivsqrt : 2 / 𝒞         y < 5 / 2 :=
    (div_lt_iff₀ hs0).mpr (by linarith [hys.2.2.1])
  have hterm : (2 / 𝒞         y) * (thetaFourier y 0 * (1 + verticalTail y)) < 11 / 3 := by
    calc
      _ < (2 / 𝒞         y) * (22 / 15) := mul_lt_mul_of_pos_left hprod (by positivity)
      _ < _ := by nlinarith
  calc
    _ ≤ (2 / y) * (1 + 𝒞         y * thetaFourier y 0 * (1 + verticalTail y)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / y + ((2 / y) * 𝒞         y) *
        (thetaFourier y 0 * (1 + verticalTail y)) := by ring
    _ = 2 / y + (2 / 𝒞         y) * (thetaFourier y 0 * (1 + verticalTail y)) := by
      have he : (2 / y) * 𝒞         y = 2 / 𝒞         y := by
        field_simp [hy0.ne', hs0.ne']
        nlinarith [𝒶            hy0.le]
      rw [he]
    _ < _ := by linarith


set_option maxHeartbeats 800000 in
private lemma row_even (t y : ℝ) (n : ℤ) : verticalRow t y (-n) = verticalRow t y n := by
  unfold verticalRow
  convert (preTransparency := .default) (postTransparency := .default) (Equiv.neg ℤ).tsum_eq (fun m : ℤ =>
    𝒜        (-Real.pi * (t / y) * ((m : ℝ) + (n : ℝ) / 2) ^ 2)) using 1
  apply tsum_congr
  intro m
  change 𝒜        (-Real.pi * (t / y) *
      ((m : ℝ) + ((-n : ℤ) : ℝ) / 2) ^ 2) =
    𝒜        (-Real.pi * (t / y) *
      (((-m : ℤ) : ℝ) + (n : ℝ) / 2) ^ 2)
  simp only [𝓅           ]
  congr 1
  ring

set_option maxHeartbeats 800000 in
private lemma weighted_row_sum {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    (∑' p : ℤ × ℤ, (p.2 : ℝ) ^ 2 * 𝒜        (-Real.pi * t * Q (1 / 2) y p)) =
      2 * 𝒜        (-Real.pi * t * (y + 1 / (4 * y))) *
        ∑' k : ℕ, normalizedRow t y k := by
  let g (n : ℤ) := (n : ℝ) ^ 2 * 𝒜        (-Real.pi * t * y * (n : ℝ) ^ 2) *
    verticalRow t y n
  have hrow (n : ℤ) : (∑' m : ℤ, (n : ℝ) ^ 2 *
      𝒜        (-Real.pi * t * Q (1 / 2) y (m, n))) = g n := by
    dsimp [g, verticalRow]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    have he : 𝒜        (-Real.pi * t * Q (1 / 2) y (m, n)) =
        𝒜        (-Real.pi * t * y * (n : ℝ) ^ 2) *
          𝒜        (-Real.pi * (t / y) * ((m : ℝ) + (n : ℝ) / 2) ^ 2) := by
      rw [← 𝒬           ]
      congr 1
      dsimp [Q]
      field_simp [ht.ne', hy.ne']
      <;> ring
    rw [he]
    ring
  have htotal := (weighted_gaussian_summable ht hy).prod_symm
  have hgs : Summable g := by
    convert (preTransparency := .default) (postTransparency := .default) htotal.prod using 1
    ext n
    change g n = ∑' m : ℤ, (n : ℝ) ^ 2 *
      𝒜        (-Real.pi * t * Q (1 / 2) y (m, n))
    exact (hrow n).symm
  have hp : Summable (fun k : ℕ => g (k + 1)) := hgs.comp_injective
    (show 𝒾                  (fun k : ℕ => (k : ℤ) + 1) from by
      intro a b hab
      exact_mod_cast add_right_cancel hab)
  have heven : (fun k : ℕ => g (-(k + 1))) = (fun k : ℕ => g (k + 1)) := by
    funext k
    dsimp [g]
    rw [row_even]
    simp only [𝓅           , neg_sq]
  have hpos : (∑' k : ℕ, g (k + 1)) =
      𝒜        (-Real.pi * t * (y + 1 / (4 * y))) *
        ∑' k : ℕ, normalizedRow t y k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp [g, normalizedRow]
    simp only [𝓏           , 𝒳               , 𝒻           ]
    have he : 𝒜        (-Real.pi * t * y * ((k : ℝ) + 1) ^ 2) =
        𝒜        (-Real.pi * t * (y + 1 / (4 * y))) *
          𝒜        (-Real.pi * t * y * (((k : ℝ) + 1) ^ 2 - 1) +
            Real.pi * t / (4 * y)) := by
      rw [← 𝒬           ]
      congr 1
      field_simp [ht.ne', hy.ne']
      <;> ring
    rw [he]
    ring
  calc
    _ = ∑' p : ℤ × ℤ, (p.swap.2 : ℝ) ^ 2 *
        𝒜        (-Real.pi * t * Q (1 / 2) y p.swap) :=
      ((Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ =>
        (p.2 : ℝ) ^ 2 * 𝒜        (-Real.pi * t * Q (1 / 2) y p))).symm
    _ = ∑' n : ℤ, ∑' m : ℤ, (n : ℝ) ^ 2 *
        𝒜        (-Real.pi * t * Q (1 / 2) y (m, n)) := by
      simpa only [Prod.swap] using htotal.tsum_prod
    _ = ∑' n : ℤ, g n := tsum_congr hrow
    _ = _ := by
      rw [tsum_of_add_one_of_neg_add_one hp (heven.symm ▸ hp), heven]
      simp_rw [hpos]
      simp only [g, 𝓰            , zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
      ring

set_option maxHeartbeats 800000 in
/-- The negative height contribution is bounded by 91/15 of the first-row scale. -/
theorem vertical_negative_bound {t y : ℝ} (ht : 1 ≤ t) (hy : 𝒞         3 / 2 ≤ y) :
    verticalNegative t y < (91 / 15) * verticalScale t y := by
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  have h := mul_lt_mul_of_pos_left (normalized_numeric_bound ht hy)
    (show 0 < verticalScale t y by dsimp [verticalScale]; positivity)
  have he := weighted_row_sum ht0 hy0
  rw [verticalNegative, he]
  dsimp [verticalScale] at h ⊢
  convert (preTransparency := .default) (postTransparency := .default) h using 1 <;> ring


set_option maxHeartbeats 800000 in
/-- The explicit positive margin in the vertical differential inequality. -/
theorem hexagonal_vertical_differential_bound {t y : ℝ} (ht : 1 ≤ t)
    (hy : 𝒞         3 / 2 ≤ y) :
    verticalScale t y * (20 * Real.pi * t / 9 - 91 / 15) <
      deriv (fun b => deriv (fun z => F t (1 / 2) z) b) y +
        (2 / y) * deriv (fun z => F t (1 / 2) z) y := by
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  have hp : 4 / 𝒞         3 ≤ Real.pi * t := by
    have hs : 0 < 𝒞         3 := by positivity
    have hh : 4 / 𝒞         3 < (3 : ℝ) := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith [𝒶            (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht 𝒥.le          , 𝒿               ]
  have hpos := verticalPositive_lower hp hy
  have hneg := vertical_negative_bound ht hy
  rw [vertical_differential_identity ht0 hy0]
  nlinarith

set_option maxHeartbeats 800000 in
private lemma height_weight_hasDeriv {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (fun b => b ^ 2 * deriv (fun z => F t (1 / 2) z) b)
      (y ^ 2 * (deriv (fun b => deriv (fun z => F t (1 / 2) z) b) y +
        (2 / y) * deriv (fun z => F t (1 / 2) z) y)) y := by
  have h2 := hasDerivAt_height_deriv t (1 / 2) ht hy
  have hd := ((hasDerivAt_id y).pow 2).mul h2.differentiableAt.hasDerivAt
  apply hd.congr_deriv
  simp only [Pi.pow_apply, id_eq, 𝔃            , pow_one, mul_one]
  field_simp [hy.ne']
  <;> ring

set_option maxHeartbeats 800000 in
private lemma height_weight_strictMono {t : ℝ} (ht : 1 ≤ t) :
    StrictMonoOn (fun y => y ^ 2 * deriv (fun z => F t (1 / 2) z) y)
      (Set.Ici (𝒞         3 / 2)) := by
  have ht0 : 0 < t := by linarith
  have hc : 0 < 𝒞         3 / 2 := by positivity
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro y hy
    exact (height_weight_hasDeriv ht0 (hc.trans_le hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := hc.trans hy
    rw [(height_weight_hasDeriv ht0 hy0).deriv]
    have h := hexagonal_vertical_differential_bound ht hy.le
    have hK : 0 < verticalScale t y := by dsimp [verticalScale]; positivity
    have hm : 0 < 20 * Real.pi * t / 9 - 91 / 15 := by
      nlinarith [mul_le_mul_of_nonneg_left ht 𝒥.le          , 𝒿               ]
    exact mul_pos (sq_pos_of_pos hy0) ((mul_pos hK hm).trans h)

set_option maxHeartbeats 800000 in
private lemma height_derivative_pos_ge_one {t y : ℝ} (ht : 1 ≤ t)
    (hy : 𝒞         3 / 2 < y) : 0 < deriv (fun z => F t (1 / 2) z) y := by
  have ht0 : 0 < t := by linarith
  have hc : 0 < 𝒞         3 / 2 := by positivity
  have hm := height_weight_strictMono ht
    (show 𝒞         3 / 2 ≤ 𝒞         3 / 2 from le_rfl) hy.le hy
  dsimp only at hm
  rw [hexagonal_height_stationary ht0, mul_zero] at hm
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (hc.trans hy))).mp hm

set_option maxHeartbeats 800000 in
/-- The height derivative is positive above the hexagonal height at every temperature. -/
theorem height_derivative_pos {t y : ℝ} (ht : 0 < t)
    (hy : 𝒞         3 / 2 < y) : 0 < deriv (fun z => F t (1 / 2) z) y := by
  by_cases ht1 : 1 ≤ t
  · exact height_derivative_pos_ge_one ht1 hy
  · have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans hy
    have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr (by linarith)
    have hdinv := hasDerivAt_height t⁻¹ (1 / 2) (inv_pos.mpr ht) hy0
    have hd := hdinv.differentiableAt.hasDerivAt.const_mul t⁻¹
    have he : (fun z => F t (1 / 2) z) =ᶠ[𝓝 y]
        (fun z => t⁻¹ * F t⁻¹ (1 / 2) z) := by
      filter_upwards [eventually_gt_nhds hy0] with z hz
      exact temperature_duality t (1 / 2) ht hz
    rw [(hd.congr_of_eventuallyEq he).deriv]
    exact mul_pos (inv_pos.mpr ht) (height_derivative_pos_ge_one hinv hy)

set_option maxHeartbeats 800000 in
/-- The hexagonal height uniquely minimizes theta on the vertical half-line. -/
theorem hexagonal_height_minimum {t y : ℝ} (ht : 0 < t)
    (hy : 𝒞         3 / 2 ≤ y) :
    F t (1 / 2) (𝒞         3 / 2) ≤ F t (1 / 2) y ∧
      (F t (1 / 2) y = F t (1 / 2) (𝒞         3 / 2) ↔ y = 𝒞         3 / 2) := by
  have hc : 0 < 𝒞         3 / 2 := by positivity
  have hm : StrictMonoOn (fun y => F t (1 / 2) y) (Set.Ici (𝒞         3 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro y hy
      exact (hasDerivAt_height t (1 / 2) ht (hc.trans_le hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact height_derivative_pos ht hy
  constructor
  · exact hm.monotoneOn (show 𝒞         3 / 2 ≤ 𝒞         3 / 2 from le_rfl) hy hy
  · constructor
    · intro he
      by_contra hn
      have hlt : 𝒞         3 / 2 < y := lt_of_le_of_ne hy (Ne.symm hn)
      have h := hm (show 𝒞         3 / 2 ≤ 𝒞         3 / 2 from le_rfl) hy hlt
      linarith
    · intro he
      rw [he]

set_option maxHeartbeats 800000 in
/-- On the entire reduced half-strip the hexagonal point is the unique theta minimizer. -/
theorem reduced_theta_minimum {t x y : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hy : 𝒞         3 / 2 ≤ y) :
    F t (1 / 2) (𝒞         3 / 2) ≤ F t x y ∧
      (F t x y = F t (1 / 2) (𝒞         3 / 2) ↔
        x = 1 / 2 ∧ y = 𝒞         3 / 2) := by
  have hs := shear_minimum ht hy hx hx'
  have hv := hexagonal_height_minimum ht hy
  constructor
  · exact hv.1.trans hs.1
  · constructor
    · intro he
      have hheight : F t (1 / 2) y = F t (1 / 2) (𝒞         3 / 2) :=
        le_antisymm (by linarith [hs.1]) hv.1
      have hshear : F t x y = F t (1 / 2) y := he.trans hheight.symm
      exact ⟨hs.2.mp hshear, hv.2.mp hheight⟩
    · rintro ⟨rfl, rfl⟩
      rfl


end
end D5.S3.Fourier.PlanarTheta

end

section

-- Adapted source: Fourier/EpsteinMellinMinimum.lean

/- GID: D5/S3/Fourier/EpsteinMellinMinimum
   generality: G
   mirror-B: D5/B/S3/Fourier/EpsteinMellinMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Convergence and the real Mellin representation of planar Epstein zeta series. -/


/-! # Planar Epstein zeta and its Mellin integral -/


open scoped BigOperators ENNReal
open MeasureTheory Set

namespace D5.S3.Fourier.PlanarTheta
noncomputable section

/-- Continuity in positive temperature. -/
theorem continuousOn_temperature (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun t => F t x y) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  have ht2 : 0 < t / 2 := by positivity
  have hc : ContinuousOn (fun s => F s x y) (Set.Ioi (t / 2)) := by
    apply continuousOn_tsum
    · intro v
      exact (by fun_prop : Continuous (fun s => 𝒜        (-Real.pi * s * Q x y v))).continuousOn
    · exact summable (t / 2) x ht2 hy
    · intro v s hs
      change |𝒜        (-Real.pi * s * Q x y v)| ≤ _
      rw [abs_of_pos (𝒢            _)]
      apply 𝒯.mpr              
      have hq : 0 ≤ Q x y v := by unfold Q; positivity
      have h := mul_le_mul_of_nonneg_left hs.le (mul_nonneg 𝒥.le           hq)
      nlinarith only [h]
  have hm : t ∈ Set.Ioi (t / 2) := by change t / 2 < t; linarith
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds hm)).continuousWithinAt

/-- The zero vector contributes zero when the real exponent s is positive. -/
def epstein (s x y : ℝ) : ℝ := ∑' v : ℤ × ℤ, (Q x y v) ^ (-s)

private lemma q_nonneg (x : ℝ) {y : ℝ} (hy : 0 < y) (v : ℤ × ℤ) : 0 ≤ Q x y v := by
  unfold Q
  positivity

private lemma q_pos {x y : ℝ} (hy : 0 < y) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    0 < Q x y v := by
  apply lt_of_le_of_ne (q_nonneg x hy v)
  intro h
  have hz : latticePoint x y v = 0 :=
    𝕂.mp                      (((lattice_geometry x hy).2 v).trans h.symm)
  have hzero : latticePoint x y (0, 0) = 0 := by
    apply 𝓍           <;> simp [latticePoint]
  exact hv ((lattice_geometry x hy).1 (hz.trans hzero.symm))

private lemma norm_square_le (v : Fin 2 → ℤ) :
    ‖v‖ ^ 2 ≤ (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [Nat.cast_max, Nat.cast_natAbs, 𝔅           ]
  rcases le_total |(v 0 : ℝ)| |(v 1 : ℝ)| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg (v 0 : ℝ)]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg (v 1 : ℝ)]

/-- The Epstein series converges throughout its natural real half-plane. -/
theorem epstein_summable {s x y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    Summable (fun v : ℤ × ℤ => (Q x y v) ^ (-s)) := by
  let C := max (2 * y) ((2 * |x| ^ 2 + 1) / y)
  have hC : 0 < C := (by positivity : 0 < 2 * y).trans_le (le_max_left _ _)
  have hmajor := (EisensteinSeries.summable_one_div_norm_rpow
    (k := 2 * s) (by linarith)).mul_left (C ^ s)
  have hvec : Summable (fun v : Fin 2 → ℤ => (Q x y (v 0, v 1)) ^ (-s)) := by
    apply hmajor.of_nonneg_of_le (fun v => 𝓑                (q_nonneg x hy _) _) ?_
    intro v
    by_cases hv : v = 0
    · subst v
      change (Q x y (0, 0)) ^ (-s) ≤ C ^ s * ‖(0 : Fin 2 → ℤ)‖ ^ (-(2 * s))
      rw [show Q x y (0, 0) = 0 by simp [Q],
        𝓺              (by linarith : (-s : ℝ) ≠ 0)]
      exact mul_nonneg (𝓑                hC.le s) (𝓑                (norm_nonneg _) _)
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hcontrol : ‖v‖ ^ 2 ≤ C * Q x y (v 0, v 1) :=
        (norm_square_le v).trans (quadratic_control hy le_rfl le_rfl le_rfl (v 0, v 1))
      have hq : ‖v‖ ^ 2 / C ≤ Q x y (v 0, v 1) :=
        (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hcontrol)
      calc
        _ ≤ (‖v‖ ^ 2 / C) ^ (-s) := 𝓷                          
          (div_pos (sq_pos_of_pos hn) hC) hq (by linarith)
        _ = C ^ s * ‖v‖ ^ (-(2 * s)) := by
          rw [𝓿             (sq_nonneg _) hC.le,
            ← 𝔇                     hn.le 2 (-s), 𝓈             hC.le s,
            div_inv_eq_mul]
          norm_num only [𝓻             ]
          rw [show (2 : ℝ) * (-s) = -(2 * s) by ring]
          ring
  exact (finTwoArrowEquiv ℤ).summable_iff.mp (by simpa [𝒽                ] using hvec)

private lemma gamma_term_integrable {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * 𝒜        (-(r * t))) (Ioi 0) := by
  have h := 𝕸                             hs
  rw [← mul_zero r, ← integrableOn_Ioi_comp_mul_left_iff _ _ hr] at h
  have hscaled := h.const_mul ((r ^ (s - 1))⁻¹)
  refine IntegrableOn.congr_fun hscaled ?_ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [𝔞             hr.le ht.le]
  field_simp [(𝒵                    hr (s - 1)).ne']
  <;> ring

private def mellinTerm (s x y : ℝ) (v : ℤ × ℤ) (t : ℝ) : ℝ :=
  if v = (0, 0) then 0 else 𝒜        (-Real.pi * t * Q x y v) * t ^ (s - 1)

private lemma mellin_term_integrable {s x y : ℝ} (hs : 0 < s) (hy : 0 < y)
    (v : ℤ × ℤ) : IntegrableOn (mellinTerm s x y v) (Ioi 0) := by
  by_cases hv : v = (0, 0)
  · have he : mellinTerm s x y v = (fun _ : ℝ => 0) := by
      funext t
      rw [mellinTerm, if_pos hv]
    rw [he]
    exact integrableOn_zero
  · have hq := q_pos (x := x) hy hv
    have h := gamma_term_integrable hs (mul_pos 𝒥           hq)
    refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro t ht
    have he : 𝒜        (-((Real.pi * Q x y v) * t)) =
        𝒜        (-Real.pi * t * Q x y v) := by congr 1; ring
    dsimp only
    rw [mellinTerm, if_neg hv, he]
    ring

private lemma mellin_term_integral {s x y : ℝ} (hs : 0 < s) (hy : 0 < y)
    (v : ℤ × ℤ) :
    (∫ t : ℝ in Ioi 0, mellinTerm s x y v t) =
      (Real.pi ^ (-s) * 𝓊          s) * (Q x y v) ^ (-s) := by
  by_cases hv : v = (0, 0)
  · subst v
    simp [mellinTerm, Q, 𝓺              (by linarith : (-s : ℝ) ≠ 0)]
  · have hq := q_pos (x := x) hy hv
    have he : (∫ t : ℝ in Ioi 0, mellinTerm s x y v t) =
        ∫ t : ℝ in Ioi 0, t ^ (s - 1) * 𝒜        (-((Real.pi * Q x y v) * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have he : 𝒜        (-((Real.pi * Q x y v) * t)) =
          𝒜        (-Real.pi * t * Q x y v) := by congr 1; ring
      dsimp only
      rw [mellinTerm, if_neg hv, he]
      ring
    rw [he, 𝕳                                      hs (mul_pos 𝒥           hq)]
    rw [one_div, 𝕲             (mul_pos 𝒥           hq).le,
      ← 𝓈             (mul_pos 𝒥           hq).le s,
      𝔞             𝒥.le           hq.le]
    ring

private lemma mellin_term_nonneg {s x y t : ℝ} (ht : 0 < t) (v : ℤ × ℤ) :
    0 ≤ mellinTerm s x y v t := by
  unfold mellinTerm
  split_ifs <;> positivity

private lemma mellin_terms_sum {s x y t : ℝ} (ht : 0 < t) (hy : 0 < y) :
    (∑' v : ℤ × ℤ, mellinTerm s x y v t) = (F t x y - 1) * t ^ (s - 1) := by
  have h := (summable t x ht hy).tsum_eq_add_tsum_ite (0, 0)
  have hz : 𝒜        (-Real.pi * t * Q x y (0, 0)) = 1 := by simp [Q]
  rw [hz] at h
  have he : (∑' v : ℤ × ℤ, if v = (0, 0) then 0 else 𝒜        (-Real.pi * t * Q x y v)) =
      F t x y - 1 := by
    dsimp [F]
    linarith only [h]
  calc
    _ = ∑' v : ℤ × ℤ, (if v = (0, 0) then 0 else
        𝒜        (-Real.pi * t * Q x y v)) * t ^ (s - 1) := by
      apply tsum_congr
      intro v
      simp only [mellinTerm]
      split_ifs <;> simp
    _ = _ := by rw [tsum_mul_right, he]

private lemma mellin_integral_norm_summable {s x y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    Summable (fun v : ℤ × ℤ => ∫ t : ℝ in Ioi 0, ‖mellinTerm s x y v t‖) := by
  have hs0 : 0 < s := by linarith
  have h := (epstein_summable (x := x) hs hy).mul_left (Real.pi ^ (-s) * 𝓊          s)
  convert (preTransparency := .default) (postTransparency := .default) h using 1
  ext v
  rw [← mellin_term_integral hs0 hy v]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact 𝔊                   (mellin_term_nonneg ht v)

private lemma mellin_weight_continuous {s x y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun t : ℝ => (F t x y - 1) * t ^ (s - 1)) (Ioi 0) := by
  apply ((continuousOn_temperature x hy).sub continuousOn_const).mul
  intro t ht
  exact (𝕷                            t (s - 1) (Or.inl ht.ne')).continuousWithinAt

/-- The positive-temperature Mellin weight is integrable for every real s greater than one. -/
theorem epstein_mellin_integrable {s x y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => (F t x y - 1) * t ^ (s - 1)) (Ioi 0) := by
  have hs0 : 0 < s := by linarith
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f := fun (v : ℤ × ℤ) (t : ℝ) => mellinTerm s x y v t
  have hf (v : ℤ × ℤ) : Integrable (f v) μ := mellin_term_integrable hs0 hy v
  have hnorm : Summable (fun v : ℤ × ℤ => ∫ t, ‖f v t‖ ∂μ) :=
    mellin_integral_norm_summable hs hy
  have hfinite : (∑' v : ℤ × ℤ, ∫⁻ t, ‖f v t‖ₑ ∂μ) < ∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
    rw [← 𝔪                             (fun v => integral_nonneg (fun t => norm_nonneg _))
      hnorm]
    exact 𝔬                    
  refine ⟨(mellin_weight_continuous hy).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he : (fun t : ℝ => ‖(F t x y - 1) * t ^ (s - 1)‖ₑ) =ᵐ[μ]
      (fun t => ‖∑' v : ℤ × ℤ, f v t‖ₑ) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    change ‖(F t x y - 1) * t ^ (s - 1)‖ₑ =
      ‖∑' v : ℤ × ℤ, mellinTerm s x y v t‖ₑ
    rw [mellin_terms_sum ht hy]
  rw [lintegral_congr_ae he]
  apply lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun v => (hf v).aestronglyMeasurable.enorm)]
  exact hfinite

/-- Mellin representation with the zero vector removed and the Gamma normalization explicit. -/
theorem epstein_mellin {s x y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    epstein s x y = (Real.pi ^ s / 𝓊          s) *
      ∫ t : ℝ in Ioi 0, (F t x y - 1) * t ^ (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hqzero (v : ℤ × ℤ) : Q x y v = 0 ↔ v = (0, 0) := by
    constructor
    · intro h
      by_contra hv
      exact (q_pos hy hv).ne' h
    · rintro rfl
      simp [Q]
  have hF (t : ℝ) (ht : t ∈ Ioi 0) : HasSum (fun v : ℤ × ℤ =>
      if Q x y v = 0 then 0 else (1 : ℂ) * 𝒜        (-Real.pi * Q x y v * t))
      ((F t x y - 1 : ℝ) : ℂ) := by
    have hn := summable t x ht hy
    have hsum : Summable (fun v : ℤ × ℤ =>
        if v = (0, 0) then (0 : ℝ) else 𝒜        (-Real.pi * t * Q x y v)) := by
      apply hn.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
      intro v
      split_ifs
      · exact (𝒢            _).le
      · exact le_rfl
    have he : (∑' v : ℤ × ℤ, if v = (0, 0) then (0 : ℝ) else
        𝒜        (-Real.pi * t * Q x y v)) = F t x y - 1 := by
      have h := mellin_terms_sum (s := 1) (x := x) ht hy
      simpa only [mellinTerm, sub_self, 𝕮             , mul_one] using h
    have hc := 𝕎.mpr                     (he ▸ hsum.hasSum)
    convert (preTransparency := .default) (postTransparency := .default) hc using 1
    ext v
    simp only [hqzero v]
    split_ifs <;> simp only [𝔵                  , one_mul, 𝓫                 ]
    congr 2
    ring
  have hsum : Summable (fun v : ℤ × ℤ => ‖(1 : ℂ)‖ / Q x y v ^ (s : ℂ).re) := by
    convert (preTransparency := .default) (postTransparency := .default) epstein_summable hs hy using 1
    ext v
    rw [norm_one, 𝓀                , one_div, 𝓈             (q_nonneg x hy v)]
  have hm := hasSum_mellin_pi_mul₀ (a := fun _ : ℤ × ℤ => (1 : ℂ))
    (p := Q x y) (s := (s : ℂ)) (fun v => q_nonneg x hy v)
    (by simpa using hs0) hF hsum
  have hterm (v : ℤ × ℤ) :
      (Real.pi : ℂ) ^ (-(s : ℂ)) * 𝕙             (s : ℂ) * 1 /
        (Q x y v : ℂ) ^ (s : ℂ) =
      (((Real.pi ^ (-s) * 𝓊          s) * (Q x y v) ^ (-s) : ℝ) : ℂ) := by
    rw [← 𝔷                 , ← 𝓔                   𝒥.le          ,
      𝕘                   , ← 𝓔                   (q_nonneg x hy v),
      ← 𝓌                 , mul_one, ← 𝕀                 ,
      𝓈             (q_nonneg x hy v), div_eq_mul_inv]
  have hi : mellin (fun t => ((F t x y - 1 : ℝ) : ℂ)) (s : ℂ) =
      ((∫ t : ℝ in Ioi 0, (F t x y - 1) * t ^ (s - 1) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← 𝓫                 , ← 𝔶                 , ← 𝓔                   ht.le]
    simp only [smul_eq_mul, ← 𝓌                 ]
    congr 1
    ring
  have he : (Real.pi ^ (-s) * 𝓊          s) * epstein s x y =
      ∫ t : ℝ in Ioi 0, (F t x y - 1) * t ^ (s - 1) := by
    apply 𝓹                       
    have hh := hm.tsum_eq
    simp_rw [hterm] at hh
    rw [← 𝓓                  , hi] at hh
    simpa only [epstein, tsum_mul_left] using hh
  rw [← he, 𝓈             𝒥.le           s]
  field_simp [(𝓩                     hs0).ne', (𝒵                    𝒥           s).ne']
  <;> ring

/-- The Epstein zeta function has the same unique minimizer on the reduced half-strip. -/
theorem reduced_epstein_minimum {s x y : ℝ} (hs : 1 < s)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hy : 𝒞         3 / 2 ≤ y) :
    epstein s (1 / 2) (𝒞         3 / 2) ≤ epstein s x y ∧
      (epstein s x y = epstein s (1 / 2) (𝒞         3 / 2) ↔
        x = 1 / 2 ∧ y = 𝒞         3 / 2) := by
  have hc : 0 < 𝒞         3 / 2 := by positivity
  have hy0 : 0 < y := hc.trans_le hy
  have hs0 : 0 < s := by linarith
  let h := fun t : ℝ => ((F t x y - 1) * t ^ (s - 1)) -
    ((F t (1 / 2) (𝒞         3 / 2) - 1) * t ^ (s - 1))
  have hint : IntegrableOn h (Ioi 0) :=
    (epstein_mellin_integrable hs hy0).sub (epstein_mellin_integrable hs hc)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] h := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hm := (reduced_theta_minimum ht hx hx' hy).1
    have hp : 0 < t ^ (s - 1) := 𝒵                    ht _
    dsimp [h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp.le]
  have he : epstein s x y - epstein s (1 / 2) (𝒞         3 / 2) =
      (Real.pi ^ s / 𝓊          s) * ∫ t : ℝ in Ioi 0, h t := by
    rw [epstein_mellin hs hy0, epstein_mellin hs hc,
      integral_sub (epstein_mellin_integrable hs hy0) (epstein_mellin_integrable hs hc)]
    ring
  have hcoeff : 0 < Real.pi ^ s / 𝓊          s :=
    div_pos (𝒵                    𝒥           s) (𝓩                     hs0)
  constructor
  · have hi : 0 ≤ ∫ t : ℝ in Ioi 0, h t := integral_nonneg_of_ae hnonneg
    have hm := mul_nonneg hcoeff.le hi
    linarith only [he, hm]
  · constructor
    · intro heq
      by_contra hxy
      have hpos (t : ℝ) (ht : 0 < t) : 0 < h t := by
        have hm := reduced_theta_minimum ht hx hx' hy
        have hstrict : F t (1 / 2) (𝒞         3 / 2) < F t x y := by
          apply lt_of_le_of_ne hm.1
          intro htheta
          exact hxy (hm.2.mp htheta.symm)
        have hp := 𝒵                    ht (s - 1)
        dsimp [h]
        nlinarith [mul_pos (sub_pos.mpr hstrict) hp]
      have hsupport : 𝔧                h ∩ Ioi 0 = Ioi 0 := by
        apply inter_eq_right.mpr
        intro t ht
        exact (hpos t ht).ne'
      have hi : 0 < ∫ t : ℝ in Ioi 0, h t := by
        apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).mpr
        rw [hsupport, 𝔙              ]
        exact 𝔨                  
      have hm := mul_pos hcoeff hi
      rw [heq, sub_self] at he
      linarith only [he, hm]
    · rintro ⟨rfl, rfl⟩
      rfl


end
end D5.S3.Fourier.PlanarTheta

end


namespace D5.S3.Fourier.PlanarTheta
open OMA.S_mo_428494 (E rho SLEquiv)
open Set Filter
open scoped Topology

noncomputable section

private theorem E_epstein (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : 0 < z.im) :
    E s z = epstein s z.re z.im := by
  classical
  unfold E epstein
  calc
    _ = ∑' p : ℤ × ℤ, Q z.re z.im (p.2, p.1) ^ (-s) := by
      apply tsum_congr
      intro p
      have hQ : Q z.re z.im (p.2, p.1) = ‖(p.1 : ℂ) * z + p.2‖ ^ 2 / z.im := by
        have hh := q_normSq (⟨z, hz⟩ : UpperHalfPlane) (p.2, p.1)
        change Q z.re z.im (p.2, p.1) =
          𝓦              ((p.2 : ℂ) + (p.1 : ℂ) * z) / z.im at hh
        simpa only [← 𝔰              , add_comm] using hh
      rw [hQ]
      by_cases hp : p = 0
      · subst p
        simp [𝓺              (neg_ne_zero.mpr hs.ne')]
      · rw [if_neg hp, 𝓿             (sq_nonneg _) hz.le, 𝓈             (sq_nonneg _) s,
          𝓈             hz.le s, div_inv_eq_mul, ← 𝔇                     (norm_nonneg _) 2 s]
        norm_num [div_eq_mul_inv, mul_comm]
    _ = _ := (Equiv.prodComm ℤ ℤ).tsum_eq (fun p => Q z.re z.im p ^ (-s))

private def qC (z : ℂ) (v : ℤ × ℤ) : ℝ := Q z.re z.im v

private def Dq (z : ℂ) (v : ℤ × ℤ) : ℂ →L[ℝ] ℝ :=
  (2 * (v.2 : ℝ) * ((v.1 : ℝ) + (v.2 : ℝ) * z.re) / z.im) • 𝓜             +
  ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + (v.2 : ℝ) * z.re) ^ 2 / z.im ^ 2) • 𝓠            

private lemma qC_hasFDerivAt {z : ℂ} (hz : 0 < z.im) (v : ℤ × ℤ) :
    HasFDerivAt (fun w => qC w v) (Dq z v) z := by
  have ha : HasFDerivAt (fun w : ℂ => (v.1 : ℝ) + (v.2 : ℝ) * w.re)
      ((v.2 : ℝ) • 𝓜            ) z :=
    (𝓜.hasFDerivAt.const_mul             (v.2 : ℝ)).const_add _
  have hi := (hasDerivAt_inv hz.ne').comp_hasFDerivAt z
    (𝓠.hasFDerivAt             (x := z))
  have hb := (ha.pow 2).mul hi
  have hc := 𝓠.hasFDerivAt             (x := z) |>.mul_const ((v.2 : ℝ) ^ 2)
  convert (preTransparency := .default) (postTransparency := .default) hb.add hc using 1
  ext u
  simp [Dq, smul_eq_mul, pow_two]
  field_simp [hz.ne']
  <;> ring

private lemma Dq_bound {z : ℂ} (hz : 0 < z.im) (v : ℤ × ℤ) :
    ‖Dq z v‖ ≤ 2 * qC z v / z.im := by
  let a : ℝ := (v.1 : ℝ) + (v.2 : ℝ) * z.re
  let b : ℝ := v.2
  let y := z.im
  have hA : |2 * b * a / y| ≤ (a ^ 2 / y + y * b ^ 2) / y := by
    rw [abs_div, abs_of_pos hz]
    apply div_le_div_of_nonneg_right _ hz.le
    have hy' : 0 < y := hz
    rw [show a ^ 2 / y + y * b ^ 2 = (a^2 + y^2 * b^2) / y by
      field_simp [hy'.ne'] <;> ring]
    apply (le_div_iff₀ hy').mpr
    rw [show |2 * b * a| * y = |2 * b * a * y| by rw [abs_mul (2 * b * a) y, abs_of_pos hy'], abs_le]
    constructor <;> nlinarith [sq_nonneg (a + y * b), sq_nonneg (a - y * b)]
  have he : (a ^ 2 / y + y * b ^ 2) / y = a ^ 2 / y ^ 2 + b ^ 2 := by
    have hy' : y ≠ 0 := hz.ne'
    field_simp [hy'] <;> ring
  have hB : |b ^ 2 - a ^ 2 / y ^ 2| ≤ (a ^ 2 / y + y * b ^ 2) / y := by
    rw [he]
    have h := abs_sub (b ^ 2) (a ^ 2 / y ^ 2)
    rw [abs_of_nonneg (sq_nonneg b), abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / y ^ 2)] at h
    linarith
  unfold Dq
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, 𝔳                 , 𝕌                 , mul_one, 𝒲               ]
  change |2 * b * a / y| + |b ^ 2 - a ^ 2 / y ^ 2| ≤
    2 * (a ^ 2 / y + y * b ^ 2) / y
  exact (add_le_add hA hB).trans_eq (by ring)

private def epiD (s : ℝ) (z : ℂ) (v : ℤ × ℤ) : ℂ →L[ℝ] ℝ :=
  if v = 0 then 0 else (-s * qC z v ^ (-s - 1)) • Dq z v

private lemma epiTerm_hasFDerivAt (s : ℝ) {z : ℂ} (hz : 0 < z.im) (v : ℤ × ℤ) :
    HasFDerivAt (fun w => qC w v ^ (-s)) (epiD s z v) z := by
  classical
  by_cases hv : v = 0
  · subst v
    simpa [epiD, qC, Q] using
      (hasFDerivAt_const (0 ^ (-s) : ℝ) z)
  · rw [epiD, if_neg hv]
    exact (qC_hasFDerivAt hz v).rpow_const (Or.inl (q_pos hz hv).ne')

private lemma box_diff_bound {s M l u : ℝ} (hs : 0 < s) (hl : 0 < l) {w : ℂ}
    (hx : |w.re| ≤ M) (hyl : l ≤ w.im) (hyu : w.im ≤ u) (v : ℤ × ℤ) :
    ‖epiD s w v‖ ≤ (s * 2 / l * (max (2 * u) ((2 * M ^ 2 + 1) / l)) ^ s)
      * (Q 0 1 v) ^ (-s) := by
  classical
  let C := max (2 * u) ((2 * M ^ 2 + 1) / l)
  have hw := hl.trans_le hyl
  have hC : 0 < C := (by linarith : 0 < 2 * u).trans_le (le_max_left _ _)
  have hnon : 0 ≤ Q 0 1 v := q_nonneg 0 (by norm_num) _
  change _ ≤ (s * 2 / l * C ^ s) * (Q 0 1 v) ^ (-s)
  by_cases hv : v = 0
  · rw [epiD, if_pos hv, norm_zero]
    positivity
  have hq : 0 < qC w v := q_pos hw hv
  have hq0 : 0 < Q 0 1 v := q_pos (by norm_num) hv
  have hbase : Q 0 1 v / C ≤ qC w v := by
    refine (div_le_iff₀ hC).mpr ?_
    simpa [qC, Q, mul_comm (qC w v) C] using
      (show (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ qC w v * C by
        rw [mul_comm]
        exact quadratic_control hl hx hyl hyu v)
  have hrpow : qC w v ^ (-s) ≤ C ^ s * Q 0 1 v ^ (-s) := by
    calc
      _ ≤ (Q 0 1 v / C) ^ (-s) :=
        𝓷                           (div_pos hq0 hC) hbase (neg_nonpos.mpr hs.le)
      _ = _ := by rw [𝓿             hq0.le hC.le, 𝓈             hC.le s, div_inv_eq_mul, mul_comm]
  rw [epiD, if_neg hv, norm_smul, 𝒲               ,
    abs_mul, abs_neg, abs_of_pos hs, abs_of_nonneg (𝓑                hq.le _)]
  calc
    _ ≤ s * qC w v ^ (-s - 1) * (2 * qC w v / w.im) :=
      mul_le_mul_of_nonneg_left (Dq_bound hw v) (by positivity)
    _ = s * 2 / w.im * qC w v ^ (-s) := by
      rw [sub_eq_add_neg, 𝕰             hq, 𝕯                ]
      field_simp [hq.ne', hw.ne']
    _ ≤ (s * 2 / l) * qC w v ^ (-s) := by
      gcongr
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

private lemma E_differentiable {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℝ (E s) z := by
  let M := |z.re| + 1
  let l := z.im / 2
  let u := z.im + 1
  let S := {w : ℂ | |w.re| < M ∧ w.im ∈ Ioo l u}
  have hℓ : 0 < l := by dsimp [l]; positivity
  have hzS : z ∈ S := by
    dsimp [S, M, l, u]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hS : IsOpen S :=
    (isOpen_Iio.preimage 𝕖.abs                    ).inter
      (isOpen_Ioo.preimage 𝓆                    )
  have hconv : Convex ℝ S := by
    have hform : S =
        𝓜             ⁻¹' Ioo (-M) M ∩ 𝓠             ⁻¹' Ioo l u := by
      ext w
      simp [S, abs_lt]
    rw [hform]
    exact ((convex_Ioo _ _).linear_preimage 𝓜.toLinearMap            ).inter
      ((convex_Ioo _ _).linear_preimage 𝓠.toLinearMap            )
  let K := s * 2 / l * (max (2 * u) ((2 * M ^ 2 + 1) / l)) ^ s
  have hsum : Summable (fun v : ℤ × ℤ => K * Q 0 1 v ^ (-s)) :=
    (epstein_summable (x := 0) hs (show (0 : ℝ) < 1 by norm_num)).mul_left K
  have hd := hasFDerivAt_tsum_of_isPreconnected (x₀ := z)
    (f := fun v w => qC w v ^ (-s)) (f' := fun v w => epiD s w v)
    hsum hS hconv.isPreconnected
    (fun v w hw => epiTerm_hasFDerivAt s (hℓ.trans hw.2.1) v)
    (fun v w hw => box_diff_bound (by linarith) hℓ hw.1.le hw.2.1.le hw.2.2.le v)
    hzS (epstein_summable hs hz) hzS
  change DifferentiableAt ℝ (E s) z
  refine hd.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.preimage 𝓆                     |>.mem_nhds hz] with w hw
  exact E_epstein s (by linarith) hw

private lemma E_invariant {s : ℝ} (hs : 0 < s)
    (g : 𝓛                         (Fin 2) ℤ) (z : UpperHalfPlane) :
    E s (g • z : UpperHalfPlane) = E s z := by
  rw [E_epstein s hs (g • z : UpperHalfPlane).im_pos, E_epstein s hs z.im_pos]
  obtain ⟨e, he⟩ := modular_reindex g z
  change epstein s (g • z : UpperHalfPlane).re (g • z : UpperHalfPlane).im =
    epstein s z.re z.im
  unfold epstein
  simp_rw [he]
  exact e.toEquiv.tsum_eq (fun p => Q z.re z.im p ^ (-s))

private lemma epstein_neg_shear (s x y : ℝ) : epstein s (-x) y = epstein s x y := by
  unfold epstein
  calc
    _ = ∑' v : ℤ × ℤ, Q x y (v.1, -v.2) ^ (-s) := by
      apply tsum_congr
      intro v
      congr 1
      simp [Q, neg_sq]
      <;> ring
    _ = _ := (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)).tsum_eq
      (fun p => Q x y p ^ (-s))

private lemma rho_coords : rho = ⟨1 / 2, 𝒞         3 / 2⟩ := by
  apply 𝓍          
  · exact (𝕒                           _).trans 𝕵                    
  · exact (𝕓                           _).trans 𝕫                    

end
end D5.S3.Fourier.PlanarTheta


namespace D5.S3.Fourier.PlanarTheta
open Filter Set MeasureTheory
open scoped Topology ENNReal

/-- Positive directional slopes on almost every slice rule out a zero derivative for the integral,
provided the right difference quotients are nonnegative. -/
private lemma integral_no_zero_derivative {μ : Measure ℝ} (hμ : μ ≠ 0)
    {G : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hi : ∀ a ∈ Icc 0 r, Integrable (G a) μ)
    (hinc : ∀ a ∈ Ioc 0 r, ∀ᵐ t ∂μ, G 0 t ≤ G a t)
    (hpoint : ∀ᵐ t ∂μ, 0 < d t ∧ HasDerivAt (fun a => G a t) (d t) 0) :
    ¬ HasDerivAt (fun a => ∫ t, G a t ∂μ) 0 0 := by
  intro h
  let a (n : ℕ) := r * (1 / ((n : ℝ) + 1))
  have hap (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hal (n : ℕ) : a n ≤ r := by
    dsimp [a]
    have hh : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by simp)
    simpa using mul_le_mul_of_nonneg_left hh hr.le
  have halim : Tendsto a atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => (hap n).ne'⟩
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  let R (n : ℕ) (t : ℝ) := (a n)⁻¹ * (G (a n) t - G 0 t)
  have hR (n : ℕ) : Integrable (R n) μ :=
    ((hi (a n) ⟨(hap n).le, hal n⟩).sub (hi 0 ⟨le_rfl, hr.le⟩)).const_mul _
  have hR0 (n : ℕ) : ∀ᵐ t ∂μ, 0 ≤ R n t :=
    (hinc (a n) ⟨hap n, hal n⟩).mono fun _ ht =>
      mul_nonneg (inv_nonneg.mpr (hap n).le) (sub_nonneg.mpr ht)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => R n t) atTop (𝓝 (d t)) := by
    filter_upwards [hpoint] with t ht
    simpa [R, 𝒽                , slope_def_field, div_eq_inv_mul] using ht.2.tendsto_slope.comp halim
  have hint (n : ℕ) : ∫ t, R n t ∂μ = slope (fun a => ∫ t, G a t ∂μ) 0 (a n) := by
    simp [R, integral_const_mul,
      integral_sub (hi (a n) ⟨(hap n).le, hal n⟩) (hi 0 ⟨le_rfl, hr.le⟩),
      slope_def_field, div_eq_inv_mul]
  have hli (n : ℕ) : (∫⁻ t, ‖R n t‖ₑ ∂μ) = 𝔭              (∫ t, R n t ∂μ) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hR n)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hR0 n] with t ht
    exact 𝔊                   ht
  have hlims : Tendsto (fun n => ∫⁻ t, ‖R n t‖ₑ ∂μ) atTop (𝓝 0) := by
    simp_rw [hli, hint]
    simpa [𝒽                ] using (𝔮.tendsto                         0).comp (h.tendsto_slope.comp halim)
  have hdmeas : AEStronglyMeasurable d μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hR n).aestronglyMeasurable) hlim
  have hfatou := lintegral_enorm_le_liminf_of_tendsto hlim
    (fun n => (hR n).aestronglyMeasurable.enorm)
  rw [hlims.liminf_eq] at hfatou
  have hd0 := (lintegral_eq_zero_iff' hdmeas.enorm).mp
    (le_antisymm hfatou bot_le)
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨t, ht, h0⟩ := (hpoint.and hd0).exists
  exact (ne_of_gt ht.1) (enorm_eq_zero.mp h0)

end D5.S3.Fourier.PlanarTheta


namespace D5.S3.Fourier.PlanarTheta
open Filter Set
open scoped Topology BigOperators

noncomputable section

private def rectScale (t y : ℝ) : ℝ :=
  2 * (Real.pi * t) * 𝒜        (-(Real.pi * t) * y)

private def rectLeading (p y : ℝ) : ℝ :=
  p / y ^ 4 * 𝒜        (p * (y - 1 / y))

private lemma rectLeading_lower {p y : ℝ} (hp : 3 ≤ p) (hy : 1 ≤ y) :
    p ≤ rectLeading p y := by
  have hD (z : ℝ) (hz : 0 < z) :
      HasDerivAt (rectLeading p)
        (p * 𝒜        (p * (z - 1 / z)) / z ^ 6 *
          (p * (z ^ 2 + 1) - 4 * z)) z := by
    have h₁ := (hasDerivAt_const z p).div ((hasDerivAt_id z).pow 4)
      (pow_ne_zero 4 hz.ne')
    have h₂ := ((hasDerivAt_id z).sub
      ((hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_id z) hz.ne')).const_mul p
    convert (preTransparency := .default) (postTransparency := .default) h₁.mul h₂.exp using 1
    dsimp
    field_simp [hz.ne']
    <;> ring
  have hM : MonotoneOn (rectLeading p) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro z hz
      exact (hD z (lt_of_lt_of_le zero_lt_one hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact (hD z (zero_lt_one.trans hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := zero_lt_one.trans hz
      rw [(hD z hz0).deriv]
      apply mul_nonneg (by positivity)
      have h₁ : 2 * z ≤ z ^ 2 + 1 := by nlinarith [sq_nonneg (z - 1)]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ p by linarith)
      have h₃ : 4 * z ≤ p * (2 * z) := by nlinarith
      linarith
  simpa [rectLeading] using hM (show (1 : ℝ) ∈ Ici 1 by simp) hy hy

private lemma rect_positive_bound {t y : ℝ} (ht : 1 ≤ t) (hy : 1 ≤ y) :
    rectScale t y * (2 * (Real.pi * t)) ≤
      (Real.pi * t) ^ 2 * (∑' v : ℤ × ℤ,
        ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + (v.2 : ℝ) * 0) ^ 2 / y ^ 2) ^ 2 *
          𝒜        (-Real.pi * t * Q 0 y v)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  let p := Real.pi * t
  have hp : 3 ≤ p :=
    𝒿.le.trans                (by simpa [p] using mul_le_mul_of_nonneg_left ht 𝒥.le          )
  let f (v : ℤ × ℤ) :=
    ((v.2 : ℝ) ^ 2 - ((v.1 : ℝ) + (v.2 : ℝ) * 0) ^ 2 / y ^ 2) ^ 2 *
      𝒜        (-Real.pi * t * Q 0 y v)
  have hf : Summable f := vertical_square_summable_at ht0 hy0
  have h₀ : f (1, 0) = (1 / y ^ 4) * 𝒜        (-p / y) := by
    norm_num [f, Q, p, div_pow]
    <;> ring
  have h₀' : f (-1, 0) = f (1, 0) := by simp [f, Q]
  have h₁ : f (0, 1) = 𝒜        (-p * y) := by simp [f, Q, p]
  have h₁' : f (0, -1) = f (0, 1) := by simp [f, Q]
  have hpart := hf.sum_le_tsum ({(1, 0), (-1, 0), (0, 1), (0, -1)} :
    Finset (ℤ × ℤ)) (fun _ _ => by dsimp [f]; positivity)
  have hsum : 2 * f (1, 0) + 2 * f (0, 1) ≤ ∑' v, f v := by
    have hnum : (∑ v ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} :
        Finset (ℤ × ℤ)), f v) = 2 * f (1, 0) + 2 * f (0, 1) := by
      norm_num [h₀', h₁'] <;> ring
    rwa [hnum] at hpart
  have hE : 𝒜        (-p * y) * 𝒜        (p * (y - 1 / y)) = 𝒜        (-p / y) := by
    rw [← 𝒬           ]
    congr 1
    ring
  have hscale : 0 ≤ rectScale t y := by unfold rectScale; positivity
  calc
    _ ≤ rectScale t y * (rectLeading p y + p) := by
      exact mul_le_mul_of_nonneg_left (by linarith [rectLeading_lower hp hy]) hscale
    _ = p ^ 2 * (2 * f (1, 0) + 2 * f (0, 1)) := by
      rw [h₀, h₁]
      unfold rectScale rectLeading
      change 2 * p * 𝒜        (-p*y) *
        (p / y^4 * 𝒜        (p*(y-1/y)) + p) = _
      rw [← hE]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg p)

private lemma rect_center_bound {t y : ℝ} (ht : 1 ≤ t) (hy : 1 ≤ y) :
    (∑' m : ℤ, 𝒜        (-Real.pi * (t / y) * (m : ℝ) ^ 2)) ≤ 2 * 𝒞         y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have h₀ : 0 < 1 / y := by positivity
  have h₁ : 1 / y ≤ t / y := by gcongr
  rw [← theta_zero_int (h₀.trans_le h₁)]
  calc
    _ ≤ thetaFourier (1 / y) 0 := theta_zero_antitone h₀ h₁
    _ = 𝒞         y * thetaFourier y 0 := by
      rw [thetaFourier_zero_duality h₀]
      simp [one_div, 𝓽            ]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (thetaFourier_zero_le_two hy) (𝒷                y)
      linarith only [h]

private lemma rect_moment {u : ℝ} (hu : 1 ≤ u) :
    (∑' n : ℤ, (n : ℝ) ^ 2 * 𝒜        (-Real.pi * u * (n : ℝ) ^ 2)) =
      2 * 𝒜        (-Real.pi * u) * (1 + gaussianTail u) := by
  let g (n : ℤ) := (n : ℝ) ^ 2 * 𝒜        (-Real.pi * u * (n : ℝ) ^ 2)
  have hpos : Summable (fun k : ℕ => g (k + 1)) := by
    simpa [g] using gaussian_moment (zero_lt_one.trans_le hu) 2
  have heven : (fun k : ℕ => g (-(k + 1))) = (fun k : ℕ => g (k + 1)) := by
    funext k
    simp only [g, 𝓅           , neg_sq]
  change (∑' n, g n) = _
  rw [tsum_of_add_one_of_neg_add_one hpos (heven.symm ▸ hpos), heven]
  rw [← hpos.sum_add_tsum_nat_add 1, 𝒹                   ]
  have htail (k : ℕ) : g ((k + 1 : ℕ) + 1 : ℤ) =
      𝒜        (-Real.pi * u) * (((k : ℝ) + 2) ^ 2 *
        𝒜        (-Real.pi * u * (((k : ℝ) + 2) ^ 2 - 1))) := by
    simp only [g, 𝓏           , 𝒳               , 𝒻           , 𝒰           , 𝒱           ]
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, mul_left_comm, ← 𝒬           ]
    congr 2
    ring
  simp_rw [htail, tsum_mul_left]
  unfold gaussianTail
  simp [g]
  ring

private lemma rect_negative_bound {t y : ℝ} (ht : 1 ≤ t) (hy : 1 ≤ y) :
    (2 * Real.pi * t / y) * (∑' v : ℤ × ℤ, (v.2 : ℝ) ^ 2 *
      𝒜        (-Real.pi * t * Q 0 y v)) < rectScale t y * 5 := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hu : 1 ≤ t * y := one_le_mul_of_one_le_of_one_le ht hy
  let A := ∑' m : ℤ, 𝒜        (-Real.pi * (t / y) * (m : ℝ) ^ 2)
  let B := ∑' n : ℤ, (n : ℝ) ^ 2 * 𝒜        (-Real.pi * (t * y) * (n : ℝ) ^ 2)
  have hsum : (∑' v : ℤ × ℤ, (v.2 : ℝ) ^ 2 * 𝒜        (-Real.pi * t * Q 0 y v)) = A * B := by
    rw [(weighted_gaussian_summable_at (x := 0) ht0 hy0).tsum_prod]
    have he (m n : ℤ) : (n : ℝ) ^ 2 * 𝒜        (-Real.pi * t * Q 0 y (m,n)) =
        𝒜        (-Real.pi * (t / y) * (m : ℝ)^2) *
          ((n : ℝ)^2 * 𝒜        (-Real.pi * (t * y) * (n : ℝ)^2)) := by
      have he' : 𝒜        (-Real.pi * t * Q 0 y (m,n)) =
          𝒜        (-Real.pi * (t / y) * (m : ℝ)^2) *
            𝒜        (-Real.pi * (t * y) * (n : ℝ)^2) := by
        rw [← 𝒬           ]
        congr 1
        simp [Q]
        ring
      rw [he']
      ring
    change (∑' m : ℤ, ∑' n : ℤ, (n : ℝ) ^ 2 * 𝒜        (-Real.pi * t * Q 0 y (m,n))) = _
    simp_rw [he, tsum_mul_left]
    rw [tsum_mul_right]
  have ha : A ≤ 2 * 𝒞         y := rect_center_bound ht hy
  have hb : B = 2 * 𝒜        (-Real.pi * (t*y)) * (1 + gaussianTail (t*y)) := rect_moment hu
  have htail := (gaussian_tail_bound (show 1 / 2 ≤ t*y by linarith)).2
  have hta : 0 ≤ gaussianTail (t*y) := by unfold gaussianTail; positivity
  have hS : 0 < rectScale t y := by unfold rectScale; positivity
  have hroot : 𝒞         y ≤ y := by
    have hpy := 𝒶            hy0.le
    have hsy := 𝒷                y
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 𝒞         y + y by positivity)]
  have hratio : 2 / y * (A * (1 + gaussianTail (t*y))) < 5 := by
    have h₁ : A ≤ 2 * y := ha.trans (by linarith)
    have h₂ : (1 + gaussianTail (t*y)) ≤ (16 : ℝ) / 15 := by linarith
    have h₃ := mul_le_mul h₁ h₂ (by linarith) (by positivity : 0 ≤ 2*y)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hy0]
    linarith only [h₃, hy0]
  rw [hsum, hb]
  calc
    _ = rectScale t y * (2 / y * (A * (1 + gaussianTail (t*y)))) := by
      unfold rectScale
      rw [show -Real.pi * (t * y) = -(Real.pi * t) * y by ring]
      ring
    _ < _ := mul_lt_mul_of_pos_left hratio hS

private lemma rect_height_operator_pos {t y : ℝ} (ht : 1 ≤ t) (hy : 1 ≤ y) :
    0 < deriv (fun b => deriv (fun z => F t 0 z) b) y +
      (2 / y) * deriv (fun z => F t 0 z) y := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hpos := rect_positive_bound ht hy
  have hneg := rect_negative_bound ht hy
  have hm : rectScale t y * 5 ≤ rectScale t y * (2 * (Real.pi * t)) := by
    apply mul_le_mul_of_nonneg_left _ (by unfold rectScale; positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht 𝒥.le          , 𝒿               ]
  rw [vertical_differential_identity_at ht0 hy0]
  exact sub_pos.mpr (hneg.trans_le (hm.trans hpos))

private lemma rect_height_stationary {t : ℝ} (ht : 0 < t) :
    deriv (fun y => F t 0 y) 1 = 0 := by
  have hd := hasDerivAt_height t 0 ht (show (0 : ℝ) < 1 by norm_num)
  let g := heightTerm t 0 1
  have he : (fun v => g ((Equiv.prodComm ℤ ℤ) v)) = fun v => -g v := by
    funext v
    rcases v with ⟨a,b⟩
    simp only [g, heightTerm, Equiv.prodComm_apply, Prod.swap, Q, mul_zero, add_zero,
      one_pow, div_one, one_mul]
    rw [add_comm ((a : ℝ)^2) ((b : ℝ)^2)]
    ring
  have h := (Equiv.prodComm ℤ ℤ).tsum_eq g
  rw [he, tsum_neg] at h
  rw [hd.deriv]
  change (∑' v, g v) = 0
  linarith only [h]

private lemma rect_height_positive_large {t y : ℝ} (ht : 1 ≤ t) (hy : 1 < y) :
    0 < deriv (fun z => F t 0 z) y := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hd (b : ℝ) (hb : 0 < b) :
      HasDerivAt (fun v => v ^ 2 * deriv (fun z => F t 0 z) v)
        (b ^ 2 * (deriv (fun v => deriv (fun z => F t 0 z) v) b +
          (2 / b) * deriv (fun z => F t 0 z) b)) b := by
    have h := ((hasDerivAt_id b).pow 2).mul
      (hasDerivAt_height_deriv t 0 ht0 hb).differentiableAt.hasDerivAt
    apply h.congr_deriv
    simp only [Pi.pow_apply, id_eq, 𝔃            , pow_one, mul_one]
    field_simp [hb.ne'] <;> ring
  have hm : StrictMonoOn (fun v => v ^ 2 * deriv (fun z => F t 0 z) v) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro b hb
      exact (hd b (zero_lt_one.trans_le hb)).continuousAt.continuousWithinAt
    · intro b hb
      rw [interior_Ici] at hb
      have hb' : 0 < b := zero_lt_one.trans hb
      rw [(hd b hb').deriv]
      exact mul_pos (sq_pos_of_pos hb') (rect_height_operator_pos ht hb.le)
  have h := hm (show (1 : ℝ) ∈ Ici 1 by simp) hy.le hy
  simp only [rect_height_stationary ht0, one_pow, mul_zero] at h
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (zero_lt_one.trans hy))).mp h

private lemma rect_height_positive {t y : ℝ} (ht : 0 < t) (hy : 1 < y) :
    0 < deriv (fun z => F t 0 z) y := by
  by_cases ht1 : 1 ≤ t
  · exact rect_height_positive_large ht1 hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  have ht2 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr (le_of_not_ge ht1)
  have hd := (hasDerivAt_height t⁻¹ 0 (inv_pos.mpr ht) hy0).differentiableAt.hasDerivAt.const_mul t⁻¹
  have he : (fun z => F t 0 z) =ᶠ[𝓝 y] (fun z => t⁻¹ * F t⁻¹ 0 z) := by
    filter_upwards [eventually_gt_nhds hy0] with b hb
    exact temperature_duality t 0 ht hb
  rw [(hd.congr_of_eventuallyEq he).deriv]
  exact mul_pos (inv_pos.mpr ht) (rect_height_positive_large ht2 hy)

end
end D5.S3.Fourier.PlanarTheta


namespace D5.S3.Fourier.PlanarTheta
open OMA.S_mo_428494 (E rho SLEquiv)
open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

private lemma posRay_measure_ne_zero : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := by
  intro h
  have h' := congrArg (fun μ : Measure ℝ => μ (Ioi 0)) h
  simpa [Measure.restrict_apply measurableSet_Ioi, 𝔙              ] using h'

private lemma mellin_factor_pos {s : ℝ} (hs : 1 < s) :
    0 < Real.pi ^ s / 𝓊          s :=
  div_pos (𝒵                    𝒥           s) (𝓩                     (by linarith))

private lemma epstein_lt_of_theta {s x y X Y : ℝ} (hs : 1 < s) (hy : 0 < y) (hY : 0 < Y)
    (h : ∀ t : ℝ, 0 < t → F t x y < F t X Y) : epstein s x y < epstein s X Y := by
  have hi := epstein_mellin_integrable (x := x) hs hy
  have hI := epstein_mellin_integrable (x := X) hs hY
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      (F t x y - 1) * t ^ (s - 1) < (F t X Y - 1) * t ^ (s - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right (h t ht) 1) (𝒵                    ht _)
  rw [epstein_mellin hs hy, epstein_mellin hs hY]
  apply mul_lt_mul_of_pos_left _ (mellin_factor_pos hs)
  have hle := hae.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_mono_ae hi hI hle) ?_
  intro he
  have heq := (integral_eq_iff_of_ae_le hi hI hle).mp he
  haveI : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr posRay_measure_ne_zero
  obtain ⟨t, ht, heq'⟩ := (hae.and heq).exists
  exact ht.ne heq'

/-- The positive Mellin weight preserves a strictly positive directional slope.
Fatou's lemma suffices because the one-sided difference quotients are nonnegative. -/
private lemma epstein_curve_not_stationary {s r : ℝ} {X Y : ℝ → ℝ}
    (hs : 1 < s) (hr : 0 < r) (hy : ∀ a ∈ Icc 0 r, 0 < Y a) (hY : ContinuousAt Y 0)
    (hmon : ∀ a ∈ Ioc 0 r, ∀ t : ℝ, 0 < t → F t (X 0) (Y 0) ≤ F t (X a) (Y a))
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun a => F t (X a) (Y a)) 0 ∧
      0 < deriv (fun a => F t (X a) (Y a)) 0) :
    ¬ HasDerivAt (fun a => epstein s (X a) (Y a)) 0 0 := by
  intro h
  let μ := volume.restrict (Ioi (0 : ℝ))
  let G (a t : ℝ) := (F t (X a) (Y a) - 1) * t ^ (s - 1)
  let d (t : ℝ) := deriv (fun a => F t (X a) (Y a)) 0 * t ^ (s - 1)
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := self_mem_ae_restrict measurableSet_Ioi
  have hi (a : ℝ) (ha : a ∈ Icc 0 r) : Integrable (G a) μ := epstein_mellin_integrable hs (hy a ha)
  have hinc (a : ℝ) (ha : a ∈ Ioc 0 r) : ∀ᵐ t ∂μ, G 0 t ≤ G a t := by
    filter_upwards [hmem] with t ht
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hmon a ha t ht) 1)
      (𝓑                ht.le _)
  have hpoint : ∀ᵐ t ∂μ, 0 < d t ∧ HasDerivAt (fun a => G a t) (d t) 0 := by
    filter_upwards [hmem] with t ht
    exact ⟨mul_pos (hd t ht).2 (𝒵                    ht _),
      ((hd t ht).1.hasDerivAt.sub_const 1).mul_const _⟩
  have he : (fun a => ∫ t, G a t ∂μ) =ᶠ[𝓝 0]
      (fun a => (Real.pi ^ s / 𝓊          s)⁻¹ * epstein s (X a) (Y a)) := by
    filter_upwards [hY.eventually (eventually_gt_nhds (hy 0 ⟨le_rfl, hr.le⟩))] with a ha
    change 0 < Y a at ha
    rw [epstein_mellin hs ha]
    simp only [G, μ, ← mul_assoc, inv_mul_cancel₀ (mellin_factor_pos hs).ne', one_mul]
  apply integral_no_zero_derivative posRay_measure_ne_zero hr hi hinc hpoint
  exact ((h.const_mul (Real.pi ^ s / 𝓊          s)⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq he

private lemma shear_strictAnti {t y : ℝ} (ht : 0 < t) (hy : 𝒞         3 / 2 ≤ y) :
    StrictAntiOn (fun x => F t x y) (Icc 0 (1 / 2)) := by
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x _
    exact (hasDerivAt_shear t x ht hy0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact shear_derivative_neg ht hy hx.1 hx.2

private lemma theta_height_strictMono {t c x : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hd : ∀ y : ℝ, c < y → 0 < deriv (fun z => F t x z) y) :
    StrictMonoOn (fun y => F t x y) (Ici c) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro y hy
    exact (hasDerivAt_height t x ht (hc.trans_le hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact hd y hy

private lemma epstein_shear_not_stationary {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hx' : x < 1 / 2) (hy : 𝒞         3 / 2 ≤ y) :
    ¬ HasDerivAt (fun a => epstein s (x - a) y) 0 0 := by
  have hy0 : 0 < y := (by positivity : 0 < 𝒞         3 / 2).trans_le hy
  apply epstein_curve_not_stationary (r := x / 2) hs (by positivity)
    (fun _ _ => hy0) continuousAt_const
  · intro a ha t ht
    simp only [sub_zero]
    have ha' : x - a ∈ Icc 0 (1 / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    exact (shear_strictAnti ht hy ha' ⟨hx.le, hx'.le⟩ (by linarith [ha.1])).le
  · intro t ht
    have hh := (hasDerivAt_shear t x ht hy0).differentiableAt.hasDerivAt
    have hsub : HasDerivAt (fun a => x - a) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub x
    have hcomp := hh.comp_of_eq (0 : ℝ) hsub (by simp)
    refine ⟨hcomp.differentiableAt, ?_⟩
    change 0 < deriv ((fun a => F t a y) ∘ fun a => x - a) 0
    rw [hcomp.deriv]
    simpa using shear_derivative_neg ht hy hx hx'

private lemma epstein_height_not_stationary {s x y c : ℝ} (hs : 1 < s)
    (hc : 0 < c) (hy : c < y)
    (hd : ∀ t z : ℝ, 0 < t → c < z → 0 < deriv (fun b => F t x b) z) :
    ¬ HasDerivAt (fun a => epstein s x (y + a)) 0 0 := by
  have hy0 := hc.trans hy
  apply epstein_curve_not_stationary (r := 1) hs one_pos
    (fun a ha => add_pos_of_pos_of_nonneg hy0 ha.1) (by fun_prop)
  · intro a ha t ht
    simp only [add_zero]
    exact (theta_height_strictMono ht hc (fun z hz => hd t z ht hz)
      hy.le (hy.le.trans (le_add_of_nonneg_right ha.1.le)) (lt_add_of_pos_right _ ha.1)).le
  · intro t ht
    have hh := (hasDerivAt_height t x ht hy0).differentiableAt.hasDerivAt
    have hadd : HasDerivAt (fun a => y + a) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add y
    have hcomp := hh.comp_of_eq (0 : ℝ) hadd (by simp)
    refine ⟨hcomp.differentiableAt, ?_⟩
    change 0 < deriv ((fun b => F t x b) ∘ fun a => y + a) 0
    rw [hcomp.deriv]
    simpa using hd t y ht hy

end
end D5.S3.Fourier.PlanarTheta


namespace D5.S3.Fourier.PlanarTheta
open OMA.S_mo_428494 (E rho SLEquiv)
open Set Filter
open scoped Topology

noncomputable section

private def planarPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] private lemma planarPoint_re (x y : ℝ) : (planarPoint x y).re = x := by
  simp [planarPoint, 𝓧             ]

@[simp] private lemma planarPoint_im (x y : ℝ) : (planarPoint x y).im = y := by
  simp [planarPoint, 𝔖             ]

private lemma planarPoint_coords (z : ℂ) : planarPoint z.re z.im = z :=
  𝓍           (planarPoint_re _ _) (planarPoint_im _ _)

private lemma planarPoint_I : planarPoint 0 1 = Complex.I := by
  simp [planarPoint]

private lemma planarPoint_rho : planarPoint (1 / 2) (𝒞         3 / 2) = rho := by
  rw [rho_coords]
  exact 𝓍           (planarPoint_re _ _) (planarPoint_im _ _)

private lemma E_at_coords {s x y : ℝ} (hs : 1 < s) (hy : 0 < y) :
    E s (planarPoint x y) = epstein s x y := by
  simpa only [planarPoint_re, planarPoint_im] using
    E_epstein s (by linarith) (z := planarPoint x y) (by simpa using hy)

private lemma epstein_curve_stationary {s : ℝ} {X Y : ℝ → ℝ} (hs : 1 < s)
    (hx : DifferentiableAt ℝ X 0) (hy : DifferentiableAt ℝ Y 0) (hp : 0 < Y 0)
    (h : fderiv ℝ (E s) (planarPoint (X 0) (Y 0)) = 0) :
    HasDerivAt (fun a => epstein s (X a) (Y a)) 0 0 := by
  let P (a : ℝ) := planarPoint (X a) (Y a)
  have hP : DifferentiableAt ℝ P 0 := by
    unfold P planarPoint
    fun_prop
  have hE := (E_differentiable hs (z := P 0) (by simpa [P] using hp)).hasFDerivAt
  change fderiv ℝ (E s) (P 0) = 0 at h
  rw [h] at hE
  have hc : HasDerivAt (fun a => E s (P a)) 0 0 := by
    have hh := hE.comp_hasDerivAt 0 hP.hasDerivAt
    rw [ContinuousLinearMap.zero_apply] at hh
    exact hh
  apply hc.congr_of_eventuallyEq
  filter_upwards [hy.continuousAt.eventually (eventually_gt_nhds hp)] with a ha
  exact (E_at_coords hs (show 0 < Y a from ha)).symm

private lemma critical_coords {s x y : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hX : x ≤ 1 / 2)
    (hy : 0 < y) (hY : 𝒞         3 / 2 ≤ y) (hnorm : 1 ≤ x ^ 2 + y ^ 2)
    (h : fderiv ℝ (E s) (planarPoint x y) = 0) :
    (x = 0 ∧ y = 1) ∨ (x = 1 / 2 ∧ y = 𝒞         3 / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · left
    refine ⟨rfl, ?_⟩
    have h1 : 1 ≤ y := by
      by_contra! hbad
      nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < 1 + y by positivity)]
    rcases eq_or_lt_of_le h1 with h1 | h1
    · exact h1.symm
    · exfalso
      apply epstein_height_not_stationary hs one_pos h1 (fun _ _ ht hy => rect_height_positive ht hy)
      apply epstein_curve_stationary hs (X := fun _ => 0) (Y := fun a => y + a)
        (by fun_prop) (by fun_prop)
      · simpa using hy
      · simpa using h
  · rcases lt_or_eq_of_le hX with hX' | rfl
    · exfalso
      apply epstein_shear_not_stationary hs hx' hX' hY
      apply epstein_curve_stationary hs (X := fun a => x - a) (Y := fun _ => y)
        (by fun_prop) (by fun_prop) hy
      simpa using h
    · right
      refine ⟨rfl, ?_⟩
      rcases eq_or_lt_of_le hY with hY | hY
      · exact hY.symm
      · exfalso
        apply epstein_height_not_stationary hs (by positivity) hY
          (fun _ _ ht hy => height_derivative_pos ht hy)
        apply epstein_curve_stationary hs (X := fun _ => 1 / 2) (Y := fun a => y + a)
          (by fun_prop) (by fun_prop)
        · simpa using hy
        · simpa using h

private lemma E_critical_precomp {s : ℝ} (hs : 1 < s) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : 0 < (f z).im)
    (he : E s =ᶠ[𝓝 z] E s ∘ f) (h : fderiv ℝ (E s) (f z) = 0) :
    fderiv ℝ (E s) z = 0 := by
  have hd := (E_differentiable hs hz).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h, ContinuousLinearMap.zero_comp] at hd
  exact (hd.congr_of_eventuallyEq he).fderiv

private abbrev SL2 := 𝓛                         (Fin 2) ℤ

private def mobius (g : SL2) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

private lemma mobius_coe (g : SL2) (z : UpperHalfPlane) :
    mobius g z = ((g • z : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

private lemma E_critical_smul {s : ℝ} (hs : 1 < s) (g : SL2) (z : UpperHalfPlane)
    (h : fderiv ℝ (E s) (g • z : UpperHalfPlane) = 0) :
    fderiv ℝ (E s) z = 0 := by
  have hden : (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
    simpa only [ModularGroup.denom_apply] using
      UpperHalfPlane.denom_ne_zero (g : 𝓸                         (Fin 2) ℝ) z
  have hfC : DifferentiableAt ℂ (mobius g) (z : ℂ) := by
    unfold mobius
    have hn : DifferentiableAt ℂ (fun w : ℂ => (g 0 0 : ℂ) * w + (g 0 1 : ℂ)) (z : ℂ) := by
      fun_prop
    have hd : DifferentiableAt ℂ (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (z : ℂ) := by
      fun_prop
    exact hn.fun_div hd hden
  have hf := hfC.restrictScalars ℝ
  have hpos : 0 < (mobius g z).im := by
    rw [mobius_coe]
    exact (g • z).im_pos
  apply E_critical_precomp hs hf hpos _ (by simpa only [mobius_coe] using h)
  filter_upwards [𝓆.continuousAt.eventually                     (eventually_gt_nhds z.im_pos)] with w hw
  let W : UpperHalfPlane := ⟨w, hw⟩
  exact ((mobius_coe g W).symm ▸ E_invariant (s := s) (by linarith) g W).symm

private lemma E_critical_reflect {s : ℝ} (hs : 1 < s) {z : ℂ}
    (hz : 0 < z.im) (h : fderiv ℝ (E s) z = 0) :
    fderiv ℝ (E s) (planarPoint (-z.re) z.im) = 0 := by
  let f : ℂ → ℂ := fun w => -𝔑               w
  have hfr (w : ℂ) : (f w).re = -w.re := by simp [f, 𝔁                    ]
  have hfi (w : ℂ) : (f w).im = w.im := by simp [f, 𝔁                    ]
  have hF : f (planarPoint (-z.re) z.im) = z := by
    apply 𝓍           <;> simp [hfr, hfi]
  have hf : DifferentiableAt ℝ f (planarPoint (-z.re) z.im) :=
    𝔑.differentiableAt.neg              
  apply E_critical_precomp hs hf (by simpa only [hF] using hz) _ (by simpa only [hF] using h)
  filter_upwards [𝓆.continuousAt.eventually                    
    (eventually_gt_nhds (show 0 < (planarPoint (-z.re) z.im).im by simpa using hz))] with w hw
  change 0 < w.im at hw
  change E s w = E s (f w)
  have hw' : 0 < (f w).im := hfi w ▸ hw
  rw [E_epstein s (by linarith) hw, E_epstein s (by linarith) hw', hfr, hfi, epstein_neg_shear]

private lemma smul_SLEquiv (g : SL2) (z : UpperHalfPlane) :
    SLEquiv (g • z : UpperHalfPlane) z :=
  ⟨g 0 0, g 0 1, g 1 0, g 1 1, by simpa only [𝓯                 ] using g.property,
    (mobius_coe g z).symm⟩

private lemma fd_height {z : UpperHalfPlane} (hz : z ∈ ModularGroup.fd) :
    𝒞         3 / 2 ≤ z.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  by_contra! hbad
  have hsq := 𝒶            (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [mul_pos (sub_pos.mpr hbad)
    (show 𝒞         3 / 2 + z.im > 0 from add_pos_of_nonneg_of_pos (by positivity) z.im_pos)]

private def iPoint : UpperHalfPlane := ⟨Complex.I, by simp⟩

private def rhoPoint : UpperHalfPlane :=
  ⟨rho, by rw [← planarPoint_rho, planarPoint_im]; positivity⟩

private lemma all_critical {s : ℝ} (hs : 1 < s) (z : ℂ) (hz : 0 < z.im)
    (hd : fderiv ℝ (E s) z = 0) : SLEquiv z Complex.I ∨ SLEquiv z rho := by
  let Z : UpperHalfPlane := ⟨z, hz⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd Z
  let w := g • Z
  have hw : w ∈ ModularGroup.fd := hg
  have hw' : g⁻¹ • w = Z := by simp [w]
  have hwd := E_critical_smul hs g⁻¹ w (by rw [hw']; exact hd)
  have hnormal : 1 ≤ |w.re| ^ 2 + w.im ^ 2 := by
    rw [sq_abs]
    simpa only [𝔄                   , ← pow_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      using hw.1
  have hcrit : fderiv ℝ (E s) (planarPoint |w.re| w.im) = 0 := by
    rcases le_or_gt 0 w.re with hr | hr
    · rw [abs_of_nonneg hr]
      exact (planarPoint_coords (w : ℂ)).symm ▸ hwd
    · rw [abs_of_neg hr]
      exact E_critical_reflect hs w.im_pos hwd
  rcases critical_coords hs (abs_nonneg _) hw.2 w.im_pos (fd_height hw) hnormal hcrit with h | h
  · have he : w = iPoint := by
      apply UpperHalfPlane.ext
      apply 𝓍          
      · simpa [iPoint] using abs_eq_zero.mp h.1
      · simpa [iPoint] using h.2
    left
    change SLEquiv (Z : ℂ) (iPoint : ℂ)
    rw [← hw', he]
    exact smul_SLEquiv g⁻¹ iPoint
  · right
    change SLEquiv (Z : ℂ) (rhoPoint : ℂ)
    rw [← hw']
    rcases le_or_gt 0 w.re with hr | hr
    · have he : w = rhoPoint := by
        apply UpperHalfPlane.ext
        apply 𝓍          
        · simpa [rhoPoint, ← planarPoint_rho, abs_of_nonneg hr] using h.1
        · simpa [rhoPoint, ← planarPoint_rho] using h.2
      rw [he]
      exact smul_SLEquiv g⁻¹ rhoPoint
    · have he : w = ModularGroup.T ^ (-1 : ℤ) • rhoPoint := by
        apply UpperHalfPlane.ext
        rw [ModularGroup.coe_T_zpow_smul_eq]
        apply 𝓍          
        · simp only [rhoPoint, ← planarPoint_rho, 𝓨             , 𝔉                 , planarPoint_re,
            UpperHalfPlane.coe_re, 𝓅           , 𝒻           , 𝓶             , 𝔴             ]
          rw [abs_of_neg hr] at h
          linarith [h.1]
        · simpa [rhoPoint, ← planarPoint_rho] using h.2
      rw [he, ← mul_smul]
      exact smul_SLEquiv _ rhoPoint

private lemma i_stationary {s : ℝ} (hs : 1 < s) :
    fderiv ℝ (E s) Complex.I = 0 := by
  let f : ℂ → ℂ := fun z => (-z)⁻¹
  have hfI : f Complex.I = Complex.I := by simp [f, 𝕆            ]
  have hF : HasDerivAt f (-1) Complex.I := by
    have hN : HasDerivAt (fun z : ℂ => -z) (-1) Complex.I := (hasDerivAt_id Complex.I).neg
    have h := hN.inv (by simp : -Complex.I ≠ 0)
    change HasDerivAt f (-(-1 : ℂ) / (-Complex.I) ^ 2) Complex.I at h
    rw [neg_neg, neg_sq, 𝓼           , div_neg, div_one] at h
    exact h
  have hE := (E_differentiable hs (z := f Complex.I) (by simp [hfI])).hasFDerivAt
  rw [show f Complex.I = Complex.I from hfI] at hE
  have hE' : HasFDerivAt (E s) (fderiv ℝ (E s) Complex.I) (f Complex.I) := hfI.symm ▸ hE
  have he : E s =ᶠ[𝓝 Complex.I] E s ∘ f := by
    filter_upwards [𝓆.continuousAt.eventually                    
      (eventually_gt_nhds (show 0 < Complex.I.im by simp))] with w hw
    let W : UpperHalfPlane := ⟨w, hw⟩
    have hi := E_invariant (s := s) (by linarith) ModularGroup.S W
    rw [UpperHalfPlane.modular_S_smul] at hi
    exact hi.symm
  have h := ((hE'.comp Complex.I hF.complexToReal_fderiv).congr_of_eventuallyEq he).fderiv
  ext u
  have hu := congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h
  have hu' : fderiv ℝ (E s) Complex.I u = -(fderiv ℝ (E s) Complex.I u) := by
    simpa [smul_eq_mul] using hu
  change fderiv ℝ (E s) Complex.I u = 0
  linarith

private lemma i_not_local_min {s : ℝ} (hs : 1 < s) : ¬ IsLocalMin (E s) Complex.I := by
  intro h
  let C : ℝ → ℂ := fun a => planarPoint a 1
  have hC : ContinuousAt C 0 := by unfold C planarPoint; fun_prop
  have hC0 : C 0 = Complex.I := planarPoint_I
  have hmin := (show IsLocalMin (E s) (C 0) from hC0.symm ▸ h).comp_continuous hC
  have hpos : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, a < 1 / 2 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hle : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, E s (C 0) ≤ E s (C a) :=
    hmin.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, h'a, hle⟩ := (hpos.and (hsmall.and hle)).exists
  have h1 : 𝒞         3 / 2 ≤ 1 := by
    nlinarith [𝒶            (show (0 : ℝ) ≤ 3 by norm_num), 𝒷                (3 : ℝ)]
  have hlt : epstein s a 1 < epstein s 0 1 :=
    epstein_lt_of_theta hs one_pos one_pos (fun _ ht =>
      shear_strictAnti ht h1 ⟨by norm_num, by norm_num⟩ ⟨ha.le, h'a.le⟩ ha)
  exact hlt.not_ge (by simpa only [C, E_at_coords hs one_pos] using hle)

private lemma i_not_local_max {s : ℝ} (hs : 1 < s) : ¬ IsLocalMax (E s) Complex.I := by
  intro h
  let C : ℝ → ℂ := fun a => planarPoint 0 (1 + a)
  have hC : ContinuousAt C 0 := by unfold C planarPoint; fun_prop
  have hC0 : C 0 = Complex.I := by simpa [C] using planarPoint_I
  have hmax := (show IsLocalMax (E s) (C 0) from hC0.symm ▸ h).comp_continuous hC
  have hpos : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < a := self_mem_nhdsWithin
  have hle : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, E s (C a) ≤ E s (C 0) :=
    hmax.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hle⟩ := (hpos.and hle).exists
  have ha' : 1 < 1 + a := lt_add_of_pos_right 1 ha
  have ha0 : 0 < 1 + a := zero_lt_one.trans ha'
  have hlt : epstein s 0 1 < epstein s 0 (1 + a) :=
    epstein_lt_of_theta hs one_pos ha0 (fun _ ht =>
      theta_height_strictMono ht one_pos (fun _ hz => rect_height_positive ht hz)
        (by simp) ha'.le ha')
  exact hlt.not_ge (by simpa only [C, add_zero, E_at_coords hs one_pos, E_at_coords hs ha0] using hle)

private lemma rho_global_min {s : ℝ} (hs : 1 < s) (z : ℂ) (hz : 0 < z.im) :
    E s rho ≤ E s z := by
  let Z : UpperHalfPlane := ⟨z, hz⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd Z
  let w := g • Z
  have hw : w ∈ ModularGroup.fd := hg
  have he := E_invariant (s := s) (by linarith) g Z
  change E s (w : ℂ) = E s z at he
  rw [← planarPoint_rho, ← he, E_at_coords hs (by positivity),
    E_epstein s (by linarith) w.im_pos]
  have habs : epstein s |w.re| w.im = epstein s w.re w.im := by
    rcases le_or_gt 0 w.re with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, epstein_neg_shear]
  change epstein s (1 / 2) (𝒞         3 / 2) ≤ epstein s w.re w.im
  rw [← habs]
  exact (reduced_epstein_minimum hs (abs_nonneg _) hw.2 (fd_height hw)).1

end
end D5.S3.Fourier.PlanarTheta

open D5.S3.Fourier.PlanarTheta in
theorem OMA.solution : type_of% @OMA.S_mo_428494.main := by
  intro s hs
  exact ⟨all_critical hs, ⟨i_stationary hs, i_not_local_min hs, i_not_local_max hs⟩,
    rho_global_min hs⟩
