import OMAStatements.S_mo_74884
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Contracting
namespace OMA.S_mo_74884
open MeasureTheory Metric Real
open Real (pi)
open Filter hiding pi
open Set hiding pi
open Finset (range sum_congr sum_le_sum mul_sum sum_mul mem_range_succ_iff
  sum_add_distrib sum_insert sum_eq_single mem_insert_self mem_insert_of_mem)
open ENNReal (ofReal ofReal_le_ofReal ofReal_mul ofReal_pow)
open EuclideanSpace (single proj)
open ContinuousLinearMap (smulRight opNorm_le_bound le_opNorm le_of_opNorm_le fst snd comp_apply)
open InnerProductSpace (toDual toDual_symm_apply)
open Submodule (span subset_span span_induction)
open Fin (sum_univ_three)
open intervalIntegral (integral_of_le integral_same integral_symm integral_congr integral_mono_on
  integral_eq_sub_of_hasDerivAt integral_add_adjacent_intervals continuous_primitive)
private abbrev qa := Vec3
private abbrev qb := (⊤ : ℕ∞)
private abbrev qc := sphere (0 : Vec3) 1
private abbrev qd := IsSmoothCompactConvexDomain
private abbrev qe := IsLocalDefiningFunction
private noncomputable abbrev qf := fun i : Fin 3 => proj (𝕜 := ℝ) i
private noncomputable abbrev qg := (toDual ℝ Vec3).symm
private abbrev qh := ContinuousLinearMap.id ℝ Vec3
private abbrev qi := @HasFDerivAt
private abbrev qj := @HasDerivAt
private abbrev qk := @IntervalIntegrable
private abbrev ql := @MeasurableSet
private noncomputable abbrev qm := @Measure.hausdorffMeasure
private abbrev qn := @OrthonormalBasis
private abbrev qo := @ContDiffOn
private abbrev qp := @ContDiffAt
private abbrev qq := @DifferentiableAt
private abbrev qr := @ContinuousOn
private abbrev qs := @ContinuousAt
private abbrev qt := @real_inner_self_eq_norm_sq
private abbrev qu := @mul_le_mul_of_nonneg_left
private abbrev qv := @mul_le_mul_of_nonneg_right
private abbrev qw := @continuousOn_const
private abbrev qx := @continuous_const
private abbrev qy := @real_inner_smul_left
private abbrev qz := @real_inner_smul_right
private abbrev qA := @real_inner_comm
private abbrev qB := @norm_eq_abs
private abbrev qC := @norm_of_nonneg
private abbrev qD := @norm_nonneg
private abbrev qE := @sq_nonneg
private abbrev qF := @inv_mul_cancel₀
private abbrev qG := @mul_inv_cancel₀
private abbrev qH := @inner_add_left
private abbrev qI := @inner_add_right
private abbrev qJ := @inner_sub_left
private abbrev qK := @inner_sub_right
private abbrev qL := @inner_smul_left
private abbrev qM := @inner_smul_right
private abbrev qN := @inner_neg_right
private abbrev qO := @mem_closedBall
private abbrev qP := @continuous_fst
private abbrev qQ := @continuous_snd
private abbrev qR := @continuous_sin
private abbrev qS := @continuous_id
private abbrev qT := @contDiff_const
private abbrev qU := @hasDerivAt_id
private abbrev qV := @hasDerivAt_id'
private abbrev qW := @hasDerivAt_pow
private abbrev qX := @hasDerivAt_sin
private abbrev qY := @hasDerivAt_cos
private abbrev qZ := @hasDerivAt_const
private abbrev q0 := @hasFDerivAt_id
private abbrev q1 := @sin_pos_of_pos_of_lt_pi
private abbrev q2 := @sin_nonneg_of_mem_Icc
private abbrev q3 := @sin_sq_add_cos_sq
private abbrev q4 := @integral_Ioc_eq_integral_Ioo
private abbrev q5 := @setLIntegral_congr_fun
private abbrev q6 := @integral_nonneg_of_ae
private abbrev q7 := @measurableSet_Ioo
private abbrev q8 := @measurable_const
private abbrev q9 := @eventually_of_mem
private abbrev qaa := @Eventually.of_forall
private abbrev qab := @self_mem_nhdsWithin
private abbrev qac := @nhdsWithin_le_nhds
private abbrev qad := @self_mem_ae_restrict
private abbrev qae := @continuousOn_finsetSum
private abbrev qaf := @integral_const_mul
private abbrev qag := @abs_real_inner_le_norm
private abbrev qah := @one_ne_zero
private abbrev qai := @mul_nonneg
private abbrev qaj := @mul_assoc
private abbrev qak := @mul_one
private abbrev qal := @mul_zero
private abbrev qam := @add_zero
private abbrev qan := @sub_zero
private abbrev qao := @one_smul
private abbrev qap := @zero_smul
private abbrev qaq := @smul_smul
private abbrev qar := @smul_eq_mul
private abbrev qas := @map_smul
private abbrev qat := @norm_smul
private abbrev qau := @norm_inv
private abbrev qav := @abs_of_pos
private abbrev qaw := @abs_of_nonneg
private abbrev qax := @abs_nonneg
private abbrev qay := @abs_mul
private abbrev qaz := @norm_add_le
private abbrev qaA := @dist_eq_norm
private abbrev qaB := @dist_zero_right
private abbrev qaC := @Real.dist_eq
private abbrev qaD := @Ioo_subset_Icc_self
private abbrev qaE := @min_le_left
private abbrev qaF := @min_le_right
private abbrev qaG := @lt_of_le_of_lt
private abbrev qaH := @lt_of_lt_of_le
private abbrev qaI := @lt_of_le_of_ne
private abbrev qaJ := @pow_le_pow_left₀
private abbrev qaK := @intervalIntegral.integral_add
private abbrev qaL := @intervalIntegral.integral_sub
private abbrev qaM := @intervalIntegral.integral_const_mul
private abbrev qaN := @intervalIntegral.integral_mul_const
private abbrev qaO := @intervalIntegral.integral_nonneg
private abbrev qaP := @integral_of_le
private abbrev qaQ := @integral_congr
private abbrev qaR := @integral_eq_sub_of_hasDerivAt
private abbrev qaS := @integral_add_adjacent_intervals
private abbrev qaT := @sum_congr
private abbrev qaU := @opNorm_le_bound
private abbrev qaV := @le_of_opNorm_le
private abbrev qaW := @toDual_symm_apply
private abbrev qaX := @ContinuousLinearMap.ext
private abbrev qaY := @DFunLike.congr_fun
private abbrev qaZ := @PiLp.continuous_apply
private abbrev qa0 := @RCLike.conj_to_real
private abbrev qa1 := @congr_arg
private abbrev qa2 := @interior_subset
private abbrev qa3 := @measure_mono
private abbrev qa4 := @ofReal_integral_eq_lintegral_ofReal
private abbrev qa5 := @mul_le_mul
private abbrev zl : Type:=EuclideanSpace ℝ (Fin 2)
private lemma zbY {ν : qa} (l : ‖ν‖ = 1) :
  ∃ b : qn (Fin 3) ℝ qa,b 2 = ν:=by
 have e : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => ν)):=by
  rw [orthonormal_iff_ite]; rintro ⟨i,w⟩ ⟨j,u⟩; have r : i = 2:=mem_singleton_iff.mp w
  have o : j = 2:=mem_singleton_iff.mp u; subst r; subst o; rw [if_pos rfl]
  change inner ℝ ν ν = 1; rw [qt,l,one_pow]
 have k : Module.finrank ℝ qa = Fintype.card (Fin 3):=finrank_euclideanSpace
 obtain ⟨b,A⟩:=e.exists_orthonormalBasis_extension_of_card_eq k; exact ⟨b,A 2 (mem_singleton 2)⟩
private lemma zbF (x : qa) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2:=by
 rw [EuclideanSpace.norm_sq_eq]; simp [sum_univ_three,norm_eq_abs,sq_abs,add_assoc]
private noncomputable def zbZ : qa ≃ᵐ ℝ × (ℝ × ℝ) :=
 (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3))).trans
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))
private lemma zdX (x : qa) : zbZ x = (x 2,(x 0,x 1)):=by rfl
private lemma zcA : MeasurePreserving zbZ volume volume:=by
 have j : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
 have i : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3))
   volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
 have e : MeasurePreserving
   ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α:=ℝ)))
   volume volume :=
  (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
 exact (j.trans i).trans e
private noncomputable def zay (s c : ℝ) (p : ℝ × ℝ) : ℝ :=
 if p.1^2 + p.2^2 ≤ s^2 then (sqrt (p.1^2 + p.2^2 + c^2))⁻¹ else 0
private noncomputable def z2 (R a : ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
 if q.1^2 + q.2.1^2 + q.2.2^2 ≤ R^2 then
  (sqrt (q.2.1^2 + q.2.2^2 + (q.1 - a)^2))⁻¹
 else 0
private lemma zdY (R a : ℝ) (q : ℝ × (ℝ × ℝ)) : 0 ≤ z2 R a q:=by
 unfold z2; split_ifs
 · exact inv_nonneg.mpr (sqrt_nonneg _)
 · exact le_rfl
private lemma zdZ (R a : ℝ) : Measurable (z2 R a):=by
 unfold z2
 refine Measurable.ite ?_ ?_ q8
 · exact measurableSet_le (((measurable_fst.pow_const 2).add (measurable_snd.fst.pow_const 2)).add
     (measurable_snd.snd.pow_const 2))
    q8
 · exact ((((measurable_snd.fst.pow_const 2).add (measurable_snd.snd.pow_const 2)).add
    ((measurable_fst.sub_const a).pow_const 2)).sqrt).inv
private lemma zcB (w : ℝ × ℝ) :
  (polarCoord.symm w).1^2 + (polarCoord.symm w).2^2 = w.1^2:=by
 have e : cos w.2^2 + sin w.2^2 = 1:=cos_sq_add_sin_sq w.2
 calc
  (polarCoord.symm w).1^2 + (polarCoord.symm w).2^2
    = (w.1 * cos w.2)^2 + (w.1 * sin w.2)^2:=rfl
  _ = w.1^2 * (cos w.2^2 + sin w.2^2):=by ring
  _ = w.1^2:=by rw [e,qak]
private lemma zd0 {s : ℝ} (G : 0 ≤ s) (c : ℝ) :
  (∫⁻ p : ℝ × ℝ,ofReal (zay s c p)) ≤ ofReal (2 * pi * s):=by
 rw [← lintegral_comp_polarCoord_symm]
 have i : ∀ w ∈ polarCoord.target, ofReal w.1 • ofReal (zay s c (polarCoord.symm w)) ≤
    (Ioc 0 s ×ˢ Ioo (-pi) pi).indicator 1 w:=by
  intro w D; have e : 0 < w.1:=D.1; have A : w.2 ∈ Ioo (-pi) pi:=D.2
  simp only [smul_eq_mul,← ofReal_mul e.le,zay,zcB]
  by_cases r : w.1^2 ≤ s^2
  · have u : w.1 ≤ s:=by nlinarith
    have o : w ∈ Ioc 0 s ×ˢ Ioo (-pi) pi:=⟨⟨e,u⟩,A⟩; rw [if_pos r,indicator_of_mem o,Pi.one_apply]
    have j : w.1 ≤ sqrt (w.1^2 + c^2):=by
     conv_lhs => rw [← sqrt_sq e.le]
     exact sqrt_le_sqrt (by linarith [qE c])
    have k : 0 < sqrt (w.1^2 + c^2):=qaH e j
    have l : w.1 * (sqrt (w.1^2 + c^2))⁻¹ ≤ 1:=by
     rw [← div_eq_mul_inv,div_le_one k]; exact j
    exact ENNReal.ofReal_le_one.mpr l
  · rw [if_neg r,qal,ENNReal.ofReal_zero]; exact zero_le
 have H : (∫⁻ w in polarCoord.target, ofReal w.1 • ofReal (zay s c (polarCoord.symm w))) ≤
   ∫⁻ w,(Ioc 0 s ×ˢ Ioo (-pi) pi).indicator 1 w:=by
  calc
   (∫⁻ w in polarCoord.target,
     ofReal w.1 • ofReal (zay s c (polarCoord.symm w)))
     ≤ ∫⁻ w in polarCoord.target,(Ioc 0 s ×ˢ Ioo (-pi) pi).indicator 1 w :=
    setLIntegral_mono' polarCoord.open_target.measurableSet i
   _ ≤ ∫⁻ w,(Ioc 0 s ×ˢ Ioo (-pi) pi).indicator 1 w:=setLIntegral_le_lintegral _ _
 refine H.trans ?_
 have B : ql (Ioc 0 s ×ˢ Ioo (-pi) pi) := measurableSet_Ioc.prod q7
 rw [lintegral_indicator_one B,Measure.volume_eq_prod,
  Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioo,qan,
  sub_neg_eq_add,← two_mul,← ofReal_mul G,mul_comm s (2 * pi)]
private lemma zcC {R a z : ℝ} (j : z^2 ≤ R^2) (p : ℝ × ℝ) :
  z2 R a (z,p) = zay (sqrt (R^2 - z^2)) (z - a) p:=by
 simp only [z2,zay,sq_sqrt (sub_nonneg.mpr j)]
 have e : z^2 + p.1^2 + p.2^2 ≤ R^2 ↔ p.1^2 + p.2^2 ≤ R^2 - z^2 :=
  ⟨fun h => by linarith,fun h => by linarith⟩
 by_cases i : z^2 + p.1^2 + p.2^2 ≤ R^2
 · rw [if_pos i,if_pos (e.mp i)]
 · rw [if_neg i,if_neg (fun h => i (e.mpr h))]
private lemma zcD {R : ℝ} (o : 0 < R) (a : ℝ) :
  Integrable (z2 R a) volume:=by
 have l : Measurable (z2 R a):=zdZ R a
 refine ⟨l.aestronglyMeasurable,?_⟩
 rw [hasFiniteIntegral_iff_ofReal (qaa (zdY R a)), Measure.volume_eq_prod,
  lintegral_prod _ l.ennreal_ofReal.aemeasurable]
 have e : ∀ z : ℝ,(∫⁻ p : ℝ × ℝ,ofReal (z2 R a (z,p))) ≤
    (Icc (-R) R).indicator (fun _ => ofReal (2 * pi * R)) z:=fun z => by
  by_cases j : z ∈ Icc (-R) R
  · have i : z^2 ≤ R^2:=by nlinarith [j.1,j.2]
    have k : sqrt (R^2 - z^2) ≤ R:=by
     conv_rhs => rw [← sqrt_sq o.le]
     exact sqrt_le_sqrt (by linarith [qE z])
    rw [indicator_of_mem j]; simp_rw [zcC i]
    exact (zd0 (sqrt_nonneg _) (z - a)).trans (ofReal_le_ofReal (qu k (by positivity)))
  · have i : R^2 < z^2:=by
     rcases not_and_or.mp j with h1 | h2
     · nlinarith [not_le.mp h1]
     · nlinarith [not_le.mp h2]
    have r : ∀ p : ℝ × ℝ,ofReal (z2 R a (z,p)) = 0:=fun p => by
     simp [z2,show ¬ (z^2 + p.1^2 + p.2^2 ≤ R^2) by
      linarith [sq_nonneg p.1,sq_nonneg p.2]]
    simp [indicator_of_notMem j,r]
 refine qaG (lintegral_mono e) ?_
 rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc]
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
private lemma zd1 {s c : ℝ} (J : 0 < s) (M : c ≠ 0) :
  (∫ p : ℝ × ℝ,zay s c p) = 2 * pi * (sqrt (s^2 + c^2) - |c|):=by
 rw [← integral_comp_polarCoord_symm]
 let f1 : ℝ → ℝ:=(Ioc 0 s).indicator (fun e => e / sqrt (e^2 + c^2))
 let f2 : ℝ → ℝ:=(Ioo (-pi) pi).indicator (fun _ => (1 : ℝ))
 have i : (∫ w in polarCoord.target,w.1 • zay s c (polarCoord.symm w)) =
    ∫ w : ℝ × ℝ,f1 w.1 * f2 w.2:=by
  rw [← integral_indicator polarCoord.open_target.measurableSet]
  refine integral_congr_ae (qaa fun w => ?_)
  by_cases G : w ∈ polarCoord.target
  · have k : 0 < w.1:=G.1; have r : w.2 ∈ Ioo (-pi) pi:=G.2; rw [indicator_of_mem G]
    simp only [f1,f2,indicator_of_mem r,mul_one,smul_eq_mul,zay,zcB]
    by_cases D : w.1 ≤ s
    · have I : w.1^2 ≤ s^2:=by nlinarith
      have H : w.1 ∈ Ioc 0 s:=⟨k,D⟩; rw [if_pos I,indicator_of_mem H,div_eq_mul_inv]
    · have j : ¬ (w.1^2 ≤ s^2):=by nlinarith
      rw [if_neg j,indicator_of_notMem (fun h => D h.2),qal]
  · rw [indicator_of_notMem G]; simp only [f1,f2]
    by_cases k : 0 < w.1
    · have r : w.2 ∉ Ioo (-pi) pi:=fun h => G ⟨k,h⟩; rw [indicator_of_notMem r,qal]
    · have j : w.1 ∉ Ioc 0 s:=fun h => k h.1; rw [indicator_of_notMem j,zero_mul]
 rw [i,Measure.volume_eq_prod,integral_prod_mul]
 have u : ∫ θ : ℝ,f2 θ = 2 * pi:=by
  simp only [f2,integral_indicator measurableSet_Ioo,
   setIntegral_const,smul_eq_mul,mul_one,Measure.real,
   Real.volume_Ioo,sub_neg_eq_add]
  rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring
 have l : ∀ e : ℝ,
   qj (fun t => sqrt (t^2 + c^2)) (e / sqrt (e^2 + c^2)) e:=by
  intro e
  have o : 0 < e^2 + c^2:=by positivity
  have K : qj (fun t : ℝ => t^2 + c^2) (2 * e) e:=by
   simpa using ((qW 2 e).add_const (c^2))
  convert K.sqrt o.ne' using 1; field_simp [Real.sqrt_ne_zero'.mpr o]
 have B : Continuous (fun e : ℝ => e / sqrt (e^2 + c^2)):=by
  refine continuous_id.div ?_ (fun e => (sqrt_pos.mpr (by positivity)).ne')
  exact ((continuous_pow 2).add qx).sqrt
 have A : ∫ e : ℝ,f1 e = sqrt (s^2 + c^2) - |c|:=by
  simp only [f1,integral_indicator measurableSet_Ioc,← integral_of_le J.le]
  rw [qaR (fun e _ => l e) (B.intervalIntegrable 0 s)]; simp [sqrt_sq_eq_abs]
 rw [A,u,mul_comm]
private lemma zcE (w : qa) :
  ∃ Q : qa ≃ₗᵢ[ℝ] qa,Q w = ‖w‖ • single (2 : Fin 3) 1:=by
 by_cases j : w = 0
 · refine ⟨LinearIsometryEquiv.refl ℝ qa,?_⟩
   simp [j]
 · have k : 0 < ‖w‖:=norm_pos_iff.mpr j
   have i : ‖‖w‖⁻¹ • w‖ = 1:=by rw [qat,qau,norm_norm,qF k.ne']
   obtain ⟨b,l⟩:=zbY i
   refine ⟨b.repr,?_⟩
   have e : w = ‖w‖ • b 2:=by rw [l,qaq,qG k.ne',qao]
   conv_lhs => rw [e]; rw [qas,OrthonormalBasis.repr_self]
private lemma zcF {R : ℝ} (l : 0 < R) (a : ℝ) (x : qa) : (closedBall (0 : qa) R).indicator
   (fun z : qa => ‖z - a • single (2 : Fin 3) 1‖⁻¹) x =
   z2 R a (zbZ x):=by
 have e : x ∈ closedBall (0 : qa) R ↔ x 2^2 + x 0^2 + x 1^2 ≤ R^2:=by
  rw [qO,qaB]; have k:=zbF x
  constructor <;> intro h <;> nlinarith [qD x]
 have i : ‖x - a • single (2 : Fin 3) 1‖ =
   sqrt (x 0^2 + x 1^2 + (x 2 - a)^2):=by
  rw [← sqrt_sq (qD _),zbF]; congr 1; simp
 simp only [z2,zdX]
 by_cases j : x ∈ closedBall (0 : qa) R
 · rw [indicator_of_mem j,if_pos (e.mp j),i]
 · rw [indicator_of_notMem j,if_neg (fun h => j (e.mpr h))]
private lemma zcG {x₀ y : qa} {R : ℝ} (r : 0 < R) :
  electricPotential (closedBall x₀ R) y = ∫ q : ℝ × (ℝ × ℝ),z2 R ‖y - x₀‖ q:=by
 unfold electricPotential; have i : ql (closedBall (0 : qa) R):=isClosed_closedBall.measurableSet
 have e : (∫ x in closedBall x₀ R,‖x - y‖⁻¹) =
   ∫ x in closedBall (0 : qa) R,‖x - (y - x₀)‖⁻¹:=by
  have o:=measurePreserving_add_right volume x₀
  rw [← integral_indicator isClosed_closedBall.measurableSet,
   ← o.integral_comp (MeasurableEquiv.addRight x₀).measurableEmbedding,
   ← integral_indicator i]
  refine integral_congr_ae (qaa fun x => ?_)
  have k : x + x₀ - y = x - (y - x₀):=by abel
  simp only [indicator,mem_closedBall,dist_eq_norm, add_sub_cancel_right,sub_zero,k]
 obtain ⟨Q,u⟩:=zcE (y - x₀)
 have l : (∫ x in closedBall (0 : qa) R,‖x - (y - x₀)‖⁻¹) = ∫ x in closedBall (0 : qa) R,
    ‖x - ‖y - x₀‖ • single (2 : Fin 3) 1‖⁻¹:=by
  rw [← integral_indicator i,
   ← Q.symm.measurePreserving.integral_comp Q.symm.toHomeomorph.measurableEmbedding,
   ← integral_indicator i]
  refine integral_congr_ae (qaa fun x => ?_)
  have j : ‖Q.symm x - (y - x₀)‖ = ‖x - ‖y - x₀‖ • single (2 : Fin 3) 1‖:=by
   rw [← Q.norm_map (Q.symm x - (y - x₀)),map_sub,Q.apply_symm_apply,u]
  simp only [indicator,mem_closedBall,dist_zero_right, Q.symm.norm_map,j]
 rw [e,l,← integral_indicator i,← zcA.integral_comp']
 exact integral_congr_ae (qaa (zcF r ‖y - x₀‖))
private lemma zbG (x₀ y : qa) {R : ℝ} (j : 0 < R) :
  IntegrableOn (fun x : qa => ‖x - y‖⁻¹) (closedBall x₀ R) volume:=by
 rw [← integrable_indicator_iff isClosed_closedBall.measurableSet]; obtain ⟨Q,k⟩:=zcE (y - x₀)
 have o : Integrable ((closedBall (0 : qa) R).indicator
    (fun x : qa => ‖x - ‖y - x₀‖ • single (2 : Fin 3) 1‖⁻¹))
   volume :=
  (zcA.integrable_comp_of_integrable (zcD j ‖y - x₀‖)).congr (qaa fun x => (zcF j ‖y - x₀‖ x).symm)
 have l : Integrable ((closedBall (0 : qa) R).indicator (fun x : qa => ‖x - (y - x₀)‖⁻¹))
   volume:=by
  refine (Q.measurePreserving.integrable_comp_of_integrable o).congr (qaa fun x => ?_)
  have e : ‖Q x - ‖y - x₀‖ • single (2 : Fin 3) 1‖ = ‖x - (y - x₀)‖:=by
   rw [← k,← map_sub,Q.norm_map]
  simp only [Function.comp_apply,indicator,mem_closedBall,dist_zero_right,Q.norm_map,e]
 refine ((measurePreserving_sub_right volume
  x₀).integrable_comp_of_integrable l).congr (qaa fun x => ?_)
 have i : x - x₀ - (y - x₀) = x - y:=by abel
 simp only [Function.comp_apply,indicator,mem_closedBall,dist_eq_norm,sub_zero,i]
private lemma zbo {i : Set qa} (j : IsCompact i) (y : qa) :
  IntegrableOn (fun x : qa => ‖x - y‖⁻¹) i volume:=by
 obtain ⟨R,l⟩:=j.isBounded.subset_closedBall (0 : qa)
 have k : 0 < max R 1:=qaH zero_lt_one (le_max_right R 1)
 have e : i ⊆ closedBall (0 : qa) (max R 1) :=
  l.trans (closedBall_subset_closedBall (le_max_left R 1))
 exact (zbG 0 y k).mono_set e
private lemma zcH {R : ℝ} (O : 0 < R) (a : ℝ) : (∫ q : ℝ × (ℝ × ℝ),z2 R a q) = 2 * pi *
    ((∫ z in (-R)..R,sqrt (R^2 + a^2 - 2 * a * z)) - (∫ z in (-R)..R,|z - a|)):=by
 rw [Measure.volume_eq_prod,integral_prod _ (zcD O a)]
 let g : ℝ → ℝ:=(Ioc (-R) R).indicator (fun z => 2 * pi * (sqrt (R^2 + a^2 - 2 * a * z) - |z - a|))
 have J : (fun z : ℝ => ∫ p : ℝ × ℝ,z2 R a (z,p)) =ᵐ[volume] g:=by
  have B : ({-R,R,a} : Set ℝ).Finite:=by simp
  have o : volume ({-R,R,a} : Set ℝ) = 0:=B.measure_zero _; rw [EventuallyEq,ae_iff]
  refine measure_mono_null (fun z M => ?_) o
  by_contra k; apply M; simp only [mem_insert_iff,mem_singleton_iff,not_or] at k
  rcases k with ⟨u,w,G⟩
  by_cases e : z ∈ Ioo (-R) R
  · have A : z ∈ Ioc (-R) R:=⟨e.1,e.2.le⟩
    have j : z^2 < R^2:=by nlinarith [e.1,e.2]
    have N : 0 < sqrt (R^2 - z^2):=sqrt_pos.mpr (sub_pos.mpr j)
    have heq : (fun p : ℝ × ℝ => z2 R a (z,p)) =
      zay (sqrt (R^2 - z^2)) (z - a) :=
     funext (zcC j.le)
    have D : sqrt (R^2 - z^2)^2 + (z - a)^2 = R^2 + a^2 - 2 * a * z:=by
     rw [sq_sqrt (sub_pos.mpr j).le]; ring
    simp only [g,indicator_of_mem A,heq,zd1 N (sub_ne_zero.mpr G),D]
  · have i : z ∉ Ioc (-R) R:=fun K => e ⟨K.1,qaI K.2 w⟩
    have j : R^2 < z^2:=by
     rcases not_and_or.mp e with h1 | h2
     · have : z < -R:=qaI (not_lt.mp h1) u; nlinarith
     · have : R < z:=qaI (not_lt.mp h2) (Ne.symm w); nlinarith
    have l : (fun p : ℝ × ℝ => z2 R a (z,p)) = 0:=by
     ext p
     have r : ¬ (z^2 + p.1^2 + p.2^2 ≤ R^2):=by
      linarith [qE p.1,qE p.2]
     simp [z2,r]
    simp [g,indicator_of_notMem i,l]
 rw [integral_congr_ae J]
 simp only [g,integral_indicator measurableSet_Ioc, ← integral_of_le (by linarith : -R ≤ R)]
 rw [qaM]
 have I : Continuous (fun z : ℝ => sqrt (R^2 + a^2 - 2 * a * z)) :=
  (continuous_const.sub (continuous_const.mul qS)).sqrt
 have H : Continuous (fun z : ℝ => |z - a|):=(continuous_id.sub qx).abs
 rw [qaL (I.intervalIntegrable (-R) R) (H.intervalIntegrable (-R) R)]
private lemma zcI {R a : ℝ} (N : 0 < R) (H : 0 < a) :
  (∫ z in (-R)..R,sqrt (R^2 + a^2 - 2 * a * z)) =
   ((R + a)^3 - |R - a| ^ 3) / (3 * a):=by
 let F : ℝ → ℝ:=fun z => -((R^2 + a^2 - 2 * a * z)^((3 : ℝ) / 2)) / (3 * a)
 have w : ∀ z ∈ Icc (-R) R,0 ≤ R^2 + a^2 - 2 * a * z:=by
  intro z D
  have J : R^2 + a^2 - 2 * a * R = (R - a)^2:=by ring
  have I : a * z ≤ a * R:=qu D.2 H.le; nlinarith [qE (R - a)]
 have j : qr F (uIcc (-R) R):=by
  rw [uIcc_of_le (by linarith)]
  have l : qr (fun z : ℝ => R^2 + a^2 - 2 * a * z) (Icc (-R) R) :=
   (continuous_const.sub (continuous_const.mul qS)).continuousOn
  have k : qr
    (fun z : ℝ => (R^2 + a^2 - 2 * a * z)^((3 : ℝ) / 2)) (Icc (-R) R) :=
   l.rpow_const (fun _ _ => Or.inr (by norm_num))
  exact k.neg.div_const (3 * a)
 have e : ∀ z ∈ Ioo (min (-R) R) (max (-R) R),
   qj F (sqrt (R^2 + a^2 - 2 * a * z)) z:=by
  intro z D; rw [min_eq_left (by linarith),max_eq_right (by linarith)] at D
  have r : 0 < R^2 + a^2 - 2 * a * z:=by
   have : a * z < a * R:=mul_lt_mul_of_pos_left D.2 H; have : 0 ≤ (R - a)^2:=qE (R - a); linarith
  have A : qj (fun t : ℝ => R^2 + a^2 - 2 * a * t) (-(2 * a)) z:=by
   simpa using ((qU z).const_mul (2 * a)).const_sub (R^2 + a^2)
  have M : qj F (-((-(2 * a)) * ((3 : ℝ) / 2) *
     (R^2 + a^2 - 2 * a * z)^((3 : ℝ) / 2 - 1)) / (3 * a)) z :=
   (A.rpow_const (p:=(3 : ℝ) / 2) (Or.inl r.ne')).neg.div_const (3 * a)
  have o : -((-(2 * a)) * ((3 : ℝ) / 2) * (R^2 + a^2 - 2 * a * z)^((3 : ℝ) / 2 - 1)) / (3 * a) =
    sqrt (R^2 + a^2 - 2 * a * z):=by
   rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num,Real.sqrt_eq_rpow]; have G : a ≠ 0:=H.ne'
   field_simp [G]
  rwa [o] at M
 have B : qk
   (fun z : ℝ => sqrt (R^2 + a^2 - 2 * a * z)) volume (-R) R :=
  ((continuous_const.sub (continuous_const.mul qS)).sqrt).intervalIntegrable (-R) R
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
  (by rwa [uIcc_of_le (by linarith)] at j)
  (by simpa [min_eq_left (by linarith : -R ≤ R),max_eq_right (by linarith : -R ≤ R)]
      using e) B]
 have i : ∀ u : ℝ,0 ≤ u → (u^2)^((3 : ℝ) / 2) = u^3:=by
  intro u K; rw [← Real.rpow_natCast u 2,← Real.rpow_mul K]; norm_num
 have J : (R^2 + a^2 - 2 * a * R)^((3 : ℝ) / 2) = |R - a| ^ 3:=by
  have : R^2 + a^2 - 2 * a * R = |R - a| ^ 2:=by rw [sq_abs]; ring
  rw [this,i |R - a| (qax _)]
 have I : (R^2 + a^2 - 2 * a * (-R))^((3 : ℝ) / 2) = (R + a)^3:=by
  have : R^2 + a^2 - 2 * a * (-R) = (R + a)^2:=by ring
  rw [this,i (R + a) (by linarith)]
 simp only [F,J,I]; ring
private lemma zb0 (a c d : ℝ) :
  (∫ z in c..d,(a - z)) = (a * d - d^2 / 2) - (a * c - c^2 / 2):=by
 have e : ∀ z : ℝ,qj (fun t : ℝ => a * t - t^2 / 2) (a - z) z:=fun z => by
  have j : qj (fun t : ℝ => a * t) (a * 1) z:=(qU z).const_mul a
  have i : qj (fun t : ℝ => t^2 / 2) ((2 : ℝ) * z^(2 - 1) / 2) z := (qW 2 z).div_const 2
  exact (j.sub i).congr_deriv (by ring)
 exact qaR (fun z _ => e z) ((continuous_const.sub qS).intervalIntegrable c d)
private lemma zb1 {x₀ y : qa} {R : ℝ} (o : 0 < R) (w : ‖y - x₀‖ ≤ R) :
  electricPotential (closedBall x₀ R) y =
   2 * pi * R^2 - (2 * pi / 3) * ‖y - x₀‖^2:=by
 rw [zcG o,zcH o]; set a : ℝ:=‖y - x₀‖; have u : 0 ≤ a:=qD _
 have e : (∫ z in (-R)..R,|z - a|) = R^2 + a^2:=by
  have i : Continuous (fun z : ℝ => |z - a|):=(continuous_id.sub qx).abs
  rw [← qaS
   (i.intervalIntegrable (μ:=volume) (-R) a)
   (i.intervalIntegrable (μ:=volume) a R)]
  have k : (∫ z in (-R)..a,|z - a|) = ∫ z in (-R)..a,(a - z) := qaQ fun z l => by
    rw [uIcc_of_le (by linarith)] at l; rw [abs_of_nonpos (sub_nonpos.mpr l.2)]; ring
  have j : (∫ z in a..R,|z - a|) = ∫ z in a..R,-(a - z) := qaQ fun z l => by
    rw [uIcc_of_le w] at l; rw [qaw (sub_nonneg.mpr l.1)]; ring
  rw [k,j,intervalIntegral.integral_neg,zb0,zb0]; ring
 rw [e]; rcases eq_or_lt_of_le u with ha0' | hapos
 · rw [← ha0']; simp [sqrt_sq o.le]; ring
 · rw [zcI o hapos,qaw (sub_nonneg.mpr w)]; have r : a ≠ 0:=hapos.ne'; field_simp [r]; ring
private lemma zd2 {x₀ y : qa} {R : ℝ} (j : 0 < R) (k : R ≤ ‖y - x₀‖) :
  electricPotential (closedBall x₀ R) y = (4 * pi / 3) * R^3 / ‖y - x₀‖:=by
 rw [zcG j,zcH j]; set a : ℝ:=‖y - x₀‖; have e : 0 < a:=qaH j k
 rw [zcI j e,abs_of_nonpos (sub_nonpos.mpr k)]
 have i : (∫ z in (-R)..R,|z - a|) = ∫ z in (-R)..R,(a - z) := qaQ fun z o => by
   rw [uIcc_of_le (by linarith)] at o; rw [abs_of_nonpos (sub_nonpos.mpr (o.2.trans k))]; ring
 rw [i,zb0]; have l : a ≠ 0:=e.ne'; field_simp [l]; ring
private lemma zbH {A B : Set qa} {y : qa}
  (i : IntegrableOn (fun x : qa => ‖x - y‖⁻¹) B volume) (e : A ⊆ B) :
  electricPotential A y ≤ electricPotential B y :=
 setIntegral_mono_set i (qaa fun _ => inv_nonneg.mpr (qD _)) (qaa e)
private lemma zcJ {A : Set qa} (y : qa) {r : ℝ} (i : 0 < r) (e : A ⊆ closedBall y r) :
  (∫ x in A,‖x - y‖⁻¹) ≤ 2 * pi * r^2:=by
 have k:=zbH (zbG y y i) e; have j:=zb1 (x₀:=y) (y:=y) i (by simp [i.le])
 unfold electricPotential at k j
 simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
  mul_zero,sub_zero] at j
 linarith
private lemma zd3 {w : Set qa} (o : IsCompact w) :
  Continuous (electricPotential w):=by
 rw [Metric.continuous_iff]; intro e k aa; have O : ql w:=o.isClosed.measurableSet
 have j : volume w < ⊤:=o.measure_lt_top; set V : ℝ:=volume.real w
 have hV : 0 ≤ V:=measureReal_nonneg; have a6 : 0 < pi:=pi_pos
 set i : ℝ:=min 1 (sqrt (k / (20 * pi)))
 have H : 0 < i:=lt_min zero_lt_one (sqrt_pos.mpr (by positivity))
 have W : 10 * pi * i^2 ≤ k / 2:=by
  have a4 : i^2 ≤ k / (20 * pi) := (sq_le_sq' (by linarith [sqrt_nonneg (k / (20 * pi))])
    (qaF 1 _)).trans_eq (sq_sqrt (by positivity))
  calc
   10 * pi * i^2 ≤ 10 * pi * (k / (20 * pi)) :=
     qu a4 (by positivity)
   _ = k / 2:=by field_simp [a6.ne']; ring
 refine ⟨min (i / 2) (k * i^2 / (8 * (V + 1))), lt_min (half_pos H) (by positivity),fun y hy => ?_⟩
 rw [qaC]; rw [qaA] at hy; have a9 : ‖y - e‖ < i / 2:=qaH hy (qaE _ _)
 let A : Set qa:=w ∩ closedBall e i; let B : Set qa:=w \ closedBall e i
 have S : ql B:=O.diff isClosed_closedBall.measurableSet
 have J : Disjoint A B:=disjoint_sdiff_self_right.mono_left inter_subset_right
 have D : A ∪ B = w:=inter_union_sdiff w (closedBall e i)
 have l : ∀ z : qa,
   electricPotential w z = (∫ x in A,‖x - z‖⁻¹) + (∫ x in B,‖x - z‖⁻¹):=fun z => by
  have G:=zbo o z; unfold electricPotential
  rw [← D,setIntegral_union J S (G.mono_set inter_subset_left) (G.mono_set sdiff_subset)]
 have T : 0 ≤ ∫ x in A,‖x - e‖⁻¹ := integral_nonneg fun _ => inv_nonneg.mpr (qD _)
 have Y : 0 ≤ ∫ x in A,‖x - y‖⁻¹:=integral_nonneg fun _ => inv_nonneg.mpr (qD _)
 have U : (∫ x in A,‖x - e‖⁻¹) ≤ 2 * pi * i^2 := zcJ e H inter_subset_right
 have I : A ⊆ closedBall y (2 * i):=fun x hx => by
  rw [qO,qaA]
  have a2 : ‖x - e‖ ≤ i:=by simpa [mem_closedBall,dist_eq_norm] using hx.2
  have P : ‖x - y‖ ≤ ‖x - e‖ + ‖y - e‖:=by
   simpa only [show (x - e) - (y - e) = x - y by abel] using norm_sub_le (x - e) (y - e)
  linarith
 have Z : (∫ x in A,‖x - y‖⁻¹) ≤ 8 * pi * i^2:=by
  have h:=zcJ y (by linarith : 0 < 2 * i) I; nlinarith
 have a0 : |(∫ x in A,‖x - y‖⁻¹) - (∫ x in A,‖x - e‖⁻¹)| ≤ k / 2 :=
  abs_le.mpr ⟨by linarith,by linarith⟩
 have r : IntegrableOn (fun x : qa => ‖x - y‖⁻¹) B volume := (zbo o y).mono_set sdiff_subset
 have u : IntegrableOn (fun x : qa => ‖x - e‖⁻¹) B volume := (zbo o e).mono_set sdiff_subset
 have a5 : ∀ x ∈ B,‖‖x - y‖⁻¹ - ‖x - e‖⁻¹‖ ≤ 2 * ‖y - e‖ / i^2:=fun x hx => by
  have a2 : i < ‖x - e‖:=by simpa [mem_closedBall,dist_eq_norm] using hx.2
  have P : ‖x - e‖ ≤ ‖x - y‖ + ‖y - e‖:=by
   simpa only [show (x - y) + (y - e) = x - e by abel] using qaz (x - y) (y - e)
  have ab : i / 2 < ‖x - y‖:=by linarith
  rw [qB,inv_sub_inv (by linarith) (by linarith),abs_div,qay,
   qav (by linarith : 0 < ‖x - y‖),qav (by linarith : 0 < ‖x - e‖)]
  have Q : |‖x - e‖ - ‖x - y‖| ≤ ‖y - e‖:=by
   simpa only [show (x - e) - (x - y) = y - e by abel] using abs_norm_sub_norm_le (x - e) (x - y)
  exact (div_le_div₀ (qD _) Q (by positivity)
   (by nlinarith : i^2 / 2 ≤ ‖x - y‖ * ‖x - e‖)).trans_eq (by ring)
 have M : volume B < ⊤:=qaG (qa3 sdiff_subset) j
 have K : (∫ x in B,‖‖x - y‖⁻¹ - ‖x - e‖⁻¹‖) ≤ (2 * ‖y - e‖ / i^2) * V:=by
  calc
   (∫ x in B,‖‖x - y‖⁻¹ - ‖x - e‖⁻¹‖) ≤ ∫ _ in B,(2 * ‖y - e‖ / i^2) :=
     setIntegral_mono_on (r.sub u).norm (integrableOn_const M.ne) S a5
   _ = volume.real B * (2 * ‖y - e‖ / i^2):=by rw [setIntegral_const,qar]
   _ ≤ V * (2 * ‖y - e‖ / i^2):=qv
     (measureReal_mono sdiff_subset j.ne) (by positivity)
   _ = (2 * ‖y - e‖ / i^2) * V:=mul_comm _ _
 have N : ‖y - e‖ < k * i^2 / (8 * (V + 1)):=qaH hy (qaF _ _)
 have a7 : (2 * ‖y - e‖ / i^2) * V < k / 2:=by
  have a8 : (V + 1 : ℝ) ≠ 0:=by linarith
  have h1 : (2 * ‖y - e‖ / i^2) * (V + 1) < k / 4:=by
   calc
    (2 * ‖y - e‖ / i^2) * (V + 1) = ‖y - e‖ * (2 / i^2 * (V + 1)):=by ring
    _ < (k * i^2 / (8 * (V + 1))) * (2 / i^2 * (V + 1)) :=
      mul_lt_mul_of_pos_right N (by positivity)
    _ = k / 4:=by field_simp [H.ne',a8]; ring
  have h2 : (2 * ‖y - e‖ / i^2) * V ≤ (2 * ‖y - e‖ / i^2) * (V + 1) :=
   qu (by linarith) (by positivity)
  linarith
 have X : |(∫ x in B,‖x - y‖⁻¹) - (∫ x in B,‖x - e‖⁻¹)| < k / 2:=by
  rw [← integral_sub r u,← qB]; exact (norm_integral_le_integral_norm _).trans_lt (K.trans_lt a7)
 rw [l y,l e,show ((∫ x in A,‖x - y‖⁻¹) + (∫ x in B,‖x - y‖⁻¹)) -
   ((∫ x in A,‖x - e‖⁻¹) + (∫ x in B,‖x - e‖⁻¹)) =
   ((∫ x in A,‖x - y‖⁻¹) - (∫ x in A,‖x - e‖⁻¹)) +
   ((∫ x in B,‖x - y‖⁻¹) - (∫ x in B,‖x - e‖⁻¹)) by ring]
 exact (abs_add_le _ _).trans_lt (by linarith)
private lemma zcK {j : Set qa} (u : IsCompact j) (e : volume j = 1) (y : qa) :
  0 ≤ electricPotential j y ∧ electricPotential j y ≤ 2 * pi + 1:=by
 refine ⟨integral_nonneg (fun _ => inv_nonneg.mpr (qD _)),?_⟩
 have r : ql j:=u.isClosed.measurableSet; let A : Set qa:=j ∩ closedBall y 1
 let B : Set qa:=j \ closedBall y 1; have w : ql B:=r.diff isClosed_closedBall.measurableSet
 have l : Disjoint A B:=disjoint_sdiff_self_right.mono_left inter_subset_right
 have k : A ∪ B = j:=inter_union_sdiff j (closedBall y 1); have i:=zbo u y; unfold electricPotential
 rw [← k,setIntegral_union l w (i.mono_set inter_subset_left) (i.mono_set sdiff_subset)]
 have I : (∫ x in A,‖x - y‖⁻¹) ≤ 2 * pi:=by
  have M:=zbH (zbG y y zero_lt_one) (inter_subset_right : A ⊆ closedBall y 1)
  have J:=zb1 (x₀:=y) (y:=y) zero_lt_one (by simp); unfold electricPotential at M J
  simp only [sub_self,norm_zero,one_pow,mul_one,ne_eq,OfNat.ofNat_ne_zero,
   not_false_eq_true,zero_pow,mul_zero,sub_zero] at J
  linarith
 have o : volume B < ⊤:=by
  refine qaG (qa3 sdiff_subset) ?_
  rw [e]; exact ENNReal.one_lt_top
 have H : (∫ x in B,‖x - y‖⁻¹) ≤ 1:=by
  have D : ∀ x ∈ B,‖x - y‖⁻¹ ≤ (1 : ℝ):=by
   intro x K
   have G : 1 < ‖x - y‖:=by
    have : x ∉ closedBall y 1:=K.2; rwa [qO,qaA,not_le] at this
   exact inv_le_one_of_one_le₀ G.le
  calc
   (∫ x in B,‖x - y‖⁻¹) ≤ ∫ _ in B,(1 : ℝ) :=
    setIntegral_mono_on (i.mono_set sdiff_subset) (integrableOn_const o.ne) w D
   _ = volume.real B:=by simp
   _ ≤ volume.real j:=measureReal_mono sdiff_subset (by rw [e]; exact ENNReal.one_ne_top)
   _ = 1:=by simp [Measure.real,e]
 linarith
private lemma zd4 {r : Set qa} (X : IsCompact r) (x₀ : qa) {i e : ℝ}
  (l : 0 < i) (N : i ≤ e) (a0 : e ≤ 2)
  (Q : closedBall x₀ i ⊆ r) (D : r ⊆ closedBall x₀ e) :
  ∀ w ∈ frontier r,∀ u ∈ frontier r,
   |electricPotential r w - electricPotential r u| ≤ 100 * (e - i):=by
 have j : 0 < e:=qaH l N; set L : ℝ:=(4 * pi / 3) * i^3 / e
 set U : ℝ:=2 * pi * e^2 - (2 * pi / 3) * i^2
 have k : ∀ y ∈ frontier r,L ≤ electricPotential r y ∧ electricPotential r y ≤ U:=by
  intro y hy
  have A : ‖y - x₀‖ ≤ e:=by
   have : y ∈ closedBall x₀ e:=(closure_minimal D isClosed_closedBall) hy.1; rwa [qO,qaA] at this
  have o : i ≤ ‖y - x₀‖:=by
   have S : ball x₀ i ⊆ interior r := interior_maximal (ball_subset_closedBall.trans Q) isOpen_ball
   have O : y ∉ ball x₀ i:=fun hm => hy.2 (S hm); rwa [mem_ball,qaA,not_lt] at O
  have B : 0 < ‖y - x₀‖:=qaH l o
  have P : L ≤ electricPotential r y:=by
   have T:=zbH (zbo X y) Q; rw [zd2 l o] at T
   have h2 : L ≤ (4 * pi / 3) * i^3 / ‖y - x₀‖ := div_le_div_of_nonneg_left (by positivity) B A
   exact h2.trans T
  have J : electricPotential r y ≤ U:=by
   have T:=zbH (zbG x₀ y j) D; rw [zb1 j A] at T
   have Y : i^2 ≤ ‖y - x₀‖^2:=by
    simpa only [sq] using mul_self_le_mul_self l.le o
   have h2 : 2 * pi * e^2 - (2 * pi / 3) * ‖y - x₀‖^2 ≤ U:=by
    have h3 : (2 * pi / 3) * i^2 ≤ (2 * pi / 3) * ‖y - x₀‖^2 := qu Y (by positivity)
    simp only [U]; linarith
   exact T.trans h2
  exact ⟨P,J⟩
 have a3 : U - L ≤ 100 * (e - i):=by
  have K : U - L =
    (2 * pi / (3 * e)) * (e - i) * (3 * e^2 + 3 * i * e + 2 * i^2):=by
   simp only [U,L]; field_simp [j.ne']; ring
  rw [K]
  have I : 3 * e^2 + 3 * i * e + 2 * i^2 ≤ 8 * e^2:=by nlinarith
  have W : (2 * pi / (3 * e)) * (e - i) * (3 * e^2 + 3 * i * e + 2 * i^2) ≤
     (2 * pi / (3 * e)) * (e - i) * (8 * e^2) :=
   qu I (qai (by positivity) (sub_nonneg.mpr N))
  have Z : (2 * pi / (3 * e)) * (e - i) * (8 * e^2) =
    (16 * pi / 3 * e) * (e - i):=by
   field_simp [j.ne']; ring
  have M : 16 * pi / 3 * e ≤ 100:=by nlinarith [pi_pos,Real.pi_le_four]
  have V : (16 * pi / 3 * e) * (e - i) ≤ 100 * (e - i) := qv M (sub_nonneg.mpr N); linarith
 intro w H u G; obtain ⟨a8,a5⟩:=k w H; obtain ⟨a7,a4⟩:=k u G
 rw [abs_le]; constructor <;> linarith
private lemma zbI {l : Set qa} (j : qd l) :
  IsCompact (frontier l) ∧ (frontier l).Nonempty:=by
 have u : IsCompact (frontier l) :=
  j.1.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr j.1.isClosed)
 refine ⟨u,?_⟩
 obtain ⟨x₀,r⟩:=j.2.2.1; have w : l.Nonempty:=⟨x₀,qa2 r⟩
 obtain ⟨R,G⟩:=j.1.isBounded.subset_closedBall (0 : qa)
 let e : qa:=(|R| + 1) • single (0 : Fin 3) 1
 have o : e ∉ l:=by
  intro B
  have D : ‖e‖ ≤ R:=by simpa [mem_closedBall,dist_zero_right] using G B
  have A : ‖e‖ = |R| + 1:=by
   simp [e,norm_smul,abs_of_pos (by positivity : 0 < |R| + 1)]
  linarith [le_abs_self R]
 by_contra k
 have i : IsClopen l := isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp k)
 rcases isClopen_iff.mp i with h0 | huniv
 · rw [h0] at w; exact not_nonempty_empty w
 · exact o (by simp [huniv])
private lemma zcL {A U : Set qa} {y : qa} {g : qa → ℝ}
  (K : qe A U y g) {x : qa} (r : x ∈ U) (o : x ∈ frontier A) :
  g x = 0:=by
 rcases K with ⟨I,_,D,_,j⟩; have i : Continuous g:=D.continuous; by_contra B
 rcases lt_or_gt_of_ne B with hlt | hgt
 · have e : IsOpen (U ∩ {z : qa | g z < 0}):=I.inter (isOpen_lt i qx)
   have u : U ∩ {z : qa | g z < 0} ⊆ A:=fun z G => (j z G.1).mpr (le_of_lt G.2)
   exact o.2 (interior_maximal u e ⟨r,hlt⟩)
 · have e : IsOpen (U ∩ {z : qa | 0 < g z}):=I.inter (isOpen_lt qx i)
   have w : x ∈ U ∩ {z : qa | 0 < g z}:=⟨r,hgt⟩; obtain ⟨z,l,k⟩:=mem_closure_iff.mp o.1 _ e w
   have J : g z ≤ 0:=(j z l.1).mp k; have H : 0 < g z:=l.2; linarith
private lemma zd5 {r U : Set qa} {y : qa} {g : qa → ℝ}
  (B : qe r U y g) {x : qa} (j : x ∈ U) (w : fderiv ℝ g x ≠ 0) :
  x ∈ frontier r ↔ g x = 0:=by
 refine ⟨zcL B j,fun o => ?_⟩
 rcases B with ⟨D,_,_,_,e⟩; have k : x ∈ r:=(e x j).mpr o.le
 refine ⟨subset_closure k,fun i => ?_⟩
 have l : IsLocalMax g x:=by
  have u : U ∩ interior r ∈ nhds x:=(D.inter isOpen_interior).mem_nhds ⟨j,i⟩
  refine q9 u (fun z A => ?_)
  rw [o]; exact (e z A.1).mp (qa2 A.2)
 exact w l.fderiv_eq_zero
private lemma zbJ {g : qa → ℝ} (e : ContDiff ℝ qb g) (y w : qa) :
  inner ℝ (gradient g y) w = fderiv ℝ g y w:=by
 let _:=e; simp [gradient]
private lemma zb2 {i U : Set qa} {y : qa} {g : qa → ℝ} (e : qe i U y g) :
  0 < ‖gradient g y‖:=by
 rw [norm_pos_iff]; intro j; apply e.2.2.2.1; ext w
 rw [← zbJ e.2.2.1 y w,j,inner_zero_left,zero_apply]
private noncomputable def zbp (g : qa → ℝ) (y : qa) : qa := ‖gradient g y‖⁻¹ • gradient g y
private lemma zb3 {e U : Set qa} {y : qa} {g : qa → ℝ} (j : qe e U y g) :
  ‖zbp g y‖ = 1:=by
 have i : 0 < ‖gradient g y‖:=zb2 j; rw [zbp,qat,qau,norm_norm,qF i.ne']
private lemma zb4 {e U : Set qa} {y : qa} {g : qa → ℝ} (j : qe e U y g) :
  gradient g y = ‖gradient g y‖ • zbp g y:=by
 have i : 0 < ‖gradient g y‖:=zb2 j; rw [zbp,qaq,qG i.ne',qao]
private noncomputable def zJ (y : qa) (b : qn (Fin 3) ℝ qa)
  (p : zl × ℝ) : qa :=
 y + p.1 0 • b 0 + p.1 1 • b 1 + p.2 • b 2
private noncomputable def zO (y : qa) (b : qn (Fin 3) ℝ qa)
  (x : qa) : zl :=
 (b.repr (x - y)) 0 • single (0 : Fin 2) 1 + (b.repr (x - y)) 1 • single (1 : Fin 2) 1
private lemma zcM (y : qa) (b : qn (Fin 3) ℝ qa) :
  ContDiff ℝ qb (zJ y b):=by
 unfold zJ
 have i : ContDiff ℝ qb (fun p : zl × ℝ => p.1 0) :=
  (proj (0 : Fin 2) : zl →L[ℝ] ℝ).contDiff.comp contDiff_fst
 have e : ContDiff ℝ qb (fun p : zl × ℝ => p.1 1) :=
  (proj (1 : Fin 2) : zl →L[ℝ] ℝ).contDiff.comp contDiff_fst
 exact (((contDiff_const.add (i.smul qT)).add (e.smul qT)).add (contDiff_snd.smul qT))
private lemma zd6 (y : qa) (b : qn (Fin 3) ℝ qa) (p : zl × ℝ) :
  qi (zJ y b) (((proj (0 : Fin 2)).comp (fst ℝ zl ℝ)).smulRight (b 0) + ((proj (1 : Fin 2)).comp
     (fst ℝ zl ℝ)).smulRight (b 1) +
    (snd ℝ zl ℝ).smulRight (b 2)) p:=by
 unfold zJ; let L0 : (zl × ℝ) →L[ℝ] ℝ := (proj (0 : Fin 2)).comp (fst ℝ zl ℝ)
 let L1 : (zl × ℝ) →L[ℝ] ℝ := (proj (1 : Fin 2)).comp (fst ℝ zl ℝ)
 have j : qi (fun q : zl × ℝ => q.1 0 • b 0) (L0.smulRight (b 0)) p :=
  (L0.hasFDerivAt (x:=p)).smul_const (b 0)
 have i : qi (fun q : zl × ℝ => q.1 1 • b 1) (L1.smulRight (b 1)) p :=
  (L1.hasFDerivAt (x:=p)).smul_const (b 1)
 have e : qi (fun q : zl × ℝ => q.2 • b 2)
   ((snd ℝ zl ℝ).smulRight (b 2)) p :=
  hasFDerivAt_snd.smul_const (b 2)
 exact (((j.const_add y).add i).add e)
private lemma zd7 (y : qa) (b : qn (Fin 3) ℝ qa) (p q : zl × ℝ) :
  ‖zJ y b p - zJ y b q‖^2 = ‖p.1 - q.1‖^2 + (p.2 - q.2)^2:=by
 have e : zJ y b p - zJ y b q =
   (p.1 0 - q.1 0) • b 0 + (p.1 1 - q.1 1) • b 1 + (p.2 - q.2) • b 2:=by
  simp only [zJ,sub_smul]; abel
 let w : qa:=b.repr ((p.1 0 - q.1 0) • b 0 + (p.1 1 - q.1 1) • b 1 + (p.2 - q.2) • b 2)
 have k : w 0 = p.1 0 - q.1 0:=by simp [w,OrthonormalBasis.repr_self]
 have j : w 1 = p.1 1 - q.1 1:=by simp [w,OrthonormalBasis.repr_self]
 have i : w 2 = p.2 - q.2:=by simp [w,OrthonormalBasis.repr_self]
 rw [e,← b.repr.norm_map,show b.repr _ = w from rfl,zbF,k,j,i,
  EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
 simp [norm_eq_abs,sq_abs]
private lemma zcN (y : qa) (b : qn (Fin 3) ℝ qa) (u : zl) (s : ℝ) :
  zO y b (zJ y b (u,s)) = u:=by
 have e : zJ y b (u,s) - y = u 0 • b 0 + u 1 • b 1 + s • b 2:=by
  simp only [zJ]; abel
 ext i; fin_cases i <;> simp [zO,e,OrthonormalBasis.repr_self]
private lemma zd8 (y : qa) (b : qn (Fin 3) ℝ qa) (x : qa) :
  zJ y b (zO y b x,(b.repr (x - y)) 2) = x:=by
 have e : x - y =
   (b.repr (x - y)) 0 • b 0 + (b.repr (x - y)) 1 • b 1 + (b.repr (x - y)) 2 • b 2:=by
  have i:=b.sum_repr (x - y); rw [sum_univ_three] at i; simpa [add_assoc] using i.symm
 have k : (zO y b x) 0 = (b.repr (x - y)) 0:=by simp [zO]
 have j : (zO y b x) 1 = (b.repr (x - y)) 1:=by simp [zO]
 unfold zJ; simp only [k,j,add_assoc] at e ⊢; rw [← e]; abel
private lemma zcO (y : qa) (b : qn (Fin 3) ℝ qa) :
  LipschitzWith 1 (zO y b):=by
 refine LipschitzWith.of_dist_le_mul (fun i e => ?_)
 simp only [NNReal.coe_one,one_mul,dist_eq_norm]
 have u : ‖zO y b i - zO y b e‖^2 =
   ((b.repr (i - e)) 0)^2 + ((b.repr (i - e)) 1)^2:=by
  have j : b.repr (i - y) - b.repr (e - y) = b.repr (i - e):=by
   rw [← map_sub]; congr 1; abel
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  have o : (zO y b i - zO y b e) 0 = (b.repr (i - e)) 0:=by
   rw [← j]; simp [zO]
  have k : (zO y b i - zO y b e) 1 = (b.repr (i - e)) 1:=by
   rw [← j]; simp [zO]
  simp [o,k,norm_eq_abs,sq_abs]
 have r : ‖i - e‖^2 =
   ((b.repr (i - e)) 0)^2 + ((b.repr (i - e)) 1)^2 + ((b.repr (i - e)) 2)^2:=by
  rw [← b.repr.norm_map,zbF]
 have l : ‖zO y b i - zO y b e‖^2 ≤ ‖i - e‖^2:=by
  linarith [qE ((b.repr (i - e)) 2)]
 nlinarith [qD (zO y b i - zO y b e),qD (i - e)]
private lemma zcP {Ω U : Set qa} {y : qa} {g : qa → ℝ} (hy : y ∈ frontier Ω) (D : qe Ω U y g)
  (b : qn (Fin 3) ℝ qa) (ac : b 2 = zbp g y) :
  ∃ (w : zl → ℝ) (ρ η : ℝ),0 < ρ ∧ 0 < η ∧ w 0 = 0 ∧ qp ℝ qb w 0 ∧ (∀ u ∈ ball (0 : zl) ρ,
    w u ∈ Ioo (-η) η ∧ qq ℝ w u ∧ ‖fderiv ℝ w u‖ ≤ 1) ∧
   (∀ u ∈ ball (0 : zl) ρ,∀ s ∈ Ioo (-η) η,zJ y b (u,s) ∈ U ∧ fderiv ℝ g (zJ y b (u,s)) ≠ 0 ∧
    (zJ y b (u,s) ∈ frontier Ω ↔ s = w u)):=by
 set r : ℝ:=‖gradient g y‖; have hr : 0 < r:=zb2 D; have aD : g y = 0:=zcL D D.2.1 hy
 have J : zJ y b (0,0) = y:=by simp [zJ]
 let G : zl × ℝ → ℝ:=fun p => g (zJ y b p); let Ψ : zl × ℝ → zl × ℝ:=fun p => (p.1,G p)
 have a7 : ContDiff ℝ qb Ψ := contDiff_fst.prodMk (D.2.2.1.comp (zcM y b))
 have K : Ψ (0,0) = (0,0):=by simp [Ψ,G,J,aD]
 have ab : fderiv ℝ g y (b 0) = 0:=by
  rw [← zbJ D.2.2.1,zb4 D,← ac,qy, b.orthonormal.2 (by intro h; cases h),qal]
 have aa : fderiv ℝ g y (b 1) = 0:=by
  rw [← zbJ D.2.2.1,zb4 D,← ac,qy, b.orthonormal.2 (by intro h; cases h),qal]
 have a9 : fderiv ℝ g y (b 2) = r:=by
  rw [← zbJ D.2.2.1,zb4 D,← ac,qy, qt,ac,zb3 D,one_pow,qak]
 let Lto := (fst ℝ zl ℝ).prod (r • snd ℝ zl ℝ); let Linv := (fst ℝ zl ℝ).prod (r⁻¹ • snd ℝ zl ℝ)
 let Leq : (zl × ℝ) ≃L[ℝ] (zl × ℝ):=ContinuousLinearEquiv.equivOfInverse Lto Linv
  (fun p => by ext <;> simp [Lto,Linv,← mul_assoc,inv_mul_cancel₀ hr.ne'])
  (fun p => by ext <;> simp [Lto,Linv,← mul_assoc,mul_inv_cancel₀ hr.ne'])
 have an : qi G (r • snd ℝ zl ℝ) (0,0):=by
  have aF : qi g (fderiv ℝ g y) (zJ y b (0,0)):=by
   rw [J]; exact (D.2.2.1.differentiable (by simp) y).hasFDerivAt
  refine (aF.comp (0,0) (zd6 y b (0,0))).congr_fderiv ?_
  exact qaX fun q => by simp [ab,aa,a9,mul_comm r q.2]
 have j : qi Ψ (Leq : (zl × ℝ) →L[ℝ] (zl × ℝ)) (0,0) := hasFDerivAt_fst.prodMk an
 have i : (qb : WithTop ℕ∞) ≠ 0:=by simp
 have e : qp ℝ qb Ψ (0,0):=a7.contDiffAt; let H:=e.toOpenPartialHomeomorph Ψ j i
 have O : (H : zl × ℝ → zl × ℝ) = Ψ := ContDiffAt.toOpenPartialHomeomorph_coe e j i
 have ae:=ContDiffAt.mem_toOpenPartialHomeomorph_source e j i
 have ad : ((0 : zl),(0 : ℝ)) ∈ H.target:=by
  rw [← K]; exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target e j i
 have Y : qp ℝ qb H.symm (0,0) := K ▸ ContDiffAt.to_localInverse e j i
 have al : H.symm (0,0) = (0,0):=by
  have h:=ContDiffAt.localInverse_apply_image e j i; rwa [K] at h
 let l : zl → zl × ℝ:=fun u => (u,0); let w : zl → ℝ:=fun u => (H.symm (l u)).2
 have af : w 0 = 0:=by simp [w,l,al]
 have B : ContDiff ℝ qb l:=contDiff_id.prodMk qT
 have o : qp ℝ qb w 0 :=
  ContDiffAt.comp (f:=H.symm ∘ l) (g:=Prod.snd) 0 contDiff_snd.contDiffAt
   (ContDiffAt.comp (f:=l) (g:=H.symm) 0 Y B.contDiffAt)
 have X : qi H.symm (Leq.symm : (zl × ℝ) →L[ℝ] (zl × ℝ)) (0,0) :=
  K ▸ (e.hasStrictFDerivAt' j i).to_localInverse.hasFDerivAt
 have T : fderiv ℝ w 0 = 0:=by
  have Z : qi l (ContinuousLinearMap.inl ℝ zl ℝ) 0 := (q0 0).prodMk (hasFDerivAt_const (0 : ℝ) 0)
  have am : qi w ((snd ℝ zl ℝ).comp ((Leq.symm : (zl × ℝ) →L[ℝ] (zl × ℝ)).comp
     (ContinuousLinearMap.inl ℝ zl ℝ))) 0 :=
   HasFDerivAt.comp (f:=H.symm ∘ l) (g:=Prod.snd) 0 hasFDerivAt_snd
    (HasFDerivAt.comp (f:=l) (g:=H.symm) 0 X Z)
  rw [am.fderiv]; ext; simp [Leq,Linv]
 have Q : Continuous (fderiv ℝ g) :=
  (D.2.2.1.fderiv_right (m:=qb) (by simp)).continuous
 have A : IsOpen (H.source ∩
   (zJ y b) ⁻¹' (U ∩ {x : qa | fderiv ℝ g x ≠ 0})) :=
  H.open_source.inter ((D.1.inter (isOpen_ne_fun Q qx)).preimage (zcM y b).continuous)
 have a3 : ((0 : zl),(0 : ℝ)) ∈
   H.source ∩ (zJ y b) ⁻¹' (U ∩ {x : qa | fderiv ℝ g x ≠ 0}) :=
  ⟨ae,by simp [J,D.2.1,D.2.2.2.1]⟩
 obtain ⟨δ,ah,W⟩:=Metric.isOpen_iff.mp A (0,0) a3
 have S : ∀ u ∈ ball (0 : zl) δ,∀ s ∈ Ioo (-δ) δ,
   (u,s) ∈ H.source ∩ (zJ y b) ⁻¹' (U ∩ {x : qa | fderiv ℝ g x ≠ 0}):=by
  intro u hu s hs; apply W; rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨mem_ball.mp hu,?_⟩
  rw [qaC,qan,abs_lt]; exact hs
 have a0 : ∀ᶠ u : zl in nhds 0,(u,(0 : ℝ)) ∈ H.target :=
  B.continuous.continuousAt.preimage_mem_nhds (H.open_target.mem_nhds ad)
 have a1 : ∀ᶠ u : zl in nhds 0,w u ∈ Ioo (-δ) δ :=
  (o.continuousAt.preimage_mem_nhds (by rw [af]; exact Ioo_mem_nhds (by linarith) ah))
 have a8 : ∀ᶠ u : zl in nhds 0,qp ℝ 2 w u := (o.of_le (by norm_cast)).eventually (by simp)
 have V : qp ℝ qb (fderiv ℝ w) 0 :=
  o.fderiv_right (m:=qb) (by simp)
 have P : ∀ᶠ u : zl in nhds 0,‖fderiv ℝ w u‖ ≤ 1:=by
  have aC : ∀ᶠ u : zl in nhds 0,‖fderiv ℝ w u‖ < 1 :=
   V.continuousAt.norm.eventually (gt_mem_nhds (by simp [T]))
  exact aC.mono (fun _ h => h.le)
 have ax : ∀ᶠ u : zl in nhds 0,(u,(0 : ℝ)) ∈ H.target ∧ w u ∈ Ioo (-δ) δ ∧
   qq ℝ w u ∧ ‖fderiv ℝ w u‖ ≤ 1:=by
  filter_upwards [a0,a1,a8,P] with u h1 h2 h3 h4
  exact ⟨h1,h2,h3.differentiableAt (by simp),h4⟩
 obtain ⟨I,a6,k⟩:=Metric.eventually_nhds_iff.mp ax; set ρ : ℝ:=min δ I
 have aA : 0 < ρ:=lt_min ah a6
 refine ⟨w,ρ,δ,aA,ah,af,o,?_,?_⟩
 · intro u hu; have ai : dist u 0 < I:=qaH (mem_ball.mp hu) (qaF _ _); obtain ⟨_,h2,h3,h4⟩:=k ai
   exact ⟨h2,h3,h4⟩
 · intro u hu s hs; have ar : u ∈ ball (0 : zl) δ:=ball_subset_ball (qaE _ _) hu
   have ai : dist u 0 < I:=qaH (mem_ball.mp hu) (qaF _ _); obtain ⟨av,a2,N⟩:=S u ar s hs
   refine ⟨a2,N,?_⟩
   rw [zd5 D a2 N]; constructor
   · intro aE
     have ay : H (u,s) = (u,0):=by rw [O]; simp [Ψ,G,aE]
     have aj : H.symm (u,0) = (u,s):=by rw [← ay,H.left_inv av]
     exact (congrArg Prod.snd aj).symm
   · rintro rfl; have au : (u,(0 : ℝ)) ∈ H.target:=(k ai).1
     have M : Ψ (H.symm (u,0)) = (u,0):=by rw [← O]; exact H.right_inv au
     have aw : (H.symm (u,0)).1 = u:=congrArg Prod.fst M
     have ag : G (H.symm (u,0)) = 0:=congrArg Prod.snd M
     have ak : H.symm (u,0) = (u,w u):=Prod.ext aw rfl; rw [ak] at ag; exact ag
private lemma zcQ {r : ℝ} (i : 0 < r) : 0 < (qm 2 : Measure zl) (ball (0 : zl) r) ∧
   (qm 2 : Measure zl) (ball (0 : zl) r) < ⊤:=by
 have e : (Module.finrank ℝ zl : ℝ) = 2:=by simp [finrank_euclideanSpace]
 rw [← e]; exact ⟨isOpen_ball.measure_pos _ (nonempty_ball.mpr i),measure_ball_lt_top⟩
private lemma zcR (y : qa) (b : qn (Fin 3) ℝ qa) {j : zl → ℝ} {w : ℝ}
  (r : ∀ u ∈ ball (0 : zl) w,qq ℝ j u ∧ ‖fderiv ℝ j u‖ ≤ 1) :
  LipschitzOnWith 2 (fun u : zl => zJ y b (u,j u))
   (ball (0 : zl) w):=by
 refine LipschitzOnWith.of_dist_le_mul (fun i o e l => ?_)
 simp only [NNReal.coe_ofNat,dist_eq_norm]
 have k : ‖j i - j e‖ ≤ (1 : ℝ) * ‖i - e‖ :=
  (convex_ball (0 : zl) w).norm_image_sub_le_of_norm_fderiv_le
   (fun u B => (r u B).1) (fun u B => (r u B).2) l o
 rw [qB,one_mul] at k
 have A : (j i - j e)^2 ≤ ‖i - e‖^2:=by
  rw [← sq_abs (j i - j e)]; exact sq_le_sq' (by linarith [qD (i - e),qax (j i - j e)]) k
 have D : ‖zJ y b (i,j i) - zJ y b (e,j e)‖^2 ≤
   (2 * ‖i - e‖)^2:=by
  rw [zd7]; nlinarith [qE ‖i - e‖]
 nlinarith [qD (zJ y b (i,j i) - zJ y b (e,j e)), qD (i - e)]
private lemma zd9 {o : Set qa} (T : qd o) {y : qa} (X : y ∈ frontier o) {l : ℝ} (S : 0 < l) :
  0 < boundaryMeasure o (ball y l):=by
 obtain ⟨U,g,Y⟩:=T.2.2.2 y X; obtain ⟨b,W⟩:=zbY (zb3 Y); obtain ⟨P,Q,_,I,_,H,_,e,k⟩:=zcP X Y b W
 let i : zl → qa:=fun u => zJ y b (u,P u)
 have O : LipschitzOnWith 2 i (ball (0 : zl) Q) := zcR y b (fun u A => ⟨(e u A).2.1,(e u A).2.2⟩)
 set r : ℝ:=min Q (l / 2); have hr : 0 < r:=lt_min I (half_pos S)
 have J : i 0 = y:=by simp [i,zJ,H]
 have K : i '' ball (0 : zl) r ⊆ ball y l ∩ frontier o:=by
  rintro _ ⟨u,A,rfl⟩; have j : u ∈ ball (0 : zl) Q:=ball_subset_ball (qaE _ _) A
  have D : dist (i u) (i 0) ≤ 2 * dist u 0:=O.dist_le_mul u j 0 (mem_ball_self I); rw [J] at D
  have a0 : dist u 0 < l / 2:=qaH (mem_ball.mp A) (qaF _ _)
  have G : i u ∈ ball y l:=mem_ball.mpr (by linarith)
  have V : i u ∈ frontier o:=(k u j (P u) (e u j).1).2.2.mpr rfl; exact ⟨G,V⟩
 have B : zO y b '' (i '' ball (0 : zl) r) = ball (0 : zl) r:=by
  ext u; simp only [mem_image]; constructor
  · rintro ⟨_,⟨w,Z,rfl⟩,rfl⟩; simpa [i,zcN] using Z
  · intro A; exact ⟨i u,⟨u,A,rfl⟩,zcN y b u (P u)⟩
 have N : (qm 2 : Measure zl) (ball (0 : zl) r) ≤
   (qm 2 : Measure qa) (i '' ball (0 : zl) r):=by
  have h:=(zcO y b).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
   (i '' ball (0 : zl) r)
  simpa [B] using h
 have M : boundaryMeasure o (ball y l) = qm 2 (ball y l ∩ frontier o) :=
  Measure.restrict_apply isOpen_ball.measurableSet
 rw [M]; exact qaH (zcQ hr).1 (N.trans (qa3 K))
private lemma zea {I : Set qa} (M : qd I) {y : qa} (Q : y ∈ frontier I) :
  ∃ W : Set qa,IsOpen W ∧ y ∈ W ∧ qm 2 (frontier I ∩ W) < ⊤:=by
 obtain ⟨U,g,T⟩:=M.2.2.2 y Q; obtain ⟨b,O⟩:=zbY (zb3 T); obtain ⟨J,H,P,r,w,_,_,e,o⟩:=zcP Q T b O
 let K : zl → qa:=fun u => zJ y b (u,J u)
 have G : LipschitzOnWith 2 K (ball (0 : zl) H) := zcR y b (fun u S => ⟨(e u S).2.1,(e u S).2.2⟩)
 let W : Set qa:={x : qa | zO y b x ∈ ball (0 : zl) H ∧
   (b.repr (x - y)) 2 ∈ Ioo (-P) P}
 have i : Continuous (zO y b):=(zcO y b).continuous
 have j : Continuous (fun x : qa => (b.repr (x - y)) 2) := (proj (2 : Fin 3)).continuous.comp
   (b.repr.continuous.comp (continuous_id.sub qx))
 have l : IsOpen W:=(isOpen_ball.preimage i).inter (isOpen_Ioo.preimage j)
 have N : y ∈ W:=by
  refine ⟨?_,?_⟩
  · simp [zO,r]
  · simp [neg_lt_zero.mpr w,w]
 have A : frontier I ∩ W ⊆ K '' ball (0 : zl) H:=by
  intro x ⟨hxf,hxu,hxs⟩; have D:=zd8 y b x; rw [← D] at hxf
  have B : (b.repr (x - y)) 2 = J (zO y b x):=(o _ hxu _ hxs).2.2.mp hxf
  refine ⟨zO y b x,hxu,?_⟩
  change zJ y b (zO y b x,J (zO y b x)) = x; rwa [← B]
 have k : qm 2 (K '' ball (0 : zl) H) < ⊤:=by
  refine qaG (G.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)) ?_
  exact ENNReal.mul_lt_top (by norm_num) (zcQ r).2
 exact ⟨W,l,N,qaG (qa3 A) k⟩
private lemma zcS {e : Set qa} (l : qd e) :
  0 < boundaryMeasure e univ ∧ boundaryMeasure e univ < ⊤ ∧
   ∀ y ∈ frontier e,∀ ε : ℝ,0 < ε → 0 < boundaryMeasure e (ball y ε):=by
 obtain ⟨j,u⟩:=zbI l
 have k : ∀ y ∈ frontier e,∀ ε : ℝ,0 < ε → 0 < boundaryMeasure e (ball y ε) :=
  fun _ G _ H => zd9 l G H
 have A : 0 < boundaryMeasure e univ:=by
  obtain ⟨w,o⟩:=u; exact qaH (k w o 1 zero_lt_one) (qa3 (subset_univ _))
 have B : boundaryMeasure e univ < ⊤:=by
  have i : ∀ y : frontier e,∃ W : Set qa,IsOpen W ∧ (y : qa) ∈ W ∧
     qm 2 (frontier e ∩ W) < ⊤ :=
   fun y => zea l y.2
  choose W hW_open hyW hW_fin using i
  obtain ⟨s,M⟩:=j.elim_finite_subcover W (fun y => hW_open y)
   (fun y G => mem_iUnion.mpr ⟨⟨y,G⟩,hyW ⟨y,G⟩⟩)
  have D : frontier e ⊆ ⋃ y ∈ s,frontier e ∩ W y:=by
   intro x K; obtain ⟨y,I,J⟩:=mem_iUnion₂.mp (M K); exact mem_iUnion₂.mpr ⟨y,I,K,J⟩
  have r : boundaryMeasure e univ = qm 2 (frontier e):=by
   simp [boundaryMeasure]
  rw [r]
  refine qaG (qa3 D) ?_
  refine qaG (measure_biUnion_finset_le s _) ?_
  exact ENNReal.sum_lt_top.mpr (fun y _ => hW_fin y)
 exact ⟨A,B,k⟩
private lemma zcT {l : Set qa} (O : qd l) {f : qa → ℝ} (hf : qr f (frontier l)) :
  eLpNorm f ⊤ (boundaryMeasure l) =
   ofReal (sSup ((fun y => |f y|) '' frontier l)):=by
 obtain ⟨A,K⟩:=zbI O; obtain ⟨_,_,V⟩:=zcS O; let S : Set ℝ:=(fun y => |f y|) '' frontier l
 have j : qr (fun y => |f y|) (frontier l):=continuous_abs.comp_continuousOn hf
 have k : IsCompact S:=A.image_of_continuousOn j; have I : S.Nonempty:=K.image _
 have D : BddAbove S:=k.bddAbove; set M : ℝ:=sSup S; have G : M ∈ S:=k.sSup_mem I; obtain ⟨e,w,i⟩:=G
 have J : 0 ≤ M:=by rw [← i]; exact qax _
 rw [eLpNorm_exponent_top]
 refine le_antisymm ?_ ?_
 · refine eLpNormEssSup_le_of_ae_bound ?_
   refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet (fun y Z => ?_)
   rw [qB]; exact le_csSup D ⟨y,Z,rfl⟩
 · rcases eq_or_lt_of_le J with hM0 | hM_pos
   · rw [← hM0,ENNReal.ofReal_zero]; exact zero_le
   · by_contra U; set E:=eLpNormEssSup f (boundaryMeasure l)
     have o : E ≠ ⊤:=ne_top_of_lt (not_le.mp U)
     have B : E.toReal < M:=(ENNReal.ofReal_lt_ofReal_iff hM_pos).mp
      (by rw [ENNReal.ofReal_toReal o]; exact not_le.mp U)
     obtain ⟨N,X,r⟩:=Metric.continuousWithinAt_iff.mp (j e w)
      ((M - E.toReal) / 2) (half_pos (sub_pos.mpr B))
     have P : ball e N ∩ frontier l ⊆ {y : qa | E < ‖f y‖ₑ}:=fun y ⟨hyb,hyf⟩ => by
      have hd : |(|f y| - M)| < (M - E.toReal) / 2:=by
       simpa [Real.dist_eq,i] using r hyf (mem_ball.mp hyb)
      have W : E.toReal < |f y|:=by linarith [(abs_lt.mp hd).1]
      have Y:=(ENNReal.ofReal_lt_ofReal_iff (qaG ENNReal.toReal_nonneg W)).mpr W
      rwa [ENNReal.ofReal_toReal o,← qB,ofReal_norm] at Y
     have H : boundaryMeasure l {y : qa | E < ‖f y‖ₑ} = 0:=by
      simpa only [not_le] using ae_iff.mp (ae_le_eLpNormEssSup (f:=f) (μ:=boundaryMeasure l))
     have T : ql (ball e N):=isOpen_ball.measurableSet
     have u : boundaryMeasure l (ball e N) =
       boundaryMeasure l (ball e N ∩ frontier l):=by
      simp [boundaryMeasure,Measure.restrict_apply T,
       Measure.restrict_apply (T.inter isClosed_frontier.measurableSet),inter_assoc]
     have Q : 0 < boundaryMeasure l (ball e N ∩ frontier l):=u ▸ V e w N X
     exact (not_le.mpr Q) ((qa3 P).trans H.le)
private lemma zcU {r : Set qa} (G : qd r) {f : qa → ℝ} (N : qr f (frontier r)) {M : ℝ} (O : 0 ≤ M)
  (I : ∀ y₁ ∈ frontier r,∀ y₂ ∈ frontier r,|f y₁ - f y₂| ≤ M) :
  ∀ y ∈ frontier r,|f y - boundaryAverage r f| ≤ M:=by
 obtain ⟨o,_⟩:=zbI G; obtain ⟨H,A,_⟩:=zcS G; set μ : Measure qa:=boundaryMeasure r
 have B : IsFiniteMeasure μ:=⟨A⟩; have e : 0 < μ.real univ:=ENNReal.toReal_pos H.ne' A.ne
 obtain ⟨C,Q⟩:=(o.image_of_continuousOn
  (continuous_abs.comp_continuousOn N)).isBounded.subset_closedBall 0
 have i : Integrable f μ :=
  (integrable_const (max C 0)).mono' (N.aestronglyMeasurable isClosed_frontier.measurableSet)
   (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun z J => by
    have K : |(|f z|)| ≤ C:=by simpa [mem_closedBall,Real.dist_eq] using Q ⟨z,J,rfl⟩
    rw [qaw (qax _)] at K
    rw [qB]; exact K.trans (le_max_left C 0))
 intro y P; have j : Integrable (fun _ : qa => f y) μ:=integrable_const (f y)
 have l : boundaryAverage r f = (μ.real univ)⁻¹ * ∫ z,f z ∂μ:=by
  change ⨍ z,f z ∂μ = _; rw [average_eq,qar]
 have u : f y = (μ.real univ)⁻¹ * ∫ _,f y ∂μ:=by
  rw [integral_const,qar,← qaj,qF e.ne',one_mul]
 have D : f y - boundaryAverage r f = (μ.real univ)⁻¹ * ∫ z,(f y - f z) ∂μ:=by
  rw [l]; conv_lhs => rw [u]; rw [← mul_sub,← integral_sub j i]
 have w : ∀ᵐ z ∂μ,‖f y - f z‖ ≤ max M 0 :=
  ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun z J => by
   rw [qB,max_eq_left O]; exact I y P z J
 have k : ‖∫ z,(f y - f z) ∂μ‖ ≤ μ.real univ * max M 0 := (norm_integral_le_integral_norm _).trans
   ((integral_mono_ae (j.sub i).norm (integrable_const _) w).trans_eq (by rw [integral_const,qar]))
 rw [D,qay,qav (inv_pos.mpr e),← qB]
 calc
  (μ.real univ)⁻¹ * ‖∫ z,(f y - f z) ∂μ‖ ≤ (μ.real univ)⁻¹ * (μ.real univ * max M 0) :=
    qu k (inv_nonneg.mpr e.le)
  _ = M:=by rw [← qaj,qF e.ne',one_mul,max_eq_left O]
private def zaG (r : qa → ℝ) : Set qa := {x : qa | x = 0 ∨ ‖x‖ ≤ r (‖x‖⁻¹ • x)}
private noncomputable def zt (r : qa → ℝ) (x : qa) : ℝ := ‖x‖ - r (‖x‖⁻¹ • x)
private noncomputable def zc (i : Fin 3) : qa := single i 1
private noncomputable def zQ (x₀ i e : ℝ) : qa := x₀ • zc 0 + i • zc 1 + e • zc 2
private lemma z3 (a b c : ℝ) : zQ a b c 0 = a:=by simp [zQ,zc]
private lemma z4 (a b c : ℝ) : zQ a b c 1 = b:=by simp [zQ,zc]
private lemma z5 (a b c : ℝ) : zQ a b c 2 = c:=by simp [zQ,zc]
private lemma zb5 {X : Type*} [TopologicalSpace X] {j i e : X → ℝ}
  (o : Continuous j) (l : Continuous i) (k : Continuous e) :
  Continuous (fun x => zQ (j x) (i x) (e x)) :=
 ((o.smul qx).add (l.smul qx)).add (k.smul qx)
private lemma zbK {j i e : ℝ → ℝ} {o l k t : ℝ} (w : qj j o t) (u : qj i l t) (r : qj e k t) :
  qj (fun s => zQ (j s) (i s) (e s)) (zQ o l k) t :=
 ((w.smul_const _).add (u.smul_const _)).add (r.smul_const _)
private lemma zai (x y : qa) :
  inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2:=by
 rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct,sum_univ_three,mul_comm]
private lemma zam (x : qa) :
  ‖x‖^2 = x 0^2 + x 1^2 + x 2^2:=by
 rw [← qt,zai]; ring
private lemma zb6 (x : qa) :
  x = x 0 • zc 0 + x 1 • zc 1 + x 2 • zc 2:=by
 ext i; fin_cases i <;> simp [zc]
private lemma zeb (x : qa) : ∑ i : Fin 3,x i • zc i = x:=by
 rw [sum_univ_three]; exact (zb6 x).symm
private lemma zan (x : qa) (i : Fin 3) : inner ℝ x (zc i) = x i:=by
 fin_cases i <;> simp [zai,zc]
private lemma zbq (i : Fin 3) : ‖zc i‖ = 1:=by simp [zc]
private lemma zG {u : qa} :
  u ∈ qc ↔ ‖u‖ = 1:=by simp
private noncomputable def zbL (v : qa) : qa :=
 let w : qa:=if |v 0| ≤ (1 : ℝ) / 2 then zc 0 - v 0 • v else zc 1 - v 1 • v
 ‖w‖⁻¹ • w
private lemma zcV {v : qa} (r : ‖v‖ = 1) :
  ‖zbL v‖ = 1 ∧ inner ℝ (zbL v) v = 0:=by
 have u : v 0^2 + v 1^2 + v 2^2 = 1:=by rw [← zam,r,one_pow]
 have e : ∀ (i : Fin 3),v i^2 < 1 → ‖‖zc i - v i • v‖⁻¹ • (zc i - v i • v)‖ = 1 ∧
   inner ℝ (‖zc i - v i • v‖⁻¹ • (zc i - v i • v)) v = 0:=fun i A => by
  set w:=zc i - v i • v
  have j : inner ℝ w v = 0:=by
   rw [qJ,qL,qA v (zc i),zan, qt,r]
   simp
  have o : ‖w‖ ≠ 0:=fun k => by
   have l : inner ℝ w w = 1 - v i^2:=by
    rw [qK,qM,j,qal,qan,qJ, qL,qt,zbq,zan]; simp [sq]
   rw [norm_eq_zero.mp k,inner_zero_left] at l; linarith
  exact ⟨by rw [qat,qB,abs_inv,abs_norm,qF o],
   by rw [qL,j,qal]⟩
 unfold zbL; split_ifs with k
 · exact e 0 (by nlinarith [abs_le.mp k])
 · exact e 1 (by
    rcases lt_or_ge (v 0) 0 with hn | hp
    · rw [abs_of_neg hn] at k; nlinarith
    · rw [qaw hp] at k; nlinarith)
private noncomputable def zbr (a b : qa) : qa :=
 zQ (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)
private noncomputable def zaO (j i e : qa) (Q : ‖j‖ = 1) (P : ‖i‖ = 1) (O : ‖e‖ = 1)
  (w : inner ℝ j i = 0) (u : inner ℝ j e = 0) (r : inner ℝ i e = 0) :
  qa ≃ₗᵢ[ℝ] qa:=by
 have H : inner ℝ i j = 0:=by rw [qA,w]
 have D : inner ℝ e j = 0:=by rw [qA,u]
 have B : inner ℝ e i = 0:=by rw [qA,r]
 have I : inner ℝ j j = 1:=by rw [qt,Q,one_pow]
 have G : inner ℝ i i = 1:=by rw [qt,P,one_pow]
 have A : inner ℝ e e = 1:=by rw [qt,O,one_pow]
 let f : qa →ₗ[ℝ] qa :=
  { toFun:=fun x => x 0 • j + x 1 • i + x 2 • e
    map_add':=fun x y => by simp [add_smul]; abel
    map_smul':=fun c x => by simp [mul_smul,smul_add] }
 let g : qa →ₗ[ℝ] qa :=
  { toFun:=fun y =>
     inner ℝ j y • zc 0 + inner ℝ i y • zc 1 + inner ℝ e y • zc 2
    map_add':=fun x y => by simp [inner_add_right,add_smul]; abel
    map_smul':=fun c x => by simp [inner_smul_right,mul_smul,smul_add] }
 have l : ∀ x : qa,‖f x‖ = ‖x‖:=fun x => by
  have N : ‖f x‖^2 = ‖x‖^2:=by
   rw [← qt,zam]
   simp only [f,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,RCLike.conj_to_real,
    I,G,A,w,u,r,H,D,B]
   ring
  nlinarith [qD (f x),qD x]
 have o : ∀ x : qa,g (f x) = x:=fun x => by
  simp only [f,g,LinearMap.coe_mk,AddHom.coe_mk,inner_add_right,inner_smul_right,
   I,G,A,w,u,r,H,D,B,mul_one,mul_zero,add_zero,zero_add]
  exact (zb6 x).symm
 have J : ∀ y : qa,f (g y) = y:=by
  have k : Function.Surjective f:=LinearMap.injective_iff_surjective.mp
   fun M K h => by simpa [o] using congrArg g h
  intro y; rcases k y with ⟨x,rfl⟩; exact congrArg f (o x)
 exact { toLinearEquiv:={ f with invFun:=g,left_inv:=o,right_inv:=J }
         norm_map':=l }
private lemma zb7 (e j i : qa) (w : ‖e‖ = 1) (u : ‖j‖ = 1)
  (r : ‖i‖ = 1) (o : inner ℝ e j = 0) (l : inner ℝ e i = 0)
  (k : inner ℝ j i = 0) :
  zaO e j i w u r o l k (zc 0) = e:=by
 simp [zaO,zc]
private lemma zb8 (j e i : qa) (w : ‖j‖ = 1) (u : ‖e‖ = 1)
  (r : ‖i‖ = 1) (o : inner ℝ j e = 0) (l : inner ℝ j i = 0)
  (k : inner ℝ e i = 0) :
  zaO j e i w u r o l k (zc 1) = e:=by
 simp [zaO,zc]
private lemma zb9 (j i e : qa) (w : ‖j‖ = 1) (u : ‖i‖ = 1)
  (r : ‖e‖ = 1) (o : inner ℝ j i = 0) (l : inner ℝ j e = 0)
  (k : inner ℝ i e = 0) :
  zaO j i e w u r o l k (zc 2) = e:=by
 simp [zaO,zc]
private noncomputable def zaP (v : qa) (r : ‖v‖ = 1) :
  qa ≃ₗᵢ[ℝ] qa :=
 let e:=zbL v; let i:=zbr v e; have j:=zcV r
 have k : ‖i‖ = 1:=by
  have o : v 0^2 + v 1^2 + v 2^2 = 1:=by rw [← zam,r,one_pow]
  have w : e 0^2 + e 1^2 + e 2^2 = 1:=by rw [← zam,j.1,one_pow]
  have u : e 0 * v 0 + e 1 * v 1 + e 2 * v 2 = 0:=by rw [← zai,j.2]
  have l : ‖i‖^2 = (v 0^2 + v 1^2 + v 2^2) * (e 0^2 + e 1^2 + e 2^2) -
    (e 0 * v 0 + e 1 * v 1 + e 2 * v 2)^2:=by
   rw [zam]; simp only [i,zbr,z3,z4,z5]; ring
  rw [o,w,u] at l; nlinarith [qD i]
 zaO e i v j.1 k r (by rw [zai]; simp only [i,zbr,z3,z4,z5]; ring) j.2
  (by rw [zai]; simp only [i,zbr,z3,z4,z5]; ring)
private lemma zca {v : qa} (e : ‖v‖ = 1) :
  zaP v e (zc 2) = v:=by simp [zaP,zb9]
private lemma zec {v : qa} (e : ‖v‖ = 1) :
  inner ℝ (zaP v e (zc 0)) v = 0:=by
 simp [zaP,zb7,(zcV e).2]
private lemma zed {v : qa} (e : ‖v‖ = 1) :
  inner ℝ (zaP v e (zc 1)) v = 0:=by
 simp only [zaP,zb8,zai,zbr, z3,z4,z5]; ring
private lemma zcb (B : qa →L[ℝ] qa →L[ℝ] ℝ) (Q : qa ≃ₗᵢ[ℝ] qa) :
  (∑ i : Fin 3,B (Q (zc i)) (Q (zc i))) = ∑ i : Fin 3,B (zc i) (zc i):=by
 have l : ∀ i : Fin 3,B (Q (zc i)) (Q (zc i)) =
   ∑ j : Fin 3,∑ k : Fin 3,(Q (zc i) j * Q (zc i) k) * B (zc k) (zc j):=by
  intro i
  conv_lhs => rw [← zeb (Q (zc i))]
  simp only [map_sum,map_smul,FunLike.coe_sum,FunLike.coe_smul,
   Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine qaT rfl fun j _ => qaT rfl fun k _ => by ring
 simp_rw [l]; rw [Finset.sum_comm]
 refine qaT rfl fun j _ => ?_
 rw [Finset.sum_comm]
 have o : ∀ (i m : Fin 3),Q (zc i) m = Q.symm (zc m) i:=fun i m => by
  rw [← zan (Q (zc i)) m,← Q.symm.inner_map_map,Q.symm_apply_apply, qA,zan]
 have e : ∀ k : Fin 3, (∑ i : Fin 3,(Q (zc i) j * Q (zc i) k) * B (zc k) (zc j)) =
   (if k = j then 1 else 0) * B (zc k) (zc j):=fun k => by
  rw [← sum_mul]; congr 1
  simp_rw [o]; rw [sum_univ_three,← zai,Q.symm.inner_map_map,zan]; simp [zc,eq_comm]
 simp [e]
private noncomputable def ze (f : qa → ℝ) (x : qa) : ℝ :=
 ∑ i : Fin 3,fderiv ℝ (fderiv ℝ f) x (zc i) (zc i)
private lemma zee (f : qa → ℝ) (Q : qa ≃ₗᵢ[ℝ] qa) (x : qa) (j : qp ℝ 2 f (Q x)) :
  ze (f ∘ Q) x = ze f (Q x):=by
 let QL : qa →L[ℝ] qa:=Q.toContinuousLinearEquiv.toContinuousLinearMap
 have heq : ∀ᶠ y in nhds x,fderiv ℝ (f ∘ Q) y = (fderiv ℝ f (Q y)).comp QL:=by
  have e : ∀ᶠ y in nhds (Q x),qq ℝ f y :=
   (j.eventually (by simp)).mono fun y i => i.differentiableAt (by norm_num)
  exact (Q.continuous.continuousAt.eventually e).mono fun y i =>
   ((i.hasFDerivAt.comp y QL.hasFDerivAt).fderiv)
 let k : (qa →L[ℝ] ℝ) →L[ℝ] (qa →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ qa qa ℝ).flip QL
 have o : qi (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (Q x)) (Q x) :=
  ((j.fderiv_right (m:=1) (by norm_num)).differentiableAt qah).hasFDerivAt
 have l:=k.hasFDerivAt.comp x (o.comp x QL.hasFDerivAt); unfold ze
 rw [(l.congr_of_eventuallyEq heq).fderiv]; simpa [k,QL] using zcb (fderiv ℝ (fderiv ℝ f) (Q x)) Q
private lemma zbb (f : qa → ℝ) (x : qa) :
  ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
 qg.norm_map _
private def zx : Set qa:={x : qa | (1 : ℝ) / 4 < ‖x‖}
private lemma zR : IsOpen zx:=isOpen_lt qx continuous_norm
private lemma z0 {u : qa} (e : u ∈ qc) :
  u ∈ zx:=by change (1 : ℝ) / 4 < ‖u‖; rw [zG.mp e]; norm_num
private lemma zF {x : qa} (e : x ∈ zx) : x ≠ 0:=fun i => by
 change (1 : ℝ) / 4 < ‖x‖ at e; rw [i,norm_zero] at e; linarith
private noncomputable def zaQ : qa →L[ℝ] qa →L[ℝ] ℝ :=
 { toLinearMap :=
    { toFun:=fun x => innerSL ℝ x
      map_add':=fun x y => by ext v; simp
      map_smul':=fun c x => by ext v; simp }
   cont:=(innerSL ℝ : qa →L⋆[ℝ] qa →L[ℝ] ℝ).continuous }
private lemma zcW (x y : qa) : zaQ x y = inner ℝ x y:=rfl
private lemma zcX (x : qa) :
  qi (fun y : qa => ‖y‖^2) ((2 : ℝ) • innerSL ℝ x) x:=by
 have heq : (fun y : qa => ‖y‖^2) = fun y => inner ℝ y y:=by
  ext y; exact (qt y).symm
 rw [heq]
 refine ((q0 x).inner ℝ (q0 x)).congr_fderiv ?_
 ext v; simp [real_inner_comm v x,two_mul]
private lemma zcY {n : WithTop ℕ∞} :
  ContDiff ℝ n (fun y : qa => ‖y‖^2):=by
 have heq : (fun y : qa => ‖y‖^2) = fun y => inner ℝ y y:=by
  ext y; exact (qt y).symm
 rw [heq]; exact contDiff_id.inner ℝ contDiff_id
private lemma zaW {x : qa} (j : x ≠ 0) :
  qi (fun y : qa => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x:=by
 have i:=hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr j))
 have e:=i.comp_hasFDerivAt x (zcX x)
 have heq : (sqrt ∘ fun y : qa => ‖y‖^2) = fun y => ‖y‖:=by
  ext y; exact sqrt_sq (qD y)
 rw [heq,sqrt_sq (qD x)] at e
 refine e.congr_fderiv ?_
 ext v
 simp only [FunLike.coe_smul,Pi.smul_apply,innerSL_apply_apply,
  inner_smul_left,RCLike.conj_to_real,smul_eq_mul]
 have : ‖x‖ ≠ 0:=norm_ne_zero_iff.mpr j; field_simp
private lemma zbs {x : qa} (e : x ≠ 0) :
  qi (fun y : qa => ‖y‖⁻¹) (-(‖x‖^2)⁻¹ • innerSL ℝ (‖x‖⁻¹ • x)) x :=
 (hasDerivAt_inv (norm_ne_zero_iff.mpr e)).comp_hasFDerivAt x (zaW e)
private noncomputable def zd (x : qa) : qa:=‖x‖⁻¹ • x
private lemma zW {x : qa} (e : x ≠ 0) :
  zd x ∈ qc:=by
 rw [zG,zd,qat,qB,abs_inv,abs_norm, qF (norm_ne_zero_iff.mpr e)]
private lemma zbM {x : qa} (e : x ≠ 0) : qi zd (‖x‖⁻¹ • qh -
    ((‖x‖^2)⁻¹ • innerSL ℝ (‖x‖⁻¹ • x)).smulRight x) x:=by
 refine ((zbs e).smul (q0 x)).congr_fderiv ?_
 ext v; simp [sub_eq_add_neg]
private lemma zar {x : qa} (e : x ≠ 0) {n : WithTop ℕ∞} :
  qp ℝ n (fun y : qa => ‖y‖) x:=by
 have heq : (fun y : qa => ‖y‖) = fun y => sqrt (‖y‖^2):=by
  ext y; exact (sqrt_sq (qD y)).symm
 rw [heq]; exact (contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr e))).comp x zcY.contDiffAt
private lemma zbc {x : qa} (e : x ≠ 0) {n : WithTop ℕ∞} :
  qp ℝ n zd x :=
 ((zar e).inv (norm_ne_zero_iff.mpr e)).smul contDiffAt_id
private noncomputable def zaz (x : qa) : qa →L[ℝ] qa →L[ℝ] ℝ := ‖x‖⁻¹ • zaQ -
  ‖x‖⁻¹ • (innerSL ℝ (zd x)).smulRight (innerSL ℝ (zd x))
private lemma zbt (x v w : qa) : zaz x v w =
   ‖x‖⁻¹ * (inner ℝ v w - inner ℝ (zd x) v * inner ℝ (zd x) w):=by
 simp [zaz,zcW,mul_sub]
private lemma zcZ {x : qa} (e : x ≠ 0) :
  qi (fderiv ℝ (fun y : qa => ‖y‖)) (zaz x) x:=by
 have heq : ∀ᶠ y in nhds x,
   fderiv ℝ (fun z : qa => ‖z‖) y = zaQ (zd y):=by
  filter_upwards [isOpen_ne.mem_nhds e] with y i using (zaW i).fderiv
 refine ((zaQ.hasFDerivAt.comp x (zbM e)).congr_of_eventuallyEq heq).congr_fderiv ?_
 ext v w
 simp only [comp_apply,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
  ContinuousLinearMap.smulRight_apply,map_sub,map_smul,zcW,
  innerSL_apply_apply,zbt,zd,inner_smul_left,
  RCLike.conj_to_real,smul_eq_mul]
 have : ‖x‖ ≠ 0:=norm_ne_zero_iff.mpr e; field_simp
private lemma zef {x : qa} (i : x ≠ 0) :
  ‖zaz x‖ ≤ 2 * ‖x‖⁻¹:=by
 refine qaU _ (by positivity) fun v => qaU _ (by positivity) fun w => ?_
 rw [zbt,qB,qay,abs_inv,abs_norm]; have e : ‖zd x‖ = 1:=zG.mp (zW i)
 have l : |inner ℝ v w| ≤ ‖v‖ * ‖w‖:=qag v w
 have k : |inner ℝ (zd x) v * inner ℝ (zd x) w| ≤ ‖v‖ * ‖w‖:=by
  rw [qay]
  exact qa5 (by simpa [e] using qag (zd x) v)
   (by simpa [e] using qag (zd x) w)
   (qax _) (qD _)
 have j : |inner ℝ v w - inner ℝ (zd x) v * inner ℝ (zd x) w| ≤
   2 * (‖v‖ * ‖w‖):=by
  linarith [abs_sub (inner ℝ v w) (inner ℝ (zd x) v * inner ℝ (zd x) w)]
 calc
  ‖x‖⁻¹ * |inner ℝ v w - inner ℝ (zd x) v * inner ℝ (zd x) w|
   ≤ ‖x‖⁻¹ * (2 * (‖v‖ * ‖w‖)):=qu j (by positivity)
  _ = 2 * ‖x‖⁻¹ * ‖v‖ * ‖w‖:=by ring
private lemma zc0 {u : qa} (i : ‖u‖ = 1) (v : qa) :
  fderiv ℝ zd u v = v - inner ℝ u v • u:=by
 have e : u ≠ 0:=fun h => by simp [h] at i
 rw [(zbM e).fderiv]; simp [i]
private lemma zbN {u : qa} (i : ‖u‖ = 1) :
  ‖fderiv ℝ zd u‖ ≤ 1:=by
 refine qaU _ zero_le_one fun v => ?_
 rw [zc0 i,one_mul]
 have e : inner ℝ u u = 1:=by rw [qt,i,one_pow]
 have j : ‖v - inner ℝ u v • u‖^2 = ‖v‖^2 - inner ℝ u v^2:=by
  rw [← qt,qJ,qK,qK, qL,qM,qL,qM, qA v u,qt,e]
  simp; ring
 nlinarith [qE (inner ℝ u v),qD (v - inner ℝ u v • u),qD v]
private lemma zeg {u : qa} (i : ‖u‖ = 1) (v w : qa) :
  fderiv ℝ (fderiv ℝ zd) u v w = -(inner ℝ u v) • w +
   (3 * inner ℝ u v * inner ℝ u w) • u - inner ℝ v w • u - inner ℝ u w • v:=by
 have e : u ≠ 0:=fun h => by simp [h] at i
 let B:=ContinuousLinearMap.smulRightL ℝ qa qa
 have heq : fderiv ℝ zd =ᶠ[nhds u] fun y =>
   ‖y‖⁻¹ • qh - B ((‖y‖^3)⁻¹ • zaQ y) y:=by
  filter_upwards [isOpen_ne.mem_nhds e] with y r
  rw [(zbM r).fderiv]
  refine qaX fun z => ?_
  change ‖y‖⁻¹ • z - ((‖y‖^2)⁻¹ * inner ℝ (‖y‖⁻¹ • y) z) • y =
   ‖y‖⁻¹ • z - ((‖y‖^3)⁻¹ * inner ℝ y z) • y
  rw [qL,qa0]; congr 2; ring
 have o:=(zbs e).smul_const (qh)
 have k : qi (fun y : qa => (‖y‖^3)⁻¹) ((-3 : ℝ) • innerSL ℝ u) u:=by
  have A : qj (fun t : ℝ => (t^3)⁻¹) (-3) ‖u‖:=by
   rw [i]; exact ((qW 3 (1 : ℝ)).inv (by norm_num)).congr_deriv (by norm_num)
  exact (A.comp_hasFDerivAt u (zaW e)).congr_fderiv (by simp [i])
 have j : qi (fun y => (‖y‖^3)⁻¹ • zaQ y)
   ((‖u‖^3)⁻¹ • zaQ + ((-3 : ℝ) • innerSL ℝ u).smulRight (zaQ u)) u :=
  k.smul (zaQ.hasFDerivAt (x:=u))
 have l:=B.hasFDerivAt_of_bilinear j (q0 u); rw [((o.sub l).congr_of_eventuallyEq heq).fderiv]
 change (-(‖u‖^2)⁻¹ * inner ℝ (‖u‖⁻¹ • u) v) • w - (((‖u‖^3)⁻¹ * inner ℝ u w) • v +
   ((‖u‖^3)⁻¹ * inner ℝ v w + (-3 * inner ℝ u v) * inner ℝ u w) • u) = _
 simp only [i,one_pow,inv_one,one_smul,one_mul,add_smul,mul_assoc,neg_mul]; module
private lemma zeh {u : qa} (j : ‖u‖ = 1) :
  ‖fderiv ℝ (fderiv ℝ zd) u‖ ≤ 6:=by
 refine qaU _ (by norm_num) fun v => qaU _ (by positivity) fun w => ?_
 rw [zeg j v w]
 have i : |inner ℝ u v| ≤ ‖v‖:=by simpa [j] using qag u v
 have e : |inner ℝ u w| ≤ ‖w‖:=by simpa [j] using qag u w
 have r : ‖-(inner ℝ u v) • w‖ ≤ ‖v‖ * ‖w‖:=by
  rw [neg_smul,norm_neg,qat,qB]; exact qv i (qD w)
 have o : ‖(3 * inner ℝ u v * inner ℝ u w) • u‖ ≤ 3 * (‖v‖ * ‖w‖):=by
  rw [qat,j,qak,qB,qay,qay, qav (by norm_num : (0 : ℝ) < 3),qaj]
  exact qu (qa5 i e (qax _) (qD _)) (by norm_num)
 have l : ‖inner ℝ v w • u‖ ≤ ‖v‖ * ‖w‖:=by
  rw [qat,j,qak,qB]; exact qag v w
 have k : ‖inner ℝ u w • v‖ ≤ ‖v‖ * ‖w‖:=by
  rw [qat,qB,mul_comm]; exact qu e (qD v)
 have t1:=norm_sub_le (-(inner ℝ u v) • w + (3 * inner ℝ u v * inner ℝ u w) • u -
  inner ℝ v w • u) (inner ℝ u w • v)
 have t2:=norm_sub_le (-(inner ℝ u v) • w + (3 * inner ℝ u v * inner ℝ u w) • u) (inner ℝ v w • u)
 have t3:=qaz (-(inner ℝ u v) • w) ((3 * inner ℝ u v * inner ℝ u w) • u); linarith
private def zq (w : qa → ℝ) : Prop := qo ℝ qb w zx ∧ ∀ (t : ℝ) (u : qa),u ∈ qc → (1 : ℝ) / 4 < t →
  w (t • u) = w u
private lemma zq.contDiffAt2 {w : qa → ℝ} (i : zq w)
  {x : qa} (e : x ∈ zx) : qp ℝ 2 w x :=
 (i.1.contDiffAt (zR.mem_nhds e)).of_le (WithTop.coe_le_coe.mpr le_top)
private lemma zq.differentiableAt {w : qa → ℝ} (i : zq w)
  {x : qa} (e : x ∈ zx) : qq ℝ w x :=
 (i.contDiffAt2 e).differentiableAt (by norm_num)
private lemma zq.differentiableAt_fderiv {w : qa → ℝ} (i : zq w)
  {x : qa} (e : x ∈ zx) : qq ℝ (fderiv ℝ w) x :=
 ((i.contDiffAt2 e).fderiv_right (m:=1) (by norm_num)).differentiableAt qah
private lemma zq.unit_eq {w : qa → ℝ} (j : zq w)
  {x : qa} (i : x ∈ zx) : w (‖x‖⁻¹ • x) = w x:=by
 have e:=zF i; have h:=j.2 ‖x‖ (‖x‖⁻¹ • x) (zW e) i; rw [qaq,qG (norm_ne_zero_iff.mpr e),qao] at h
 exact h.symm
private lemma zq.smul_eq {w : qa → ℝ} (j : zq w)
  {x : qa} (l : x ∈ zx) {s : ℝ} (o : 0 < s) (i : s • x ∈ zx) :
  w (s • x) = w x:=by
 have k:=j.unit_eq i
 have e : ‖s • x‖⁻¹ • (s • x) = ‖x‖⁻¹ • x:=by
  rw [qat,qB,qav o,mul_inv,qaq]
  congr 1; field_simp
 rw [e,j.unit_eq l] at k; exact k.symm
private lemma zq.fderiv_self {w : qa → ℝ} (k : zq w)
  {x : qa} (i : x ∈ zx) : fderiv ℝ w x x = 0:=by
 have A : qi w (fderiv ℝ w x) ((1 : ℝ) • x):=by
  simpa using (k.differentiableAt i).hasFDerivAt
 have u : qj (fun s : ℝ => s • x) x (1 : ℝ):=by
  simpa using (qU (1 : ℝ)).smul_const x
 have o : qj (fun s : ℝ => w (s • x)) (fderiv ℝ w x x) (1 : ℝ) := A.comp_hasDerivAt (1 : ℝ) u
 have r : qs (fun s : ℝ => s • x) (1 : ℝ):=continuousAt_id.smul continuousAt_const
 have e : (fun s : ℝ => w (s • x)) =ᶠ[nhds (1 : ℝ)] fun _ => w x:=by
  filter_upwards [Ioi_mem_nhds one_pos, r.eventually (zR.mem_nhds (by simpa using i))] with s l j
  exact k.smul_eq i l j
 exact o.unique ((qZ (1 : ℝ) (w x)).congr_of_eventuallyEq e)
private lemma zq.inner_gradient_self {w : qa → ℝ} (i : zq w)
  {x : qa} (e : x ∈ zx) : inner ℝ (gradient w x) x = 0:=by
 rw [gradient,qaW,i.fderiv_self e]
private lemma zq.fderiv_smul {w : qa → ℝ} (j : zq w)
  {x : qa} (o : x ∈ zx) {t : ℝ} (r : 0 < t) (i : t • x ∈ zx) :
  fderiv ℝ w (t • x) = t⁻¹ • fderiv ℝ w x:=by
 have B : Continuous (fun y : qa => t • y):=continuous_id'.const_smul t
 have heq : (fun y => w (t • y)) =ᶠ[nhds x] w:=by
  filter_upwards [zR.mem_nhds o, B.continuousAt.eventually (zR.mem_nhds i)] with y u k
  exact j.smul_eq u r k
 have e:=(j.differentiableAt i).hasFDerivAt.comp x ((q0 x).const_smul t)
 have l : fderiv ℝ w x = t • fderiv ℝ w (t • x):=by
  have A:=((j.differentiableAt o).hasFDerivAt.congr_of_eventuallyEq heq).unique e
  ext v; simpa using qaY A v
 rw [l,qaq,qF r.ne',qao]
private lemma zq.gradient_smul {w : qa → ℝ} (j : zq w)
  {x : qa} (i : x ∈ zx) {t : ℝ} (k : 0 < t) (e : t • x ∈ zx) :
  gradient w (t • x) = t⁻¹ • gradient w x:=by
 simp only [gradient,j.fderiv_smul i k e,map_smul]
private lemma zq.snd_smul {w : qa → ℝ} (k : zq w)
  {x : qa} (o : x ∈ zx) {t : ℝ} (r : 0 < t) (i : t • x ∈ zx) :
  fderiv ℝ (fderiv ℝ w) (t • x) = t⁻¹^2 • fderiv ℝ (fderiv ℝ w) x:=by
 have G : Continuous (fun y : qa => t • y):=continuous_id'.const_smul t
 have heq : (fun y => fderiv ℝ w (t • y)) =ᶠ[nhds x] fun y => t⁻¹ • fderiv ℝ w y:=by
  filter_upwards [zR.mem_nhds o, G.continuousAt.eventually (zR.mem_nhds i)] with y A l
  exact k.fderiv_smul A r l
 have e:=(k.differentiableAt_fderiv i).hasFDerivAt.comp x ((q0 x).const_smul t)
 have j:=(k.differentiableAt_fderiv o).hasFDerivAt.const_smul t⁻¹
 have B:=(j.congr_of_eventuallyEq heq).unique e
 ext v₁ v₂
 have u:=qaY (qaY B v₁) v₂
 simp only [smul_apply,comp_apply, ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] at u ⊢
 have D : t ≠ 0:=r.ne'
 calc
  fderiv ℝ (fderiv ℝ w) (t • x) v₁ v₂
   = t⁻¹ * (t * fderiv ℝ (fderiv ℝ w) (t • x) v₁ v₂):=by field_simp
  _ = t⁻¹ * (t⁻¹ * fderiv ℝ (fderiv ℝ w) x v₁ v₂):=by rw [u]
  _ = t⁻¹^2 * fderiv ℝ (fderiv ℝ w) x v₁ v₂:=by ring
private lemma zq.snd_symm {w : qa → ℝ} (k : zq w) {x : qa} (j : x ∈ zx) (i e : qa) :
  fderiv ℝ (fderiv ℝ w) x i e = fderiv ℝ (fderiv ℝ w) x e i :=
 (k.contDiffAt2 j).isSymmSndFDerivAt (by simp) i e
private lemma zq.snd_self_left {w : qa → ℝ} (j : zq w) {x : qa} (i : x ∈ zx) (v : qa) :
  fderiv ℝ (fderiv ℝ w) x x v = -fderiv ℝ w x v:=by
 rw [j.snd_symm i]; have o:=((j.differentiableAt_fderiv i).hasFDerivAt).clm_apply (q0 x)
 have e : (fun y => fderiv ℝ w y (id y)) =ᶠ[nhds x] fun _ => (0 : ℝ):=by
  filter_upwards [zR.mem_nhds i] with y k using j.fderiv_self k
 have l:=qaY (o.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq e)) v
 simp only [add_apply,comp_apply,ContinuousLinearMap.flip_apply,
  ContinuousLinearMap.id_apply,zero_apply,id_eq] at l
 linarith
private lemma zq.snd_self_self {w : qa → ℝ} (i : zq w)
  {x : qa} (e : x ∈ zx) : fderiv ℝ (fderiv ℝ w) x x x = 0:=by
 rw [i.snd_self_left e,i.fderiv_self e,neg_zero]
private lemma zq.comp_orth {w : qa → ℝ} (e : zq w)
  (Q : qa ≃ₗᵢ[ℝ] qa) : zq (w ∘ Q):=by
 refine ⟨e.1.comp Q.toContinuousLinearEquiv.contDiff.contDiffOn fun x k => ?_,?_⟩
 · change (1 : ℝ) / 4 < ‖Q x‖; rwa [Q.norm_map]
 · intro t u i j; simp only [Function.comp_apply,map_smul]
   exact e.2 t (Q u) (by rw [zG,Q.norm_map,zG.mp i]) j
private lemma zq.contOn_snd {w : qa → ℝ} (e : zq w) :
  qr (fderiv ℝ (fderiv ℝ w)) zx:=by
 have i : qo ℝ 2 w zx:=e.1.of_le (WithTop.coe_le_coe.mpr le_top)
 have j : qo ℝ 1 (fderiv ℝ w) zx := i.fderiv_of_isOpen zR (by norm_num)
 exact (j.fderiv_of_isOpen zR (m:=0) (by norm_num)).continuousOn
private lemma zq.continuousOn_sphere {w : qa → ℝ} (e : zq w) :
  qr w (qc) :=
 e.1.continuousOn.mono fun _ => z0
private lemma zq.continuousOn_gradient {w : qa → ℝ} (e : zq w) :
  qr (gradient w) (qc):=by
 have j : qo ℝ 1 w zx:=e.1.of_le (WithTop.coe_le_coe.mpr le_top)
 have i : qr (fderiv ℝ w) zx :=
  (j.fderiv_of_isOpen zR (m:=0) (by norm_num)).continuousOn
 exact (qg.continuous.comp_continuousOn i).mono fun _ => z0
private lemma zq.continuousOn_lap {w : qa → ℝ} (e : zq w) :
  qr (ze w) (qc):=by
 refine (qae _ fun i _ => ?_).mono fun _ => z0
 let ev1:=ContinuousLinearMap.apply ℝ (qa →L[ℝ] ℝ) (zc i)
 let ev2:=ContinuousLinearMap.apply ℝ ℝ (zc i)
 exact (ev2.continuous.comp ev1.continuous).comp_continuousOn e.contOn_snd
private noncomputable def za (θ e : ℝ) : qa := zQ (sin θ * cos e) (sin θ * sin e) (cos θ)
private lemma zaf (θ e : ℝ) : za θ e ∈ qc:=by
 rw [zG]
 have i : ‖za θ e‖^2 = 1:=by
  rw [zam]; simp only [za,z3,z4,z5]
  calc
   (sin θ * cos e)^2 + (sin θ * sin e)^2 + cos θ^2
    = sin θ^2 * (sin e^2 + cos e^2) + cos θ^2:=by ring
   _ = sin θ^2 + cos θ^2:=by rw [q3,qak]
   _ = 1:=q3 θ
 nlinarith [qD (za θ e)]
private lemma zcc : Continuous (fun p : ℝ × ℝ => za p.1 p.2) := zb5
  ((continuous_sin.comp qP).mul (continuous_cos.comp qQ))
  ((continuous_sin.comp qP).mul (continuous_sin.comp qQ))
  (continuous_cos.comp qP)
private lemma zc1 (θ : ℝ) :
  Function.Periodic (za θ) (2 * pi):=fun e => by
 ext i; fin_cases i <;> simp [za,zQ,cos_add_two_pi,sin_add_two_pi]
private noncomputable def zb (f : qa → ℝ) : ℝ :=
 ∫ θ in (0 : ℝ)..Real.pi,(∫ φ in (0 : ℝ)..(2 * pi),f (za θ φ)) * sin θ
private lemma zaX {f : qa → ℝ} (e : qr f (qc)) :
  Continuous (fun p : ℝ × ℝ => f (za p.1 p.2)) :=
 e.comp_continuous zcc fun p => zaf p.1 p.2
private lemma za0 {f : qa → ℝ} (e : qr f (qc)) :
  Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * pi),f (za θ φ)) :=
 intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (zaX e) 0 (2 * pi)
private lemma zcd {h : qa → ℝ} (j : qr h (qc)) : Tendsto (fun η : ℝ => ∫ θ in η..(pi - η),
   (∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ)
   (nhds 0) (nhds (zb h)):=by
 have e : Continuous (fun θ => (∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ) := (za0 j).mul qR
 have i : Continuous (fun x => ∫ θ in (0 : ℝ)..x,
   (∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ) :=
  continuous_primitive (fun _ _ => e.intervalIntegrable _ _) 0
 have heq : (fun η => ∫ θ in η..(pi - η), (∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ) =
   fun η => (∫ θ in (0 : ℝ)..(pi - η), (∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ) -
   (∫ θ in (0 : ℝ)..η,(∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ):=by
  ext η; symm; rw [sub_eq_iff_eq_add,add_comm]
  exact (qaS (e.intervalIntegrable _ _) (e.intervalIntegrable _ _)).symm
 rw [heq]
 have k : Continuous (fun η => (∫ θ in (0 : ℝ)..(pi - η),
    (∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ) -
   (∫ θ in (0 : ℝ)..η,(∫ φ in (0 : ℝ)..(2 * pi),h (za θ φ)) * sin θ)) :=
  (i.comp (continuous_const.sub qS)).sub i
 simpa [zb] using (k.continuousAt (x:=0)).tendsto
private lemma z9 {f g : qa → ℝ} (i : qr f (qc)) (e : qr g (qc)) :
  zb (fun u => f u + g u) = zb f + zb g:=by
 unfold zb
 have j : ∀ θ,(∫ φ in (0 : ℝ)..(2 * pi),f (za θ φ) + g (za θ φ)) =
   (∫ φ in (0 : ℝ)..(2 * pi),f (za θ φ)) +
   (∫ φ in (0 : ℝ)..(2 * pi),g (za θ φ)):=fun θ =>
  qaK (((zaX i).comp (Continuous.prodMk_right θ)).intervalIntegrable _ _)
   (((zaX e).comp (Continuous.prodMk_right θ)).intervalIntegrable _ _)
 simp_rw [j,add_mul]
 exact qaK (((za0 i).mul qR).intervalIntegrable _ _) (((za0 e).mul qR).intervalIntegrable _ _)
private lemma zK (c : ℝ) (f : qa → ℝ) :
  zb (fun u => c * f u) = c * zb f:=by
 unfold zb; simp_rw [qaM,qaj,qaM]
private lemma zbu {f g : qa → ℝ} (i : qr f (qc)) (e : qr g (qc)) :
  zb (fun u => f u - g u) = zb f - zb g:=by
 have h:=z9 i (g:=fun u => (-1 : ℝ) * g u) (continuousOn_const.mul e); rw [zK] at h
 convert h using 1 <;> ring_nf
private lemma zaR {k : Type*} (s : Finset k) (f : k → qa → ℝ) (j : ∀ i ∈ s,qr (f i) (qc)) :
  zb (fun u => ∑ i ∈ s,f i u) = ∑ i ∈ s,zb (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [zb]
 | insert a s ha ih =>
  simp_rw [sum_insert ha]
  rw [z9 (j a (mem_insert_self a s)) (qae s fun i e => j i (mem_insert_of_mem e)),
   ih fun i e => j i (mem_insert_of_mem e)]
private lemma zaA {f : qa → ℝ}
  (j : ∀ u ∈ qc,0 ≤ f u) : 0 ≤ zb f :=
 qaO pi_pos.le fun θ e => qai (qaO (by positivity) fun i _ => j _ (zaf θ i)) (q2 e)
private lemma zas {f g : qa → ℝ} (k : qr f (qc)) (j : qr g (qc))
  (e : ∀ u ∈ qc,f u ≤ g u) : zb f ≤ zb g:=by
 have h:=zaA (f:=fun u => g u - f u) fun u i => sub_nonneg.mpr (e u i); rw [zbu j k] at h; linarith
private lemma zei {f : qa → ℝ} (e : qr f (qc)) :
  |zb f| ≤ zb (fun u => |f u|):=by
 refine abs_le.mpr ⟨?_,zas e e.abs fun u _ => le_abs_self _⟩
 have h:=zas (f:=fun u => (-1 : ℝ) * |f u|) (continuousOn_const.mul e.abs) e
  fun u _ => by simpa using neg_abs_le (f u)
 rw [zK] at h; linarith
private lemma zT {f g : qa → ℝ}
  (h : ∀ u ∈ qc,f u = g u) : zb f = zb g:=by
 unfold zb; simp_rw [h _ (zaf _ _)]
private lemma zc2 {A B C : ℝ} (k : 0 ≤ A)
  (i : ∀ t : ℝ,0 ≤ t^2 * A + 2 * t * B + C) : B^2 ≤ A * C:=by
 rcases eq_or_lt_of_le k with hA0 | hAp
 · have e : B = 0:=by
    by_contra j; have h:=i (-(C + 1) / (2 * B))
    rw [← hA0,qal,zero_add, show 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) by field_simp] at h
    linarith
   rw [e,← hA0]; simp
 · have h:=qai hAp.le (i (-B / A))
   have l : A * ((-B / A)^2 * A + 2 * (-B / A) * B + C) = A * C - B^2:=by
    have : A ≠ 0:=hAp.ne'; field_simp; ring
   linarith
private lemma za1 {f g : qa → ℝ} (j : qr f (qc)) (i : qr g (qc)) : zb (fun u => f u * g u)^2 ≤
   zb (fun u => f u^2) * zb (fun u => g u^2):=by
 refine zc2 (zaA fun _ _ => qE _) fun t => ?_
 have r : 0 ≤ zb (fun u => (t * f u + g u)^2):=zaA fun _ _ => qE _
 have l : qr (fun u => t^2 * f u^2) (sphere 0 1) := continuousOn_const.mul (j.pow 2)
 have k : qr (fun u => (2 * t) * (f u * g u)) (sphere 0 1) := continuousOn_const.mul (j.mul i)
 have o : qr (fun u => g u^2) (sphere 0 1):=i.pow 2
 have e : (fun u => (t * f u + g u)^2) =
   fun u => (t^2 * f u^2 + (2 * t) * (f u * g u)) + g u^2:=by ext u; ring
 rw [e,z9 (f:=fun u => t^2 * f u^2 + (2 * t) * (f u * g u))
  (g:=fun u => g u^2) (l.add k) o,
  z9 (f:=fun u => t^2 * f u^2) (g:=fun u => (2 * t) * (f u * g u)) l k,
  zK,zK] at r
 linarith
private lemma zc3 {a b : ℝ} (e : a ≤ b) {f g : ℝ → ℝ} (l : qr f (Icc a b)) (k : qr g (Icc a b)) :
  (∫ x in a..b,f x * g x)^2 ≤ (∫ x in a..b,f x^2) * (∫ x in a..b,g x^2):=by
 have j : ∀ {h : ℝ → ℝ},qr h (Icc a b) →
   qk h volume a b:=fun u =>
  (uIcc_of_le e ▸ u : qr _ (uIcc a b)).intervalIntegrable
 refine zc2 (qaO e fun _ _ => qE _) fun t => ?_
 have A : 0 ≤ ∫ x in a..b,(t * f x + g x)^2 := qaO e fun _ _ => qE _
 have r : qk (fun x => t^2 * f x^2) volume a b := j (continuousOn_const.mul (l.pow 2))
 have o : qk (fun x => (2 * t) * (f x * g x)) volume a b := j (continuousOn_const.mul (l.mul k))
 have w : qk (fun x => g x^2) volume a b:=j (k.pow 2)
 have i : (fun x => (t * f x + g x)^2) =
   fun x => (t^2 * f x^2 + (2 * t) * (f x * g x)) + g x^2:=by ext x; ring
 rw [i,qaK (r.add o) w, qaK r o,qaM, qaM] at A; linarith
private lemma zaH {a b : ℝ} {F f : ℝ → ℝ} (i : ∀ x ∈ uIcc a b,qj F (f x) x)
  (e : qr f (uIcc a b)) : (∫ x in a..b,f x) = F b - F a :=
 qaR i e.intervalIntegrable
private lemma za2 : zb (fun _ => (1 : ℝ)) = 4 * pi:=by
 unfold zb
 have e : (∫ θ in (0 : ℝ)..Real.pi,sin θ) = 2:=by
  rw [zaH (F:=fun t => -cos t) (fun t _ => (qY t).neg.congr_deriv (by ring))
   continuous_sin.continuousOn]
  norm_num
 simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
  intervalIntegral.integral_const_mul,e]
 ring
private lemma zc4 (i j : Fin 3) :
  zb (fun u => u i * u j) = if i = j then 4 * pi / 3 else 0:=by
 have r : (∫ θ in (0 : ℝ)..Real.pi,sin θ^3) = (4 : ℝ) / 3:=by
  rw [zaH (F:=fun t => cos t^3 / 3 - cos t) (f:=fun θ => sin θ^3)
   (fun θ _ => ((((qY θ).pow 3).div_const 3).sub (qY θ)).congr_deriv <| by
    calc
     3 * cos θ^2 * -sin θ / 3 - -sin θ
      = sin θ * (1 - cos θ^2):=by ring
     _ = sin θ^3:=by
       rw [show 1 - cos θ^2 = sin θ^2 by
        linarith [q3 θ]]; ring)
   (continuous_sin.pow 3).continuousOn]; norm_num
 have o : (∫ θ in (0 : ℝ)..Real.pi,cos θ^2 * sin θ) = (2 : ℝ) / 3:=by
  rw [zaH (F:=fun t => -(cos t^3 / 3))
   (f:=fun θ => cos θ^2 * sin θ)
   (fun θ _ => ((((qY θ).pow 3).div_const 3).neg).congr_deriv (by ring))
   ((continuous_cos.pow 2).mul qR).continuousOn]; norm_num
 have A : (∫ e in (0 : ℝ)..(2 * pi),cos e^2) = pi:=by
  rw [zaH (F:=fun t => t / 2 + sin t * cos t / 2)
   (f:=fun e => cos e^2) (fun e _ => (((qU e).div_const 2).add
    (((qX e).mul (qY e)).div_const 2)).congr_deriv
    (by linarith [q3 e]))
   (continuous_cos.pow 2).continuousOn]; simp
 have I : (∫ e in (0 : ℝ)..(2 * pi),sin e^2) = pi:=by
  have J : (∫ e in (0 : ℝ)..(2 * pi),sin e^2 + cos e^2) =
    2 * pi:=by simp [sin_sq_add_cos_sq]
  have N : qk (fun e => sin e^2) volume 0 (2 * pi) := (continuous_sin.pow 2).intervalIntegrable _ _
  have M : qk (fun e => cos e^2) volume 0 (2 * pi) := (continuous_cos.pow 2).intervalIntegrable _ _
  rw [qaK N M,A] at J; linarith
 have l : (∫ e in (0 : ℝ)..(2 * pi),cos e * sin e) = 0:=by
  rw [zaH (F:=fun t => sin t^2 / 2) (f:=fun e => cos e * sin e)
   (fun e _ => (((qX e).pow 2).div_const 2).congr_deriv (by ring))
   (continuous_cos.mul qR).continuousOn]; simp
 have B : (∫ e in (0 : ℝ)..(2 * pi),cos e) = 0:=by
  rw [zaH (fun e _ => qX e) continuous_cos.continuousOn]; simp
 have w : (∫ e in (0 : ℝ)..(2 * pi),sin e) = 0:=by
  rw [zaH (F:=fun t => -cos t) (fun e _ => (qY e).neg.congr_deriv (by ring))
   continuous_sin.continuousOn]; simp
 have k : ∀ (f : qa → ℝ) (a b : ℝ → ℝ), (∀ θ e,f (za θ e) = a θ * b e) → zb f =
   (∫ e in (0 : ℝ)..(2 * pi),b e) * (∫ θ in (0 : ℝ)..Real.pi,a θ * sin θ):=by
  intro f a b h; unfold zb
  rw [qaQ fun θ _ => by
   rw [qaQ fun e _ => h θ e,qaM, mul_comm (a θ),qaj],qaM]
 have H : ∀ θ e,za θ e 0 = sin θ * cos e:=fun _ _ => z3 _ _ _
 have G : ∀ θ e,za θ e 1 = sin θ * sin e:=fun _ _ => z4 _ _ _
 have D : ∀ θ e,za θ e 2 = cos θ:=fun _ _ => z5 _ _ _
 have K : (fun θ => sin θ^2 * sin θ) = fun θ => sin θ^3:=by ext; ring
 fin_cases i <;> fin_cases j <;> dsimp
 · rw [k _ (fun θ => sin θ^2) (fun e => cos e^2)
    (fun θ e => by rw [H]; ring),A,K,r]; ring
 · rw [k _ (fun θ => sin θ^2) (fun e => cos e * sin e)
    (fun θ e => by rw [H,G]; ring),l,zero_mul]
 · rw [k _ (fun θ => sin θ * cos θ) cos
    (fun θ e => by rw [H,D]; ring),B,zero_mul]
 · rw [k _ (fun θ => sin θ^2) (fun e => cos e * sin e)
    (fun θ e => by rw [H,G]; ring),l,zero_mul]
 · rw [k _ (fun θ => sin θ^2) (fun e => sin e^2)
    (fun θ e => by rw [G]; ring),I,K,r]; ring
 · rw [k _ (fun θ => sin θ * cos θ) sin
    (fun θ e => by rw [G,D]; ring),w,zero_mul]
 · rw [k _ (fun θ => cos θ * sin θ) cos
    (fun θ e => by rw [H,D]; ring),B,zero_mul]
 · rw [k _ (fun θ => cos θ * sin θ) sin
    (fun θ e => by rw [G,D]; ring),w,zero_mul]
 · rw [k _ (fun θ => cos θ^2) (fun _ => (1 : ℝ))
    (fun θ _ => by rw [D]; ring),o]
   simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; ring
private noncomputable def zaa (p : qa) : qa:=p 0 • za (p 1) (p 2)
private def za3 : Set qa :=
 {p | (1 : ℝ) / 2 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < pi ∧ 0 < p 2 ∧ p 2 < 2 * pi}
private def zaI : Set qa:={x | (1 : ℝ) / 2 < ‖x‖ ∧ ‖x‖ < 1}
private lemma zce (p : qa) : ∃ L : qa →L[ℝ] qa,
   qi zaa L p ∧ LinearMap.det L.toLinearMap = p 0^2 * sin (p 1):=by
 let pr:=fun i : Fin 3 => qf i
 have e : ∀ i : Fin 3,qi (fun q : qa => q i) (pr i) p := fun i => (pr i).hasFDerivAt
 have l:=(qX (p 1)).comp_hasFDerivAt p (e 1); have u:=(qY (p 1)).comp_hasFDerivAt p (e 1)
 have o:=(qX (p 2)).comp_hasFDerivAt p (e 2); have r:=(qY (p 2)).comp_hasFDerivAt p (e 2)
 have D:=(((e 0).mul l).mul r).smul_const (zc 0); have B:=(((e 0).mul l).mul o).smul_const (zc 1)
 have A:=((e 0).mul u).smul_const (zc 2)
 have k : qi zaa _ p:=((D.add B).add A).congr_of_eventuallyEq (qaa fun q => by
   ext i; fin_cases i <;> simp [zaa,za,zQ,zc,mul_assoc])
 refine ⟨_,k,?_⟩
 let b:=(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
 rw [← LinearMap.det_toMatrix b,Matrix.det_fin_three]
 have w : ∀ (L : qa →L[ℝ] qa) (i j : Fin 3),
   LinearMap.toMatrix b b L.toLinearMap i j = L (zc j) i:=fun L i j => by
  simp [LinearMap.toMatrix_apply,b,zc]
 simp only [w,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
  Pi.mul_apply,Function.comp_apply,pr,zc,EuclideanSpace.coe_proj,
  PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,smul_eq_mul,
  Fin.isValue,Fin.reduceEq,↓reduceIte,mul_one,mul_zero,add_zero,zero_add]
 have t1 : cos (p 1)^2 = 1 - sin (p 1)^2:=by
  linarith [q3 (p 1)]
 have t2 : cos (p 2)^2 = 1 - sin (p 2)^2:=by
  linarith [q3 (p 2)]
 calc
  _ = p 0^2 * sin (p 1) *
   ((sin (p 1)^2 + cos (p 1)^2) * (sin (p 2)^2 + cos (p 2)^2)):=by
    ring
  _ = p 0^2 * sin (p 1):=by rw [t1,t2]; ring
private lemma zej : InjOn zaa za3:=by
 rintro p ⟨S,_,D,B,o,M⟩ q ⟨Q,_,l,k,j,J⟩ e
 have G : p 0 = q 0:=by
  have h:=congrArg norm e
  simp only [zaa,norm_smul,zG.mp (zaf _ _),mul_one, norm_eq_abs,abs_of_pos (by linarith : 0 < p 0),
   abs_of_pos (by linarith : 0 < q 0)] at h
  exact h
 have u : p 1 = q 1:=by
  have O : p 0 * cos (p 1) = q 0 * cos (q 1):=by
   simpa [zaa,za,z5] using congrArg (fun x : qa => x 2) e
  rw [G] at O
  exact Real.injOn_cos ⟨D.le,B.le⟩ ⟨l.le,k.le⟩ (mul_left_cancel₀ (by linarith : q 0 ≠ 0) O)
 have w : 0 < q 0 * sin (q 1) := mul_pos (by linarith) (q1 l k)
 have r : cos (p 2) = cos (q 2):=by
  have U : p 0 * (sin (p 1) * cos (p 2)) =
    q 0 * (sin (q 1) * cos (q 2)):=by
   simpa [zaa,za,z3] using congrArg (fun x : qa => x 0) e
  rw [G,u] at U; exact mul_left_cancel₀ w.ne' (by linarith)
 have I : sin (p 2) = sin (q 2):=by
  have T : p 0 * (sin (p 1) * sin (p 2)) =
    q 0 * (sin (q 1) * sin (q 2)):=by
   simpa [zaa,za,z4] using congrArg (fun x : qa => x 1) e
  rw [G,u] at T; exact mul_left_cancel₀ w.ne' (by linarith)
 have P : p 2 = q 2:=by
  by_cases N : p 2 ≤ pi
  · have K : q 2 ≤ pi:=by
     by_contra A
     linarith [q2 ⟨o.le,N⟩, Real.sin_neg_of_neg_of_neg_pi_lt (show q 2 - 2 * pi < 0 by linarith)
       (by linarith),Real.sin_sub_two_pi (q 2)]
    exact Real.injOn_cos ⟨o.le,N⟩ ⟨j.le,K⟩ r
  · have K : pi < q 2:=by
     by_contra A
     linarith [q2 ⟨j.le,le_of_not_gt A⟩,
      Real.sin_neg_of_neg_of_neg_pi_lt (show p 2 - 2 * pi < 0 by linarith)
       (by linarith),Real.sin_sub_two_pi (p 2)]
    have H : cos (2 * pi - p 2) = cos (2 * pi - q 2):=by
     simp [Real.cos_two_pi_sub,r]
    linarith [Real.injOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ H]
 ext i; fin_cases i <;> assumption
private lemma zek : EventuallyEq (MeasureTheory.ae volume)
   (zaa '' za3 : Set qa) zaI:=by
 have M : zaa '' za3 ⊆ zaI:=by
  rintro _ ⟨p,⟨O,N,_⟩,rfl⟩
  have T : ‖zaa p‖ = p 0:=by
   rw [zaa,qat,zG.mp (zaf _ _),qak, qB,qav (by linarith)]
  exact ⟨T ▸ O,T ▸ N⟩
 let S : Submodule ℝ qa := LinearMap.ker (qf (1 : Fin 3)).toLinearMap
 have P : S ≠ ⊤:=fun h => by
  have : zc 1 ∈ S:=h ▸ Submodule.mem_top; simp [S,zc] at this
 have H : zaI \ (zaa '' za3) ⊆ (S : Set qa):=by
  intro x ⟨⟨hxa,hxb⟩,hxnot⟩; change x 1 = 0; by_contra K; apply hxnot
  set r:=‖x‖
  have D : 0 < r:=by linarith
  have Z : x 0^2 + x 1^2 + x 2^2 = r^2:=(zam x).symm; have U : 0 < x 1^2:=sq_pos_of_ne_zero K
  have Q : -1 < x 2 / r ∧ x 2 / r < 1:=abs_lt.mp <| by
   rw [← sqrt_sq_eq_abs]; simpa using sqrt_lt_sqrt (qE _) (show (x 2 / r)^2 < 1 by
     rw [div_pow,div_lt_one (pow_pos D 2)]; nlinarith [qE (x 0)])
  set θ:=arccos (x 2 / r)
  have o : 0 < θ ∧ θ < pi:=⟨Real.arccos_pos.mpr Q.2,Real.arccos_lt_pi.mpr Q.1⟩
  have j : cos θ = x 2 / r:=Real.cos_arccos Q.1.le Q.2.le; set s:=r * sin θ
  have w : 0 < s:=mul_pos D (q1 o.1 o.2)
  have Y : s^2 = x 0^2 + x 1^2:=by
   have W:=q3 θ
   have hm : r^2 * (x 2 / r)^2 = x 2^2:=by field_simp
   rw [j] at W; dsimp [s]; nlinarith
  have k : -1 < x 0 / s ∧ x 0 / s < 1:=abs_lt.mp <| by
   rw [← sqrt_sq_eq_abs]; simpa using sqrt_lt_sqrt (qE _)
    (show (x 0 / s)^2 < 1 by rw [div_pow,div_lt_one (pow_pos w 2)]; linarith)
  set α:=arccos (x 0 / s)
  have u : 0 < α ∧ α < pi:=⟨Real.arccos_pos.mpr k.2,Real.arccos_lt_pi.mpr k.1⟩
  set l:=if 0 < x 1 then α else 2 * pi - α
  have e : sin α = |x 1| / s:=by
   rw [Real.sin_arccos,show 1 - (x 0 / s)^2 = (x 1 / s)^2 by field_simp; linarith,
    sqrt_sq_eq_abs,abs_div,qav w]
  have A : sin l = x 1 / s:=by
   simp only [l]; split_ifs with hp
   · rw [e,qav hp]
   · rw [Real.sin_two_pi_sub,e,abs_of_neg (qaI (le_of_not_gt hp) K),
      neg_div,neg_neg]
  have B : cos l = x 0 / s:=by
   simp only [l]; split_ifs
   · exact Real.cos_arccos k.1.le k.2.le
   · rw [show cos (2 * pi - α) = cos α from Real.cos_two_pi_sub α]
     exact Real.cos_arccos k.1.le k.2.le
  have J : 0 < l:=by simp only [l]; split_ifs <;> linarith [u.1,u.2]
  have I : l < 2 * pi:=by simp only [l]; split_ifs <;> linarith [u.1,u.2]
  refine ⟨zQ r θ l,⟨by simpa [z3] using hxa,by simpa [z3] using hxb,
   by simpa [z4] using o.1,by simpa [z4] using o.2,
   by simpa [z5] using J,by simpa [z5] using I⟩,?_⟩
  have V : zaa (zQ r θ l) = r • za θ l:=by
   simp [zaa,z3,z4,z5]
  rw [V]; ext i; fin_cases i
  · dsimp; rw [za,z3,B,← qaj]; exact mul_div_cancel₀ _ w.ne'
  · dsimp; rw [za,z4,A,← qaj]; exact mul_div_cancel₀ _ w.ne'
  · dsimp; rw [za,z5,j]; exact mul_div_cancel₀ _ D.ne'
 have G:=measure_mono_null H (Measure.addHaar_submodule volume S P)
 filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr G] with x X
 exact propext ⟨fun h => M h,fun h => by_contra fun T => X ⟨h,T⟩⟩
private lemma zc5 {f : qa → ℝ} (I : qr f (qc)) :
  (∫ x in zaI,f (zd x)) = ((7 : ℝ) / 24) * zb f:=by
 have u : ∀ i : Fin 3,Continuous (fun p : qa => p i) := fun i => (qf i).continuous
 have e : ql za3 := ((isOpen_lt qx (u 0)).inter <| (isOpen_lt (u 0) qx).inter <|
   (isOpen_lt qx (u 1)).inter <| (isOpen_lt (u 1) qx).inter <|
   (isOpen_lt qx (u 2)).inter (isOpen_lt (u 2) qx)).measurableSet
 rw [← MeasureTheory.setIntegral_congr_set zek,
  MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume e
   (fun p _ => (zce p).choose_spec.1.hasFDerivWithinAt) zej,
  setIntegral_congr_fun e fun p ⟨hp0,_,hp1a,hp1b,_,_⟩ => by
   have G : 0 < p 0:=by linarith
   have D:=(zce p).choose_spec.2
   have A : 0 < p 0^2 * sin (p 1) := mul_pos (pow_pos G 2) (q1 hp1a hp1b)
   have H : zd (zaa p) = za (p 1) (p 2):=by
    rw [zd,zaa,qat,zG.mp (zaf _ _), qak,qB,qav G,qaq,qF G.ne',qao]
   change |LinearMap.det ((zce p).choose).toLinearMap| *
    f (zd (zaa p)) = p 0^2 * (sin (p 1) * f (za (p 1) (p 2)))
   rw [D,qav A,H]; ring]
 let m1:=MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
 have e1 : MeasurePreserving m1:=PiLp.volume_preserving_toLp (Fin 3)
 let m0:=(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
 have e0 : MeasurePreserving m0 :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
 let m2:=(MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
 have e2 : MeasurePreserving m2 :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
 let I2 : Set (Fin 2 → ℝ):=univ.pi ![Ioo 0 pi,Ioo 0 (2 * pi)]
 rw [← e1.setIntegral_preimage_emb m1.measurableEmbedding,
  ← e0.setIntegral_preimage_emb m0.measurableEmbedding]
 have l : m0 ⁻¹' (m1 ⁻¹' za3) = Ioo ((1 : ℝ) / 2) 1 ×ˢ I2:=by
  ext ⟨r,w⟩
  simp only [za3,I2,m0,m1,Set.mem_preimage,Set.mem_prod,
   mem_Ioo,Set.mem_univ_pi,Fin.forall_fin_two,MeasurableEquiv.coe_toLp,
   MeasurableEquiv.piFinSuccAbove_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change (1 : ℝ) / 2 < r ∧ r < 1 ∧ 0 < w 0 ∧ w 0 < pi ∧ 0 < w 1 ∧ w 1 < 2 * pi ↔ _
  tauto
 rw [l]
 have o : (∫ q : ℝ × (Fin 2 → ℝ) in Ioo ((1 : ℝ) / 2) 1 ×ˢ I2,
   (m1 (m0 q)) 0^2 * (sin ((m1 (m0 q)) 1) * f (za ((m1 (m0 q)) 1) ((m1 (m0 q)) 2)))) =
   (∫ r in Ioo ((1 : ℝ) / 2) 1,r^2) *
   (∫ w in I2,sin (w 0) * f (za (w 0) (w 1))) :=
  setIntegral_prod_mul (fun r : ℝ => r^2) (fun w : Fin 2 → ℝ => sin (w 0) * f (za (w 0) (w 1))) _ _
 rw [o]
 congr 1
 · rw [← q4,
    ← qaP (by norm_num : (1 : ℝ) / 2 ≤ 1),
    zaH (F:=fun r => r^3 / 3) (f:=fun r => r^2)
     (fun r _ => (((qW 3 r).div_const 3).congr_deriv (by ring)))
     (continuous_pow 2).continuousOn]; norm_num
 · rw [← e2.setIntegral_preimage_emb m2.measurableEmbedding]
   have k : m2 ⁻¹' I2 = Ioo 0 pi ×ˢ Ioo 0 (2 * pi):=by
    ext ⟨a,b⟩; simp [I2,m2,Fin.forall_fin_two]
   rw [k]
   have B : IntegrableOn (fun p : ℝ × ℝ => f (za p.1 p.2) * sin p.1)
     (Ioo 0 pi ×ˢ Ioo 0 (2 * pi)) :=
    ((((zaX I).mul (continuous_sin.comp qP)).continuousOn).integrableOn_compact
     (isCompact_Icc.prod isCompact_Icc)).mono_set
     (prod_mono qaD qaD)
   have j : (∫ p : ℝ × ℝ in Ioo 0 pi ×ˢ Ioo 0 (2 * pi),
     (fun w : Fin 2 → ℝ => sin (w 0) * f (za (w 0) (w 1))) (m2 p)) =
     ∫ p : ℝ × ℝ in Ioo 0 pi ×ˢ Ioo 0 (2 * pi),
      f (za p.1 p.2) * sin p.1 :=
    setIntegral_congr_fun (measurableSet_Ioo.prod q7) fun ⟨_,_⟩ _ => mul_comm _ _
   rw [j,show (∫ p : ℝ × ℝ in Ioo 0 pi ×ˢ Ioo 0 (2 * pi), f (za p.1 p.2) * sin p.1) =
     ∫ θ in Ioo 0 pi,∫ φ in Ioo 0 (2 * pi), f (za θ φ) * sin θ from setIntegral_prod _ B,
    ← q4,zb,
    qaP pi_pos.le]
   refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
   rw [← q4, qaP (by positivity),integral_mul_const]
private lemma zcf {f : qa → ℝ} (k : qr f (qc))
  (Q : qa ≃ₗᵢ[ℝ] qa) : zb (f ∘ Q) = zb f:=by
 have i : qr (f ∘ Q) (qc) := k.comp Q.continuous.continuousOn fun u l => by
   rw [zG,Q.norm_map,zG.mp l]
 have e : Q ⁻¹' zaI = zaI:=by ext x; simp [zaI,Q.norm_map]
 have heq : (∫ x in zaI,(f ∘ Q) (zd x)) =
   (∫ x in zaI,f (zd x)):=by
  have j : (fun x => (f ∘ Q) (zd x)) = fun x => f (zd (Q x)):=by
   ext x; simp [zd,Q.norm_map,map_smul]
  rw [j]
  simpa [e] using Q.measurePreserving.setIntegral_preimage_emb
   Q.toHomeomorph.measurableEmbedding (fun x => f (zd x)) zaI
 linarith [zc5 i,zc5 k]
private noncomputable def zm (θ e : ℝ) : qa := zQ (cos θ * cos e) (cos θ * sin e) (-sin θ)
private noncomputable def zu (e : ℝ) : qa := zQ (-sin e) (cos e) 0
private lemma zc6 (θ e : ℝ) :
  qj (fun t => za t e) (zm θ e) θ :=
 zbK ((qX θ).mul_const _) ((qX θ).mul_const _) (qY θ)
private lemma zel (θ e : ℝ) :
  qj (fun t => zm t e) (-za θ e) θ:=by
 refine (zbK ((qY θ).mul_const _) ((qY θ).mul_const _) ((qX θ).neg)).congr_deriv ?_
 ext i; fin_cases i <;> simp [za,zQ,zc]
private lemma zc7 (θ e : ℝ) :
  qj (fun p => za θ p) (sin θ • zu e) e:=by
 refine (zbK ((qY e).const_mul _) ((qX e).const_mul _) (qZ e _)).congr_deriv ?_
 ext i; fin_cases i <;> simp [zu,zQ,zc]
private lemma zem (e : ℝ) :
  qj zu (zQ (-cos e) (-sin e) 0) e :=
 zbK ((qX e).neg.congr_deriv (by ring)) (qY e) (qZ e (0 : ℝ))
private lemma zc8 (θ e : ℝ) : ‖zm θ e‖ = 1 ∧ ‖zu e‖ = 1 ∧ inner ℝ (zm θ e) (zu e) = 0 ∧
  inner ℝ (zm θ e) (za θ e) = 0 ∧
  inner ℝ (zu e) (za θ e) = 0:=by
 have i : cos e^2 = 1 - sin e^2:=by linarith [q3 e]
 have j : cos θ^2 = 1 - sin θ^2:=by linarith [q3 θ]
 refine ⟨?_,?_, by simp only [zai,zm,zu,z3,z4,z5]; ring,
  by
   simp only [zai,zm,za,z3,z4,z5]
   calc
       _ = cos θ * sin θ * (sin e^2 + cos e^2 - 1):=by ring
       _ = 0:=by rw [i]; ring,
  by simp only [zai,zu,za,z3,z4,z5]; ring⟩
 · have k : ‖zm θ e‖^2 = 1:=by
    simp only [zam,zm,z3,z4,z5]
    calc
     _ = cos θ^2 * (sin e^2 + cos e^2) + sin θ^2:=by ring
     _ = 1:=by rw [i,j]; ring
   nlinarith [qD (zm θ e)]
 · have k : ‖zu e‖^2 = 1:=by
    simp only [zam,zu,z3,z4,z5,i]; ring
   nlinarith [qD (zu e)]
private lemma zc9 {w : qa → ℝ} (i : zq w) (θ e : ℝ) :
  qj (fun t => w (za t e)) (fderiv ℝ w (za θ e) (zm θ e)) θ :=
 (i.differentiableAt (z0 (zaf θ e))).hasFDerivAt.comp_hasDerivAt θ (zc6 θ e)
private lemma zen {w : qa → ℝ} (i : zq w) (θ e : ℝ) : qj (fun p => w (za θ p))
   (sin θ * fderiv ℝ w (za θ e) (zu e)) e :=
 ((i.differentiableAt (z0 (zaf θ e))).hasFDerivAt.comp_hasDerivAt e
  (zc7 θ e)).congr_deriv (by simp [map_smul,smul_eq_mul])
private noncomputable def zU (w : qa → ℝ) (θ e : ℝ) : ℝ := cos θ * fderiv ℝ w (za θ e) (zm θ e) +
 sin θ * fderiv ℝ (fderiv ℝ w) (za θ e) (zm θ e) (zm θ e)
private noncomputable def zaJ (w : qa → ℝ) (θ e : ℝ) : ℝ :=
 sin θ^2 * fderiv ℝ (fderiv ℝ w) (za θ e) (zu e) (zu e) -
 sin θ * cos θ * fderiv ℝ w (za θ e) (zm θ e)
private lemma zda {w : qa → ℝ} (i : zq w) (θ e : ℝ) :
  qj (fun t => sin t * fderiv ℝ w (za t e) (zm t e))
   (zU w θ e) θ:=by
 have j:=z0 (zaf θ e)
 have k : qj (fun t => fderiv ℝ w (za t e))
   (fderiv ℝ (fderiv ℝ w) (za θ e) (zm θ e)) θ :=
  (i.differentiableAt_fderiv j).hasFDerivAt.comp_hasDerivAt θ (zc6 θ e)
 refine ((qX θ).mul (k.clm_apply (zel θ e))).congr_deriv ?_
 change cos θ * fderiv ℝ w (za θ e) (zm θ e) + sin θ *
  (fderiv ℝ (fderiv ℝ w) (za θ e) (zm θ e) (zm θ e) + fderiv ℝ w (za θ e) (-za θ e)) = _
 rw [map_neg,i.fderiv_self j]; unfold zU; ring
private lemma zdb {w : qa → ℝ} (u : zq w) (θ e : ℝ) :
  qj (fun p => sin θ * fderiv ℝ w (za θ p) (zu p))
   (zaJ w θ e) e:=by
 have A:=z0 (zaf θ e)
 have B : qj (fun p => fderiv ℝ w (za θ p))
   (fderiv ℝ (fderiv ℝ w) (za θ e) (sin θ • zu e)) e :=
  (u.differentiableAt_fderiv A).hasFDerivAt.comp_hasDerivAt e (zc7 θ e)
 have D:=(B.clm_apply (zem e)).const_mul (sin θ)
 have j : zQ (-cos e) (-sin e) 0 =
   -(sin θ • za θ e + cos θ • zm θ e):=by
  have r : -cos e = -(sin θ * (sin θ * cos e) +
    cos θ * (cos θ * cos e)):=by
   linear_combination -cos e * (q3 θ).symm
  have o : -sin e = -(sin θ * (sin θ * sin e) +
    cos θ * (cos θ * sin e)):=by
   linear_combination -sin e * (q3 θ).symm
  ext i; fin_cases i
  · dsimp; rw [z3,za,zm,z3,z3]; exact r
  · dsimp; rw [z4,za,zm,z4,z4]; exact o
  · dsimp; rw [z5,za,zm,z5,z5]; ring
 refine D.congr_deriv ?_
 have l : fderiv ℝ (fderiv ℝ w) (za θ e) (sin θ • zu e) (zu e) =
   sin θ * fderiv ℝ (fderiv ℝ w) (za θ e) (zu e) (zu e):=by
  rw [qas,smul_apply,qar]
 have k : fderiv ℝ w (za θ e) (zQ (-cos e) (-sin e) 0) =
   -(cos θ * fderiv ℝ w (za θ e) (zm θ e)):=by
  rw [j,map_neg,map_add,qas,qas,u.fderiv_self A]; simp only [smul_eq_mul]; ring
 change sin θ * (fderiv ℝ (fderiv ℝ w) (za θ e) (sin θ • zu e) (zu e) +
  fderiv ℝ w (za θ e) (zQ (-cos e) (-sin e) 0)) = _
 rw [l,k]; unfold zaJ; ring
private lemma zdc {w : qa → ℝ} (k : zq w) {θ : ℝ} (o : sin θ ≠ 0) (e : ℝ) : sin θ * ze w (za θ e) =
   zU w θ e + (sin θ)⁻¹ * zaJ w θ e:=by
 set u:=za θ e; have l:=z0 (zaf θ e); have i:=zc8 θ e
 let Q:=zaO (zm θ e) (zu e) u i.1 i.2.1 (zG.mp (zaf θ e)) i.2.2.1 i.2.2.2.1 i.2.2.2.2
 have j : ze w u = fderiv ℝ (fderiv ℝ w) u (zm θ e) (zm θ e) +
   fderiv ℝ (fderiv ℝ w) u (zu e) (zu e):=by
  unfold ze
  rw [← zcb (fderiv ℝ (fderiv ℝ w) u) Q,sum_univ_three, zb7,zb8,zb9,k.snd_self_self l,qam]
 rw [j]; unfold zU zaJ; field_simp; ring
private lemma zeo {f g : qa → ℝ} (A : zq f) (θ e : ℝ) :
  inner ℝ (gradient f (za θ e)) (gradient g (za θ e)) =
   fderiv ℝ f (za θ e) (zm θ e) * fderiv ℝ g (za θ e) (zm θ e) +
   fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e):=by
 set u:=za θ e; have w:=z0 (zaf θ e); have j:=zc8 θ e
 let Q:=zaO (zm θ e) (zu e) u j.1 j.2.1 (zG.mp (zaf θ e)) j.2.2.1 j.2.2.2.1 j.2.2.2.2
 rw [← Q.symm.inner_map_map,zai]
 have k : ∀ (h : qa → ℝ) (i : Fin 3),
   Q.symm (gradient h u) i = fderiv ℝ h u (Q (zc i)):=fun h i => by
  rw [← zan (Q.symm (gradient h u)) i,← Q.inner_map_map,Q.apply_symm_apply, gradient,qaW]
 have r : Q (zc 0) = zm θ e:=zb7 ..; have o : Q (zc 1) = zu e:=zb8 ..; have l : Q (zc 2) = u:=zb9 ..
 rw [k f 0,k g 0,k f 1,k g 1,k f 2,k g 2,r,o,l, A.fderiv_self w,zero_mul,qam]
private lemma za4 : Continuous (fun p : ℝ × ℝ => zm p.1 p.2) := zb5
  ((continuous_cos.comp qP).mul (continuous_cos.comp qQ))
  ((continuous_cos.comp qP).mul (continuous_sin.comp qQ))
  (continuous_sin.comp qP).neg
private lemma zcg : Continuous (fun p : ℝ × ℝ => zu p.2) := zb5 (continuous_sin.comp qQ).neg
  (continuous_cos.comp qQ) qx
private lemma zaY {w : qa → ℝ} (e : zq w) {V : ℝ × ℝ → qa} (i : Continuous V) :
  Continuous (fun p : ℝ × ℝ => fderiv ℝ w (za p.1 p.2) (V p)):=by
 have heq : (fun p : ℝ × ℝ => fderiv ℝ w (za p.1 p.2) (V p)) =
   fun p => inner ℝ (gradient w (za p.1 p.2)) (V p):=by ext p; simp [gradient]
 rw [heq]; exact (e.continuousOn_gradient.comp_continuous zcc fun p => zaf p.1 p.2).inner i
private lemma zdd {w : qa → ℝ} (i : zq w) {V : ℝ × ℝ → qa} (e : Continuous V) :
  Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ w) (za p.1 p.2) (V p) (V p)):=by
 have j : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ w) (za p.1 p.2)) :=
  i.contOn_snd.comp_continuous zcc fun p => z0 (zaf p.1 p.2)
 have k : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ w) (za p.1 p.2) (V p)) :=
  isBoundedBilinearMap_apply.continuous.comp (j.prodMk e)
 exact isBoundedBilinearMap_apply.continuous.comp (k.prodMk e)
private lemma zbO {w : qa → ℝ} (e : zq w) :
  Continuous (fun p : ℝ × ℝ => zU w p.1 p.2) :=
 ((continuous_cos.comp qP).mul (zaY e za4)).add ((continuous_sin.comp qP).mul (zdd e za4))
private lemma zde {w : qa → ℝ} (e : zq w) :
  Continuous (fun p : ℝ × ℝ => zaJ w p.1 p.2) :=
 (((continuous_sin.comp qP).pow 2).mul (zdd e zcg)).sub (((continuous_sin.comp qP).mul
   (continuous_cos.comp qP)).mul (zaY e za4))
private lemma zbP {a b c d : ℝ} (j : a ≤ b) (i : c ≤ d) {h : ℝ → ℝ → ℝ}
  (k : qr (Function.uncurry h) (Icc a b ×ˢ Icc c d)) :
  (∫ x in a..b,∫ y in c..d,h x y) = ∫ y in c..d,∫ x in a..b,h x y:=by
 have e : Integrable (Function.uncurry h) ((volume.restrict (Ioc a b)).prod
    (volume.restrict (Ioc c d))):=by
  rw [Measure.prod_restrict]
  exact (k.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 simp only [integral_of_le j,integral_of_le i]; exact MeasureTheory.integral_integral_swap e
private lemma zch : (nhdsWithin (0 : ℝ) (Ioo 0 (pi / 2))).NeBot:=by
 rw [← mem_closure_iff_nhdsWithin_neBot,Metric.mem_closure_iff]; intro e i
 refine ⟨min (e / 2) (pi / 4),⟨by positivity,?_⟩,?_⟩
 · exact qaG (qaF _ _) (by linarith [pi_pos])
 · rw [dist_comm,qaC,qan,qav (by positivity)]; exact qaG (qaE _ _) (by linarith)
private lemma zdf {a b : ℝ} (F G dF dG : ℝ → ℝ)
  (l : Continuous F) (k : Continuous dF) (j : Continuous dG)
  (o : ∀ x ∈ uIcc a b,qj (fun t => F t * G t) (dF x + F x * dG x) x) :
  (∫ x in a..b,F x * dG x) = (F b * G b - F a * G a) - ∫ x in a..b,dF x:=by
 have i : qk dF volume a b:=k.intervalIntegrable a b
 have e : qk (fun x => F x * dG x) volume a b := (l.mul j).intervalIntegrable a b
 have h:=qaR (f:=fun t => F t * G t) o (i.add e); rw [qaK i e] at h; linarith
private lemma zag {F : ℝ → ℝ → ℝ} (e : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
  (θ : ℝ) : Continuous (F θ) :=
 e.comp (continuous_const.prodMk continuous_id')
private lemma zbv {F : ℝ → ℝ → ℝ} (i : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
  (e : ℝ) : Continuous (fun θ => F θ e) :=
 i.comp (continuous_id'.prodMk qx)
private lemma za5 {a b : ℝ} {h : ℝ → ℝ → ℝ} (e : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) :
  Continuous (fun x => ∫ y in a..b,h x y) :=
 intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=h) e a b
private lemma zdg {a b : ℝ} {h : ℝ → ℝ → ℝ} (e : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) :
  Continuous (fun y => ∫ x in a..b,h x y) :=
 intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  (f:=fun y x => h x y) (e.comp continuous_swap) a b
private lemma zdh {a b : ℝ} {h : ℝ → ℝ → ℝ} (e : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) :
  Continuous (fun x => ∫ y in a..b,h (pi - x) y) :=
 za5 (e.comp ((continuous_const.sub qP).prodMk qQ))
private lemma zbw {f g : qa → ℝ} (D : zq f) (A : zq g) : zb (fun u => f u * ze g u) =
   -zb (fun u => inner ℝ (gradient f u) (gradient g u)):=by
 let bdry : ℝ → ℝ → ℝ:=fun θ e => f (za θ e) * (sin θ * fderiv ℝ g (za θ e) (zm θ e))
 have r:=zaX D.continuousOn_sphere; have l:=zbO A; have H:=zde A
 have T : Continuous (fun p : ℝ × ℝ => f (za p.1 p.2) * zU g p.1 p.2) := r.mul l
 have I : Continuous (fun p : ℝ × ℝ => fderiv ℝ f (za p.1 p.2) (zu p.2) *
   fderiv ℝ g (za p.1 p.2) (zu p.2)) :=
  (zaY D zcg).mul (zaY A zcg)
 have N : Continuous (fun p : ℝ × ℝ => fderiv ℝ f (za p.1 p.2) (zm p.1 p.2) *
   fderiv ℝ g (za p.1 p.2) (zm p.1 p.2)) :=
  (zaY D za4).mul (zaY A za4)
 have P : Continuous (fun p : ℝ × ℝ => (fderiv ℝ f (za p.1 p.2) (zm p.1 p.2) *
    fderiv ℝ g (za p.1 p.2) (zm p.1 p.2)) * sin p.1) :=
  N.mul (continuous_sin.comp qP)
 have k : Continuous (fun p : ℝ × ℝ => bdry p.1 p.2) := (zaX D.continuousOn_sphere).mul
   ((continuous_sin.comp qP).mul (zaY A za4))
 have B : ∀ j ∈ Ioo (0 : ℝ) (pi / 2), (∫ θ in j..(pi - j),
    (∫ e in (0 : ℝ)..(2 * pi),f (za θ e) * ze g (za θ e)) * sin θ) =
   -(∫ θ in j..(pi - j), (∫ e in (0 : ℝ)..(2 * pi),
     inner ℝ (gradient f (za θ e)) (gradient g (za θ e))) * sin θ) +
   (∫ e in (0 : ℝ)..(2 * pi),bdry (pi - j) e - bdry j e):=by
  rintro j ⟨a6,a5⟩
  have M : j ≤ pi - j:=by linarith
  have K : (0 : ℝ) ≤ 2 * pi:=by positivity
  have G : ∀ θ ∈ uIcc j (pi - j), (∫ e in (0 : ℝ)..(2 * pi),f (za θ e) * ze g (za θ e)) * sin θ =
    (∫ e in (0 : ℝ)..(2 * pi),f (za θ e) * zU g θ e) -
    (∫ e in (0 : ℝ)..(2 * pi), fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e)) *
     sin θ:=by
   intro θ o; rw [uIcc_of_le M] at o
   have hs : sin θ ≠ 0 := (q1 (by linarith [o.1]) (by linarith [o.2])).ne'; rw [← qaN]
   have Z : ∀ e,f (za θ e) * ze g (za θ e) * sin θ = f (za θ e) * zU g θ e +
     (sin θ)⁻¹ * (f (za θ e) * zaJ g θ e):=fun e => by
    have a0:=zdc A hs e
    calc
     f (za θ e) * ze g (za θ e) * sin θ
      = f (za θ e) * (sin θ * ze g (za θ e)):=by ring
     _ = _:=by rw [a0]; ring
   have W:=zag (F:=fun t p => f (za t p)) r θ; have w:=zag (F:=zaJ g) H θ
   have O : Continuous (fun e => f (za θ e) * zaJ g θ e):=W.mul w
   have S:=zag (F:=fun t p => f (za t p) * zU g t p) T θ
   have a2:=S.intervalIntegrable (μ:=volume) 0 (2 * pi)
   have a1:=(O.const_mul (sin θ)⁻¹).intervalIntegrable
    (μ:=volume) 0 (2 * pi)
   rw [qaQ fun e _ => Z e, qaK a2 a1,qaM]
   have Q:=zag (F:=fun t p => fderiv ℝ f (za t p) (zu p) * fderiv ℝ g (za t p) (zu p)) I θ
   have V:=Q.const_mul (sin θ^2)
   have J:=zdf (a:=0) (b:=2 * pi) (fun e => f (za θ e))
    (fun e => sin θ * fderiv ℝ g (za θ e) (zu e))
    (fun e => sin θ^2 * (fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e)))
    (fun e => zaJ g θ e) W V w fun e _ =>
    ((zen D θ e).mul (zdb A θ e)).congr_deriv (by ring)
   have he : zu (2 * pi) = zu 0:=by
    ext i; fin_cases i <;> simp [zu,zQ]
   have U : za θ (2 * pi) = za θ 0:=by simpa using zc1 θ 0
   rw [U,he,sub_self,zero_sub,qaM] at J; rw [J]; field_simp; ring
  rw [qaQ G,qaL
   (f:=fun x => ∫ e in (0 : ℝ)..(2 * pi),f (za x e) * zU g x e)
   (g:=fun x => (∫ e in (0 : ℝ)..(2 * pi),
    fderiv ℝ f (za x e) (zu e) * fderiv ℝ g (za x e) (zu e)) *
    sin x)
   ((za5 (h:=fun θ e => f (za θ e) * zU g θ e) T).intervalIntegrable _ _)
   (((za5 (h:=fun θ e => fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e)) I).mul
    qR).intervalIntegrable _ _),
   zbP M K (h:=fun θ e => f (za θ e) * zU g θ e) T.continuousOn]
  have o : ∀ e,(∫ θ in j..(pi - j),f (za θ e) * zU g θ e) = (bdry (pi - j) e - bdry j e) -
    ∫ θ in j..(pi - j), (fderiv ℝ f (za θ e) (zm θ e) *
      fderiv ℝ g (za θ e) (zm θ e)) * sin θ:=fun e =>
   zdf (a:=j) (b:=pi - j) (fun θ => f (za θ e)) (fun θ => sin θ * fderiv ℝ g (za θ e) (zm θ e))
    (fun θ => (fderiv ℝ f (za θ e) (zm θ e) * fderiv ℝ g (za θ e) (zm θ e)) * sin θ)
    (fun θ => zU g θ e)
    (zbv (F:=fun t p => f (za t p)) r e)
    (zbv (F:=fun t p => (fderiv ℝ f (za t p) (zm t p) * fderiv ℝ g (za t p) (zm t p)) * sin t) P e)
    (zbv (F:=zU g) l e)
    fun θ _ => ((zc9 D θ e).mul (zda A θ e)).congr_deriv (by ring)
  rw [qaQ fun e _ => o e,qaL
   (f:=fun e => bdry (pi - j) e - bdry j e)
   (g:=fun e => ∫ θ in j..(pi - j), (fderiv ℝ f (za θ e) (zm θ e) *
     fderiv ℝ g (za θ e) (zm θ e)) * sin θ)
   (((zag (F:=bdry) k (pi - j)).sub
    (zag (F:=bdry) k j)).intervalIntegrable (μ:=volume) _ _)
   ((zdg (h:=fun θ e => (fderiv ℝ f (za θ e) (zm θ e) * fderiv ℝ g (za θ e) (zm θ e)) * sin θ)
    P).intervalIntegrable (μ:=volume) _ _),
   ← zbP M K (h:=fun θ e => (fderiv ℝ f (za θ e) (zm θ e) *
     fderiv ℝ g (za θ e) (zm θ e)) * sin θ) P.continuousOn]
  have a3 : (∫ θ in j..(pi - j), ∫ e in (0 : ℝ)..(2 * pi), (fderiv ℝ f (za θ e) (zm θ e) *
      fderiv ℝ g (za θ e) (zm θ e)) * sin θ) +
    (∫ θ in j..(pi - j), (∫ e in (0 : ℝ)..(2 * pi),
      fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e)) *
      sin θ) =
    ∫ θ in j..(pi - j), (∫ e in (0 : ℝ)..(2 * pi),
      inner ℝ (gradient f (za θ e)) (gradient g (za θ e))) * sin θ:=by
   have h1 : (∫ θ in j..(pi - j),∫ e in (0 : ℝ)..(2 * pi), (fderiv ℝ f (za θ e) (zm θ e) *
      fderiv ℝ g (za θ e) (zm θ e)) * sin θ) =
     ∫ θ in j..(pi - j), (∫ e in (0 : ℝ)..(2 * pi), fderiv ℝ f (za θ e) (zm θ e) *
        fderiv ℝ g (za θ e) (zm θ e)) * sin θ :=
    qaQ fun θ _ => qaN _ _
   rw [h1,← qaK
    (f:=fun θ => (∫ e in (0 : ℝ)..(2 * pi),
     fderiv ℝ f (za θ e) (zm θ e) * fderiv ℝ g (za θ e) (zm θ e)) *
     sin θ)
    (g:=fun θ => (∫ e in (0 : ℝ)..(2 * pi),
     fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e)) *
     sin θ)
    (((za5 (h:=fun θ e => fderiv ℝ f (za θ e) (zm θ e) * fderiv ℝ g (za θ e) (zm θ e))
     N).mul qR).intervalIntegrable (μ:=volume) _ _)
    (((za5 (h:=fun θ e => fderiv ℝ f (za θ e) (zu e) * fderiv ℝ g (za θ e) (zu e))
     I).mul qR).intervalIntegrable (μ:=volume) _ _)]
   refine qaQ fun θ _ => ?_
   rw [← add_mul,← qaK
    ((zag (F:=fun t p => fderiv ℝ f (za t p) (zm t p) *
     fderiv ℝ g (za t p) (zm t p)) N θ).intervalIntegrable _ _)
    ((zag (F:=fun t p => fderiv ℝ f (za t p) (zu p) *
     fderiv ℝ g (za t p) (zu p)) I θ).intervalIntegrable _ _)]
   congr 1; exact qaQ fun e _ => (zeo D θ e).symm
  linarith
 have a4 : Continuous (fun j => ∫ e in (0 : ℝ)..(2 * pi),
   bdry (pi - j) e - bdry j e) :=
  za5 (h:=fun j e => bdry (pi - j) e - bdry j e)
   ((k.comp ((continuous_const.sub qP).prodMk qQ)).sub k)
 have Y : Tendsto (fun j => ∫ e in (0 : ℝ)..(2 * pi),
   bdry (pi - j) e - bdry j e) (nhds 0) (nhds 0):=by
  simpa [bdry,sin_zero,sin_pi] using (a4.continuousAt (x:=0)).tendsto
 have hl:=zch
 have hL:=(zcd (D.continuousOn_sphere.mul A.continuousOn_lap)).mono_left
  (qac (s:=Ioo 0 (pi / 2)))
 have hR := ((zcd (D.continuousOn_gradient.inner A.continuousOn_gradient)).neg.add
  Y).mono_left (qac (s:=Ioo 0 (pi / 2)))
 rw [qam] at hR
 exact tendsto_nhds_unique hL (hR.congr' (eventually_nhdsWithin_of_forall fun j X => (B j X).symm))
private lemma zdi {f g : qa → ℝ} (i : zq f) (e : zq g) :
  zb (fun u => f u * ze g u) = zb (fun u => ze f u * g u):=by
 rw [zbw i e,zT (fun u _ => mul_comm (ze f u) (g u)), zbw e i,zT (fun u _ => qA _ _)]
private noncomputable def zC (θ : ℝ) : ℝ:=log ((1 - cos θ) / 2)
private lemma zbQ {θ : ℝ} (e : 0 < θ) (i : θ < pi) : cos θ < 1:=by
 rw [← cos_zero]; exact Real.strictAntiOn_cos ⟨le_refl 0,pi_pos.le⟩ ⟨e.le,i.le⟩ e
private lemma zdj {i : ℝ} (k : 0 < i) :
  qr zC (Icc i (pi - i)) :=
 continuousOn_log.comp (((continuous_const.sub continuous_cos).div_const 2).continuousOn)
  fun θ e => by
   have j:=zbQ (θ:=θ) (by linarith [e.1]) (by linarith [e.2])
   exact ne_of_gt (show 0 < (1 - cos θ) / 2 by linarith)
private lemma zep {θ : ℝ} (k : 0 < θ) (j : θ < pi) :
  qj zC (sin θ / (1 - cos θ)) θ:=by
 have e : 0 < (1 - cos θ) / 2:=by linarith [zbQ k j]
 have i : qj (fun t => (1 - cos t) / 2) (sin θ / 2) θ :=
  (((qY θ).const_sub 1).div_const 2).congr_deriv (by ring)
 exact (i.log e.ne').congr_deriv (by field_simp)
private lemma zeq {e : ℝ} (o : 0 < e) (D : e < pi / 2) :
  (∫ θ in e..(pi - e),zC θ^2 * sin θ) ≤ 4:=by
 let A : ℝ → ℝ:=fun s => 2 * (s * (log s^2 - 2 * log s + 2))
 let S : ℝ → ℝ:=fun t => (1 - cos t) / 2
 have r : ∀ {x : ℝ},0 < x → qj A (2 * log x^2) x:=fun {x} l => by
  have G:=hasDerivAt_log l.ne'
  refine (((qU x).mul (((G.pow 2).sub (G.const_mul 2)).add
   (qZ x (2 : ℝ)))).const_mul 2).congr_deriv ?_
  have : x ≠ 0:=l.ne'; dsimp; field_simp; ring
 have B : ∀ θ ∈ Icc e (pi - e),0 < S θ ∧ S θ ≤ 1:=fun θ i => by
  have K:=zbQ (θ:=θ) (by linarith [i.1]) (by linarith [i.2])
  exact ⟨by dsimp [S]; linarith,by dsimp [S]; linarith [neg_one_le_cos θ]⟩
 have k : e ≤ pi - e:=by linarith
 rw [zaH (F:=fun t => A (S t)) (f:=fun θ => zC θ^2 * sin θ) (fun θ i => by
   rw [uIcc_of_le k] at i
   have w : qj S (sin θ / 2) θ := (((qY θ).const_sub 1).div_const 2).congr_deriv (by ring)
   exact ((r (B θ i).1).comp θ w).congr_deriv (by dsimp [zC,S]; ring))
  (by rw [uIcc_of_le k]; exact ((zdj o).pow 2).mul
        continuous_sin.continuousOn)]
 have H : 0 ≤ A (S e):=qai (by norm_num) <|
  qai (B e ⟨le_refl _,k⟩).1.le (by nlinarith [qE (log (S e) - 1)])
 have j:=B (pi - e) ⟨k,le_refl _⟩
 have u : (∫ x in S (pi - e)..1,2 * log x^2) = A 1 - A (S (pi - e)) :=
  zaH (f:=fun x => 2 * log x^2) (fun x l => by
    rw [uIcc_of_le j.2] at l; exact r (qaH j.1 l.1))
   (by rw [uIcc_of_le j.2]; exact continuousOn_const.mul
         ((continuousOn_log.mono fun x l => (qaH j.1 l.1).ne').pow 2))
 have I : 0 ≤ ∫ x in S (pi - e)..1,2 * log x^2 := qaO j.2 fun _ _ => by positivity
 have J : A 1 = 4:=by simp [A]; norm_num
 linarith
private lemma zer : Tendsto (fun e : ℝ => zC e * sin e)
   (nhdsWithin 0 (Ioo 0 (pi / 2))) (nhds 0):=by
 have o : Tendsto (fun e : ℝ => 8 * sqrt (sin (e / 2)))
   (nhdsWithin 0 (Ioo 0 (pi / 2))) (nhds 0):=by
  have D : Continuous (fun e : ℝ => 8 * sqrt (sin (e / 2))) :=
   continuous_const.mul (continuous_sqrt.comp (continuous_sin.comp (continuous_id.div_const 2)))
  simpa using (D.continuousAt (x:=0)).tendsto.mono_left qac
 refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun e ⟨hη0,hη1⟩ => ?_) o
 set s:=sin (e / 2); have i : 0 < s:=q1 (by linarith) (by linarith)
 have H : (1 - cos e) / 2 = s^2:=by
  have : cos e = cos (2 * (e / 2)):=by ring_nf
  rw [this,cos_two_mul]; linarith [q3 (e / 2)]
 have G : sin e = 2 * s * cos (e / 2):=by
  have : sin e = sin (2 * (e / 2)):=by ring_nf
  rw [this,sin_two_mul]
 have w : zC e * sin e = 4 * cos (e / 2) * (s * log s):=by
  unfold zC; rw [H,Real.log_pow,G]; push_cast; ring
 have j : 0 < sqrt s:=sqrt_pos.mpr i
 have u : log s = 2 * log (sqrt s):=by
  have h:=Real.log_pow (sqrt s) 2; rw [sq_sqrt i.le] at h; push_cast at h; exact h
 have B : |log (sqrt s)| ≤ (sqrt s)⁻¹:=by
  have r : sqrt s ≤ 1:=Real.sqrt_le_one.mpr (sin_le_one _)
  have l : -(sqrt s)⁻¹ ≤ log (sqrt s):=by
   have:=Real.log_le_sub_one_of_pos (inv_pos.mpr j); rw [log_inv] at this; linarith
  have A : log (sqrt s) ≤ (sqrt s)⁻¹ :=
   (Real.log_le_sub_one_of_pos j).trans <| (show sqrt s - 1 ≤ 1 by linarith).trans
    (by simpa using inv_anti₀ j r)
  exact abs_le.mpr ⟨l,A⟩
 have k : |s * log s| ≤ 2 * sqrt s:=by
  rw [u,qay,qav i,qay,qav (by norm_num : (0 : ℝ) < 2)]
  calc
   s * (2 * |log (sqrt s)|) ≤ s * (2 * (sqrt s)⁻¹) :=
     qu (qu B (by norm_num)) i.le
   _ = 2 * (sqrt s^2 * (sqrt s)⁻¹):=by rw [sq_sqrt i.le]; ring
   _ = 2 * sqrt s:=by have:=j.ne'; field_simp
 rw [qB,w,qay,qay,qav (by norm_num : (0 : ℝ) < 4)]
 calc
  4 * |cos (e / 2)| * |s * log s|
   ≤ 4 * 1 * (2 * sqrt s):=qa5
    (qu (abs_cos_le_one _) (by norm_num))
    k (qax _) (by norm_num)
  _ = 8 * sqrt s:=by ring
private lemma zes {w : qa → ℝ} (B : zq w) : |4 * pi * w (zc 2) - zb w| ≤
   sqrt (8 * pi * zb (fun u => ze w u^2)):=by
 let gterm : ℝ → ℝ → ℝ:=fun θ e => zC θ * (sin θ * fderiv ℝ w (za θ e) (zm θ e)) -
   (1 + cos θ) * w (za θ e)
 let F : ℝ → ℝ:=fun η => (∫ e in (0 : ℝ)..(2 * pi),gterm (pi - η) e - gterm η e) -
  (∫ θ in η..(pi - η),(∫ e in (0 : ℝ)..(2 * pi),w (za θ e)) * sin θ)
 have Q:=zaY B za4; have N:=zaX B.continuousOn_sphere
 have U : ∀ η ∈ Ioo (0 : ℝ) (pi / 2),
   |F η| ≤ sqrt (8 * pi * zb (fun u => ze w u^2)):=by
  rintro η ⟨J,a6⟩
  have k : η ≤ pi - η:=by linarith
  have a4:=zdj J
  have K : ∀ θ ∈ uIcc η (pi - η), zC θ * sin θ * (∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e)) =
    ∫ e in (0 : ℝ)..(2 * pi),zC θ * zU w θ e:=fun θ j => by
   rw [uIcc_of_le k] at j; have hs : sin θ ≠ 0 := (q1 (by linarith [j.1]) (by linarith [j.2])).ne'
   rw [qaj,← qaM, show zC θ * (∫ e in (0 : ℝ)..(2 * pi), sin θ * ze w (za θ e)) =
     zC θ * (∫ e in (0 : ℝ)..(2 * pi),zU w θ e) from ?_,
    qaM]
   congr 1
   have T:=zag (F:=zU w) (zbO B) θ; have G:=zag (F:=zaJ w) (zde B) θ
   have D:=T.intervalIntegrable (μ:=volume) 0 (2 * pi)
   have r:=(G.const_mul (sin θ)⁻¹).intervalIntegrable
    (μ:=volume) 0 (2 * pi)
   rw [qaQ fun e _ => zdc B hs e, qaK D r,qaM, qaR
     (fun e _ => zdb B θ e) (G.intervalIntegrable _ _)]
   have he : zu (2 * pi) = zu 0:=by
    ext i; fin_cases i <;> simp [zu,zQ]
   have a7 : za θ (2 * pi) = za θ 0:=by simpa using zc1 θ 0
   rw [a7,he,sub_self,qal,qam]
  have av : F η = ∫ θ in η..(pi - η),zC θ * sin θ *
    (∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e)):=by
   have X : (0 : ℝ) ≤ 2 * pi:=by positivity
   rw [qaQ K,
    zbP k X (h:=fun θ e => zC θ * zU w θ e)
     ((a4.comp continuousOn_fst fun _ hp => hp.1).mul (zbO B).continuousOn)]
   have a3 : Continuous (fun p : ℝ × ℝ => w (za p.1 p.2) * sin p.1) :=
    N.mul (continuous_sin.comp qP)
   have ad : ∀ e,(∫ θ in η..(pi - η),zC θ * zU w θ e) = (gterm (pi - η) e - gterm η e) -
     ∫ θ in η..(pi - η),w (za θ e) * sin θ:=fun e => by
    have a1 : qr (fun θ => zU w θ e) (Icc η (pi - η)) :=
     (zbv (F:=zU w) (zbO B) e).continuousOn
    have af : qr (fun θ => zC θ * zU w θ e)
      (uIcc η (pi - η)):=by rw [uIcc_of_le k]; exact a4.mul a1
    have ac:=af.intervalIntegrable (μ:=volume); have a2:=zbv (F:=fun t p => w (za t p) * sin t) a3 e
    have ab:=a2.intervalIntegrable (μ:=volume) η (pi - η)
    have h:=qaR (f:=fun t => gterm t e)
     (f':=fun θ => zC θ * zU w θ e + w (za θ e) * sin θ)
     (fun θ j => by
      rw [uIcc_of_le k] at j
      have h0 : 0 < θ:=by linarith [j.1]
      have V : θ < pi:=by linarith [j.2]
      have au : 1 - cos θ ≠ 0:=by linarith [zbQ h0 V]
      have aq : sin θ^2 = (1 - cos θ) * (1 + cos θ):=by
       linarith [q3 θ]
      have aa : sin θ / (1 - cos θ) * sin θ = 1 + cos θ:=by
       rw [div_mul_eq_mul_div,← sq,aq,mul_div_cancel_left₀ _ au]
      have ax : qj (fun t => zC t * (sin t * fderiv ℝ w (za t e) (zm t e)))
        ((1 + cos θ) * fderiv ℝ w (za θ e) (zm θ e) +
         zC θ * zU w θ e) θ :=
       ((zep h0 V).mul (zda B θ e)).congr_deriv (by rw [← qaj,aa])
      have aw : qj (fun t => (1 + cos t) * w (za t e)) (-sin θ * w (za θ e) +
         (1 + cos θ) * fderiv ℝ w (za θ e) (zm θ e)) θ :=
       ((qY θ).const_add 1).mul (zc9 B θ e)
      exact (ax.sub aw).congr_deriv (by ring)) (ac.add ab)
    rw [qaK ac ab] at h; linarith
   have P : ∀ θ,Continuous (gterm θ):=fun θ => by
    have V:=zag (F:=fun t p => fderiv ℝ w (za t p) (zm t p)) Q θ
    have h2:=zag (F:=fun t p => w (za t p)) N θ
    exact ((V.const_mul (sin θ)).const_mul (zC θ)).sub (h2.const_mul (1 + cos θ))
   rw [qaQ fun e _ => ad e, qaL
     (f:=fun e => gterm (pi - η) e - gterm η e)
     (g:=fun e => ∫ θ in η..(pi - η),w (za θ e) * sin θ)
     (((P _).sub (P _)).intervalIntegrable (μ:=volume) _ _)
     ((zdg (h:=fun θ e => w (za θ e) * sin θ)
      a3).intervalIntegrable (μ:=volume) _ _),
    ← zbP k X (h:=fun θ e => w (za θ e) * sin θ) a3.continuousOn]
   dsimp [F]; congr 1
   exact (qaQ fun θ _ => qaN _ _).symm
  let lapInt : ℝ → ℝ:=fun θ => ∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e)
  have ay : F η = ∫ θ in η..(pi - η),zC θ * sin θ * lapInt θ:=av; rw [ay]
  have I : Continuous lapInt:=za0 B.continuousOn_lap
  have A : Continuous (fun θ => sqrt (sin θ)) := continuous_sqrt.comp qR
  have W:=zc3 k
   (f:=fun θ => zC θ * sqrt (sin θ))
   (g:=fun θ => sqrt (sin θ) * lapInt θ)
   (a4.mul A.continuousOn) (A.continuousOn.mul I.continuousOn)
  have a0 : (∫ θ in η..(pi - η),(zC θ * sqrt (sin θ)) * (sqrt (sin θ) * lapInt θ)) =
    ∫ θ in η..(pi - η),zC θ * sin θ * lapInt θ :=
   qaQ fun θ j => by
    rw [uIcc_of_le k] at j
    have hs : 0 ≤ sin θ := q2 ⟨by linarith [j.1],by linarith [j.2]⟩
    rw [show (zC θ * sqrt (sin θ)) * (sqrt (sin θ) * lapInt θ) =
     zC θ * sqrt (sin θ)^2 * lapInt θ by ring,sq_sqrt hs]
  have Z :
    (∫ θ in η..(pi - η),(zC θ * sqrt (sin θ))^2) ≤ 4:=by
   refine (qaQ fun θ j => ?_).trans_le (zeq J a6)
   rw [uIcc_of_le k] at j; rw [mul_pow,sq_sqrt (q2 ⟨by linarith [j.1],by linarith [j.2]⟩)]
  have Y : (∫ θ in η..(pi - η),(sqrt (sin θ) * ∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e))^2) ≤
    2 * pi * zb (fun u => ze w u^2):=by
   let H : ℝ → ℝ:=fun θ => (∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e)^2) * sin θ
   have S : Continuous H := (za0 (B.continuousOn_lap.pow 2)).mul qR
   have V : (∫ θ in η..(pi - η),(sqrt (sin θ) * ∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e))^2) ≤
     ∫ θ in η..(pi - η),(2 * pi) * H θ:=by
    refine integral_mono_on k ((((continuous_sqrt.comp qR).mul
      (za0 B.continuousOn_lap)).pow 2).intervalIntegrable _ _)
     ((S.const_mul _).intervalIntegrable _ _) fun θ j => ?_
    have hs : 0 ≤ sin θ := q2 ⟨by linarith [j.1],by linarith [j.2]⟩
    rw [mul_pow,sq_sqrt hs]
    have O:=zc3 (by positivity : (0 : ℝ) ≤ 2 * pi)
     (f:=fun _ => (1 : ℝ)) (g:=fun e => ze w (za θ e)) qw
     ((zaX B.continuousOn_lap).comp (Continuous.prodMk_right θ)).continuousOn
    simp only [one_mul,one_pow,intervalIntegral.integral_const,sub_zero, smul_eq_mul] at O
    have:=qu O hs
    dsimp [H]; linarith
   have h2 : (∫ θ in η..(pi - η),H θ) ≤ zb (fun u => ze w u^2):=by
    have a9 : ∀ θ ∈ Icc (0 : ℝ) pi,0 ≤ H θ:=fun θ j => qai (qaO (by positivity) fun _ _ => qE _)
      (q2 j)
    have aB:=qaS
     (S.intervalIntegrable (μ:=volume) 0 η)
     (S.intervalIntegrable (μ:=volume) η (pi - η))
    have aA:=qaS
     (S.intervalIntegrable (μ:=volume) 0 (pi - η))
     (S.intervalIntegrable (μ:=volume) (pi - η) pi)
    have aD : 0 ≤ ∫ θ in (0 : ℝ)..η,H θ := qaO J.le fun θ j => a9 θ ⟨j.1,by linarith [j.2]⟩
    have aC : 0 ≤ ∫ θ in (pi - η)..Real.pi,H θ := qaO (by linarith) fun θ j =>
      a9 θ ⟨by linarith [j.1],j.2⟩
    change (∫ θ in η..(pi - η),H θ) ≤ ∫ θ in (0 : ℝ)..Real.pi,H θ; linarith
   rw [qaM] at V; exact V.trans (qu h2 (by positivity))
  rw [a0] at W
  have az : 0 ≤ ∫ θ in η..(pi - η),
    (zC θ * sqrt (sin θ))^2 :=
   qaO k fun _ _ => qE _
  have a8 : 0 ≤ ∫ θ in η..(pi - η),(sqrt (sin θ) *
    ∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e))^2 :=
   qaO k fun _ _ => qE _
  have ap : (∫ θ in η..(pi - η),zC θ * sin θ * (∫ e in (0 : ℝ)..(2 * pi),ze w (za θ e)))^2 ≤
    8 * pi * zb (fun u => ze w u^2) :=
   calc
    _ ≤ _:=W
    _ ≤ 4 * (2 * pi * zb (fun u => ze w u^2)) :=
      qa5 Z Y a8 (by norm_num)
    _ = _:=by ring
  exact abs_le_sqrt ap
 let l:=nhdsWithin (0 : ℝ) (Ioo 0 (pi / 2)); have hl : l.NeBot:=zch
 have ao : Tendsto (fun η : ℝ => zC (pi - η) * sin (pi - η) * ∫ e in (0 : ℝ)..(2 * pi),
    fderiv ℝ w (za (pi - η) e) (zm (pi - η) e)) l (nhds 0):=by
  have D : qs (fun η : ℝ =>
    zC (pi - η) * sin (pi - η)) 0 :=
   ((Real.continuousAt_log (by simp [cos_pi])).comp (((continuous_const.sub (continuous_cos.comp
     (continuous_const.sub qS))).div_const 2).continuousAt)).mul
    (continuous_sin.comp (continuous_const.sub qS)).continuousAt
  have r : Continuous (fun η : ℝ => ∫ e in (0 : ℝ)..(2 * pi),
    fderiv ℝ w (za (pi - η) e) (zm (pi - η) e)) :=
   zdh (h:=fun t p => fderiv ℝ w (za t p) (zm t p)) Q
  have o : Tendsto (fun η : ℝ => zC (pi - η) * sin (pi - η) * ∫ e in (0 : ℝ)..(2 * pi),
     fderiv ℝ w (za (pi - η) e) (zm (pi - η) e)) (nhds 0)
    (nhds ((zC (pi - 0) * sin (pi - 0)) * ∫ e in (0 : ℝ)..(2 * pi),
      fderiv ℝ w (za (pi - 0) e) (zm (pi - 0) e))) :=
   D.tendsto.mul (r.continuousAt (x:=0)).tendsto
  rw [qan,sin_pi,qal,zero_mul] at o; exact o.mono_left qac
 have an : Tendsto (fun η : ℝ => zC η * sin η *
   ∫ e in (0 : ℝ)..(2 * pi),fderiv ℝ w (za η e) (zm η e)) l (nhds 0):=by
  have r : Continuous (fun η : ℝ => ∫ e in (0 : ℝ)..(2 * pi),
    fderiv ℝ w (za η e) (zm η e)) :=
   za5 (h:=fun η e => fderiv ℝ w (za η e) (zm η e)) Q
  have o:=zer.mul
   ((r.continuousAt (x:=0)).tendsto.mono_left qac)
  rwa [zero_mul] at o
 have am : Tendsto (fun η : ℝ => (1 + cos (pi - η)) *
   ∫ e in (0 : ℝ)..(2 * pi),w (za (pi - η) e)) l (nhds 0):=by
  have r : Continuous (fun η : ℝ =>
    ∫ e in (0 : ℝ)..(2 * pi),w (za (pi - η) e)) :=
   zdh (h:=fun t p => w (za t p)) N
  have D : Continuous (fun η : ℝ => 1 + cos (pi - η)) :=
   continuous_const.add (continuous_cos.comp (continuous_const.sub qS))
  have o:=(D.continuousAt (x:=0)).tendsto.mul (r.continuousAt (x:=0)).tendsto
  rw [show (1 + cos (pi - 0)) * (∫ e in (0 : ℝ)..(2 * pi),w (za (pi - 0) e)) = 0 by
   simp [cos_pi]] at o
  exact o.mono_left qac
 have al : Tendsto (fun η : ℝ => (1 + cos η) *
   ∫ e in (0 : ℝ)..(2 * pi),w (za η e)) l (nhds (4 * pi * w (zc 2))):=by
  have D : Continuous (fun η : ℝ => 1 + cos η):=continuous_const.add continuous_cos
  have r:=za0 B.continuousOn_sphere
  have ar : ∀ e,za 0 e = zc 2:=fun e => by
   ext i; fin_cases i <;> simp [za,zQ,zc]
  have o:=(D.continuousAt (x:=0)).tendsto.mul (r.continuousAt (x:=0)).tendsto
  have h0 : (1 + cos 0) * (∫ e in (0 : ℝ)..(2 * pi),w (za 0 e)) =
    4 * pi * w (zc 2):=by simp [ar]; ring
  rw [h0] at o; exact o.mono_left qac
 have M : ∀ θ : ℝ,(∫ e in (0 : ℝ)..(2 * pi),gterm θ e) = zC θ * sin θ *
    (∫ e in (0 : ℝ)..(2 * pi),fderiv ℝ w (za θ e) (zm θ e)) -
   (1 + cos θ) * (∫ e in (0 : ℝ)..(2 * pi),w (za θ e)):=fun θ => by
  have hd:=(zag (F:=fun t p => fderiv ℝ w (za t p) (zm t p))
   Q θ).intervalIntegrable (μ:=volume) 0 (2 * pi)
  have aj:=(zag (F:=fun t p => w (za t p))
   N θ).intervalIntegrable (μ:=volume) 0 (2 * pi)
  have ae : ∀ e ∈ uIcc (0 : ℝ) (2 * pi),gterm θ e = (zC θ * sin θ) * fderiv ℝ w (za θ e) (zm θ e) -
    (1 + cos θ) * w (za θ e):=fun _ _ => by dsimp [gterm]; ring
  rw [qaQ ae, qaL (hd.const_mul _) (aj.const_mul _), qaM,qaM]
 have P : ∀ θ : ℝ,Continuous (gterm θ):=fun θ => by
  have V:=zag (F:=fun t p => fderiv ℝ w (za t p) (zm t p)) Q θ
  have h2:=zag (F:=fun t p => w (za t p)) N θ
  exact ((V.const_mul (sin θ)).const_mul (zC θ)).sub (h2.const_mul (1 + cos θ))
 have ag : ∀ η : ℝ,F η = ((zC (pi - η) * sin (pi - η) * ∫ e in (0 : ℝ)..(2 * pi),
      fderiv ℝ w (za (pi - η) e) (zm (pi - η) e)) -
    (1 + cos (pi - η)) * ∫ e in (0 : ℝ)..(2 * pi),w (za (pi - η) e)) -
   ((zC η * sin η * ∫ e in (0 : ℝ)..(2 * pi),fderiv ℝ w (za η e) (zm η e)) -
    (1 + cos η) * ∫ e in (0 : ℝ)..(2 * pi),w (za η e)) -
   (∫ θ in η..(pi - η),
    (∫ e in (0 : ℝ)..(2 * pi),w (za θ e)) * sin θ):=fun η => by
  dsimp only [F]
  rw [qaL
   ((P (pi - η)).intervalIntegrable (μ:=volume) _ _)
   ((P η).intervalIntegrable (μ:=volume) _ _),M,M]
 have ak : Tendsto F l (nhds (4 * pi * w (zc 2) - zb w)):=by
  have h:=(((ao.sub am).sub (an.sub al)).sub ((zcd B.continuousOn_sphere).mono_left qac)).congr
   (fun η => (ag η).symm)
  rwa [show ((0 - 0) - (0 - 4 * pi * w (zc 2))) - zb w = 4 * pi * w (zc 2) - zb w by ring] at h
 exact le_of_tendsto ak.abs (eventually_nhdsWithin_of_forall U)
private lemma zet {w : qa → ℝ} (l : zq w) {v : qa} (G : v ∈ qc) :
  |w v| ≤ (sqrt (4 * pi))⁻¹ * sqrt (zb (fun u => w u^2)) +
   (sqrt (2 * pi))⁻¹ * sqrt (zb (fun u => ze w u^2)):=by
 let Q:=zaP v (zG.mp G); have i:=zes (l.comp_orth Q)
 have k : zb (fun u => ze (w ∘ Q) u^2) =
   zb (fun u => ze w u^2):=by
  rw [zT (g:=(fun u => ze w u^2) ∘ Q) fun u H => by
   have D : Q u ∈ zx:=by
    change (1 : ℝ) / 4 < ‖Q u‖; rw [Q.norm_map,zG.mp H]; norm_num
   simp [zee w Q u (l.contDiffAt2 D)],
   zcf (f:=fun u => ze w u^2) (l.continuousOn_lap.pow 2) Q]
 rw [show (w ∘ Q) (zc 2) = w v by simp [Q,zca],
  zcf l.continuousOn_sphere Q,k] at i
 have e : 0 < 4 * pi:=by positivity
 have o : 4 * pi * |w v| ≤ |zb w| +
   sqrt (8 * pi * zb (fun u => ze w u^2)):=by
  have K:=abs_add_le (4 * pi * w v - zb w) (zb w); rw [sub_add_cancel,qay,qav e] at K; linarith
 have r : |zb w| ≤
   sqrt (4 * pi) * sqrt (zb (fun u => w u^2)):=by
  have h:=za1 (f:=fun _ => (1 : ℝ)) qw l.continuousOn_sphere; simp only [one_mul,one_pow,za2] at h
  rw [← sqrt_mul e.le]; exact abs_le_sqrt h
 have j:=qu (o.trans (add_le_add_left r _)) (inv_nonneg.mpr e.le)
 rw [inv_mul_cancel_left₀ e.ne',mul_add] at j
 refine j.trans_eq ?_
 have B : (4 * pi)⁻¹ * sqrt (4 * pi) = (sqrt (4 * pi))⁻¹:=by
  have J : sqrt (4 * pi) ≠ 0:=(sqrt_pos.mpr e).ne'; have I:=sq_sqrt e.le; field_simp; linarith
 have A : (4 * pi)⁻¹ * sqrt (8 * pi) = (sqrt (2 * pi))⁻¹:=by
  rw [← sqrt_sq (show 0 ≤ (4 * pi)⁻¹ by positivity),
   ← sqrt_mul (by positivity),
   show (4 * pi)⁻¹^2 * (8 * pi) = (2 * pi)⁻¹ by
    have:=pi_ne_zero; field_simp; ring,Real.sqrt_inv]
 rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * pi),← qaj,← qaj,B,A]
private lemma zci {f : qa → ℝ} {x v : qa} (j : qp ℝ 2 f x) :
  qj (fun s : ℝ => fderiv ℝ f (x + s • v) v)
   (fderiv ℝ (fderiv ℝ f) x v v) 0:=by
 have k : qq ℝ (fderiv ℝ f) x :=
  ((j.fderiv_right (m:=1) (by norm_num)).differentiableAt qah)
 have e : qj (fun s : ℝ => x + s • v) v 0:=by
  simpa using ((qU (0 : ℝ)).smul_const v).const_add x
 have l : qj (fun s : ℝ => fderiv ℝ f (x + s • v)) (fderiv ℝ (fderiv ℝ f) x v) 0:=by
  have i : qi (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v):=by
   simpa using k.hasFDerivAt
  exact i.comp_hasDerivAt 0 e
 simpa using l.clm_apply (qZ (0 : ℝ) v)
private lemma zbR {f : qa → ℝ} {x : qa} (l : qp ℝ 2 f x) (i : Fin 3) :
  fderiv ℝ (fderiv ℝ f) x (zc i) (zc i) =
   deriv (deriv (fun s : ℝ => f (x + s • zc i))) 0:=by
 have k : deriv (fun s : ℝ => f (x + s • zc i)) =ᶠ[nhds (0 : ℝ)]
   fun s => fderiv ℝ f (x + s • zc i) (zc i):=by
  have u : Continuous (fun s : ℝ => x + s • zc i) := continuous_const.add (continuous_id'.smul qx)
  have e : ∀ᶠ y in nhds x,qq ℝ f y :=
   (l.eventually (by simp)).mono fun y o => o.differentiableAt (by norm_num)
  filter_upwards [u.continuousAt.eventually (by simpa using e)] with s r
  have j : qj (fun t : ℝ => x + t • zc i) (zc i) s:=by
   simpa using ((qU s).smul_const (zc i)).const_add x
  exact (r.hasFDerivAt.comp_hasDerivAt s j).deriv
 exact ((zci l).congr_of_eventuallyEq k).deriv.symm
private lemma zaS {f g : qa → ℝ} {x : qa} (o : qp ℝ 2 f x) (l : qp ℝ 2 g x) :
  ze (fun y => f y + g y) x = ze f x + ze g x:=by
 have r : fderiv ℝ (fun y => f y + g y) =ᶠ[nhds x] fun y => fderiv ℝ f y + fderiv ℝ g y:=by
  filter_upwards [o.eventually (by simp),l.eventually (by simp)] with y i e
  exact fderiv_add (i.differentiableAt (by norm_num)) (e.differentiableAt (by norm_num))
 have k:=((o.fderiv_right (m:=1) (by norm_num)).differentiableAt qah).hasFDerivAt
 have j:=((l.fderiv_right (m:=1) (by norm_num)).differentiableAt qah).hasFDerivAt; unfold ze
 rw [((k.add j).congr_of_eventuallyEq r).fderiv]; simp [sum_add_distrib]
private lemma zbx (c : ℝ) (f : qa → ℝ) (x : qa) :
  ze (fun y => c * f y) x = c * ze f x:=by
 have k : fderiv ℝ (c • f) = c • fderiv ℝ f:=fderiv_const_smul_field (f:=f) c
 have j : fderiv ℝ (c • fderiv ℝ f) x = c • fderiv ℝ (fderiv ℝ f) x:=by
  have e : fderiv ℝ (fun y => c • fderiv ℝ f y) x =
    (c • fderiv ℝ (fderiv ℝ f)) x :=
   congrFun (fderiv_const_smul_field (f:=fderiv ℝ f) c) x
  exact e
 change (∑ i : Fin 3,fderiv ℝ (fderiv ℝ (c • f)) x (zc i) (zc i)) = c * ze f x
 rw [k,j]; unfold ze; rw [mul_sum]; rfl
private lemma zbS {f g : qa → ℝ} {x : qa} (B : qp ℝ 2 f x) (A : qp ℝ 2 g x) :
  ze (fun y => f y * g y) x =
   ze f x * g x + 2 * inner ℝ (gradient f x) (gradient g x) + f x * ze g x:=by
 have e : ∀ i : Fin 3, fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x (zc i) (zc i) =
   fderiv ℝ (fderiv ℝ f) x (zc i) (zc i) * g x +
   2 * (fderiv ℝ f x (zc i) * fderiv ℝ g x (zc i)) +
   f x * fderiv ℝ (fderiv ℝ g) x (zc i) (zc i):=fun i => by
  have I : Continuous (fun s : ℝ => x + s • zc i) := continuous_const.add (continuous_id'.smul qx)
  have o : ∀ᶠ s : ℝ in nhds (0 : ℝ),qj (fun t => f (x + t • zc i))
    (fderiv ℝ f (x + s • zc i) (zc i)) s:=by
   filter_upwards [I.continuousAt.eventually (by simpa using B.eventually (by simp))] with s r
   exact (r.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
    (by simpa using ((qU s).smul_const (zc i)).const_add x)
  have k : ∀ᶠ s : ℝ in nhds (0 : ℝ),qj (fun t => g (x + t • zc i))
    (fderiv ℝ g (x + s • zc i) (zc i)) s:=by
   filter_upwards [I.continuousAt.eventually (by simpa using A.eventually (by simp))] with s r
   exact (r.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
    (by simpa using ((qU s).smul_const (zc i)).const_add x)
  have D : deriv (fun t => f (x + t • zc i) * g (x + t • zc i)) =ᶠ[nhds (0 : ℝ)]
    fun s => fderiv ℝ f (x + s • zc i) (zc i) * g (x + s • zc i) +
     f (x + s • zc i) * fderiv ℝ g (x + s • zc i) (zc i):=by
   filter_upwards [o,k] with s H G using (H.mul G).deriv
  have l : qj (fun t : ℝ => f (x + t • zc i)) (fderiv ℝ f x (zc i)) 0:=by
   simpa using o.self_of_nhds
  have j : qj (fun t : ℝ => g (x + t • zc i)) (fderiv ℝ g x (zc i)) 0:=by
   simpa using k.self_of_nhds
  have H:=(zci (v:=zc i) B).mul j; have G:=l.mul (zci (v:=zc i) A)
  rw [zbR (B.mul A) i,((H.add G).congr_of_eventuallyEq D).deriv]
  simp only [zero_smul,add_zero]; ring
 have u : inner ℝ (gradient f x) (gradient g x) =
   ∑ i : Fin 3,fderiv ℝ f x (zc i) * fderiv ℝ g x (zc i):=by
  have w : ∀ (h : qa → ℝ) (i : Fin 3),gradient h x i = fderiv ℝ h x (zc i) :=
   fun h i => by rw [← zan (gradient h x) i,gradient,
    qaW]
  rw [zai,sum_univ_three]; simp only [w]
 simp only [ze,e,sum_add_distrib,← sum_mul,← mul_sum,u]
private def zz (a b c : ℕ) (x : qa) : ℝ:=x 0^a * x 1^b * x 2^c
private lemma zaT (a b c : ℕ) {n : WithTop ℕ∞} :
  ContDiff ℝ n (zz a b c) :=
 (((qf (0 : Fin 3)).contDiff.pow a).mul ((qf (1 : Fin 3)).contDiff.pow b)).mul
  ((qf (2 : Fin 3)).contDiff.pow c)
private lemma zby (a b c : ℕ) : ze (zz a b c) = fun x =>
   ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) * zz (a - 2) b c x +
   ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) * zz a (b - 2) c x +
   ((c : ℝ) * ((c - 1 : ℕ) : ℝ)) * zz a b (c - 2) x:=by
 have e : ∀ (m : ℕ) (z : ℝ),
   deriv (deriv (fun s : ℝ => (z + s)^m)) 0 = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * z^(m - 2):=by
  intro m z
  have l : deriv (fun s : ℝ => (z + s)^m) = fun s => (m : ℝ) * (z + s)^(m - 1):=by
   ext s; exact (((qU s).const_add z).pow m).deriv.trans (by simp)
  have j : qj (fun s : ℝ => (m : ℝ) * (z + s)^(m - 1))
    ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * (z + 0)^(m - 2))) 0:=by
   simpa [Nat.sub_sub] using (((qU (0 : ℝ)).const_add z).pow (m - 1)).const_mul (m : ℝ)
  rw [l,j.deriv,qam,qaj]
 ext x
 unfold ze
 rw [sum_univ_three,zbR (zaT a b c).contDiffAt 0, zbR (zaT a b c).contDiffAt 1,
  zbR (zaT a b c).contDiffAt 2]
 have u : (fun s : ℝ => zz a b c (x + s • zc 0)) =
   fun s => (x 0 + s)^a * (x 1^b * x 2^c):=by
  ext s; simp [zz,zc,mul_assoc]
 have r : (fun s : ℝ => zz a b c (x + s • zc 1)) =
   fun s => (x 1 + s)^b * (x 0^a * x 2^c):=by
  ext s; simp [zz,zc]; ring
 have o : (fun s : ℝ => zz a b c (x + s • zc 2)) =
   fun s => (x 2 + s)^c * (x 0^a * x 1^b):=by
  ext s; simp [zz,zc]; ring
 have i : ∀ (g : ℝ → ℝ) (k : ℝ),deriv (deriv (fun s => g s * k)) 0 = deriv (deriv g) 0 * k :=
  fun g k => by
   have : deriv (fun s => g s * k) = fun s => deriv g s * k :=
    funext fun _ => deriv_mul_const_field k
   rw [this,deriv_mul_const_field]
 rw [u,r,o,i,i,i,e,e,e]; simp only [zz]; ring
private def zy (d : ℕ) : Submodule ℝ (qa → ℝ) :=
 span ℝ {f | ∃ a b c : ℕ,a + b + c = d ∧ f = zz a b c}
private lemma zaK {a b c d : ℕ} (h : a + b + c = d) :
  zz a b c ∈ zy d :=
 subset_span ⟨a,b,c,h,rfl⟩
private lemma zeu (d : ℕ) : Module.Finite ℝ (zy d):=by
 classical
 let S : Finset (ℕ × ℕ × ℕ) := range (d + 1) ×ˢ (range (d + 1) ×ˢ range (d + 1))
 have e : {f | ∃ a b c : ℕ,a + b + c = d ∧ f = zz a b c} ⊆
   (S.image fun t => zz t.1 t.2.1 t.2.2 : Set (qa → ℝ)):=by
  rintro _ ⟨a,b,c,_,rfl⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a,b,c),?_,rfl⟩)
  simp only [S,Finset.mem_product,Finset.mem_range]; exact ⟨by omega,by omega,by omega⟩
 exact Module.Finite.span_of_finite ℝ ((Finset.finite_toSet _).subset e)
private lemma zV {d : ℕ} {P : qa → ℝ} (e : P ∈ zy d)
  {n : WithTop ℕ∞} : ContDiff ℝ n P:=by
 induction e using span_induction with
 | mem _ hf => rcases hf with ⟨a,b,c,_,rfl⟩; exact zaT a b c
 | zero => exact qT
 | add _ _ _ _ h1 h2 => exact h1.add h2
 | smul _ _ _ h => exact contDiff_const.smul h
private lemma zdk {d : ℕ} {P : qa → ℝ} (e : P ∈ zy d)
  (t : ℝ) (x : qa) : P (t • x) = t^d * P x:=by
 induction e using span_induction with
 | mem _ hf =>
  rcases hf with ⟨a,b,c,rfl,rfl⟩; simp only [zz,PiLp.smul_apply,smul_eq_mul,pow_add]; ring
 | zero => simp
 | add f g _ _ hf hg => simp [hf,hg,mul_add]
 | smul c f _ hf => simp [hf]; ring
private lemma zdl {d : ℕ} {P : qa → ℝ} (i : P ∈ zy d)
  (x : qa) : fderiv ℝ P x x = (d : ℝ) * P x:=by
 have k : qq ℝ P x :=
  (zV (n:=1) i).contDiffAt.differentiableAt qah
 have e : qi P (fderiv ℝ P x) ((1 : ℝ) • x):=by simpa using k.hasFDerivAt
 have j : qj (fun t : ℝ => P (t • x)) (fderiv ℝ P x x) 1 :=
  e.comp_hasDerivAt 1 (by simpa using (qU (1 : ℝ)).smul_const x)
 have l : qj (fun t : ℝ => t^d * P x) ((d : ℝ) * P x) 1:=by
  simpa using (qW d (1 : ℝ)).mul_const (P x)
 have heq : (fun t : ℝ => P (t • x)) = fun t => t^d * P x := funext fun t => zdk i t x
 rw [heq] at j; exact j.unique l
private lemma zdm {i e : ℕ} {P : qa → ℝ} {Q : qa → ℝ} (D : P ∈ zy i) (B : Q ∈ zy e) :
  (fun x => P x * Q x) ∈ zy (i + e):=by
 induction D using span_induction with
 | mem f hf =>
  rcases hf with ⟨u,o,k,A,rfl⟩
  induction B using span_induction with
  | mem g hg =>
   rcases hg with ⟨r,l,j,w,rfl⟩
   have heq : (fun x => zz u o k x * zz r l j x) =
     zz (u + r) (o + l) (k + j):=by
    ext x; simp only [zz,pow_add]; ring
   rw [heq]; exact zaK (by omega)
  | zero => convert (zy (i + e)).zero_mem using 1; ext; simp
  | add g₁ g₂ _ _ h1 h2 =>
   convert (zy (i + e)).add_mem h1 h2 using 1; ext x; dsimp; ring
  | smul c g _ hg =>
   convert (zy (i + e)).smul_mem c hg using 1; ext x; dsimp; ring
 | zero => convert (zy (i + e)).zero_mem using 1; ext; simp
 | add f₁ f₂ _ _ h1 h2 =>
  convert (zy (i + e)).add_mem h1 h2 using 1; ext x; dsimp; ring
 | smul c f _ hf =>
  convert (zy (i + e)).smul_mem c hf using 1; ext x; dsimp; ring
private lemma zcj {d : ℕ} (k : d < 2) {P : qa → ℝ}
  (i : P ∈ zy d) : ze P = 0:=by
 induction i using span_induction with
 | mem f hf =>
  rcases hf with ⟨a,b,c,_,rfl⟩; rw [zby]
  have e : ∀ m : ℕ,m < 2 → (m : ℝ) * ((m - 1 : ℕ) : ℝ) = 0:=fun m j => by
   have : m = 0 ∨ m = 1:=by omega
   rcases this with rfl | rfl <;> simp
  ext x; simp [e a (by omega),e b (by omega),e c (by omega)]
 | zero => ext x; simp [ze]
 | add f g hf hg h1 h2 =>
  ext x; change ze (fun y => f y + g y) x = 0
  rw [zaS (zV hf).contDiffAt (zV hg).contDiffAt,h1,h2]; simp
 | smul r f _ h1 =>
  ext x; change ze (fun y => r * f y) x = 0; rw [zbx,h1]; simp
private lemma zck {d : ℕ} {P : qa → ℝ} (k : P ∈ zy d) :
  ze P ∈ zy (d - 2):=by
 by_cases o : d < 2
 · rw [zcj o k]; exact Submodule.zero_mem _
 induction k using span_induction with
 | mem f hf =>
  rcases hf with ⟨a,b,c,_,rfl⟩; rw [zby]
  have e : ∀ (m a' b' c' : ℕ),(2 ≤ m → a' + b' + c' = d - 2) →
    (fun x => ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * zz a' b' c' x) ∈
     zy (d - 2):=fun m a' b' c' l => by
   by_cases j : 2 ≤ m
   · exact Submodule.smul_mem _ _ (zaK (l j))
   · have i : (m : ℝ) * ((m - 1 : ℕ) : ℝ) = 0:=by
      have : m = 0 ∨ m = 1:=by omega
      rcases this with rfl | rfl <;> simp
     convert (zy (d - 2)).zero_mem using 1; ext; simp [i]
  exact Submodule.add_mem _ (Submodule.add_mem _ (e a (a - 2) b c fun _ => by omega)
    (e b a (b - 2) c fun _ => by omega))
   (e c a b (c - 2) fun _ => by omega)
 | zero =>
  rw [show ze (0 : qa → ℝ) = 0 by ext x; simp [ze]]
  exact Submodule.zero_mem _
 | add f g hf hg h1 j =>
  rw [show ze (f + g) = ze f + ze g from funext fun x => zaS (zV hf).contDiffAt (zV hg).contDiffAt]
  exact Submodule.add_mem _ h1 j
 | smul r f _ h1 =>
  rw [show ze (r • f) = r • ze f from funext fun x => zbx r f x]; exact Submodule.smul_mem _ r h1
private lemma zcl (j d : ℕ) {P : qa → ℝ} (e : P ∈ zy d) :
  ze^[j] P ∈ zy (d - 2 * j):=by
 induction j generalizing d P with
 | zero => simpa using e
 | succ j ih =>
  rw [Function.iterate_succ_apply,show d - 2 * (j + 1) = (d - 2) - 2 * j by omega]
  exact ih (d - 2) (zck e)
private lemma zdn {j d : ℕ} (h : d < 2 * j) {P : qa → ℝ}
  (e : P ∈ zy d) : ze^[j] P = 0:=by
 rcases j with _ | j
 · omega
 · rw [Function.iterate_succ_apply']; exact zcj (d:=d - 2 * j) (by omega) (zcl j d e)
private noncomputable def zL (P : qa → ℝ) (x : qa) : ℝ:=‖x‖^2 * P x
private lemma zev : (fun x : qa => ‖x‖^2) ∈ zy 2:=by
 have heq : (fun x : qa => ‖x‖^2) =
   zz 2 0 0 + zz 0 2 0 + zz 0 0 2:=by
  ext x; rw [zam]; simp [zz]
 rw [heq]; exact Submodule.add_mem _ (Submodule.add_mem _ (zaK rfl) (zaK rfl)) (zaK rfl)
private lemma zbd {k : ℕ} {R : qa → ℝ} (e : R ∈ zy k) :
  zL R ∈ zy (k + 2):=by
 rw [Nat.add_comm]; exact zdm zev e
private lemma zdo {k : ℕ} {R : qa → ℝ} (l : R ∈ zy k) :
  ze (zL R) = zL (ze R) + ((4 * (k : ℝ) + 6)) • R:=by
 ext x
 unfold zL; rw [zbS zcY.contDiffAt (zV l).contDiffAt]
 have e : ze (fun y : qa => ‖y‖^2) x = 6:=by
  have heq : (fun y : qa => ‖y‖^2) =
    fun y => (zz 2 0 0 y + zz 0 2 0 y) + zz 0 0 2 y:=by
   ext y; rw [zam]; simp [zz]
  rw [heq,zaS ((zaT 2 0 0).add (zaT 0 2 0)).contDiffAt (zaT 0 0 2).contDiffAt,
   zaS (zaT 2 0 0).contDiffAt (zaT 0 2 0).contDiffAt,
   zby,zby,zby]
  simp [zz]; norm_num
 have j : gradient (fun y : qa => ‖y‖^2) x = (2 : ℝ) • x:=by
  apply ext_inner_right ℝ; intro v; rw [gradient,qaW,(zcX x).fderiv]; simp [inner_smul_left]
 have i : inner ℝ ((2 : ℝ) • x) (gradient R x) = 2 * ((k : ℝ) * R x):=by
  rw [qL,qa0,qA,gradient, qaW,zdl l x]
 rw [e,j,i]; dsimp; ring
private lemma zew {k : ℕ} {R : qa → ℝ} (o : R ∈ zy k) : ∀ j : ℕ,1 ≤ j → 2 * (j - 1) ≤ k →
   ze^[j] (zL R) =
   zL (ze^[j] R) +
    ((j : ℝ) * (4 * (k : ℝ) + 10 - 4 * (j : ℝ))) • ze^[j - 1] R:=by
 intro j A i
 induction j with
 | zero => omega
 | succ m ih =>
  rcases m with _ | m
  · simp only [zero_add,Nat.sub_self,Function.iterate_one,Function.iterate_zero,id_eq,
     Nat.cast_one]
    rw [zdo o]; congr 2; ring
  · have r:=ih (by omega) (by omega); simp only [Nat.add_sub_cancel] at r i ⊢
    rw [Function.iterate_succ_apply' ze (m + 1),r]
    have u : ze^[m + 1] R ∈ zy (k - 2 * (m + 1)) := zcl (m + 1) k o
    have w : ze^[m] R ∈ zy (k - 2 * m):=zcl m k o
    set cm : ℝ:=((m + 1 : ℕ) : ℝ) * (4 * (k : ℝ) + 10 - 4 * ((m + 1 : ℕ) : ℝ))
    have l : ze (zL (ze^[m + 1] R) + cm • ze^[m] R) =
      ze (zL (ze^[m + 1] R)) + cm • ze (ze^[m] R):=by
     ext x
     rw [show zL (ze^[m + 1] R) + cm • ze^[m] R =
      fun y => zL (ze^[m + 1] R) y + cm * ze^[m] R y from rfl,
      zaS (f:=zL (ze^[m + 1] R))
       (g:=fun y => cm * ze^[m] R y)
       (zV (zbd u)).contDiffAt
       (zV (Submodule.smul_mem _ cm w)).contDiffAt,
      zbx]; rfl
    rw [l,zdo u,← Function.iterate_succ_apply' ze m,
     ← Function.iterate_succ_apply' ze (m + 1),add_assoc,← add_smul]
    have e : ((k - 2 * (m + 1) : ℕ) : ℝ) = (k : ℝ) - 2 * ((m + 1 : ℕ) : ℝ):=by
     rw [Nat.cast_sub i]; push_cast; ring
    rw [e]; congr 2; dsimp only [cm]; push_cast; ring
private lemma zex (d : ℕ) {P : qa → ℝ} (J : P ∈ zy d) : ∃ H ∈ zy d,ze H = 0 ∧
   ((d < 2 ∧ P = H) ∨ (2 ≤ d ∧ ∃ Q ∈ zy (d - 2),P = H + zL Q)):=by
 by_cases W : d < 2
 · exact ⟨P,J,zcj W J,Or.inl ⟨W,rfl⟩⟩
 have N : 2 ≤ d:=by omega
 set k:=d - 2
 have M : k + 2 = d:=by omega
 let T : zy k →ₗ[ℝ] zy k :=
  { toFun:=fun R => ⟨ze (zL R.1),by
     simpa using zck (zbd R.2)⟩
    map_add':=fun i e => Subtype.ext <| funext fun x => by
     have h : zL (i.1 + e.1) =
       fun y => zL i.1 y + zL e.1 y:=by
      ext y; simp [zL,mul_add]
     change ze (zL (i.1 + e.1)) x = _
     rw [h]; exact zaS (zV (zbd i.2)).contDiffAt
      (zV (zbd e.2)).contDiffAt
    map_smul':=fun c R => Subtype.ext <| funext fun x => by
     have h : zL (c • R.1) = fun y => c * zL R.1 y:=by
      ext y; simp [zL]; ring
     change ze (zL (c • R.1)) x = _
     rw [h,zbx]; rfl }
 have G : Function.Injective T:=by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]; intro R Z
  have O : ze (zL R.1) = 0:=congrArg Subtype.val Z
  have o : ∀ m : ℕ,ze^[k + 1 - m] R.1 = 0:=by
   intro m
   induction m with
   | zero => exact zdn (by omega) R.2
   | succ m ih =>
    by_cases X : m ≤ k
    · set j:=k + 1 - m
      have w : 1 ≤ j:=by omega
      have l : k + 1 - (m + 1) = j - 1:=by omega
      rw [l]
      by_cases D : 2 * (j - 1) ≤ k
      · have A:=zew R.2 j w D
        have B : ze^[j] (zL R.1) = 0:=by
         rw [show j = (j - 1) + 1 by omega,Function.iterate_succ_apply,O]
         clear A ih; induction (j - 1) with
         | zero => rfl
         | succ n ihn =>
          rw [Function.iterate_succ_apply',ihn]; ext x; simp [ze]
        have K : zL (ze^[j] R.1) = 0:=by
         rw [show ze^[j] R.1 = 0 from ih]; ext x; simp [zL]
        rw [B,K,zero_add] at A
        have Y : (j : ℝ) * (4 * (k : ℝ) + 10 - 4 * (j : ℝ)) ≠ 0:=by
         have h1 : (1 : ℝ) ≤ (j : ℝ):=by exact_mod_cast w
         have h2 : 2 * ((j : ℝ) - 1) ≤ (k : ℝ):=by
          have : (2 * (j - 1) : ℕ) ≤ k:=D
          have I : ((2 * (j - 1) : ℕ) : ℝ) ≤ (k : ℝ):=by exact_mod_cast this
          rw [Nat.cast_mul,Nat.cast_sub w] at I; simpa using I
         exact mul_ne_zero (by linarith) (by linarith)
        exact (smul_eq_zero.mp A.symm).resolve_left Y
      · exact zdn (by omega) R.2
    · have : k + 1 - (m + 1) = 0:=by omega
      have : k + 1 - m = 0:=by omega
      simpa [‹k + 1 - (m + 1) = 0›,‹k + 1 - m = 0›] using ih
  exact Subtype.ext (by simpa using o (k + 1))
 have V : Module.Finite ℝ (zy k):=zeu k
 have r : Function.Surjective T:=LinearMap.injective_iff_surjective.mp G
 rcases r ⟨ze P,zck J⟩ with ⟨⟨Q,U⟩,S⟩; have u : ze (zL Q) = ze P:=congrArg Subtype.val S
 refine ⟨P - zL Q, Submodule.sub_mem _ J (M ▸ zbd U),?_, Or.inr ⟨N,Q,U,by ext x; simp⟩⟩
 ext x
 have l : P - zL Q = fun y => P y + (-1 : ℝ) * zL Q y:=by
  ext y; simp [sub_eq_add_neg]
 rw [l,zaS (zV J).contDiffAt (contDiff_const.mul (zV (zbd U))).contDiffAt, zbx,u]; simp
private def zao (e : ℕ) (H : qa → ℝ) : Prop := H ∈ zy e ∧ ze H = 0
private lemma zey : ∀ (d : ℕ) {P : qa → ℝ},P ∈ zy d → ∃ H : ℕ → qa → ℝ,(∀ e ≤ d,zao e (H e)) ∧
    ∀ u ∈ qc,P u = ∑ e ∈ range (d + 1),H e u:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  intro P K; rcases zex d K with ⟨Hd,o,i,⟨_,w⟩ | ⟨I,Q,J,rfl⟩⟩
  · subst w
    refine ⟨fun e => if e = d then P else 0,fun e _ => ?_,fun u _ => ?_⟩
    · by_cases h : e = d
      · simp [h,zao,o,i]
      · simp [h,zao]; ext x; simp [ze]
    · rw [sum_eq_single d (fun e _ h => by simp [h])
       (fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim)]; simp
  · rcases ih (d - 2) (by omega) J with ⟨H',A,k⟩
    refine ⟨fun e => if e = d then Hd else if e ≤ d - 2 then H' e else 0,fun e _ => ?_,?_⟩
    · by_cases D : e = d
      · simp [D,zao,o,i]
      · by_cases B : e ≤ d - 2
        · simp [D,B,A e B]
        · simp [D,B,zao]; ext x; simp [ze]
    · intro u G
      have r : zL Q u = Q u:=by
       simp [zL,zG.mp G]
      rw [Pi.add_apply,r,k u G, show d + 1 = (d - 2 + 1) + 1 + 1 by omega,
       Finset.sum_range_succ (n:=(d - 2 + 1) + 1),Finset.sum_range_succ (n:=d - 2 + 1)]
      dsimp only
      rw [if_pos (by omega : d - 2 + 1 + 1 = d),if_neg (by omega : d - 2 + 1 ≠ d),
       if_neg (by omega : ¬ d - 2 + 1 ≤ d - 2),Pi.zero_apply,qam]
      have l : (∑ e ∈ range (d - 2 + 1), (if e = d then Hd else if e ≤ d - 2 then H' e else 0) u) =
        ∑ e ∈ range (d - 2 + 1),H' e u :=
       qaT rfl fun e j => by
        have:=Finset.mem_range.mp j; rw [if_neg (by omega),if_pos (by omega)]
      rw [l,add_comm]
private lemma zez : ∀ (e : ℕ) {u : qa},‖u‖ = 1 → gradient (fun x : qa => ‖x‖⁻¹^e) u = -(e : ℝ) • u ∧
   ze (fun x : qa => ‖x‖⁻¹^e) u = (e : ℝ) * ((e : ℝ) - 1):=by
 have k : ∀ x : qa,qg (innerSL ℝ x) = x := fun x => by apply ext_inner_right ℝ; intro v; simp
 intro e
 induction e with
 | zero =>
  intro u _; simp only [pow_zero,Nat.cast_zero,neg_zero,zero_smul,zero_mul]
  exact ⟨by simp [gradient],by simp [ze]⟩
 | succ e ih =>
  intro u j
  have i : u ≠ 0:=fun h => by simp [h] at j
  rcases ih j with ⟨K,H⟩
  have w : gradient (fun x : qa => ‖x‖⁻¹) u = -u:=by
   rw [gradient,(zbs i).fderiv]; simp [j,k]
  have o : qp ℝ 2 (fun x : qa => ‖x‖⁻¹) u := (zar i).inv (norm_ne_zero_iff.mpr i)
  have J : ze (fun x : qa => ‖x‖⁻¹) u = 0:=by
   have l:=zbS (zar i) o
   have A : (fun y : qa => ‖y‖ * ‖y‖⁻¹) =ᶠ[nhds u] fun _ => (1 : ℝ):=by
    filter_upwards [isOpen_ne.mem_nhds i] with y D
    exact qG (norm_ne_zero_iff.mpr D)
   have r : ze (fun y : qa => ‖y‖ * ‖y‖⁻¹) u = 0:=by
    have O : fderiv ℝ (fun y : qa => ‖y‖ * ‖y‖⁻¹) =ᶠ[nhds u] fun _ => 0:=by
     filter_upwards [A.eventually_nhds] with y D
     rw [EventuallyEq.fderiv_eq D]; simp
    unfold ze; rw [O.fderiv_eq]; simp
   have I : ze (fun y : qa => ‖y‖) u = 2:=by
    unfold ze; rw [(zcZ i).fderiv,sum_univ_three]
    simp only [zbt,zd,j,inv_one,one_smul,one_mul, zan,real_inner_self_eq_norm_sq,zbq,one_pow]
    have:=zam u; rw [j,one_pow] at this; linarith
   have M : gradient (fun y : qa => ‖y‖) u = u:=by
    rw [gradient,(zaW i).fderiv]; simp [j,k]
   have G : inner ℝ u u = 1:=by rw [qt,j,one_pow]
   rw [r,I,M,w,j,inv_one,qN,G] at l; linarith
  refine ⟨?_,?_⟩
  · have N:=(zbs i).pow (e + 1); rw [gradient,N.fderiv]
    simp only [j,inv_one,one_pow,mul_one,one_smul,nsmul_eq_mul,smul_neg,map_neg,
     map_smul,k,Nat.cast_add,Nat.cast_one,neg_smul]
  · have heq : (fun x : qa => ‖x‖⁻¹^(e + 1)) =
      fun x => ‖x‖⁻¹^e * ‖x‖⁻¹:=by ext x; rw [pow_succ]
    have B : qp ℝ 2 (fun x : qa => ‖x‖⁻¹^e) u:=o.pow e; rw [heq,zbS B o,H,K,w,J,j]
    simp only [inv_one,one_pow,mul_one,mul_zero,add_zero,inner_neg_right,
     inner_smul_left,RCLike.conj_to_real,real_inner_self_eq_norm_sq,j,Nat.cast_add,
     Nat.cast_one]
    ring
private noncomputable def zah (e : ℕ) (H : qa → ℝ) (x : qa) : ℝ := ‖x‖⁻¹^e * H x
private lemma zbe {e : ℕ} {H : qa → ℝ} (r : zao e H) : zq (zah e H) ∧ (∀ u ∈ qc,zah e H u = H u) ∧
  (∀ u ∈ qc,
   ze (zah e H) u = -((e : ℝ) * ((e : ℝ) + 1)) * H u):=by
 refine ⟨⟨?_,?_⟩,fun u k => by simp [zah,zG.mp k],?_⟩
 · refine ContDiffOn.mul (fun x D => ?_) (zV r.1).contDiffOn
   have i:=zF D; exact (((zar i).inv (norm_ne_zero_iff.mpr i)).pow e).contDiffWithinAt
 · intro t u k G
   have l : 0 < t:=by linarith
   simp only [zah,norm_smul,zG.mp k,mul_one,norm_eq_abs, abs_of_pos l,zdk r.1 t u,inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero e l.ne')]
   simp
 · intro u k; have j:=zG.mp k
   have i : u ≠ 0:=fun h => by simp [h] at j
   rcases zez e j with ⟨A,w⟩
   have B : qp ℝ 2 (fun x : qa => ‖x‖⁻¹) u := (zar i).inv (norm_ne_zero_iff.mpr i)
   have o : qp ℝ 2 (fun x : qa => ‖x‖⁻¹^e) u:=B.pow e; unfold zah
   rw [zbS o (zV r.1).contDiffAt,w,A, show ze H u = 0 from congrFun r.2 u,j,inv_one,one_pow,qal,qam,
    qL,qa0,qA,gradient,
    qaW,zdl r.1 u]
   ring
private lemma zdp {e m : ℕ} {H G : qa → ℝ} (K : zao e H) (M : zao m G) (A : e ≠ m) :
  zb (fun u => H u * G u) = 0:=by
 rcases zbe K with ⟨B,r,j⟩; rcases zbe M with ⟨D,w,k⟩; have o:=zdi B D
 have J : zb (fun u => zah e H u * ze (zah m G) u) =
   -((m : ℝ) * ((m : ℝ) + 1)) * zb (fun u => H u * G u):=by
  rw [← zK]
  exact zT fun u l => by rw [r u l,k u l]; ring
 have I : zb (fun u => ze (zah e H) u * zah m G u) =
   -((e : ℝ) * ((e : ℝ) + 1)) * zb (fun u => H u * G u):=by
  rw [← zK]
  exact zT fun u l => by rw [j u l,w u l]; ring
 rw [J,I] at o
 have i : (e : ℝ) * ((e : ℝ) + 1) ≠ (m : ℝ) * ((m : ℝ) + 1):=by
  rcases lt_or_gt_of_ne A with h | h
  · have : (e : ℝ) < (m : ℝ):=by exact_mod_cast h
    have : (0 : ℝ) ≤ (e : ℝ):=Nat.cast_nonneg e; nlinarith
  · have : (m : ℝ) < (e : ℝ):=by exact_mod_cast h
    have : (0 : ℝ) ≤ (m : ℝ):=Nat.cast_nonneg m; nlinarith
 have : ((e : ℝ) * ((e : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) *
   zb (fun u => H u * G u) = 0:=by linarith
 exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr i)
private lemma zbz (d : ℕ) (H : ℕ → qa → ℝ) (r : ∀ e ≤ d,zao e (H e)) (c : ℕ → ℝ) :
  zb (fun u => (∑ e ∈ range (d + 1),c e * H e u)^2) =
   ∑ e ∈ range (d + 1),c e^2 * zb (fun u => H e u^2):=by
 have o : ∀ e ∈ range (d + 1),
   qr (H e) (qc):=fun e i =>
  (zV (n:=0) (r e (Nat.lt_succ_iff.mp (Finset.mem_range.mp i))).1).continuous.continuousOn
 have l : (fun u => (∑ e ∈ range (d + 1),c e * H e u)^2) = fun u =>
   ∑ e ∈ range (d + 1),∑ m ∈ range (d + 1),
    (c e * c m) * (H e u * H m u):=by
  ext u; rw [sq,sum_mul]
  refine qaT rfl fun e _ => ?_
  rw [mul_sum]; refine qaT rfl fun m _ => by ring
 rw [l,zaR (range (d + 1)) (fun e u => ∑ m ∈ range (d + 1),(c e * c m) * (H e u * H m u))
  fun e i => qae _ fun m k => continuousOn_const.mul ((o e i).mul (o m k))]
 refine qaT rfl fun e i => ?_
 rw [zaR (range (d + 1)) (fun m u => (c e * c m) * (H e u * H m u))
  fun m k => continuousOn_const.mul ((o e i).mul (o m k))]
 have j : ∀ m ∈ range (d + 1), zb (fun u => (c e * c m) * (H e u * H m u)) =
   if m = e then c e^2 * zb (fun u => H e u^2) else 0:=fun m k => by
  rw [zK]; split_ifs with heq
  · subst heq; simp only [← sq]
  · rw [zdp (r e (by simp at i; omega)) (r m (by simp at k; omega))
     (Ne.symm heq),qal]
 rw [qaT rfl j,Finset.sum_ite_eq',if_pos i]
private lemma zdq {w : qa → ℝ} (hw : qr w (qc)) {ε : ℝ} (a7 : 0 < ε) :
  ∃ (d : ℕ) (H : ℕ → qa → ℝ),(∀ e ≤ d,zao e (H e)) ∧ ∀ u ∈ qc,
    |w u - ∑ e ∈ range (d + 1),H e u| ≤ ε:=by
 let S:=qc; have a5 : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
 let A : Subalgebra ℝ C(S,ℝ) :=
  { carrier:={F | ∃ (d : ℕ) (P : ℕ → qa → ℝ),
     (∀ k ≤ d,P k ∈ zy k) ∧ ∀ u : S,F u = ∑ k ∈ range (d + 1),P k u.1}
    mul_mem':=by
     rintro F₁ F₂ ⟨l,B,G,J⟩ ⟨j,r,D,I⟩
     refine ⟨l + j,fun m x =>
      ∑ p ∈ (range (l + 1) ×ˢ range (j + 1)).filter
       (fun p => p.1 + p.2 = m),B p.1 x * r p.2 x,fun m _ => ?_,fun u => ?_⟩
     · have T : ∀ p ∈ (range (l + 1) ×ˢ range (j + 1)).filter
         (fun p => p.1 + p.2 = m),
         (fun x => B p.1 x * r p.2 x) ∈ zy m:=fun p hp => by
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
        exact hp.2 ▸ zdm (G p.1 (by omega)) (D p.2 (by omega))
       have O:=Submodule.sum_mem (zy m) T
       convert O using 1; ext x; simp
     · change F₁ u * F₂ u = _; rw [J u,I u,sum_mul]; simp_rw [mul_sum,← Finset.sum_product']
       symm
       refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
       simp only [Finset.mem_product,Finset.mem_range] at hp ⊢; omega
    one_mem':=⟨0,fun _ => zz 0 0 0,fun k o => by
     have : k = 0:=by omega
     subst this; exact zaK rfl,fun _ => by simp [zz]⟩
    add_mem':=by
     rintro F₁ F₂ ⟨l,B,G,J⟩ ⟨j,r,D,I⟩
     refine ⟨max l j,fun k => (if k ≤ l then B k else 0) + (if k ≤ j then r k else 0),
      fun k _ => Submodule.add_mem _
       (by split_ifs with h; exacts [G k h,Submodule.zero_mem _])
       (by split_ifs with h; exacts [D k h,Submodule.zero_mem _]),fun u => ?_⟩
     change F₁ u + F₂ u = _; rw [J u,I u]; simp only [Pi.add_apply,sum_add_distrib]
     have U : ∀ (n m : ℕ) (Q : ℕ → qa → ℝ),n ≤ m →
       (∑ k ∈ range (n + 1),Q k u.1) =
       ∑ k ∈ range (m + 1),(if k ≤ n then Q k else 0) u.1:=fun n m Q ag => by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ m + 1)) fun k _ o => by
       have : ¬(k ≤ n):=by simp at o; omega
       simp [this]]
      exact qaT rfl fun k o => by
       have : k ≤ n:=by simp at o; omega
       simp [this]
     rw [U l _ B (le_max_left _ _),U j _ r (le_max_right _ _)]
    algebraMap_mem':=fun c => ⟨0,fun _ => c • zz 0 0 0,fun k o => by
     have : k = 0:=by omega
     subst this; exact Submodule.smul_mem _ c (zaK rfl),
     fun _ => by simp [zz]⟩ }
 have Y : A.SeparatesPoints:=by
  intro u v a8
  have ab : ∃ i : Fin 3,u.1 i ≠ v.1 i:=by
   by_contra a1; apply a8; apply Subtype.ext; ext i
   exact not_ne_iff.mp fun h => a1 ⟨i,h⟩
  rcases ab with ⟨i,hi⟩
  let Fi : C(S,ℝ):=⟨fun x => x.1 i, (qf i).continuous.comp continuous_subtype_val⟩
  have ac : Fi ∈ A:=by
   have hm : (fun x : qa => x i) ∈ zy 1:=by
    fin_cases i
    · convert zaK (d:=1) (a:=1) (b:=0) (c:=0) rfl using 1
      ext x; simp [zz]
    · convert zaK (d:=1) (a:=0) (b:=1) (c:=0) rfl using 1
      ext x; simp [zz]
    · convert zaK (d:=1) (a:=0) (b:=0) (c:=1) rfl using 1
      ext x; simp [zz]
   exact ⟨1,fun k => if k = 1 then fun x => x i else 0,fun k _ => by
    by_cases h : k = 1
    · simp [h,hm]
    · simp [h],
    fun x => by
     simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
     change x.1 i = _; simp⟩
  exact ⟨_,⟨Fi,ac,rfl⟩,hi⟩
 have X:=ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A Y
 let wC : C(S,ℝ):=⟨fun u => w u.1,hw.comp_continuous continuous_subtype_val fun u => u.2⟩
 have T : wC ∈ closure (A : Set C(S,ℝ)):=by
  change wC ∈ A.topologicalClosure; rw [X]; trivial
 rcases Metric.mem_closure_iff.mp T ε a7 with ⟨F,⟨d,P,hP,hF⟩,W⟩
 have a0 : ∀ k : ℕ,∃ Hk : ℕ → qa → ℝ, (k ≤ d → (∀ e ≤ k,zao e (Hk e)) ∧
    ∀ u ∈ S,P k u = ∑ e ∈ range (k + 1),Hk e u):=fun k => by
  by_cases o : k ≤ d
  · rcases zey k (hP k o) with ⟨Hk,h1,h2⟩; exact ⟨Hk,fun _ => ⟨h1,h2⟩⟩
  · exact ⟨fun _ => 0,fun h => (o h).elim⟩
 choose Hk hHk using a0
 let H : ℕ → qa → ℝ:=fun e x => ∑ k ∈ (range (d + 1)).filter (fun k => e ≤ k),Hk k e x
 refine ⟨d,H,fun e _ => ⟨?_,?_⟩,fun u hu => ?_⟩
 · have hm : ∀ k ∈ (range (d + 1)).filter (fun k => e ≤ k),
     Hk k e ∈ zy e:=fun k o => by
    simp only [Finset.mem_filter,Finset.mem_range] at o; exact ((hHk k (by omega)).1 e o.2).1
   have O:=Submodule.sum_mem (zy e) hm
   convert O using 1; ext x; simp [H]
 · have K : ∀ (s : Finset ℕ),
     (∀ k ∈ s,zao e (Hk k e)) →
     ze (fun x => ∑ k ∈ s,Hk k e x) = 0:=fun s hs => by
    induction s using Finset.induction_on with
    | empty => ext x; simp [ze]
    | insert a s ha ih =>
     have a2:=hs a (mem_insert_self a s)
     have Z : ∀ k ∈ s,zao e (Hk k e) := fun k o => hs k (mem_insert_of_mem o)
     have V : (fun x => ∑ k ∈ s,Hk k e x) ∈ zy e:=by
      have O:=Submodule.sum_mem (zy e) (fun k o => (Z k o).1)
      convert O using 1; ext x; simp
     ext x; simp_rw [sum_insert ha]
     rw [zaS (zV a2.1).contDiffAt (zV V).contDiffAt,
      congrFun a2.2 x,congrFun (ih Z) x]; simp
   exact K _ fun k o => by
    simp only [Finset.mem_filter,Finset.mem_range] at o; exact (hHk k (by omega)).1 e o.2
 · have N : F ⟨u,hu⟩ = ∑ e ∈ range (d + 1),H e u:=by
    rw [hF ⟨u,hu⟩]
    have h1 : (∑ k ∈ range (d + 1),P k u) = ∑ k ∈ range (d + 1),∑ e ∈ range (d + 1),
       if e ≤ k then Hk k e u else 0 :=
     qaT rfl fun k o => by
      have aa : k ≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp o)
      rw [(hHk k aa).2 u hu,
       ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ d + 1)) fun e _ M => by
        rw [if_neg (by rw [Finset.mem_range] at M; omega)]]
      exact qaT rfl fun e M => by
       rw [if_pos (by rw [Finset.mem_range] at M; omega)]
    rw [h1,Finset.sum_comm]
    exact qaT rfl fun e _ => by simp [H,Finset.sum_filter]
   rw [← N]
   exact (ContinuousMap.norm_coe_le_norm (wC - F) ⟨u,hu⟩).trans (by rw [← qaA]; exact W.le)
private lemma zeA {w : qa → ℝ} (J : zq w) (r : ∀ i : Fin 3,zb (fun u => u i * w u) = 0) :
  zb (fun u => w u^2) ≤ ((1 : ℝ) / 4) * zb (fun u => (ze w u + 2 * w u)^2) ∧
  zb (fun u => ze w u^2) ≤ 4 * zb (fun u => (ze w u + 2 * w u)^2) ∧
  zb (fun u => ‖fderiv ℝ w u‖^2) ≤
   3 * zb (fun u => (ze w u + 2 * w u)^2):=by
 let L : qa → ℝ:=fun u => ze w u + 2 * w u
 have X : qr L (qc) := J.continuousOn_lap.add (continuousOn_const.mul J.continuousOn_sphere)
 have j:=J.continuousOn_sphere; set W2:=zb (fun u => w u^2); set L2:=zb (fun u => L u^2)
 have o : 0 ≤ W2:=zaA fun _ _ => qE _; have a3 : 0 ≤ L2:=zaA fun _ _ => qE _
 have T : ∀ {H : qa → ℝ},H ∈ zy 1 →
   zb (fun u => w u * H u) = 0:=fun hH => by
  induction hH using span_induction with
  | mem f hf =>
   rcases hf with ⟨a,b,c,hd,rfl⟩
   have W : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
     (a = 0 ∧ b = 0 ∧ c = 1):=by omega
   rcases W with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   · simpa [zz,mul_comm] using r 0
   · simpa [zz,mul_comm] using r 1
   · simpa [zz,mul_comm] using r 2
  | zero => simp [zb]
  | add f₁ f₂ h₁ h₂ e1 e2 =>
   rw [zT (g:=fun u => w u * f₁ u + w u * f₂ u) fun _ _ => by
     simp [Pi.add_apply,mul_add],
    z9 (f:=fun u => w u * f₁ u) (g:=fun u => w u * f₂ u)
     (j.mul (zV (n:=0) h₁).continuous.continuousOn)
     (j.mul (zV (n:=0) h₂).continuous.continuousOn),e1,e2,qam]
  | smul c f _ ef =>
   rw [zT (g:=fun u => c * (w u * f u)) fun _ _ => by dsimp; ring,
    zK,ef,qal]
 have a2 : W2 ≤ ((1 : ℝ) / 4) * L2:=by
  have a8 : ∀ l : ℝ,0 < l → (max (W2 - 4 * pi * l * (sqrt W2 + 1)) 0)^2 ≤
    ((1 : ℝ) / 4) * L2 * (sqrt W2 + sqrt (4 * pi) * l)^2:=by
   intro l I; rcases zdq j I with ⟨d,H,hH,a1⟩; let P : qa → ℝ:=fun u => ∑ e ∈ range (d + 1),H e u
   let c : ℕ → ℝ:=fun e => if e = 1 then 0 else (2 - (e : ℝ) * ((e : ℝ) + 1))⁻¹
   let Q : qa → ℝ:=fun u => ∑ e ∈ range (d + 1),c e * H e u
   have D : ∀ e ∈ range (d + 1),
     qr (H e) (qc):=fun e k =>
    (zV (n:=0) (hH e (by simp at k; omega)).1).continuous.continuousOn
   have B : qr P (sphere 0 1):=qae _ D
   have aj : qr Q (sphere 0 1) := qae _ fun e k => continuousOn_const.mul (D e k)
   have am : zb (fun u => L u * Q u) = zb (fun u => w u * P u):=by
    simp only [Q,P,mul_sum]
    rw [zaR (range (d + 1)) (fun e u => L u * (c e * H e u))
      fun e k => X.mul (continuousOn_const.mul (D e k)),
     zaR (range (d + 1)) (fun e u => w u * H e u) fun e k => j.mul (D e k)]
    refine qaT rfl fun e k => ?_
    have G : e ≤ d:=by simp at k; omega
    by_cases O : e = 1
    · subst O; rw [T (hH 1 G).1]; simp [c,zb]
    · have a9 : 2 - (e : ℝ) * ((e : ℝ) + 1) ≠ 0:=by
       rcases e with _ | _ | n
       · norm_num
       · exact (O rfl).elim
       · have hn : (0 : ℝ) ≤ (n : ℝ):=Nat.cast_nonneg n; push_cast; nlinarith [qE (n : ℝ)]
      rcases zbe (hH e G) with ⟨h0,heq,ae⟩
      have a0 : zb (fun u => ze w u * H e u) =
        -((e : ℝ) * ((e : ℝ) + 1)) * zb (fun u => w u * H e u):=by
       rw [zT fun u hu => by rw [← heq u hu],← zdi J h0,
        ← zK]
       exact zT fun u hu => by rw [ae u hu]; ring
      have an : zb (fun u => L u * H e u) =
        (2 - (e : ℝ) * ((e : ℝ) + 1)) * zb (fun u => w u * H e u):=by
       have a7 : (fun u => L u * H e u) =
         fun u => ze w u * H e u + 2 * (w u * H e u):=by ext u; dsimp [L]; ring
       rw [a7,z9 (f:=fun u => ze w u * H e u)
        (g:=fun u => 2 * (w u * H e u)) (J.continuousOn_lap.mul (D e k))
        (continuousOn_const.mul (j.mul (D e k))),a0,zK]; ring
      rw [show (fun u => L u * (c e * H e u)) = fun u => c e * (L u * H e u) by ext; ring,
       zK,an]; simp only [c,if_neg O,inv_mul_cancel_left₀ a9]
   have al : zb (fun u => Q u^2) ≤ ((1 : ℝ) / 4) * zb (fun u => P u^2):=by
    have aa : zb (fun u => P u^2) =
      ∑ e ∈ range (d + 1),zb (fun u => H e u^2):=by
     simpa using zbz d H hH (fun _ => 1)
    rw [zbz d H hH c,aa,mul_sum]
    refine sum_le_sum fun e _ => qv ?_
     (zaA fun _ _ => qE _)
    by_cases O : e = 1
    · simp [c,O]
    · simp only [c,if_neg O,inv_pow]
      have ag : (4 : ℝ) ≤ (2 - (e : ℝ) * ((e : ℝ) + 1))^2:=by
       rcases e with _ | _ | n
       · norm_num
       · exact (O rfl).elim
       · have hn : (0 : ℝ) ≤ (n : ℝ):=Nat.cast_nonneg n
         have h4 : (4 : ℝ) ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 1 + 1) - 2:=by
          nlinarith [qE (n : ℝ)]
         push_cast; nlinarith
      rw [one_div]; exact inv_anti₀ (by norm_num) ag
   have ai : zb (fun u => w u * P u)^2 ≤
     ((1 : ℝ) / 4) * L2 * zb (fun u => P u^2):=by
    rw [← am]
    exact (za1 X aj).trans
     (by have:=qu al a3; linarith)
   have U : zb (fun u => (P u - w u)^2) ≤ 4 * pi * l^2:=by
    calc
     zb (fun u => (P u - w u)^2)
      ≤ zb (fun _ => l^2 * (1 : ℝ)) :=
       zas ((B.sub j).pow 2) qw fun u hu => by
        rw [qak,← sq_abs (P u - w u),abs_sub_comm]
        exact sq_le_sq' (by linarith [qax (w u - P u)]) (a1 u hu)
     _ = 4 * pi * l^2:=by rw [zK,za2]; ring
   have Y : zb (fun u => P u^2) ≤
     (sqrt W2 + sqrt (4 * pi) * l)^2:=by
    have af : (fun u => P u^2) =
      fun u => (w u^2 + 2 * (w u * (P u - w u))) + (P u - w u)^2:=by ext u; ring
    have O : qr (fun u => w u^2) (sphere 0 1):=j.pow 2
    have h2 : qr (fun u => 2 * (w u * (P u - w u))) (sphere 0 1) :=
     continuousOn_const.mul (j.mul (B.sub j))
    have h3 : qr (fun u => (P u - w u)^2) (sphere 0 1) := (B.sub j).pow 2
    have V : |zb (fun u => w u * (P u - w u))| ≤
      sqrt W2 * (sqrt (4 * pi) * l):=by
     have N:=(za1 j (B.sub j)).trans (qu U o)
     refine (abs_le_sqrt N).trans_eq ?_
     rw [sqrt_mul o,sqrt_mul (by positivity),sqrt_sq I.le]
    rw [af,z9 (f:=fun u => w u^2 + 2 * (w u * (P u - w u)))
      (g:=fun u => (P u - w u)^2) (O.add h2) h3,
     z9 (f:=fun u => w u^2) (g:=fun u => 2 * (w u * (P u - w u))) O h2,
     zK]
    have:=(le_abs_self _).trans V
    have ar : sqrt W2^2 = W2:=sq_sqrt o
    have aq : (sqrt (4 * pi) * l)^2 = 4 * pi * l^2:=by
     rw [mul_pow,sq_sqrt (by positivity)]
    linarith
   have S : W2 - 4 * pi * l * (sqrt W2 + 1) ≤
     zb (fun u => w u * P u):=by
    have ap : W2 - zb (fun u => w u * P u) =
      zb (fun u => w u * (w u - P u)):=by
     rw [← zbu (f:=fun u => w u^2) (g:=fun u => w u * P u) (j.pow 2) (j.mul B)]
     exact zT fun u _ => by ring
    have av : zb (fun u => w u * (w u - P u)) ≤
      sqrt W2 * (sqrt (4 * pi) * l):=by
     have ah : zb (fun u => (w u - P u)^2) ≤ 4 * pi * l^2:=by
      rwa [zT (g:=fun u => (P u - w u)^2) fun _ _ => by ring]
     have N:=(za1 j (j.sub B)).trans (qu ah o)
     exact (le_abs_self _).trans <| (abs_le_sqrt N).trans_eq <| by
      rw [sqrt_mul o,sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * pi),
       sqrt_sq I.le]
    have ad : sqrt (4 * pi) ≤ 4 * pi:=by
     have O : (1 : ℝ) ≤ 4 * pi:=by linarith [Real.two_le_pi]
     nlinarith [sq_sqrt (show (0 : ℝ) ≤ 4 * pi by positivity),
      sqrt_nonneg (4 * pi)]
    have : sqrt W2 * (sqrt (4 * pi) * l) ≤
      4 * pi * l * (sqrt W2 + 1):=by
     have:=qv ad (qai I.le (sqrt_nonneg W2))
     nlinarith [pi_pos,I]
    linarith
   by_cases K : 0 ≤ W2 - 4 * pi * l * (sqrt W2 + 1)
   · rw [max_eq_left K]
     have a6 : (W2 - 4 * pi * l * (sqrt W2 + 1))^2 ≤
       zb (fun u => w u * P u)^2:=by
      simpa only [sq] using mul_self_le_mul_self K S
     exact a6.trans (ai.trans (qu Y (qai (by norm_num) a3)))
   · rw [max_eq_right (le_of_not_ge K),zero_pow (by norm_num)]
     exact qai (qai (by norm_num) a3) (qE _)
  rcases eq_or_lt_of_le o with h0 | hWp
  · rw [← h0]; positivity
  · have hl : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot :=
     zch.mono (nhdsWithin_mono 0 fun _ h => h.1)
    have N : Continuous (fun l : ℝ =>
      (max (W2 - 4 * pi * l * (sqrt W2 + 1)) 0)^2) :=
     ((continuous_const.sub ((continuous_const.mul continuous_id').mul qx)).max qx).pow 2
    have ak : Continuous (fun l : ℝ =>
      ((1 : ℝ) / 4) * L2 * (sqrt W2 + sqrt (4 * pi) * l)^2) :=
     continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id')).pow 2)
    have au : W2^2 ≤ ((1 : ℝ) / 4) * L2 * W2:=by
     have ac : Tendsto (fun l : ℝ => (max (W2 - 4 * pi * l * (sqrt W2 + 1)) 0)^2)
       (nhdsWithin 0 (Ioi 0)) (nhds (W2^2)):=by
      simpa [max_eq_left o] using
       (N.continuousAt (x:=0)).tendsto.mono_left qac
     have ab : Tendsto (fun l : ℝ => ((1 : ℝ) / 4) * L2 * (sqrt W2 + sqrt (4 * pi) * l)^2)
       (nhdsWithin 0 (Ioi 0)) (nhds (((1 : ℝ) / 4) * L2 * W2)):=by
      simpa [sq_sqrt o] using
       (ak.continuousAt (x:=0)).tendsto.mono_left qac
     exact le_of_tendsto_of_tendsto ac ab (eventually_nhdsWithin_of_forall a8)
    nlinarith
 have M : zb (fun u => ze w u^2) ≤ 4 * L2:=by
  have Z : zb (fun u => ze w u^2) ≤
    zb (fun u => 2 * L u^2 + 8 * w u^2) :=
   zas (J.continuousOn_lap.pow 2)
    ((continuousOn_const.mul (X.pow 2)).add (continuousOn_const.mul (j.pow 2)))
    fun u _ => by dsimp [L]; nlinarith [qE (L u + 2 * w u)]
  rw [z9 (f:=fun u => 2 * L u^2) (g:=fun u => 8 * w u^2)
   (continuousOn_const.mul (X.pow 2)) (continuousOn_const.mul (j.pow 2)),
   zK,zK] at Z
  linarith
 have A : zb (fun u => ‖fderiv ℝ w u‖^2) ≤ 3 * L2:=by
  have heq : zb (fun u => ‖fderiv ℝ w u‖^2) =
    -zb (fun u => w u * ze w u):=by
   rw [zbw J J,neg_neg]
   exact zT fun u _ => by
    rw [qt,zbb]
  have Z : -zb (fun u => w u * ze w u) ≤
    zb (fun u => ((1 : ℝ) / 2) * w u^2 + ((1 : ℝ) / 2) * ze w u^2):=by
   rw [show -zb (fun u => w u * ze w u) = zb (fun u => (-1 : ℝ) * (w u * ze w u)) by rw [zK]; ring]
   exact zas (continuousOn_const.mul (j.mul J.continuousOn_lap))
    ((continuousOn_const.mul (j.pow 2)).add (continuousOn_const.mul (J.continuousOn_lap.pow 2)))
    fun u _ => by nlinarith [qE (w u + ze w u)]
  rw [z9 (f:=fun u => ((1 : ℝ) / 2) * w u^2)
   (g:=fun u => ((1 : ℝ) / 2) * ze w u^2)
   (continuousOn_const.mul (j.pow 2)) (continuousOn_const.mul (J.continuousOn_lap.pow 2)),
   zK,zK] at Z
  linarith
 exact ⟨a2,M,A⟩
private lemma zaB {r : qa → ℝ} (i : zq r)
  {x : qa} (e : x ∈ zx) : zt r x = ‖x‖ - r x:=by
 unfold zt; rw [i.unit_eq e]
private lemma zbA {r : qa → ℝ} (k : zq r) {y : qa} (j : y ∈ zx) :
  fderiv ℝ (zt r) y = innerSL ℝ (‖y‖⁻¹ • y) - fderiv ℝ r y ∧
  gradient (zt r) y = ‖y‖⁻¹ • y - gradient r y ∧
  fderiv ℝ (fderiv ℝ (zt r)) y = zaz y - fderiv ℝ (fderiv ℝ r) y:=by
 have heq : zt r =ᶠ[nhds y] fun x => ‖x‖ - r x:=by
  filter_upwards [zR.mem_nhds j] with x e using zaB k e
 have i : ∀ x ∈ zx,
   fderiv ℝ (zt r) x = innerSL ℝ (‖x‖⁻¹ • x) - fderiv ℝ r x:=fun x e => by
  have heqx : zt r =ᶠ[nhds x] fun z => ‖z‖ - r z:=by
   filter_upwards [zR.mem_nhds e] with z o using zaB k o
  exact (((zaW (zF e)).sub (k.differentiableAt e).hasFDerivAt).congr_of_eventuallyEq heqx).fderiv
 have l : fderiv ℝ (zt r) =ᶠ[nhds y]
   fun x => fderiv ℝ (fun z : qa => ‖z‖) x - fderiv ℝ r x:=by
  filter_upwards [zR.mem_nhds j] with x e
  rw [i x e,(zaW (zF e)).fderiv]
 refine ⟨i y j,?_, (((zcZ (zF j)).sub
   (k.differentiableAt_fderiv j).hasFDerivAt).congr_of_eventuallyEq l).fderiv⟩
 rw [gradient,i y j,map_sub,gradient]
 congr 1; apply ext_inner_right ℝ; intro v; simp [inner_smul_left]
private lemma zeB {R : ℝ} {w : qa → ℝ} (A : zq w)
  {u : qa} (N : u ∈ qc) (W : (1 : ℝ) / 4 < R + w u) :
  let e:=R + w u; let α:=gradient w u; let s:=sqrt (1 + e⁻¹^2 * ‖α‖^2)
  2 * s * levelSetMeanCurvature (zt (fun x => R + w x)) (e • u) =
   2 * e⁻¹ - e⁻¹^2 * ze w u + s⁻¹^2 * e⁻¹^3 * ‖α‖^2 +
    s⁻¹^2 * e⁻¹^4 * fderiv ℝ (fderiv ℝ w) u α α:=by
 intro e α s; have r:=zG.mp N
 have M : inner ℝ u u = 1:=by rw [qt,r,one_pow]
 have k : 0 < e:=by linarith
 have hr : zq (fun x => R + w x) :=
  ⟨contDiffOn_const.add A.1,fun t v Y ht => by dsimp; rw [A.2 t v Y ht]⟩
 have X : e • u ∈ zx:=by
  change (1 : ℝ) / 4 < ‖e • u‖; rw [qat,r,qak,qB,qav k]; exact W
 have G : ‖e • u‖ = e:=by rw [qat,r,qak,qB,qav k]
 have D : zd (e • u) = u:=by
  rw [zd,G,qaq,qF k.ne',qao]
 have S : fderiv ℝ (fun x => R + w x) = fderiv ℝ w:=by
  ext x v; rw [fderiv_const_add]
 rcases zbA hr X with ⟨_,a1,O⟩
 have Q : gradient (fun x => R + w x) (e • u) = e⁻¹ • α:=by
  rw [gradient,S,← gradient,A.gradient_smul (z0 N) k X]
 have Y : gradient (zt (fun x => R + w x)) (e • u) = u - e⁻¹ • α:=by
  rw [a1,Q]; change zd (e • u) - _ = _; rw [D]
 have o : inner ℝ α u = 0:=A.inner_gradient_self (z0 N)
 have l : inner ℝ u α = 0:=by rw [qA,o]
 have K : ‖u - e⁻¹ • α‖ = s:=by
  have Z : ‖u - e⁻¹ • α‖^2 = 1 + e⁻¹^2 * ‖α‖^2:=by
   rw [← qt]
   simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    RCLike.conj_to_real,o,l,M,real_inner_self_eq_norm_sq]; ring
  rw [← sqrt_sq (qD _),Z]
 have V : 0 < s:=sqrt_pos.mpr (by positivity)
 have H : fderiv ℝ (fderiv ℝ (zt (fun x => R + w x))) (e • u) =
   zaz (e • u) - e⁻¹^2 • fderiv ℝ (fderiv ℝ w) u:=by
  rw [O,S,A.snd_smul (z0 N) k X]
 have I : (∑ i : Fin 3,zaz (e • u) (zc i) (zc i)) = 2 * e⁻¹:=by
  rw [sum_univ_three]; simp only [zbt,G,D,zan,real_inner_self_eq_norm_sq, zbq,one_pow]
  have a0 : u 0^2 + u 1^2 + u 2^2 = 1:=by rw [← zam,r,one_pow]
  calc
   e⁻¹ * (1 - u 0 * u 0) + e⁻¹ * (1 - u 1 * u 1) + e⁻¹ * (1 - u 2 * u 2)
    = e⁻¹ * (3 - (u 0^2 + u 1^2 + u 2^2)):=by ring
   _ = 2 * e⁻¹:=by rw [a0]; ring
 have U : zaz (e • u) (u - e⁻¹ • α) (u - e⁻¹ • α) = e⁻¹^3 * ‖α‖^2:=by
  rw [zbt,G,D,qt,K, sq_sqrt (by positivity),qK,qM,l,M]; ring
 have T : fderiv ℝ (fderiv ℝ w) u (u - e⁻¹ • α) (u - e⁻¹ • α) =
   2 * e⁻¹ * ‖α‖^2 + e⁻¹^2 * fderiv ℝ (fderiv ℝ w) u α α:=by
  have j:=z0 N
  have B : fderiv ℝ (fderiv ℝ w) u u α = -‖α‖^2:=by
   rw [A.snd_self_left j,← qaW,← gradient, qt]
  have J : fderiv ℝ (fderiv ℝ w) u α u = -‖α‖^2:=by rw [A.snd_symm j,B]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul, A.snd_self_self j,B,J]; ring
 unfold levelSetMeanCurvature
 dsimp only
 rw [Y,K,H,mul_div_cancel₀ _ (by positivity : 2 * s ≠ 0)]
 have P : (∑ i : Fin 3, (zaz (e • u) - e⁻¹^2 • fderiv ℝ (fderiv ℝ w) u) (single i 1) (single i 1)) =
   2 * e⁻¹ - e⁻¹^2 * ze w u:=by
  simp only [sub_apply,smul_apply,smul_eq_mul,Finset.sum_sub_distrib,← mul_sum]; rw [← I]; rfl
 rw [P]; simp only [sub_apply,smul_apply,smul_eq_mul,U,T]; ring
private lemma zeC {R K : ℝ} {w : qa → ℝ} (U : (1 : ℝ) / 2 ≤ R) (ae : R ≤ 1) (X : K ≤ 1)
  (hw : zq w) {u : qa} (hu : u ∈ qc)
  (N : |w u| ≤ (1 : ℝ) / 8) (T : ‖fderiv ℝ (fderiv ℝ w) u‖ ≤ 200)
  (hH : |levelSetMeanCurvature (zt (fun x => R + w x)) ((R + w u) • u) - R⁻¹| ≤ K) :
  |ze w u + 2 * w u| ≤ 4 * K + 4 * w u^2 + 1806 * ‖fderiv ℝ w u‖^2:=by
 set e:=R + w u; set α:=gradient w u; set s:=sqrt (1 + e⁻¹^2 * ‖α‖^2)
 set H:=levelSetMeanCurvature (zt (fun x => R + w x)) (e • u); have a4:=abs_le.mp N
 have k : (3 : ℝ) / 8 ≤ e:=by dsimp [e]; linarith
 have W : e ≤ (9 : ℝ) / 8:=by dsimp [e]; linarith
 have i : 0 < e:=by linarith
 have J : 0 < R:=by linarith
 have o : e⁻¹ ≤ 3:=by
  calc
   e⁻¹ ≤ ((3 : ℝ) / 8)⁻¹:=inv_anti₀ (by norm_num) k
   _ ≤ 3:=by norm_num
 have ad : R⁻¹ ≤ 2:=by
  calc
   R⁻¹ ≤ ((1 : ℝ) / 2)⁻¹:=inv_anti₀ (by norm_num) U
   _ = 2:=by norm_num
 have P : 1 ≤ s:=Real.one_le_sqrt.mpr (by linarith [show 0 ≤ e⁻¹^2 * ‖α‖^2 by positivity])
 have D : s⁻¹^2 ≤ 1:=by
  have : s⁻¹ ≤ 1:=inv_le_one_of_one_le₀ P; nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ s by linarith)]
 have I:=zeB (R:=R) hw hu (by dsimp [e] at k; linarith)
 change 2 * s * H = 2 * e⁻¹ - e⁻¹^2 * ze w u + s⁻¹^2 * e⁻¹^3 * ‖α‖^2 +
  s⁻¹^2 * e⁻¹^4 * fderiv ℝ (fderiv ℝ w) u α α at I
 have G:=congrArg (fun z => e^2 * z) I
 have S : ze w u + 2 * w u = -(2 * e^2 * (H - R⁻¹)) - 2 * R⁻¹ * w u^2 - 2 * e^2 * (s - 1) * H +
   (s⁻¹^2 * e⁻¹ * ‖α‖^2 + s⁻¹^2 * e⁻¹^2 * fderiv ℝ (fderiv ℝ w) u α α):=by
  have ac : e ≠ 0:=i.ne'; have Z : R ≠ 0:=J.ne'
  have l : e^2 * (2 * e⁻¹ - e⁻¹^2 * ze w u + s⁻¹^2 * e⁻¹^3 * ‖α‖^2 +
    s⁻¹^2 * e⁻¹^4 * fderiv ℝ (fderiv ℝ w) u α α) =
    2 * e - ze w u + s⁻¹^2 * e⁻¹ * ‖α‖^2 +
     s⁻¹^2 * e⁻¹^2 * fderiv ℝ (fderiv ℝ w) u α α:=by field_simp
  rw [l] at G
  have Y : 2 * e + 2 * w u - 2 * e^2 * R⁻¹ = -(2 * R⁻¹ * w u^2):=by
   dsimp [e]; field_simp; ring
  linarith
 have A : ‖α‖ = ‖fderiv ℝ w u‖:=zbb w u
 have aa : |-(2 * e^2 * (H - R⁻¹))| ≤ 4 * K:=by
  rw [abs_neg,qay,qaw (by positivity : 0 ≤ 2 * e^2)]
  have : 2 * e^2 ≤ 4:=by nlinarith
  exact (qa5 this hH (qax _) (by norm_num))
 have a9 : |2 * R⁻¹ * w u^2| ≤ 4 * w u^2:=by
  rw [qaw (by positivity)]; nlinarith [qE (w u)]
 have j : 0 ≤ s - 1 ∧ s - 1 ≤ ((1 : ℝ) / 2) * e⁻¹^2 * ‖α‖^2:=by
  refine ⟨by linarith,?_⟩
  have ab : (s - 1) * (s + 1) = e⁻¹^2 * ‖α‖^2:=by
   calc
    (s - 1) * (s + 1) = s^2 - 1:=by ring
    _ = e⁻¹^2 * ‖α‖^2:=by rw [sq_sqrt (by positivity)]; ring
  nlinarith
 have V : |H| ≤ 3:=by
  have:=abs_le.mp hH
  exact abs_le.mpr ⟨by linarith [inv_nonneg.mpr J.le],by linarith⟩
 have a8 : |2 * e^2 * (s - 1) * H| ≤ 3 * ‖α‖^2:=by
  rw [qay,qaw (qai (by positivity) j.1)]
  have M : 2 * e^2 * (s - 1) ≤ ‖α‖^2:=by
   calc
    2 * e^2 * (s - 1) ≤ 2 * e^2 * (((1 : ℝ) / 2) * e⁻¹^2 * ‖α‖^2) :=
      qu j.2 (by positivity)
    _ = ‖α‖^2:=by have:=i.ne'; field_simp
  calc
   2 * e^2 * (s - 1) * |H| ≤ ‖α‖^2 * 3 :=
     qa5 M V (qax _) (qE _)
   _ = 3 * ‖α‖^2:=by ring
 have r : |fderiv ℝ (fderiv ℝ w) u α α| ≤ 200 * ‖α‖^2:=by
  have M:=le_opNorm (fderiv ℝ (fderiv ℝ w) u α) α; have h2:=le_opNorm (fderiv ℝ (fderiv ℝ w) u) α
  rw [qB] at M
  calc
   |fderiv ℝ (fderiv ℝ w) u α α| ≤ ‖fderiv ℝ (fderiv ℝ w) u‖ * ‖α‖ * ‖α‖ :=
     M.trans (qv h2 (qD α))
   _ ≤ 200 * ‖α‖ * ‖α‖:=qv
     (qv T (qD α)) (qD α)
   _ = 200 * ‖α‖^2:=by ring
 have a7 : |s⁻¹^2 * e⁻¹ * ‖α‖^2 + s⁻¹^2 * e⁻¹^2 * fderiv ℝ (fderiv ℝ w) u α α| ≤
   1803 * ‖α‖^2:=by
  refine (abs_add_le _ _).trans ?_
  have ha : |s⁻¹^2 * e⁻¹ * ‖α‖^2| ≤ 3 * ‖α‖^2:=by
   rw [qaw (qai (qai (qE _) (inv_nonneg.mpr i.le)) (qE _))]
   have O : s⁻¹^2 * e⁻¹ ≤ 3:=by
    simpa using qa5 D o (inv_nonneg.mpr i.le) zero_le_one
   exact qv O (qE _)
  have hb : |s⁻¹^2 * e⁻¹^2 * fderiv ℝ (fderiv ℝ w) u α α| ≤ 1800 * ‖α‖^2:=by
   rw [qay,qaw (qai (qE _) (qE _))]
   have Q : e⁻¹^2 ≤ 9:=by
    calc
     e⁻¹^2 = e⁻¹ * e⁻¹:=sq _
     _ ≤ 3 * 3:=qa5 o o (inv_nonneg.mpr i.le) (by norm_num)
     _ = 9:=by norm_num
   have B : s⁻¹^2 * e⁻¹^2 ≤ 9:=by
    simpa using qa5 D Q (qE _) zero_le_one
   calc
    s⁻¹^2 * e⁻¹^2 * |fderiv ℝ (fderiv ℝ w) u α α|
     ≤ 9 * (200 * ‖α‖^2):=qa5 B r (qax _) (by norm_num)
    _ = 1800 * ‖α‖^2:=by ring
  linarith
 rw [S,← A]
 have a1:=abs_add_le (-(2 * e^2 * (H - R⁻¹)) - 2 * R⁻¹ * w u^2 - 2 * e^2 * (s - 1) * H)
  (s⁻¹^2 * e⁻¹ * ‖α‖^2 + s⁻¹^2 * e⁻¹^2 * fderiv ℝ (fderiv ℝ w) u α α)
 have a2:=abs_sub (-(2 * e^2 * (H - R⁻¹)) - 2 * R⁻¹ * w u^2) (2 * e^2 * (s - 1) * H)
 have a3:=abs_sub (-(2 * e^2 * (H - R⁻¹))) (2 * R⁻¹ * w u^2); linarith
private lemma zeD {R e : ℝ} {w : qa → ℝ}
  (T : (1 : ℝ) / 2 ≤ R) (S : R ≤ 1) (V : 0 ≤ e) (H : e ≤ 1) (A : zq w)
  (I : ∀ u ∈ qc,|w u| ≤ (10 : ℝ)⁻¹^4)
  (O : ∀ u ∈ qc,‖fderiv ℝ w u‖ ≤ (10 : ℝ)⁻¹^4)
  (N : ∀ u ∈ qc,‖fderiv ℝ (fderiv ℝ w) u‖ ≤ 200)
  (B : ∀ i : Fin 3,zb (fun u => u i * w u) = 0)
  (hH : ∀ u ∈ qc, |levelSetMeanCurvature (zt (fun x => R + w x)) ((R + w u) • u) - R⁻¹| ≤ e) :
  ∀ v ∈ qc,|w v| ≤ 27 * e:=by
 let j : ℝ:=(10 : ℝ)⁻¹^4
 have P : ∀ u ∈ qc, (ze w u + 2 * w u)^2 ≤
   32 * e^2 + (4 * 1810^2 * j^2) * (w u^2 + ‖fderiv ℝ w u‖^2):=fun u o => by
  have hb:=zeC T S H A o ((I u o).trans (by norm_num)) (N u o) (hH u o)
  have h1 : w u^2 ≤ j * |w u|:=by
   rw [← sq_abs,sq]; exact qv (I u o) (qax _)
  have h2 : ‖fderiv ℝ w u‖^2 ≤ j * ‖fderiv ℝ w u‖:=by
   rw [sq]; exact qv (O u o) (qD _)
  have W : |ze w u + 2 * w u| ≤ 4 * e + 1810 * j * (|w u| + ‖fderiv ℝ w u‖):=by
   have : (0 : ℝ) ≤ j:=by positivity
   nlinarith [qax (w u),qD (fderiv ℝ w u)]
  have J:=mul_self_le_mul_self (qax _) W; rw [← sq,sq_abs,← sq] at J
  refine J.trans ?_
  have ha:=qE (4 * e - 1810 * j * (|w u| + ‖fderiv ℝ w u‖)); have a3:=qE (|w u| - ‖fderiv ℝ w u‖)
  have : |w u| ^ 2 = w u^2:=sq_abs _; nlinarith
 have Q : qr (fun u => (ze w u + 2 * w u)^2) (sphere 0 1) :=
  (A.continuousOn_lap.add (continuousOn_const.mul A.continuousOn_sphere)).pow 2
 have k : qr (fun u => w u^2) (sphere 0 1):=A.continuousOn_sphere.pow 2
 have l : qr (fun u => ‖fderiv ℝ w u‖^2) (sphere 0 1):=by
  have : (fun u => ‖fderiv ℝ w u‖^2) = fun u => ‖gradient w u‖^2:=by
   ext u; rw [zbb]
  rw [this]; exact A.continuousOn_gradient.norm.pow 2
 have K : zb (fun u => (ze w u + 2 * w u)^2) ≤ 32 * e^2 * (4 * pi) + (4 * 1810^2 * j^2) *
    (zb (fun u => w u^2) + zb (fun u => ‖fderiv ℝ w u‖^2)):=by
  have h0:=zas Q
   (g:=fun u => 32 * e^2 * (1 : ℝ) + (4 * 1810^2 * j^2) * (w u^2 + ‖fderiv ℝ w u‖^2))
   (continuousOn_const.add (continuousOn_const.mul (k.add l)))
   fun u o => by simpa using P u o
  rwa [z9 (f:=fun _ => 32 * e^2 * (1 : ℝ))
   (g:=fun u => (4 * 1810^2 * j^2) * (w u^2 + ‖fderiv ℝ w u‖^2))
   qw (continuousOn_const.mul (k.add l)),
   zK,za2,zK,z9 k l] at h0
 rcases zeA A B with ⟨a0,a1,a2⟩; set M:=zb (fun u => (ze w u + 2 * w u)^2)
 have U : 0 ≤ M:=zaA fun _ _ => qE _
 have G : (4 * 1810^2 * j^2) * (3 + (1 : ℝ) / 4) ≤ (1 : ℝ) / 2:=by
  dsimp [j]; norm_num
 have hM : M ≤ 256 * pi * e^2:=by
  have h1 : (4 * 1810^2 * j^2) * (zb (fun u => w u^2) + zb (fun u => ‖fderiv ℝ w u‖^2)) ≤
    ((1 : ℝ) / 2) * M :=
   calc
    _ ≤ (4 * 1810^2 * j^2) * ((3 + (1 : ℝ) / 4) * M) :=
      qu (by linarith) (by positivity)
    _ = ((4 * 1810^2 * j^2) * (3 + (1 : ℝ) / 4)) * M:=by ring
    _ ≤ ((1 : ℝ) / 2) * M:=qv G U
  have h2 : M ≤ 32 * e^2 * (4 * pi) + ((1 : ℝ) / 2) * M:=K.trans (by linarith)
  have W : 2 * (32 * e^2 * (4 * pi)) = 256 * pi * e^2:=by ring
  linarith
 intro v X; have a4:=zet A X
 have Z : (sqrt (4 * pi))⁻¹ * sqrt (zb (fun u => w u^2)) ≤ 4 * e:=by
  have r : zb (fun u => w u^2) ≤ (4 * pi) * (4 * e)^2:=by linarith
  calc
   (sqrt (4 * pi))⁻¹ * sqrt (zb (fun u => w u^2))
    ≤ (sqrt (4 * pi))⁻¹ * sqrt ((4 * pi) * (4 * e)^2) :=
     qu (sqrt_le_sqrt r) (by positivity)
   _ = 4 * e:=by
     rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * pi),
      sqrt_sq (by positivity : 0 ≤ 4 * e),
      inv_mul_cancel_left₀ (sqrt_pos.mpr (by positivity)).ne']
 have Y : (sqrt (2 * pi))⁻¹ *
   sqrt (zb (fun u => ze w u^2)) ≤ 23 * e:=by
  have D : zb (fun u => ze w u^2) ≤ (2 * pi) * (23 * e)^2:=by
   have : 4 * (256 * pi * e^2) ≤ (2 * pi) * (23 * e)^2:=by
    nlinarith [pi_pos,qE e]
   linarith
  calc
   (sqrt (2 * pi))⁻¹ * sqrt (zb (fun u => ze w u^2))
    ≤ (sqrt (2 * pi))⁻¹ * sqrt ((2 * pi) * (23 * e)^2) :=
     qu (sqrt_le_sqrt D) (by positivity)
   _ = 23 * e:=by
     rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * pi),
      sqrt_sq (by positivity : 0 ≤ 23 * e),
      inv_mul_cancel_left₀ (sqrt_pos.mpr (by positivity)).ne']
 linarith
private noncomputable def zi : ℝ:=(10 : ℝ)⁻¹^6
private lemma zab : 0 < zi:=by unfold zi; positivity
private def zat (R : ℝ) (r : qa → ℝ) : Prop := (1 : ℝ) / 2 ≤ R ∧ R ≤ 1 ∧ zq r ∧
 (∀ u ∈ qc,|r u - R| ≤ zi) ∧
 (∀ u ∈ qc,‖fderiv ℝ r u‖ ≤ zi) ∧
 (∀ u ∈ qc,‖fderiv ℝ (fderiv ℝ r) u‖ ≤ 40)
private lemma zap {R : ℝ} {r : qa → ℝ} (G : zat R r) {a u : qa} (V : ‖a‖ ≤ 4 * zi) (P : u ∈ qc)
  {t : ℝ} (O : t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4)) :
  a + t • u ∈ zx ∧
  t - 4 * zi ≤ ‖a + t • u‖ ∧ ‖a + t • u‖ ≤ t + 4 * zi ∧
  ‖gradient (zt r) (a + t • u) - u‖ ≤ 30 * zi ∧
  (99 : ℝ) / 100 ≤ fderiv ℝ (zt r) (a + t • u) u:=by
 have i:=zG.mp P
 have Q : ‖t • u‖ = t:=by
  rw [qat,i,qak,qB,qav (by linarith [O.1])]
 have J : ‖a + t • u‖ ≤ t + 4 * zi:=by
  linarith [qaz a (t • u)]
 have l : t - 4 * zi ≤ ‖a + t • u‖:=by
  have:=norm_sub_le (a + t • u) a
  rw [add_sub_cancel_left] at this; linarith
 have B : (3 : ℝ) / 10 ≤ ‖a + t • u‖:=by unfold zi at l; linarith [O.1]
 have A : a + t • u ∈ zx:=by change (1 : ℝ) / 4 < ‖a + t • u‖; linarith
 have k : ‖a + t • u‖⁻¹ ≤ (10 : ℝ) / 3:=by
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 10) B
 have e : 0 < ‖a + t • u‖:=by linarith
 rcases zbA G.2.2.1 A with ⟨_,K,_⟩; set z:=a + t • u; have j : zd z ∈ qc := zW (zF A)
 have o : gradient r z = ‖z‖⁻¹ • gradient r (zd z):=by
  have:=G.2.2.1.gradient_smul (z0 j) e (by simpa [zd,smul_smul,mul_inv_cancel₀ e.ne'] using A)
  simpa [zd,smul_smul,mul_inv_cancel₀ e.ne'] using this
 have T : ‖‖z‖⁻¹ • z - u‖ ≤ ((80 : ℝ) / 3) * zi:=by
  have I : ‖z‖⁻¹ • z - u = ‖z‖⁻¹ • (a + (t - ‖z‖) • u):=by
   have D : u = ‖z‖⁻¹ • (‖z‖ • u):=by rw [qaq,qF e.ne',qao]
   conv_lhs => rw [D]
   rw [← smul_sub]; congr 1; dsimp [z]; rw [sub_smul]; abel
  rw [I,qat,qB,qav (inv_pos.mpr e)]
  have H : ‖a + (t - ‖z‖) • u‖ ≤ 8 * zi:=by
   have U:=qaz a ((t - ‖z‖) • u); rw [qat,i,qak,qB] at U
   have : |t - ‖z‖| ≤ 4 * zi:=abs_le.mpr ⟨by linarith,by linarith⟩
   linarith
  calc
   ‖z‖⁻¹ * ‖a + (t - ‖z‖) • u‖ ≤ ((10 : ℝ) / 3) * (8 * zi) :=
     qa5 k H (qD _) (by norm_num)
   _ = ((80 : ℝ) / 3) * zi:=by ring
 have S : ‖gradient r z‖ ≤ ((10 : ℝ) / 3) * zi:=by
  rw [o,qat,qB,qav (inv_pos.mpr e),zbb]; exact qa5 k (G.2.2.2.2.1 _ j) (qD _) (by norm_num)
 have w : ‖gradient (zt r) z - u‖ ≤ 30 * zi:=by
  rw [K,show ‖z‖⁻¹ • z - gradient r z - u = (‖z‖⁻¹ • z - u) - gradient r z by abel]
  linarith [norm_sub_le (‖z‖⁻¹ • z - u) (gradient r z)]
 have M : (99 : ℝ) / 100 ≤ fderiv ℝ (zt r) z u:=by
  have heq : fderiv ℝ (zt r) z u =
    1 + inner ℝ (gradient (zt r) z - u) u:=by
   rw [qJ,qt,i,one_pow,gradient, qaW]; ring
  have N : |inner ℝ (gradient (zt r) z - u) u| ≤ 30 * zi := (qag _ _).trans (by rw [i,qak]; exact w)
  rw [heq]; have:=(abs_le.mp N).1; unfold zi at this; linarith
 exact ⟨A,l,J,w,M⟩
private lemma zcm {R : ℝ} {r : qa → ℝ} (Y : zat R r) {a u : qa} (U : ‖a‖ ≤ 4 * zi) (T : u ∈ qc) :
  (∃ t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4),zt r (a + t • u) = 0) ∧
  (∀ t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4),zt r (a + t • u) = 0 → |t - R| ≤ 6 * zi) ∧
  StrictMonoOn (fun t => zt r (a + t • u)) (Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4)):=by
 rcases Y with ⟨A,w,l,k,_,_⟩; let G : ℝ → ℝ:=fun t => zt r (a + t • u)
 have O : ∀ t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4),
   qj G (fderiv ℝ (zt r) (a + t • u) u) t:=fun t B => by
  have H:=(zap ⟨A,w,l,k,‹_›,‹_›⟩ U T B).1
  have heq : zt r =ᶠ[nhds (a + t • u)] fun x => ‖x‖ - r x:=by
   filter_upwards [zR.mem_nhds H] with x S using zaB l S
  have W : qq ℝ (zt r) (a + t • u) := (((zaW (zF H)).sub
    (l.differentiableAt H).hasFDerivAt).congr_of_eventuallyEq heq).differentiableAt
  have X : qj (fun s : ℝ => a + s • u) u t:=by
   simpa using ((qU t).smul_const u).const_add a
  exact W.hasFDerivAt.comp_hasDerivAt t X
 have o : qr G (Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4)) :=
  fun t B => (O t B).continuousAt.continuousWithinAt
 have j : StrictMonoOn G (Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) o fun t B => by
   have M : t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=qa2 B; rw [(O t M).deriv]
   linarith [(zap ⟨A,w,l,k,‹_›,‹_›⟩ U T M).2.2.2.2]
 have e : R - 6 * zi ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=by
  unfold zi; constructor <;> linarith
 have i : R + 6 * zi ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=by
  unfold zi; constructor <;> linarith
 have P : G (R - 6 * zi) < 0:=by
  rcases zap ⟨A,w,l,k,‹_›,‹_›⟩ U T e with ⟨H,_,a1,_⟩; have N:=(abs_le.mp (k _ (zW (zF H)))).1
  dsimp [G,zt]; change ‖_‖ - r (zd _) < 0; linarith [zab]
 have Q : 0 < G (R + 6 * zi):=by
  rcases zap ⟨A,w,l,k,‹_›,‹_›⟩ U T i with ⟨H,a0,_,_⟩; have N:=(abs_le.mp (k _ (zW (zF H)))).2
  dsimp [G,zt]; change 0 < ‖_‖ - r (zd _); linarith [zab]
 have V : R - 6 * zi ≤ R + 6 * zi:=by linarith [zab]
 have D : Icc (R - 6 * zi) (R + 6 * zi) ⊆ Icc (1 / 3) (5 / 4) :=
  fun _ S => ⟨e.1.trans S.1,S.2.trans i.2⟩
 rcases intermediate_value_Icc V (o.mono D) ⟨P.le,Q.le⟩ with ⟨J,I,K⟩
 refine ⟨⟨J,D I,K⟩,fun t B h0 => abs_le.mpr ⟨?_,?_⟩,j⟩
 · by_contra Z; have:=j B e (by linarith); linarith
 · by_contra a2; have:=j i B (by linarith); linarith
private noncomputable def zr (r : qa → ℝ) (a x : qa) : ℝ :=
 @dite ℝ (∃ t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4),
  zt r (a + t • zd x) = 0) (Classical.propDecidable _)
  (fun h => h.choose) (fun _ => 1)
private lemma zeE (r : qa → ℝ) (a x : qa) {t : ℝ} (i : 0 < t) :
  zr r a (t • x) = zr r a x:=by
 have e : zd (t • x) = zd x:=by
  simp only [zd,norm_smul,norm_eq_abs,abs_of_pos i,mul_inv,smul_smul]
  congr 1; field_simp
 unfold zr; rw [e]
private lemma zaj {R : ℝ} {r : qa → ℝ} (A : zat R r) {a u : qa} (D : ‖a‖ ≤ 4 * zi) (w : u ∈ qc) :
  zr r a u ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4) ∧
  zt r (a + zr r a u • u) = 0 ∧
  |zr r a u - R| ≤ 6 * zi:=by
 have l : zd u = u:=by simp [zd,zG.mp w]
 rcases zcm A D w with ⟨B,o,_⟩
 have i : ∃ t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4),
   zt r (a + t • zd u) = 0:=by rwa [l]
 set e : ℝ:=i.choose; have heq : zr r a u = e:=dif_pos i
 have k : e ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=i.choose_spec.1
 have j : zt r (a + e • u) = 0:=by
  have G : zt r (a + e • zd u) = 0:=i.choose_spec.2; rwa [l] at G
 rw [heq]; exact ⟨k,j,o e k j⟩
private lemma zdr {R : ℝ} {r : qa → ℝ} (i : zat R r) {a u : qa} (j : ‖a‖ ≤ 4 * zi) (e : u ∈ qc)
  {t : ℝ} (l : t ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4))
  (w : zt r (a + t • u) = 0) : t = zr r a u:=by
 rcases zaj i j e with ⟨o,k,_⟩; exact (zcm i j e).2.2.injOn l o (w.trans k.symm)
private lemma zds {R : ℝ} {r : qa → ℝ} (A : zat R r) {a : qa} (u : ‖a‖ ≤ 4 * zi) (y : qa) :
  a + y ∈ zaG r ↔ y ∈ zaG (zr r a):=by
 have e : ∀ z : qa,z ≠ 0 → R - zi ≤ r (‖z‖⁻¹ • z):=fun z I => by
  have h:=(abs_le.mp (A.2.2.2.1 _ (zW I))).1; dsimp [zd] at h; linarith
 have w : ∀ z : qa,z ≠ 0 → r (‖z‖⁻¹ • z) ≤ R + zi:=fun z I => by
  have h:=(abs_le.mp (A.2.2.2.1 _ (zW I))).2; dsimp [zd] at h; linarith
 have V:=A.1; have U:=A.2.1
 by_cases o : y = 0
 · subst o
   refine iff_of_true ?_ (Or.inl rfl)
   by_cases H : a = 0
   · simp [zaG,H]
   · right; rw [qam]; have h:=e a H; unfold zi at u h; linarith
 have J : zd y ∈ qc:=zW o
 have k : y = ‖y‖ • zd y:=by
  simp [zd,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr o)]
 rcases zaj A u J with ⟨i,G,N⟩
 have B : y ∈ zaG (zr r a) ↔ ‖y‖ ≤ zr r a (zd y):=by
  simp [zaG,zd,o]
 rw [B]
 by_cases Q : ‖y‖ < (1 : ℝ) / 3
 · refine iff_of_true ?_ (Q.le.trans i.1)
   by_cases l : a + y = 0
   · exact Or.inl l
   · right; have T:=e (a + y) l; have X:=qaz a y; unfold zi at u T; linarith
 by_cases P : ‖y‖ ≤ (5 : ℝ) / 4
 · have O : ‖y‖ ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=⟨le_of_not_gt Q,P⟩
   have j : a + y ≠ 0:=zF (k ▸ (zap A u J O).1)
   have D : a + y ∈ zaG r ↔ zt r (a + ‖y‖ • zd y) ≤ 0:=by
    rw [← k]; simp [zaG,zt,j]
   rw [D,← G]; exact (zcm A u J).2.2.le_iff_le O i
 · have M : (5 : ℝ) / 4 < ‖y‖:=lt_of_not_ge P
   refine iff_of_false ?_ (not_le_of_gt (i.2.trans_lt M))
   rintro (l | hle)
   · have : ‖y‖ ≤ ‖a‖:=by
      have h:=norm_sub_le (a + y) a; rw [add_sub_cancel_left,l,norm_zero] at h; linarith
     unfold zi at u; linarith
   · have j : a + y ≠ 0:=fun W => by
      have h:=norm_sub_le (a + y) a; rw [add_sub_cancel_left,W,norm_zero] at h
      unfold zi at u; linarith
     have K:=w (a + y) j
     have S : ‖y‖ - ‖a‖ ≤ ‖a + y‖:=by
      have:=norm_sub_le (a + y) a; rw [add_sub_cancel_left] at this; linarith
     unfold zi at u K; linarith
private lemma zeF {R : ℝ} {r : qa → ℝ} (D : zat R r)
  {a b u : qa} (ha : ‖a‖ ≤ 4 * zi) (hb : ‖b‖ ≤ 4 * zi)
  (G : u ∈ qc) :
  |zr r b u - zr r a u + inner ℝ (b - a) u| ≤ 90 * zi * ‖b - a‖:=by
 set e:=zr r a u; set τb:=zr r b u; rcases zaj D ha G with ⟨I,N,_⟩; rcases zaj D hb G with ⟨H,M,_⟩
 let c : ℝ → qa:=fun s => (1 - s) • a + s • b; let o : ℝ → ℝ:=fun s => (1 - s) * e + s * τb
 let z : ℝ → qa:=fun s => c s + o s • u
 have j : ∀ s ∈ Icc (0 : ℝ) 1,
   ‖c s‖ ≤ 4 * zi ∧ o s ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=fun s k => by
  have X : 0 ≤ 1 - s:=by linarith [k.2]
  refine ⟨(qaz _ _).trans ?_,⟨by dsimp [o]; nlinarith [I.1,H.1,k.1],
   by dsimp [o]; nlinarith [I.2,H.2,k.1]⟩⟩
  rw [qat,qat,qB,qB,qaw X, qaw k.1]
  calc
   (1 - s) * ‖a‖ + s * ‖b‖
    ≤ (1 - s) * (4 * zi) + s * (4 * zi) :=
     add_le_add (qu ha X) (qu hb k.1)
   _ = 4 * zi:=by ring
 have hd : ∀ s ∈ Icc (0 : ℝ) 1,qj (fun q => zt r (z q))
   (inner ℝ (gradient (zt r) (z s)) ((b - a) + (τb - e) • u)) s:=fun s k => by
  have i:=(zap D (j s k).1 G (j s k).2).1
  have heq : zt r =ᶠ[nhds (z s)] fun x => ‖x‖ - r x:=by
   filter_upwards [zR.mem_nhds i] with x hx using zaB D.2.2.1 hx
  have V : qq ℝ (zt r) (z s) := (((zaW (zF i)).sub
    (D.2.2.1.differentiableAt i).hasFDerivAt).congr_of_eventuallyEq heq).differentiableAt
  have U : qj z ((b - a) + (τb - e) • u) s:=by
   have W : qj c (b - a) s := ((((qU s).const_sub 1).smul_const a).add
     ((qU s).smul_const b)).congr_deriv (by module)
   have K : qj o (τb - e) s := ((((qU s).const_sub 1).mul_const e).add
     ((qU s).mul_const τb)).congr_deriv (by ring)
   exact W.add (K.smul_const u)
  refine (V.hasFDerivAt.comp_hasDerivAt s U).congr_deriv ?_
  rw [gradient,qaW]
 have B : qr (fun q => zt r (z q)) (Icc 0 1) := fun s k => (hd s k).continuousAt.continuousWithinAt
 rcases exists_hasDerivAt_eq_slope (fun q => zt r (z q)) _ zero_lt_one B
  (fun s k => hd s (qaD k)) with ⟨s₀,hs₀,hslope⟩
 have P : z 0 = a + e • u:=by simp [z,c,o]
 have O : z 1 = b + τb • u:=by simp [z,c,o]
 rw [P,O,N,M,sub_self,zero_div] at hslope; have l:=qaD hs₀
 have T:=(zap D (j s₀ l).1 G (j s₀ l).2).2.2.2.1; set w:=gradient (zt r) (z s₀) - u; have A:=zG.mp G
 have S : (τb - e) + inner ℝ (b - a) u = -inner ℝ w ((b - a) + (τb - e) • u):=by
  have Z : inner ℝ (gradient (zt r) (z s₀)) ((b - a) + (τb - e) • u) =
    inner ℝ w ((b - a) + (τb - e) • u) + inner ℝ (b - a) u + (τb - e):=by
   have : gradient (zt r) (z s₀) = w + u:=by simp [w]
   rw [this,qH,qI u,qM u, qt,A,qA u (b - a)]; ring
  linarith
 have J : |τb - e + inner ℝ (b - a) u| ≤
   30 * zi * (‖b - a‖ + |τb - e|):=by
  rw [S,abs_neg]
  refine (qag _ _).trans ?_
  have Q : ‖(b - a) + (τb - e) • u‖ ≤ ‖b - a‖ + |τb - e|:=by
   simpa [norm_smul,A,norm_eq_abs] using qaz (b - a) ((τb - e) • u)
  exact qa5 T Q (qD _) (by linarith [zab])
 have Y : |τb - e| ≤ 2 * ‖b - a‖:=by
  have X : |inner ℝ (b - a) u| ≤ ‖b - a‖:=by
   simpa [A] using qag (b - a) u
  have h2:=abs_sub (τb - e + inner ℝ (b - a) u) (inner ℝ (b - a) u); rw [add_sub_cancel_right] at h2
  have h3 : |τb - e| ≤ (1 + 30 * zi) * ‖b - a‖ + 30 * zi * |τb - e|:=by
   linarith
  have h4 : (1 - 30 * zi) * |τb - e| ≤ (1 + 30 * zi) * ‖b - a‖:=by linarith
  unfold zi at h4; nlinarith [qD (b - a),qax (τb - e)]
 calc
  |τb - e + inner ℝ (b - a) u|
   ≤ 30 * zi * (‖b - a‖ + 2 * ‖b - a‖) :=
    J.trans (qu (by linarith) (by linarith [zab]))
  _ = 90 * zi * ‖b - a‖:=by ring
private lemma zbf {R : ℝ} {r : qa → ℝ} (H : zat R r)
  {a : qa} (ha : ‖a‖ ≤ 4 * zi) : zq (zr r a):=by
 refine ⟨fun x₀ B => ?_,fun t u _ ht => zeE r a u (by linarith)⟩
 have U:=zF B; have Q : 0 < ‖x₀‖:=norm_pos_iff.mpr U; set j:=zd x₀; have D : j ∈ qc:=zW U
 rcases zaj H ha D with ⟨W,Y,X⟩; set i:=zr r a j; set e:=‖x₀‖⁻¹ * i
 have T : e • x₀ = i • j:=by simp [e,j,zd,smul_smul,mul_comm]
 rcases zap H ha D W with ⟨A,_,_,_,a7⟩; let g0 : qa → ℝ:=fun z => ‖z‖ - r z
 let P : qa × ℝ → qa × ℝ:=fun p => (p.1,g0 (a + p.2 • p.1)); have G : a + e • x₀ ∈ zx:=T ▸ A
 have K : ContDiff ℝ qb (fun p : qa × ℝ => a + p.2 • p.1) :=
  contDiff_const.add (contDiff_snd.smul contDiff_fst)
 have O : qp ℝ qb g0 (a + e • x₀) := (zar (zF G)).sub (H.2.2.1.1.contDiffAt (zR.mem_nhds G))
 have l : qp ℝ qb P (x₀,e) := contDiffAt_fst.prodMk
   (ContDiffAt.comp (f:=fun p : qa × ℝ => a + p.2 • p.1) (x₀,e) O K.contDiffAt)
 let L : qa →L[ℝ] ℝ:=fderiv ℝ g0 (a + e • x₀)
 have ai : L = fderiv ℝ (zt r) (a + e • x₀):=by
  have heq : zt r =ᶠ[nhds (a + e • x₀)] g0:=by
   filter_upwards [zR.mem_nhds G] with z hz using zaB H.2.2.1 hz
  exact heq.fderiv_eq.symm
 have a0 : 0 < L x₀:=by
  have : x₀ = ‖x₀‖ • j:=by simp [j,zd,smul_smul,mul_inv_cancel₀ Q.ne']
  rw [this,qas,qar,ai,T]; exact mul_pos Q (by linarith)
 let fL : qa × ℝ →L[ℝ] qa × ℝ := (fst ℝ qa ℝ).prod (e • L.comp (fst ℝ qa ℝ) + (L x₀) • snd ℝ qa ℝ)
 let gL : qa × ℝ →L[ℝ] qa × ℝ := (fst ℝ qa ℝ).prod ((L x₀)⁻¹ • (snd ℝ qa ℝ -
    e • L.comp (fst ℝ qa ℝ)))
 let E:=ContinuousLinearEquiv.equivOfInverse fL gL (fun ⟨v,c⟩ => by
   ext1
   · rfl
   · simp only [fL,gL,ContinuousLinearMap.prod_apply,add_apply,sub_apply,smul_apply,
      comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',smul_eq_mul]
     have:=a0.ne'; field_simp; ring)
  (fun ⟨v,c⟩ => by
   ext1
   · rfl
   · simp only [fL,gL,ContinuousLinearMap.prod_apply,add_apply,sub_apply,smul_apply,
      comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',smul_eq_mul]
     have:=a0.ne'; field_simp; ring)
 have k : qi P (E : (qa × ℝ) →L[ℝ] (qa × ℝ)) (x₀,e):=by
  have J : qi (fun p : qa × ℝ => a + p.2 • p.1) (e • fst ℝ qa ℝ +
     (snd ℝ qa ℝ).smulRight x₀) (x₀,e) :=
   (((snd ℝ qa ℝ).hasFDerivAt (x:=(x₀,e))).smul
    ((fst ℝ qa ℝ).hasFDerivAt (x:=(x₀,e)))).const_add a
  have a4 : qi g0 L (a + e • x₀) := ((O.of_le (WithTop.coe_le_coe.mpr le_top) :
    qp ℝ 1 g0 (a + e • x₀)).differentiableAt qah).hasFDerivAt
  refine ((fst ℝ qa ℝ).hasFDerivAt.prodMk (a4.comp (x₀,e) J)).congr_fderiv ?_
  refine qaX fun p => Prod.ext rfl ?_
  simp [E,fL,add_comm,mul_comm]
 have hn : (qb : WithTop ℕ∞) ≠ 0:=by simp
 have w : P (x₀,e) = (x₀,0):=by
  simp only [P,g0,T]; rw [← zaB H.2.2.1 A,Y]
 let inv:=l.localInverse k hn
 have V : qp ℝ qb inv (x₀,0):=by
  rw [← w]; exact l.to_localInverse k hn
 let σ : qa → ℝ:=fun x => (inv (x,0)).2
 have N : qp ℝ qb σ x₀ := contDiffAt_snd.comp x₀ (V.comp x₀ (contDiffAt_id.prodMk contDiffAt_const))
 have Z : σ x₀ = e:=by
  dsimp [σ,inv]; rw [← w,l.localInverse_apply_image k hn]
 have o : i ∈ Ioo ((1 : ℝ) / 3) ((5 : ℝ) / 4):=by
  have ah:=abs_le.mp X; unfold zi at ah; constructor <;> linarith [H.1,H.2.1]
 have a5 : qs (fun x : qa => ‖x‖ * σ x) x₀ := continuous_norm.continuousAt.mul N.continuousAt
 have ac : ‖x₀‖ * σ x₀ = i:=by rw [Z]; dsimp [e]; exact mul_inv_cancel_left₀ Q.ne' i
 have I : ∀ᶠ x in nhds x₀,P (inv (x,0)) = (x,0):=by
  have ag : qs (fun x : qa => (x,(0 : ℝ))) x₀ := continuousAt_id.prodMk continuousAt_const
  have ad : ∀ᶠ p in nhds (x₀,(0 : ℝ)),P (inv p) = p:=by
   rw [← w]; exact (l.hasStrictFDerivAt' k hn).eventually_right_inverse
  exact ag.eventually ad
 have heq : zr r a =ᶠ[nhds x₀] fun x => ‖x‖ * σ x:=by
  filter_upwards [zR.mem_nhds B,I, a5.eventually (isOpen_Ioo.mem_nhds (ac ▸ o))] with x hx a3 ab
  have h1 : (inv (x,0)).1 = x:=congrArg Prod.fst a3
  have h2 : g0 (a + σ x • x) = 0:=by
   have:=congrArg Prod.snd a3; dsimp [P,σ] at this ⊢; rwa [h1] at this
  have ae : 0 < ‖x‖:=norm_pos_iff.mpr (zF hx); have S : zd x ∈ qc := zW (zF hx)
  have a2 : σ x • x = (‖x‖ * σ x) • zd x:=by
   rw [zd,qaq,show ‖x‖ * σ x * ‖x‖⁻¹ = σ x * (‖x‖ * ‖x‖⁻¹) by ring,
    qG ae.ne',qak]
  have M : ‖x‖ * σ x ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=qaD ab; have a9:=(zap H ha S M).1
  have af : zt r (a + (‖x‖ * σ x) • zd x) = 0:=by
   rw [zaB H.2.2.1 a9,← a2]; exact h2
  have a1:=zdr H ha S M af
  have aa : zd (zd x) = zd x:=by
   rw [zd,zG.mp S,inv_one,qao]
  rw [a1]; unfold zr; rw [aa]
 exact (((zar U).mul N).congr_of_eventuallyEq heq).contDiffWithinAt
private lemma zdt {R : ℝ} {r : qa → ℝ} (D : zat R r) {a u : qa} (ha : ‖a‖ ≤ 4 * zi) (hu : u ∈ qc) :
  ‖fderiv ℝ (zr r a) u‖ ≤ 20 * zi:=by
 have o:=zG.mp hu; have e:=z0 hu; set ra:=zr r a; have N : zq ra:=zbf D ha
 rcases zaj D ha hu with ⟨J,ag,K⟩; set H:=ra u; set g:=zt r
 let p : qa → qa:=fun x => a + ra x • zd x
 have V : p u = a + H • u:=by simp [p,H,zd,o]
 rcases zap D ha hu J with ⟨l,T,_,ad,a5⟩; set z:=a + H • u; set P:=fderiv ℝ g z u
 have Q : 0 < P:=by linarith
 have A : (g ∘ p) =ᶠ[nhds u] fun _ => (0 : ℝ):=by
  filter_upwards [zR.mem_nhds e] with x M
  have a7:=zW (zF M); have a8 : ra x = ra (zd x):=(N.unit_eq M).symm
  dsimp [p,g]; rw [a8]; exact (zaj D ha a7).2.1
 have a0 : ∀ {w : qa},w ∈ zx → qp ℝ 2 g w:=fun {w} hw => ((zar (zF hw)).sub
   (D.2.2.1.contDiffAt2 hw)).congr_of_eventuallyEq (by
    filter_upwards [zR.mem_nhds hw] with y hy using zaB D.2.2.1 hy)
 have ak : qp ℝ 2 p u:=contDiffAt_const.add ((N.contDiffAt2 e).smul (zbc (zF e)))
 have j : ∀ x ∈ zx,qi p
   ((fderiv ℝ ra x).smulRight (zd x) + ra x • fderiv ℝ zd x) x :=
  fun x M => (((N.differentiableAt M).hasFDerivAt.smul
   ((zbc (n:=1) (zF M)).differentiableAt
    qah).hasFDerivAt).const_add a).congr_fderiv (by ext v; simp [add_comm])
 have Z : ∀ x ∈ zx,p x ∈ zx →
   fderiv ℝ (g ∘ p) x = (fderiv ℝ g (p x)).comp (fderiv ℝ p x):=fun x M aa =>
  fderiv_comp x ((a0 aa).differentiableAt (by norm_num)) (j x M).differentiableAt
 have G : ∀ v : qa,fderiv ℝ g z (fderiv ℝ p u v) = 0:=fun v => by
  have h0 : fderiv ℝ (g ∘ p) u = 0:=by rw [A.fderiv_eq]; simp
  rw [Z u e (V ▸ l),V] at h0; simpa using qaY h0 v
 have I : fderiv ℝ p u =
   (fderiv ℝ ra u).smulRight u + H • fderiv ℝ zd u:=by
  simpa [zd,o] using (j u e).fderiv
 have aj : ‖fderiv ℝ g z‖ ≤ 2:=by
  rw [← zbb]
  have:=qaz (gradient g z - u) u
  rw [sub_add_cancel,o] at this; unfold zi at ad; linarith
 have ae : ‖fderiv ℝ ra u‖ ≤ 20 * zi:=by
  refine qaU _ (by linarith [zab]) fun v => ?_
  have hv:=G v; rw [I] at hv
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,
   map_add,map_smul,smul_eq_mul] at hv
  have O : inner ℝ u (fderiv ℝ zd u v) = 0:=by
   rw [zc0 o,qK,qM, qt,o]; ring
  have W : ‖fderiv ℝ zd u v‖ ≤ ‖v‖:=by
   simpa using qaV (fderiv ℝ zd u) (zbN o) v
  have ac : |fderiv ℝ g z (fderiv ℝ zd u v)| ≤ 17 * zi * ‖v‖:=by
   rcases zbA D.2.2.1 l with ⟨Y,_,_⟩; set k:=fderiv ℝ zd u v
   have B : 0 < ‖z‖:=norm_pos_iff.mpr (zF l)
   have a6 : (3 : ℝ) / 10 ≤ ‖z‖:=by
    have:=D.1; have:=(abs_le.mp K).1; unfold zi at T this; linarith
   have U : ‖z‖⁻¹ ≤ (10 : ℝ) / 3:=by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 10) a6
   have ab : inner ℝ (‖z‖⁻¹ • z) k = ‖z‖⁻¹ * inner ℝ a k:=by
    rw [qL,qa0]; dsimp [z]; rw [qH,qL,qa0,O,qal,qam]
   have X : fderiv ℝ r z = ‖z‖⁻¹ • fderiv ℝ r (zd z):=by
    have S:=zW (zF l)
    have:=D.2.2.1.fderiv_smul (z0 S) B (by simpa [zd,smul_smul,mul_inv_cancel₀ B.ne'] using l)
    simpa [zd,smul_smul,mul_inv_cancel₀ B.ne'] using this
   rw [Y,sub_apply,innerSL_apply_apply,ab,X,smul_apply,qar]
   have ao : |‖z‖⁻¹ * inner ℝ a k| ≤ ((40 : ℝ) / 3) * zi * ‖v‖:=by
    rw [qay,qav (inv_pos.mpr B)]
    have af : |inner ℝ a k| ≤ 4 * zi * ‖v‖ := (qag a k).trans (qa5 ha W (qD k) (by linarith [zab]))
    calc
     ‖z‖⁻¹ * |inner ℝ a k| ≤ ((10 : ℝ) / 3) * (4 * zi * ‖v‖) :=
       qa5 U af (qax _) (by norm_num)
     _ = ((40 : ℝ) / 3) * zi * ‖v‖:=by ring
   have an : |‖z‖⁻¹ * fderiv ℝ r (zd z) k| ≤ ((10 : ℝ) / 3) * zi * ‖v‖:=by
    rw [qay,qav (inv_pos.mpr B)]
    have a9 : |fderiv ℝ r (zd z) k| ≤ zi * ‖v‖:=by
     rw [← qB]; exact (le_opNorm _ k).trans (qa5 (D.2.2.2.2.1 _ (zW (zF l))) W (qD k) zab.le)
    calc
     ‖z‖⁻¹ * |fderiv ℝ r (zd z) k| ≤ ((10 : ℝ) / 3) * (zi * ‖v‖) :=
       qa5 U a9 (qax _) (by norm_num)
     _ = ((10 : ℝ) / 3) * zi * ‖v‖:=by ring
   have:=abs_sub (‖z‖⁻¹ * inner ℝ a k) (‖z‖⁻¹ * fderiv ℝ r (zd z) k)
   have:=qai zab.le (qD v)
   linarith
  have i : 0 ≤ H ∧ H ≤ 11 / 10:=by
   have:=D.2.1; have:=(abs_le.mp K).2; unfold zi at this
   exact ⟨by linarith [J.1],by linarith⟩
  have ai : P * |fderiv ℝ ra u v| ≤ H * (17 * zi * ‖v‖):=by
   have heq : P * fderiv ℝ ra u v = -(H * fderiv ℝ g z (fderiv ℝ zd u v)):=by
    dsimp [P]; linarith
   have:=congrArg abs heq
   rw [qay,qav Q,abs_neg,qay,qaw i.1] at this; rw [this]; exact qu ac i.1
  have a4 : H * (17 * zi * ‖v‖) ≤ (187 / 10) * (zi * ‖v‖):=by
   have:=qv i.2 (show 0 ≤ 17 * zi * ‖v‖ by linarith [qai zab.le (qD v)])
   linarith
  have a2 : ((99 : ℝ) / 100) * |fderiv ℝ ra u v| ≤ P * |fderiv ℝ ra u v| := qv a5 (qax _); rw [qB]
  have:=qai zab.le (qD v)
  linarith
 exact ae
private lemma zeG {g : qa → ℝ} {p : qa → qa} {u : qa} (B : (g ∘ p) =ᶠ[nhds u] fun _ => (0 : ℝ))
  (G : qp ℝ 2 g (p u)) (k : qp ℝ 2 p u) (v w : qa) :
  fderiv ℝ (fderiv ℝ g) (p u) (fderiv ℝ p u v) (fderiv ℝ p u w) +
   fderiv ℝ g (p u) (fderiv ℝ (fderiv ℝ p) u v w) = 0:=by
 let C:=ContinuousLinearMap.compL ℝ qa qa ℝ
 have e : fderiv ℝ (g ∘ p) =ᶠ[nhds u] fun x => C (fderiv ℝ g (p x)) (fderiv ℝ p x):=by
  filter_upwards [k.eventually (by simp),
   k.continuousAt.eventually (G.eventually (by simp))] with x r A
  exact fderiv_comp x (A.differentiableAt (by norm_num)) (r.differentiableAt (by norm_num))
 have j : qi (fun x => fderiv ℝ g (p x))
   ((fderiv ℝ (fderiv ℝ g) (p u)).comp (fderiv ℝ p u)) u :=
  (((G.fderiv_right (m:=1) (by norm_num)).differentiableAt qah).hasFDerivAt).comp u
   (k.differentiableAt (by norm_num)).hasFDerivAt
 have i : qi (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) u) u :=
  ((k.fderiv_right (m:=1) (by norm_num)).differentiableAt qah).hasFDerivAt
 have D:=C.hasFDerivAt_of_bilinear j i
 have J : fderiv ℝ (fderiv ℝ (g ∘ p)) u = 0:=by
  have I : fderiv ℝ (g ∘ p) =ᶠ[nhds u] fun _ => 0:=by
   filter_upwards [B.eventually_nhds] with x H
   rw [EventuallyEq.fderiv_eq H]; simp
  rw [I.fderiv_eq]; simp
 have o:=(D.congr_of_eventuallyEq e).fderiv.symm.trans J; have l:=qaY (qaY o v) w
 change fderiv ℝ g (p u) (fderiv ℝ (fderiv ℝ p) u v w) +
  fderiv ℝ (fderiv ℝ g) (p u) (fderiv ℝ p u v) (fderiv ℝ p u w) = 0 at l
 linarith
private lemma zeH {ra : qa → ℝ} (k : zq ra) (a : qa) {u : qa} (H : u ∈ qc) (v w : qa) :
  fderiv ℝ (fderiv ℝ (fun x => a + ra x • zd x)) u v w = (fderiv ℝ (fderiv ℝ ra) u v w) • u +
   (fderiv ℝ ra u w) • (fderiv ℝ zd u v) +
   (fderiv ℝ ra u v) • (fderiv ℝ zd u w) +
   ra u • (fderiv ℝ (fderiv ℝ zd) u v w):=by
 have r:=zG.mp H; have e:=z0 H; let S:=ContinuousLinearMap.smulRightL ℝ qa qa
 have A : fderiv ℝ (fun x => a + ra x • zd x) =ᶠ[nhds u]
   fun x => S (fderiv ℝ ra x) (zd x) + ra x • fderiv ℝ zd x:=by
  filter_upwards [zR.mem_nhds e] with x G
  exact ((((k.differentiableAt G).hasFDerivAt.smul
   ((zbc (n:=1) (zF G)).differentiableAt qah).hasFDerivAt).const_add a).congr_fderiv
   (qaX fun z => by simp [S,add_comm])).fderiv
 have l:=(k.differentiableAt_fderiv e).hasFDerivAt; have i : qp ℝ 2 zd u := zbc (zF e)
 have B:=(i.differentiableAt (by norm_num)).hasFDerivAt
 have o:=((i.fderiv_right (m:=1) (by norm_num)).differentiableAt qah).hasFDerivAt
 have D:=S.hasFDerivAt_of_bilinear l B
 rw [((D.add ((k.differentiableAt e).hasFDerivAt.smul o)).congr_of_eventuallyEq A).fderiv]
 have j : zd u = u:=by simp [zd,r]
 change (fderiv ℝ ra u w) • (fderiv ℝ zd u v) + (fderiv ℝ (fderiv ℝ ra) u v w) • zd u +
  (ra u • (fderiv ℝ (fderiv ℝ zd) u v w) + (fderiv ℝ ra u v) • (fderiv ℝ zd u w)) = _
 rw [j]; abel
private lemma zeI {R : ℝ} {r : qa → ℝ} (A : zat R r) {a u : qa} (ha : ‖a‖ ≤ 4 * zi) (V : u ∈ qc) :
  ‖fderiv ℝ (fderiv ℝ (zr r a)) u‖ ≤ 200:=by
 have k:=zG.mp V; have i:=z0 V; set ra:=zr r a; have I : zq ra:=zbf A ha
 have a4 : ‖fderiv ℝ ra u‖ ≤ 20 * zi:=zdt A ha V; rcases zaj A ha V with ⟨K,_,M⟩; set τ:=ra u
 set g:=zt r; let p : qa → qa:=fun x => a + ra x • zd x
 have a1 : p u = a + τ • u:=by simp [p,τ,zd,k]
 rcases zap A ha V K with ⟨B,X,_,ah,aa⟩; set z:=a + τ • u; set β:=fderiv ℝ g z u
 have W : 0 < β:=by linarith
 have o : (g ∘ p) =ᶠ[nhds u] fun _ => (0 : ℝ):=by
  filter_upwards [zR.mem_nhds i] with x T
  have ad : ra x = ra (zd x):=(I.unit_eq T).symm; dsimp [p,g]; rw [ad]
  exact (zaj A ha (zW (zF T))).2.1
 have P : ∀ {w : qa},w ∈ zx → qp ℝ 2 g w:=fun {w} hw => ((zar (zF hw)).sub
   (A.2.2.1.contDiffAt2 hw)).congr_of_eventuallyEq (by
    filter_upwards [zR.mem_nhds hw] with y hy using zaB A.2.2.1 hy)
 have a3 : qp ℝ 2 p u:=contDiffAt_const.add ((I.contDiffAt2 i).smul (zbc (zF i)))
 have l : ∀ x ∈ zx,qi p
   ((fderiv ℝ ra x).smulRight (zd x) + ra x • fderiv ℝ zd x) x :=
  fun x T => (((I.differentiableAt T).hasFDerivAt.smul
   ((zbc (n:=1) (zF T)).differentiableAt
    qah).hasFDerivAt).const_add a).congr_fderiv (by ext v; simp [add_comm])
 have aj : ∀ x ∈ zx,p x ∈ zx →
   fderiv ℝ (g ∘ p) x = (fderiv ℝ g (p x)).comp (fderiv ℝ p x):=fun x T ae =>
  fderiv_comp x ((P ae).differentiableAt (by norm_num)) (l x T).differentiableAt
 have J : fderiv ℝ p u =
   (fderiv ℝ ra u).smulRight u + τ • fderiv ℝ zd u:=by
  simpa [zd,k] using (l u i).fderiv
 have D : ‖fderiv ℝ g z‖ ≤ 2:=by
  rw [← zbb]
  have:=qaz (gradient g z - u) u
  rw [sub_add_cancel,k] at this; unfold zi at ah; linarith
 have G : ∀ v w : qa, fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w) +
    fderiv ℝ g z (fderiv ℝ (fderiv ℝ p) u v w) = 0:=fun v w => by
  have h0:=zeG o (P (a1 ▸ B)) a3 v w; rwa [a1] at h0
 have a2 : ∀ v w : qa,fderiv ℝ (fderiv ℝ p) u v w = (fderiv ℝ (fderiv ℝ ra) u v w) • u +
   (fderiv ℝ ra u w) • (fderiv ℝ zd u v) +
   (fderiv ℝ ra u v) • (fderiv ℝ zd u w) +
   τ • (fderiv ℝ (fderiv ℝ zd) u v w) :=
  zeH I a V
 have Y : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ 171:=by
  rcases zbA A.2.2.1 B with ⟨_,_,a0⟩
  have S : (49 : ℝ) / 100 ≤ ‖z‖:=by
   have:=A.1; have:=(abs_le.mp M).1; unfold zi at X this; linarith
  have H : 0 < ‖z‖:=by linarith
  have ak : ‖z‖⁻¹ ≤ (100 : ℝ) / 49:=by
   simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 49 / 100) S
  have N:=zW (zF B)
  have U : fderiv ℝ (fderiv ℝ r) z =
    ‖z‖⁻¹^2 • fderiv ℝ (fderiv ℝ r) (zd z):=by
   have:=A.2.2.1.snd_smul (z0 N) H (by simpa [zd,smul_smul,mul_inv_cancel₀ H.ne'] using B)
   simpa [zd,smul_smul,mul_inv_cancel₀ H.ne'] using this
  rw [a0,U]; have Q : ‖zaz z‖ ≤ 2 * (100 / 49) := (zef (zF B)).trans (by linarith)
  have h2 : ‖‖z‖⁻¹^2 • fderiv ℝ (fderiv ℝ r) (zd z)‖ ≤
    ((100 : ℝ) / 49)^2 * 40:=by
   refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
   rw [qB,qaw (qE _)]
   have ac : ‖z‖⁻¹^2 ≤ ((100 : ℝ) / 49)^2:=by nlinarith [inv_nonneg.mpr H.le]
   exact qa5 ac (A.2.2.2.2.2 _ N) (qD (fderiv ℝ (fderiv ℝ r) (zd z))) (by positivity)
  linarith [norm_sub_le (zaz z) (‖z‖⁻¹^2 • fderiv ℝ (fderiv ℝ r) (zd z))]
 have e : 0 ≤ τ ∧ τ ≤ 101 / 100:=by
  have:=A.2.1; have:=(abs_le.mp M).2; unfold zi at this
  exact ⟨by linarith [K.1],by linarith⟩
 have j : ‖fderiv ℝ p u‖ ≤ 102 / 100:=by
  rw [J]
  refine (qaz _ _).trans ?_
  have Q : ‖(fderiv ℝ ra u).smulRight u‖ ≤ 20 * zi:=by
   refine qaU _ (by linarith [zab]) fun v => ?_
   simp only [ContinuousLinearMap.smulRight_apply,norm_smul,k,mul_one,norm_eq_abs]
   exact (le_opNorm _ v).trans (qv a4 (qD v))
  have h2 : ‖τ • fderiv ℝ zd u‖ ≤ τ:=by
   rw [qat,qB,qaw e.1]; exact mul_le_of_le_one_right e.1 (zbN k)
  unfold zi at Q; linarith [e.2]
 refine qaU _ (by norm_num) fun v => qaU _ (by positivity) fun w => ?_
 have Z:=G v w; rw [a2 v w,map_add,map_add,map_add,qas,qas,qas,qas] at Z
 simp only [smul_eq_mul] at Z
 have heq : β * fderiv ℝ (fderiv ℝ ra) u v w =
   -(fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w) +
    fderiv ℝ ra u w * fderiv ℝ g z (fderiv ℝ zd u v) +
    fderiv ℝ ra u v * fderiv ℝ g z (fderiv ℝ zd u w) +
    τ * fderiv ℝ g z (fderiv ℝ (fderiv ℝ zd) u v w)):=by dsimp [β]; linarith
 have hP : 0 ≤ ‖v‖ * ‖w‖:=qai (qD v) (qD w)
 have aq : |fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w)| ≤
   178 * (‖v‖ * ‖w‖):=by
  rw [← qB]; have ag : ‖fderiv ℝ p u v‖ ≤ (102 / 100) * ‖v‖ := qaV _ j v
  have af : ‖fderiv ℝ p u w‖ ≤ (102 / 100) * ‖w‖ := qaV _ j w
  calc
   ‖fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w)‖
    ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖fderiv ℝ p u v‖ * ‖fderiv ℝ p u w‖ :=
     (le_opNorm _ _).trans
      (qv (le_opNorm _ _) (qD _))
   _ ≤ 171 * ((102 / 100) * ‖v‖) * ((102 / 100) * ‖w‖) :=
     qa5 (qa5 Y ag (qD _) (by norm_num)) af
      (qD _) (by positivity)
   _ ≤ 178 * (‖v‖ * ‖w‖):=by
     calc
      171 * ((102 / 100) * ‖v‖) * ((102 / 100) * ‖w‖)
       = (171 * (102 / 100) * (102 / 100)) * (‖v‖ * ‖w‖):=by ring
      _ ≤ 178 * (‖v‖ * ‖w‖):=qv (by norm_num) hP
 have O : ‖fderiv ℝ ra u‖ ≤ (1 : ℝ) / 10:=by unfold zi at a4; linarith
 have ap : |fderiv ℝ ra u w * fderiv ℝ g z (fderiv ℝ zd u v)| ≤ ‖v‖ * ‖w‖:=by
  rw [qay]
  have Q : |fderiv ℝ ra u w| ≤ (1 / 10) * ‖w‖:=by
   rw [← qB]; exact qaV _ O w
  have h2 : |fderiv ℝ g z (fderiv ℝ zd u v)| ≤ 2 * ‖v‖:=by
   rw [← qB]
   refine (qaV _ D _).trans ?_
   have ab:=qaV _ (zbN k) v; linarith
  calc
   |fderiv ℝ ra u w| * |fderiv ℝ g z (fderiv ℝ zd u v)|
    ≤ ((1 / 10) * ‖w‖) * (2 * ‖v‖):=qa5 Q h2 (qax _) (by positivity)
   _ ≤ ‖v‖ * ‖w‖:=by linarith
 have ao : |fderiv ℝ ra u v * fderiv ℝ g z (fderiv ℝ zd u w)| ≤ ‖v‖ * ‖w‖:=by
  rw [qay]
  have Q : |fderiv ℝ ra u v| ≤ (1 / 10) * ‖v‖:=by
   rw [← qB]; exact qaV _ O v
  have h2 : |fderiv ℝ g z (fderiv ℝ zd u w)| ≤ 2 * ‖w‖:=by
   rw [← qB]
   refine (qaV _ D _).trans ?_
   have ab:=qaV _ (zbN k) w; linarith
  calc
   |fderiv ℝ ra u v| * |fderiv ℝ g z (fderiv ℝ zd u w)|
    ≤ ((1 / 10) * ‖v‖) * (2 * ‖w‖):=qa5 Q h2 (qax _) (by positivity)
   _ ≤ ‖v‖ * ‖w‖:=by linarith
 have an : |τ * fderiv ℝ g z (fderiv ℝ (fderiv ℝ zd) u v w)| ≤ 13 * (‖v‖ * ‖w‖):=by
  rw [qay,qaw e.1]
  have am : ‖fderiv ℝ (fderiv ℝ zd) u v w‖ ≤ 6 * ‖v‖ * ‖w‖ := (le_opNorm _ w).trans (qv
    (qaV _ (zeh k) v)
    (qD w))
  have Q : |fderiv ℝ g z (fderiv ℝ (fderiv ℝ zd) u v w)| ≤ 12 * (‖v‖ * ‖w‖):=by
   rw [← qB]; exact (qaV _ D _).trans (by linarith)
  calc
   τ * |fderiv ℝ g z (fderiv ℝ (fderiv ℝ zd) u v w)|
    ≤ (101 / 100) * (12 * (‖v‖ * ‖w‖)):=qa5 e.2 Q (qax _) (by norm_num)
   _ ≤ 13 * (‖v‖ * ‖w‖):=by linarith
 have a5:=congrArg abs heq; rw [qay,qav W,abs_neg] at a5
 have ai : β * |fderiv ℝ (fderiv ℝ ra) u v w| ≤ 193 * (‖v‖ * ‖w‖):=by
  rw [a5]
  have t1:=abs_add_le (fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w) +
   fderiv ℝ ra u w * fderiv ℝ g z (fderiv ℝ zd u v) +
   fderiv ℝ ra u v * fderiv ℝ g z (fderiv ℝ zd u w))
   (τ * fderiv ℝ g z (fderiv ℝ (fderiv ℝ zd) u v w))
  have t2:=abs_add_le (fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w) +
   fderiv ℝ ra u w * fderiv ℝ g z (fderiv ℝ zd u v))
   (fderiv ℝ ra u v * fderiv ℝ g z (fderiv ℝ zd u w))
  have t3:=abs_add_le (fderiv ℝ (fderiv ℝ g) z (fderiv ℝ p u v) (fderiv ℝ p u w))
   (fderiv ℝ ra u w * fderiv ℝ g z (fderiv ℝ zd u v))
  linarith
 have a9:=qv aa (qax (fderiv ℝ (fderiv ℝ ra) u v w)); rw [qB]; linarith
private lemma zeJ {R : ℝ} {r : qa → ℝ} (A : zat R r) : ∃ a : qa,‖a‖ ≤ 4 * zi ∧
   ∀ i : Fin 3,zb (fun u => u i * (zr r a u - R)) = 0:=by
 let T : qa → qa:=fun a => a + ((3 : ℝ) / (4 * pi)) •
   ∑ i : Fin 3,zb (fun u => u i * (zr r a u - R)) • zc i
 have l : ∀ i : Fin 3,qr (fun u : qa => u i) (sphere 0 1) := fun i => (qf i).continuous.continuousOn
 have I : ∀ a b : qa,‖a‖ ≤ 4 * zi → ‖b‖ ≤ 4 * zi →
   ‖T b - T a‖ ≤ ((1 : ℝ) / 2) * ‖b - a‖:=fun a b ha hb => by
  have O:=(zbf A ha).continuousOn_sphere; have N:=(zbf A hb).continuousOn_sphere
  have G : ∀ i : Fin 3,(T b - T a) i = ((3 : ℝ) / (4 * pi)) * zb (fun u =>
     u i * (zr r b u - zr r a u + inner ℝ (b - a) u)):=fun i => by
   have ab : (b - a) i =
     ((3 : ℝ) / (4 * pi)) * zb (fun u => u i * inner ℝ (b - a) u):=by
    have V : (fun u : qa => u i * inner ℝ (b - a) u) =
      fun u => ∑ j : Fin 3,(b - a) j * (u i * u j):=by
     ext u; rw [zai,sum_univ_three]; ring
    rw [V,zaR Finset.univ (fun j u => (b - a) j * (u i * u j))
     fun j _ => continuousOn_const.mul ((l i).mul (l j))]
    have hs : ∀ j : Fin 3,zb (fun u => (b - a) j * (u i * u j)) =
      if j = i then (b - a) i * (4 * pi / 3) else 0:=fun j => by
     rw [zK,zc4]
     by_cases h : j = i
     · subst h; simp
     · have h' : i ≠ j:=Ne.symm h; simp [h,h']
    simp only [hs,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    have:=pi_ne_zero; field_simp
   have a1 : ∀ c : qa,(T c) i =
     c i + ((3 : ℝ) / (4 * pi)) * zb (fun u => u i * (zr r c u - R)) :=
    fun c => by simp [T,zc,Pi.single_apply]
   rw [PiLp.sub_apply,a1 b,a1 a]
   have S : zb (fun u => u i * (zr r b u - R)) - zb (fun u => u i * (zr r a u - R)) =
     zb (fun u => u i * (zr r b u - zr r a u)):=by
    rw [← zbu (f:=fun u => u i * (zr r b u - R))
     (g:=fun u => u i * (zr r a u - R))
     ((l i).mul (N.sub qw))
     ((l i).mul (O.sub qw))]
    exact zT fun _ _ => by ring
   have Z : zb (fun u => u i * inner ℝ (b - a) u) + zb (fun u => u i * (zr r b u - zr r a u)) =
     zb (fun u =>
      u i * (zr r b u - zr r a u + inner ℝ (b - a) u)):=by
    rw [← z9 (f:=fun u => u i * inner ℝ (b - a) u)
     (g:=fun u => u i * (zr r b u - zr r a u))
     ((l i).mul (continuousOn_const.inner continuousOn_id))
     ((l i).mul (N.sub O))]
    exact zT fun _ _ => by ring
   calc
    b i + 3 / (4 * pi) * zb (fun u => u i * (zr r b u - R)) -
      (a i + 3 / (4 * pi) * zb (fun u => u i * (zr r a u - R)))
     = (b - a) i + 3 / (4 * pi) *
       (zb (fun u => u i * (zr r b u - R)) -
        zb (fun u => u i * (zr r a u - R))):=by
       rw [PiLp.sub_apply]; ring
    _ = 3 / (4 * pi) * (zb (fun u => u i * inner ℝ (b - a) u) +
       zb (fun u => u i * (zr r b u - zr r a u))):=by
       rw [ab,S]; ring
    _ = _:=by rw [Z]
  have o : ∀ i : Fin 3,|(T b - T a) i| ≤ 270 * zi * ‖b - a‖:=fun i => by
   rw [G i,qay,qav (by positivity)]
   have Y : qr (fun u => u i * (zr r b u - zr r a u + inner ℝ (b - a) u))
     (sphere 0 1) :=
    (l i).mul ((N.sub O).add (continuousOn_const.inner continuousOn_id))
   have U : |zb (fun u => u i * (zr r b u - zr r a u + inner ℝ (b - a) u))| ≤
     (90 * zi * ‖b - a‖) * (4 * pi):=by
    refine (zei Y).trans ?_
    rw [← za2,← zK]
    refine zas Y.abs qw fun u D => ?_
    rw [qak,qay]
    have a3 : |u i| ≤ 1:=by
     rw [← zan]; simpa [zbq,zG.mp D] using qag u (zc i)
    calc
     |u i| * |zr r b u - zr r a u + inner ℝ (b - a) u|
      ≤ 1 * (90 * zi * ‖b - a‖):=qa5 a3 (zeF A ha hb D)
        (qax _) zero_le_one
     _ = 90 * zi * ‖b - a‖:=one_mul _
   calc
    3 / (4 * pi) * |zb _|
     ≤ 3 / (4 * pi) * ((90 * zi * ‖b - a‖) * (4 * pi)) :=
      qu U (by positivity)
    _ = 270 * zi * ‖b - a‖:=by have:=pi_ne_zero; field_simp; ring
  have t1:=qaz ((T b - T a) 0 • zc 0 + (T b - T a) 1 • zc 1) ((T b - T a) 2 • zc 2)
  have t2:=qaz ((T b - T a) 0 • zc 0) ((T b - T a) 1 • zc 1); rw [← zb6 (T b - T a)] at t1
  simp only [norm_smul,zbq,mul_one,norm_eq_abs] at t1 t2
  have w : ‖T b - T a‖ ≤ 810 * zi * ‖b - a‖:=by
   linarith [o 0,o 1,o 2]
  refine w.trans ?_
  have : 810 * zi ≤ (1 : ℝ) / 2:=by unfold zi; norm_num
  exact qv this (qD _)
 have ao : ‖T 0‖ ≤ 2 * zi:=by
  have a6 : ∀ u ∈ qc,zr r 0 u = r u:=fun u D => by
   symm
   have a4:=abs_le.mp (A.2.2.2.1 u D)
   have hm : r u ∈ Icc ((1 : ℝ) / 3) ((5 : ℝ) / 4):=by
    have:=A.1; have:=A.2.1; unfold zi at a4; constructor <;> linarith
   refine zdr A (by simp [zab.le]) D hm ?_
   have H : 0 < r u:=by linarith [hm.1]
   simp [zt,norm_smul,zG.mp D,abs_of_pos H, smul_smul,inv_mul_cancel₀ H.ne']
  by_cases h0 : T 0 = 0
  · rw [h0,norm_zero]; linarith [zab]
  set e:=zd (T 0); have he : ‖e‖ = 1:=zG.mp (zW h0)
  have a7 : ‖T 0‖ = ((3 : ℝ) / (4 * pi)) *
    zb (fun u => inner ℝ u e * (r u - R)):=by
   have h1 : inner ℝ (T 0) e = ‖T 0‖:=by
    simp only [e,zd,inner_smul_right,real_inner_self_eq_norm_sq]
    have:=norm_ne_zero_iff.mpr h0; field_simp
   rw [← h1]; dsimp [T]; rw [zero_add,qL,qa0]; congr 1
   rw [sum_univ_three,qH,qH]
   have a8 : ∀ j : Fin 3,inner ℝ (zc j) e = e j := fun j => by rw [qA,zan]
   simp only [inner_smul_left,RCLike.conj_to_real,a8]
   have aa : qr (fun u => r u - R) (sphere 0 1) := A.2.2.1.continuousOn_sphere.sub qw
   have k : ∀ i : Fin 3,qr (fun u => e i * (u i * (r u - R)))
     (sphere 0 1):=fun i => continuousOn_const.mul ((l i).mul aa)
   have J : ∀ i : Fin 3,zb (fun u => u i * (zr r 0 u - R)) * e i =
     zb (fun u => e i * (u i * (r u - R))):=fun i => by
    rw [zK,mul_comm]; congr 1
    exact zT fun u D => by rw [a6 u D]
   rw [J 0,J 1,J 2,
    ← z9 (f:=fun u => e 0 * (u 0 * (r u - R)))
     (g:=fun u => e 1 * (u 1 * (r u - R))) (k 0) (k 1),
    ← z9
     (f:=fun u => e 0 * (u 0 * (r u - R)) + e 1 * (u 1 * (r u - R)))
     (g:=fun u => e 2 * (u 2 * (r u - R))) ((k 0).add (k 1)) (k 2)]
   exact zT fun u _ => by rw [zai]; ring
  have P : zb (fun u => inner ℝ u e^2) = 4 * pi / 3:=by
   let Q:=zaP e he
   have h1 : zb (fun u => inner ℝ u e^2) =
     zb ((fun u => inner ℝ u e^2) ∘ Q) :=
    (zcf ((continuousOn_id.inner qw).pow 2) Q).symm
   rw [h1,zT (g:=fun u => u 2 * u 2) fun u _ => by
    have : inner ℝ (Q u) e = u 2:=by
     rw [← zca he,Q.inner_map_map,zan]
    dsimp; rw [this,sq],zc4]; simp
  have W:=za1 (f:=fun u => inner ℝ u e) (g:=fun u => r u - R) (continuousOn_id.inner qw)
   (A.2.2.1.continuousOn_sphere.sub qw)
  have a5 : zb (fun u => (r u - R)^2) ≤ 4 * pi * zi^2:=by
   rw [mul_comm,← za2,← zK]
   refine zas ((A.2.2.1.continuousOn_sphere.sub qw).pow 2) qw fun u D => ?_
   rw [qak,← sq_abs (r u - R),sq,sq]; exact mul_self_le_mul_self (qax _) (A.2.2.2.1 u D)
  rw [P] at W; have M:=W.trans (qu a5 (by positivity))
  have al : ‖T 0‖^2 ≤ 3 * zi^2:=by
   rw [a7,mul_pow]
   calc
    (3 / (4 * pi))^2 * zb (fun u => inner ℝ u e * (r u - R))^2
     ≤ (3 / (4 * pi))^2 * (4 * pi / 3 * (4 * pi * zi^2)) :=
      qu M (qE _)
    _ = 3 * zi^2:=by have:=pi_ne_zero; field_simp
  nlinarith [qD (T 0),zab]
 let K:=closedBall (0 : qa) (4 * zi)
 have B : MapsTo T K K:=fun a ha => by
  rw [qO,qaB] at ha ⊢; have h1:=I 0 a (by rw [norm_zero]; linarith [zab]) ha
  have h2:=qaz (T a - T 0) (T 0); rw [sub_add_cancel] at h2; rw [qan] at h1; linarith
 let κ : NNReal:=⟨(1 : ℝ) / 2,by norm_num⟩
 have X : ContractingWith κ (B.restrict T K K) :=
  ⟨by change (1 : ℝ) / 2 < 1; norm_num,LipschitzWith.of_dist_le_mul fun x y => by
   have hx : ‖x.1‖ ≤ 4 * zi:=by
    simpa only [K,mem_closedBall,dist_zero_right] using x.2
   have hy : ‖y.1‖ ≤ 4 * zi:=by
    simpa only [K,mem_closedBall,dist_zero_right] using y.2
   change ‖T x.1 - T y.1‖ ≤ ((1 : ℝ) / 2) * ‖x.1 - y.1‖
   exact I y.1 x.1 hy hx⟩
 have ac : (0 : qa) ∈ K:=by simp [K,zab.le]
 rcases X.exists_fixedPoint' (IsClosed.isComplete isClosed_closedBall)
  B ac (edist_ne_top _ _) with ⟨a,haK,hTa,_,_⟩
 refine ⟨a,by simpa only [K,mem_closedBall,dist_zero_right] using haK,fun i => ?_⟩
 have hi:=congrArg (fun v : qa => inner ℝ v (zc i)) (show T a = a from hTa)
 have a9 : ∀ j : Fin 3,inner ℝ (zc j) (zc i) = if j = i then 1 else 0:=fun j => by
  rw [zan,zc,PiLp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j:=Ne.symm h; simp [h,h']
 rw [show inner ℝ (T a) (zc i) = inner ℝ a (zc i) +
   ((3 : ℝ) / (4 * pi)) * zb (fun u => u i * (zr r a u - R)) from by
  dsimp only [T]; rw [qH,qL,qa0,sum_inner]
  simp only [inner_smul_left,RCLike.conj_to_real,a9,mul_ite,mul_one,mul_zero,
   Finset.sum_ite_eq',Finset.mem_univ,if_true]] at hi
 have w : ((3 : ℝ) / (4 * pi)) *
   zb (fun u => u i * (zr r a u - R)) = 0:=by linarith
 exact (mul_eq_zero.mp w).resolve_left (by positivity)
private lemma zeK (g : qa → ℝ) (a y : qa) : levelSetMeanCurvature (fun x => g (a + x)) y =
   levelSetMeanCurvature g (a + y):=by
 have e : ∀ x : qa,fderiv ℝ (fun z => g (a + z)) x = fderiv ℝ g (a + x):=fun _ =>
  fderiv_comp_add_left a
 have i : gradient (fun z => g (a + z)) y = gradient g (a + y):=by simp [gradient,e]
 have j : fderiv ℝ (fderiv ℝ (fun z => g (a + z))) y = fderiv ℝ (fderiv ℝ g) (a + y):=by
  rw [funext e]; exact fderiv_comp_add_left a
 simp only [levelSetMeanCurvature,i,j]
private lemma zeL {R : ℝ} {r : qa → ℝ} (hr : zat R r) {a u : qa} (ha : ‖a‖ ≤ 4 * zi) (hu : u ∈ qc) :
  levelSetMeanCurvature (zt (zr r a)) (zr r a u • u) =
   levelSetMeanCurvature (zt r) (a + zr r a u • u):=by
 rw [← zeK]; set ra:=zr r a; have B : zq ra:=zbf hr ha; have ae:=zG.mp hu
 rcases zaj hr ha hu with ⟨S,_,_⟩; set P:=ra u
 have o : 0 < P:=by linarith [S.1]
 set y:=P • u
 have K : y ∈ zx:=by
  change (1 : ℝ) / 4 < ‖y‖; rw [qat,ae,qak,qB,qav o]; linarith [S.1]
 have a5 : ‖y‖ = P:=by rw [qat,ae,qak,qB,qav o]
 have a4 : zd y = u:=by
  simp [y,zd,a5,smul_smul,inv_mul_cancel₀ o.ne']
 rcases zap hr ha hu S with ⟨ad,_,_,_,aL⟩; let g1 : qa → ℝ:=fun x => zt r (a + x)
 let g2 : qa → ℝ:=zt ra
 have ab : qp ℝ 2 g1 y:=by
  have hc : qp ℝ 2 (zt r) (a + y) := ((zar (zF ad)).sub
    (hr.2.2.1.contDiffAt2 ad)).congr_of_eventuallyEq (by
     filter_upwards [zR.mem_nhds ad] with z hz using zaB hr.2.2.1 hz)
  exact hc.comp y (contDiff_const.add contDiff_id).contDiffAt
 have ar : qp ℝ 2 g2 y := ((zar (zF K)).sub (B.contDiffAt2 K)).congr_of_eventuallyEq (by
    filter_upwards [zR.mem_nhds K] with z hz using zaB B hz)
 set v1:=gradient g1 y; set v2:=gradient g2 y; rcases zbA B K with ⟨_,ao,_⟩
 have M : v2 = u - gradient ra y:=by
  dsimp [v2,g2]; rw [ao]; change zd y - _ = _; rw [a4]
 have T : inner ℝ v2 u = 1:=by
  have G : inner ℝ (gradient ra y) u = 0:=by
   have:=B.inner_gradient_self K
   dsimp [y] at this; rw [qM] at this; exact (mul_eq_zero.mp this).resolve_left o.ne'
  rw [M,qJ,qt,ae,one_pow,G,qan]
 have a6 : v2 ≠ 0:=fun h0 => by rw [h0,inner_zero_left] at T; norm_num at T
 have e : 0 < ‖v2‖:=norm_pos_iff.mpr a6
 have N : ∀ h : qa,inner ℝ v2 h = 0 → inner ℝ v1 h = 0 ∧ ∃ w : qa,
    fderiv ℝ (fderiv ℝ g1) y h h + inner ℝ v1 w = 0 ∧
    fderiv ℝ (fderiv ℝ g2) y h h + inner ℝ v2 w = 0:=fun h hh => by
  let q : ℝ → qa:=fun t => y + t • h; let j : ℝ → qa:=fun t => (ra (q t) * ‖q t‖⁻¹) • q t
  have a0 : ContDiff ℝ 2 q:=contDiff_const.add (contDiff_id.smul qT)
  have Z : qp ℝ 2 j 0:=by
   have D : q 0 = y:=by simp [q]
   have aq : qp ℝ 2 (fun t => ra (q t)) 0 := (D ▸ B.contDiffAt2 K).comp 0 a0.contDiffAt
   have aH : qp ℝ 2 (fun t => ‖q t‖⁻¹) 0 := ((D ▸ zar (zF K)).inv
     (by rw [D]; exact norm_ne_zero_iff.mpr (zF K))).comp 0 a0.contDiffAt
   exact (aq.mul aH).smul a0.contDiffAt
  have J : j 0 = y:=by
   have V : ra y = P:=by
    rw [← B.unit_eq K]; change ra (zd y) = P; rw [a4]
   simp [j,q,V,a5,mul_inv_cancel₀ o.ne']
  have H : qj j h 0:=by
   have D : q 0 = y:=by simp [q]
   have ah : qj q h 0 := (((qU (0 : ℝ)).smul_const h).const_add y).congr_deriv (by simp)
   have ap : qj (fun t => ra (q t)) (fderiv ℝ ra y h) 0 := (show qi ra (fderiv ℝ ra y) (q 0) by
     rw [D]; exact (B.differentiableAt K).hasFDerivAt).comp_hasDerivAt 0 ah
   have aF : qj (fun t => ‖q t‖⁻¹) (-(P^2)⁻¹ * inner ℝ u h) 0:=by
    have h0 : qi (fun z : qa => ‖z‖⁻¹) (-(‖y‖^2)⁻¹ • innerSL ℝ (‖y‖⁻¹ • y))
      (q 0):=by rw [D]; exact zbs (zF K)
    refine (h0.comp_hasDerivAt 0 ah).congr_deriv ?_
    change -(‖y‖^2)⁻¹ * inner ℝ (zd y) h = _; rw [a5,a4]
   have V : ra (q 0) = P:=by
    rw [D,← B.unit_eq K]; change ra (zd y) = P; rw [a4]
   have aB : ‖q 0‖⁻¹ = P⁻¹:=by rw [D,a5]
   have heq_d : fderiv ℝ ra y h = inner ℝ u h:=by
    rw [M,qJ,gradient,qaW] at hh; linarith
   refine ((ap.mul aF).smul ah).congr_deriv ?_
   dsimp only [Pi.mul_apply]; rw [V,aB,D,heq_d]
   have aj : inner ℝ u h * P⁻¹ + P * (-(P^2)⁻¹ * inner ℝ u h) = 0:=by
    have:=o.ne'; field_simp; ring
   rw [aj,qap,qG o.ne',qao,qam]
  have I : ∀ t : ℝ,q t ∈ zx →
    j t = ra (zd (q t)) • zd (q t):=fun t U => by
   have h1 : ra (q t) = ra (zd (q t)):=(B.unit_eq U).symm; simp [j,zd,h1,smul_smul]
  have W : (g1 ∘ j) =ᶠ[nhds (0 : ℝ)] fun _ => 0:=by
   filter_upwards [a0.continuous.continuousAt.eventually
    (zR.mem_nhds (by simpa [q] using K))] with t U
   dsimp [g1]; rw [I t U]; exact (zaj hr ha (zW (zF U))).2.1
  have ag : (g2 ∘ j) =ᶠ[nhds (0 : ℝ)] fun _ => 0:=by
   filter_upwards [a0.continuous.continuousAt.eventually
    (zR.mem_nhds (by simpa [q] using K))] with t U
   have al:=zW (zF U)
   have an : 0 < ra (zd (q t)):=by
    linarith [(zaj hr ha al).1.1]
   dsimp [g2,zt]; rw [I t U,qat,zG.mp al,qak, qB,qav an,qaq,qF an.ne',qao,sub_self]
  have ak : inner ℝ v1 h = 0:=by
   have aG : qj (g1 ∘ j) (fderiv ℝ g1 y h) 0 := (show qi g1 (fderiv ℝ g1 y) (j 0) by
     rw [J]; exact (ab.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt 0 H
   have h0:=aG.unique ((qZ (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq W)
   dsimp only [v1]; rwa [gradient,qaW]
  have A : ∀ {gk : qa → ℝ},qp ℝ 2 gk y → (gk ∘ j) =ᶠ[nhds (0 : ℝ)] (fun _ => 0) →
    fderiv ℝ (fderiv ℝ gk) y h h + inner ℝ (gradient gk y) (deriv (deriv j) 0) = 0 :=
   fun {gk} hcgk hgk0 => by
    have X : ∀ᶠ t in nhds (0 : ℝ),qj j (deriv j t) t:=by
     filter_upwards [Z.eventually (by simp)] with t U
     exact (U.differentiableAt (by norm_num)).hasDerivAt
    have ai : qj (deriv j) (deriv (deriv j) 0) 0:=by
     have heq_d : deriv j = fun t => fderiv ℝ j t 1:=rfl
     have au : qp ℝ 1 (deriv j) 0:=by
      rw [heq_d]
      exact (ContinuousLinearMap.apply ℝ qa (1 : ℝ)).contDiff.contDiffAt.comp 0
       (Z.fderiv_right (m:=1) (by norm_num))
     exact (au.differentiableAt qah).hasDerivAt
    have a7 : deriv j 0 = h:=H.deriv
    have Y : deriv (gk ∘ j) =ᶠ[nhds (0 : ℝ)] fun t => fderiv ℝ gk (j t) (deriv j t):=by
     filter_upwards [X, Z.continuousAt.eventually (J ▸ hcgk.eventually (by simp))] with t aE aD
     exact ((aD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t aE).deriv
    have hL : qj (fun t => fderiv ℝ gk (j t)) (fderiv ℝ (fderiv ℝ gk) y h) 0 :=
     (show qi (fderiv ℝ gk) (fderiv ℝ (fderiv ℝ gk) y) (j 0) by
      rw [J]; exact ((hcgk.fderiv_right (m:=1) (by norm_num)).differentiableAt
       qah).hasFDerivAt).comp_hasDerivAt 0 H
    have am:=(hL.clm_apply ai).congr_of_eventuallyEq Y
    have h0 : deriv (deriv (gk ∘ j)) 0 = 0:=by
     have h1 : deriv (gk ∘ j) =ᶠ[nhds (0 : ℝ)] fun _ => 0:=by
      filter_upwards [hgk0.eventually_nhds] with t U
      rw [EventuallyEq.deriv_eq U]; simp
     rw [h1.deriv_eq]; simp
    have hv:=am.deriv.symm.trans h0; simp only [a7,J] at hv; rw [gradient,qaW]; linarith
  exact ⟨ak,deriv (deriv j) 0,A ab W,A ar ag⟩
 set c:=inner ℝ v1 v2 / ‖v2‖^2
 have l : v1 = c • v2:=by
  have G : inner ℝ v2 (v1 - c • v2) = 0:=by
   have aJ : inner ℝ v2 v1 = inner ℝ v1 v2:=qA v1 v2; rw [qK,qM,qt,aJ]
   dsimp [c]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 e.ne'),sub_self]
  have h1:=(N (v1 - c • v2) G).1
  have aA : ‖v1 - c • v2‖^2 = 0:=by
   rw [← qt,qJ,h1,qL,qa0, G,qal,qan]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp aA))
 have a8 : 0 < c:=by
  have h1 : inner ℝ v1 u = c:=by
   rw [l,qL,qa0,T,qak]
  have h2 : inner ℝ v1 u = fderiv ℝ (zt r) (a + y) u:=by
   dsimp [v1,g1]; rw [gradient,qaW,fderiv_comp_add_left]
  linarith
 have k : ‖v1‖ = c * ‖v2‖:=by
  rw [l,qat,qB,qav a8]
 set ν:=‖v2‖⁻¹ • v2
 have a3 : ‖ν‖ = 1:=by
  simp [ν,norm_smul,inv_mul_cancel₀ e.ne']
 let Q:=zaP ν a3
 have a1 : ∀ i : Fin 3,i ≠ 2 → inner ℝ v2 (Q (zc i)) = 0:=fun i hi => by
  have h0 : inner ℝ (Q (zc i)) ν = 0:=by
   fin_cases i
   · exact zec a3
   · exact zed a3
   · exact (hi rfl).elim
  rw [qA] at h0; simp only [ν,inner_smul_left,RCLike.conj_to_real] at h0
  exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero e.ne')
 have a9 : ∀ i : Fin 3,i ≠ 2 → fderiv ℝ (fderiv ℝ g1) y (Q (zc i)) (Q (zc i)) =
   c * fderiv ℝ (fderiv ℝ g2) y (Q (zc i)) (Q (zc i)):=fun i hi => by
  rcases (N (Q (zc i)) (a1 i hi)).2 with ⟨w,h1,h2⟩; rw [l,qL,qa0] at h1
  have aS : c * fderiv ℝ (fderiv ℝ g2) y (Q (zc i)) (Q (zc i)) +
    c * inner ℝ v2 w = 0:=by linear_combination c * h2
  linarith
 have aa : ∀ (gk : qa → ℝ) (vk : qa), ‖vk‖ ≠ 0 → ‖vk‖⁻¹ • vk = ν →
   (∑ i : Fin 3,fderiv ℝ (fderiv ℝ gk) y (zc i) (zc i)) -
    ‖vk‖⁻¹^2 * fderiv ℝ (fderiv ℝ gk) y vk vk =
   fderiv ℝ (fderiv ℝ gk) y (Q (zc 0)) (Q (zc 0)) +
    fderiv ℝ (fderiv ℝ gk) y (Q (zc 1)) (Q (zc 1)):=fun gk vk _ ay => by
  rw [← zcb (fderiv ℝ (fderiv ℝ gk) y) Q,sum_univ_three]; have aI : Q (zc 2) = ν:=zca a3
  have ax : fderiv ℝ (fderiv ℝ gk) y ν ν = ‖vk‖⁻¹^2 * fderiv ℝ (fderiv ℝ gk) y vk vk:=by
   rw [← ay,qas,qas]; simp only [smul_apply,smul_eq_mul]; ring
  rw [aI,ax]; ring
 have O : ‖v1‖⁻¹ • v1 = ν:=by
  rw [k,l,mul_inv,qaq]; dsimp [ν]; congr 1
  have:=a8.ne'; field_simp
 unfold levelSetMeanCurvature; dsimp only
 change ((∑ i : Fin 3,fderiv ℝ (fderiv ℝ g2) y (zc i) (zc i)) -
   ‖v2‖⁻¹^2 * fderiv ℝ (fderiv ℝ g2) y v2 v2) / (2 * ‖v2‖) =
  ((∑ i : Fin 3,fderiv ℝ (fderiv ℝ g1) y (zc i) (zc i)) -
   ‖v1‖⁻¹^2 * fderiv ℝ (fderiv ℝ g1) y v1 v1) / (2 * ‖v1‖)
 rw [aa g1 v1 (by rw [k]; exact mul_ne_zero a8.ne' e.ne') O, aa g2 v2 e.ne' rfl,
  a9 0 (by norm_num [Fin.ext_iff]),
  a9 1 (by norm_num [Fin.ext_iff]),k]
 have aP:=a8.ne'; have aM:=e.ne'; field_simp
private lemma zeM : ∃ (i B : ℝ),0 < i ∧ 0 < B ∧ ∀ (R D : ℝ) (r : qa → ℝ), (1 : ℝ) / 2 ≤ R → R ≤ 1 →
    0 ≤ D → D ≤ i →
    qo ℝ qb r {x : qa | (1 : ℝ) / 4 < ‖x‖} →
    (∀ (t : ℝ) (u : qa),u ∈ qc → (1 : ℝ) / 4 < t → r (t • u) = r u) →
    (∀ u ∈ qc,|r u - R| ≤ i) →
    (∀ u ∈ qc,‖fderiv ℝ r u‖ ≤ i) →
    (∀ u ∈ qc,‖fderiv ℝ (fderiv ℝ r) u‖ ≤ 40) →
    (∀ u ∈ qc, |levelSetMeanCurvature (zt r) (r u • u) - R⁻¹| ≤ D) →
    ∃ (a : qa) (k j : ℝ), 0 < k ∧ k ≤ j ∧ j ≤ 2 ∧ j - k ≤ B * D ∧ closedBall a k ⊆ zaG r ∧
     zaG r ⊆ closedBall a j:=by
 refine ⟨zi,54,zab,by norm_num,?_⟩
 intro R D r X W O l a4 S a3 a2 a1 hH; have e : zat R r:=⟨X,W,⟨a4,S⟩,a3,a2,a1⟩
 rcases zeJ e with ⟨a,H,K⟩; let w : qa → ℝ:=fun x => zr r a x - R; have Q : zq (zr r a):=zbf e H
 have hw : zq w := ⟨Q.1.sub contDiffOn_const,fun t u o ht => by dsimp [w]; rw [Q.2 t u o ht]⟩
 have T : fderiv ℝ w = fderiv ℝ (zr r a):=by
  ext x v; exact qaY (fderiv_sub_const R) v
 have V : (fun x => R + w x) = zr r a:=by ext x; dsimp [w]; ring
 have A : ∀ v ∈ qc,|w v| ≤ 27 * D:=by
  refine zeD X W O (l.trans (by unfold zi; norm_num)) hw
   (fun u o => ((zaj e H o).2.2).trans (by unfold zi; norm_num))
   (fun u o => by
    rw [T]; exact (zdt e H o).trans (by unfold zi; norm_num))
   (fun u o => by rw [T]; exact zeI e H o)
   K fun u o => ?_
  have U : R + w u = zr r a u:=congrFun V u; rw [V,U,zeL e H o]; rcases zaj e H o with ⟨N,I,_⟩
  set z:=a + zr r a u • u; have J:=zF (zap e H o N).1; have Y:=zW J
  have a0 : r (zd z) = ‖z‖:=by
   dsimp [zt] at I; change ‖z‖ - r (zd z) = 0 at I; linarith
  have P : z = r (zd z) • zd z:=by
   rw [a0,zd,qaq,qG (norm_ne_zero_iff.mpr J),qao]
  rw [P]; exact hH _ Y
 have a9 : 27 * D ≤ (1 : ℝ) / 4:=by
  have:=qu l (by norm_num : (0 : ℝ) ≤ 27)
  unfold zi at this; linarith
 refine ⟨a,R - 27 * D,R + 27 * D,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
 · intro x Z
   have G : x = a + (x - a):=by abel
   rw [G,zds e H]
   by_cases M : x - a = 0
   · exact Or.inl M
   · right
     have hn : ‖x - a‖ ≤ R - 27 * D:=by rwa [qO,qaA] at Z
     have hb:=(abs_le.mp (A _ (zW M))).1; dsimp [w,zd] at hb; linarith
 · intro x Z
   have G : a + (x - a) ∈ zaG r:=by simpa using Z
   rw [zds e H] at G; rw [qO,qaA]; rcases G with M | hle
   · rw [M,norm_zero]; linarith
   · by_cases M : x - a = 0
     · rw [M,norm_zero]; linarith
     · have hb:=(abs_le.mp (A _ (zW M))).2; dsimp [w,zd] at hb; linarith
private lemma zbg {u : qa} (e : u ∈ qc) : u ∈ zx:=by
 change (1 : ℝ) / 4 < ‖u‖; rw [zG.mp e]; norm_num
private lemma zbh {f : qa → ℝ} {u : qa} (i : zq f)
  (e : u ∈ qc) : qs (gradient f) u :=
 qg.continuous.continuousAt.comp
  ((i.contDiffAt2 (zbg e)).fderiv_right (m:=1) (by norm_num)).continuousAt
private lemma zeN {w : qa → ℝ} (hw : zq w) (ar : zb w = 0) :
  zb (fun u => w u^2) ≤ ((1 : ℝ) / 2) * zb (fun u => ‖fderiv ℝ w u‖^2):=by
 have l:=hw.continuousOn_sphere
 have S : qr (fun u => ‖gradient w u‖) (qc):=fun u o => (zbh hw o).norm.continuousWithinAt
 have a0 : ∀ u : qa,‖gradient w u‖ = ‖fderiv ℝ w u‖:=fun u => qg.norm_map _
 set W2:=zb (fun u => w u^2); set G2:=zb (fun u => ‖gradient w u‖^2)
 have K : 0 ≤ W2:=zaA fun _ _ => qE _; have ap : 0 ≤ G2:=zaA fun _ _ => qE _
 have Z : ∀ {H : qa → ℝ},H ∈ zy 0 → zb (fun u => w u * H u) = 0 := fun N => by
   induction N using span_induction with
   | mem f hf =>
    rcases hf with ⟨a,b,c,hd,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0:=by omega
    simpa [zz] using ar
   | zero => simp [zb]
   | add f₁ f₂ h₁ h₂ e1 e2 =>
    rw [zT (g:=fun u => w u * f₁ u + w u * f₂ u) fun _ _ => by
      simp [Pi.add_apply,mul_add],
     z9 (f:=fun u => w u * f₁ u) (g:=fun u => w u * f₂ u)
      (l.mul (zV (n:=0) h₁).continuous.continuousOn)
      (l.mul (zV (n:=0) h₂).continuous.continuousOn),e1,e2,qam]
   | smul c f _ ef =>
    rw [zT (g:=fun u => c * (w u * f u)) fun _ _ => by dsimp; ring,
     zK,ef,qal]
 have aj : ∀ r : ℝ,0 < r → (max (W2 - 4 * pi * r * (sqrt W2 + 1)) 0)^2 ≤
   ((1 : ℝ) / 2) * G2 * (sqrt W2 + sqrt (4 * pi) * r)^2:=by
  intro r a5; rcases zdq l a5 with ⟨d,H,N,a8⟩; let P : qa → ℝ:=fun u => ∑ e ∈ range (d + 1),H e u
  let c : ℕ → ℝ:=fun e => if e = 0 then 0 else ((e : ℝ) * ((e : ℝ) + 1))⁻¹
  let E : ℕ → qa → ℝ:=fun e x => c e * zah e (H e) x
  let Q : qa → ℝ:=fun x => ∑ e ∈ range (d + 1),E e x
  have A : ∀ e ∈ range (d + 1),qr (H e) (sphere 0 1):=fun e k =>
   (zV (n:=0) (N e (mem_range_succ_iff.mp k)).1).continuous.continuousOn
  have V : qr P (sphere 0 1):=qae _ A
  have a3 : ∀ e ∈ range (d + 1),zq (E e):=fun e k => by
   have G:=(zbe (N e (mem_range_succ_iff.mp k))).1
   exact ⟨contDiffOn_const.mul G.1,fun t u o ht => by dsimp [E]; rw [G.2 t u o ht]⟩
  have M : zq Q := ⟨ContDiffOn.sum fun e k => (a3 e k).1,
    fun t u o ht => qaT rfl fun e k => (a3 e k).2 t u o ht⟩
  have an : ∀ u ∈ qc,
    Q u = ∑ e ∈ range (d + 1),c e * H e u:=fun u o =>
   qaT rfl fun e k => by
    dsimp [E]; rw [(zbe (N e (mem_range_succ_iff.mp k))).2.1 u o]
  have X : ∀ u ∈ qc, ze Q u = -∑ e ∈ range (d + 1),
     (if e = 0 then (0 : ℝ) else 1) * H e u:=by
   intro u o
   have ae : ∀ s : Finset ℕ,(∀ e ∈ s,e ≤ d) → ze (fun x => ∑ e ∈ s,E e x) u =
      ∑ e ∈ s,-(if e = 0 then (0 : ℝ) else 1) * H e u:=by
    intro s
    refine Finset.induction_on s (fun _ => by simp [ze]) fun a s has ih af => ?_
    have ak : a ≤ d:=af a (mem_insert_self a s)
    have a4 : ∀ e ∈ s,e ≤ d:=fun e k => af e (mem_insert_of_mem k)
    have aD : qp ℝ 2 (E a) u := (a3 a (mem_range_succ_iff.mpr ak)).contDiffAt2 (zbg o)
    have a7 : qp ℝ 2 (fun x => ∑ e ∈ s,E e x) u := ContDiffAt.sum fun e k =>
      (a3 e (mem_range_succ_iff.mpr (a4 e k))).contDiffAt2 (zbg o)
    have heq : (fun x => ∑ e ∈ insert a s,E e x) =
      fun x => E a x + ∑ e ∈ s,E e x:=by ext x; exact sum_insert has
    rw [heq,zaS aD a7,ih a4,sum_insert has]
    congr 1
    rcases zbe (N a ak) with ⟨am,_,a9⟩
    have ax : ze (E a) u = c a * ze (zah a (H a)) u:=by
     dsimp [E,ze]
     have aC : fderiv ℝ (fun x => c a * zah a (H a) x) =ᶠ[nhds u]
       fun x => c a • fderiv ℝ (zah a (H a)) x:=by
      filter_upwards [(am.contDiffAt2 (zbg o)).eventually (by simp)] with x hx
      exact fderiv_const_mul (hx.differentiableAt (by norm_num)) (c a)
     have aB : qi (fun x => c a • fderiv ℝ (zah a (H a)) x)
       (c a • fderiv ℝ (fderiv ℝ (zah a (H a))) u) u :=
      (am.differentiableAt_fderiv (zbg o)).hasFDerivAt.const_smul (c a)
     rw [aC.fderiv_eq,aB.fderiv,mul_sum]
     rfl
    rw [ax,a9 u o]
    by_cases W : a = 0
    · simp [c,W]
    · have ag : (a : ℝ) * ((a : ℝ) + 1) ≠ 0:=by
       have : (1 : ℝ) ≤ (a : ℝ):=by exact_mod_cast Nat.pos_of_ne_zero W
       positivity
      simp only [c,if_neg W]; field_simp [ag]
   rw [ae (range (d + 1)) (fun _ h => mem_range_succ_iff.mp h)]; simp [neg_mul]
  have I : zb (fun u => inner ℝ (gradient w u) (gradient Q u)) =
    zb (fun u => w u * P u):=by
   have O:=zbw hw M
   have B : zb (fun u => inner ℝ (gradient w u) (gradient Q u)) =
     zb (fun u => -(w u * ze Q u)):=by
    rw [show (fun u => -(w u * ze Q u)) = fun u => (-1) * (w u * ze Q u) by
     ext; ring,zK,O]; ring
   rw [B,zT fun u o => by
     rw [X u o,mul_neg,neg_neg,mul_sum],
    zaR (range (d + 1)) (fun e u => w u * ((if e = 0 then (0 : ℝ) else 1) * H e u))
     fun e k => l.mul (continuousOn_const.mul (A e k)),
    show (fun u => w u * P u) = fun u => ∑ e ∈ range (d + 1),w u * H e u by
     ext u; simp [P,mul_sum],
    zaR (range (d + 1)) (fun e u => w u * H e u) fun e k => l.mul (A e k)]
   refine qaT rfl fun e k => ?_
   by_cases G : e = 0
   · subst G; rw [Z (N 0 (Nat.zero_le d)).1]; simp [zb]
   · simp [G]
  have J : zb (fun u => ‖gradient Q u‖^2) ≤
    ((1 : ℝ) / 2) * zb (fun u => P u^2):=by
   have O:=zbw M M
   have B : zb (fun u => ‖gradient Q u‖^2) =
     zb (fun u => -(Q u * ze Q u)):=by
    rw [zT (g:=fun u => inner ℝ (gradient Q u) (gradient Q u)) fun u _ => (qt _).symm,
     show (fun u => -(Q u * ze Q u)) = fun u => (-1) * (Q u * ze Q u) by
      ext; ring,zK,O]; ring
   let c2 : ℕ → ℝ:=fun e => sqrt (c e)
   have U : ∀ e,0 ≤ c e:=fun e => by dsimp [c]; split_ifs <;> positivity
   have heqQ : zb (fun u => -(Q u * ze Q u)) =
     zb (fun u => (∑ e ∈ range (d + 1),c2 e * H e u)^2):=by
    have h1 : zb (fun u => -(Q u * ze Q u)) = ∑ i ∈ range (d + 1),∑ j ∈ range (d + 1),
       c i * (if j = 0 then (0 : ℝ) else 1) * zb (fun u => H i u * H j u):=by
     rw [zT fun u o => by
       rw [an u o,X u o,mul_neg,neg_neg,sum_mul],
      zaR (range (d + 1)) (fun i u => c i * H i u *
        ∑ e ∈ range (d + 1),(if e = 0 then (0 : ℝ) else 1) * H e u)
       fun i hi => (continuousOn_const.mul (A i hi)).mul
        (qae _ fun j hj => continuousOn_const.mul (A j hj))]
     refine qaT rfl fun i hi => ?_
     rw [zT fun u _ => by rw [mul_sum],
      zaR (range (d + 1)) (fun j u => c i * H i u * ((if j = 0 then (0 : ℝ) else 1) * H j u))
       fun j hj => (continuousOn_const.mul (A i hi)).mul (continuousOn_const.mul (A j hj))]
     refine qaT rfl fun j _ => ?_
     rw [← zK]; exact zT fun _ _ => by ring
    rw [h1,zbz d H N c2]
    refine qaT rfl fun i hi => ?_
    rw [sum_eq_single i]
    · dsimp [c2]; rw [sq_sqrt (U i)]
      by_cases G : i = 0 <;> simp [c,G,sq]
    · intro j hj az
      rw [zdp (N i (mem_range_succ_iff.mp hi)) (N j (mem_range_succ_iff.mp hj)) az.symm,qal]
    · intro aA; exact (aA hi).elim
   have ao : zb (fun u => P u^2) =
     ∑ e ∈ range (d + 1),zb (fun u => H e u^2):=by
    simpa using zbz d H N (fun _ => 1)
   rw [B,heqQ,zbz d H N c2,ao,mul_sum]
   refine sum_le_sum fun e _ => qv ?_
    (zaA fun _ _ => qE _)
   dsimp [c2]; rw [sq_sqrt (U e)]
   by_cases G : e = 0
   · simp [c,G]
   · simp only [c,if_neg G,one_div]
     refine inv_anti₀ (by norm_num) ?_
     have h1 : (1 : ℝ) ≤ (e : ℝ):=by exact_mod_cast Nat.pos_of_ne_zero G
     nlinarith
  have T : qr (fun u => ‖gradient Q u‖) (qc):=fun u o => (zbh M o).norm.continuousWithinAt
  have a7 : zb (fun u => w u * P u)^2 ≤
    ((1 : ℝ) / 2) * G2 * zb (fun u => P u^2):=by
   have al : |zb (fun u => w u * P u)| ≤
     zb (fun u => ‖gradient w u‖ * ‖gradient Q u‖):=by
    rw [← I]
    have h1 : zb (fun u => inner ℝ (gradient w u) (gradient Q u)) ≤
      zb (fun u => ‖gradient w u‖ * ‖gradient Q u‖) :=
     zas (fun u o => ((zbh hw o).inner (zbh M o)).continuousWithinAt)
      (S.mul T) fun u _ => real_inner_le_norm _ _
    have h2 : -zb (fun u => ‖gradient w u‖ * ‖gradient Q u‖) ≤
      zb (fun u => inner ℝ (gradient w u) (gradient Q u)):=by
     have:=zas (f:=fun u => (-1 : ℝ) * (‖gradient w u‖ * ‖gradient Q u‖))
      (continuousOn_const.mul (S.mul T))
      (fun u o => ((zbh hw o).inner (zbh M o)).continuousWithinAt)
      fun u _ => by rw [neg_one_mul]; exact neg_le_of_abs_le (qag _ _)
     rw [zK] at this; linarith
    exact abs_le.mpr ⟨h2,h1⟩
   calc
    zb (fun u => w u * P u)^2
     = |zb (fun u => w u * P u)| ^ 2:=(sq_abs _).symm
    _ ≤ zb (fun u => ‖gradient w u‖ * ‖gradient Q u‖)^2 :=
      sq_le_sq' (by linarith [qax (zb (fun u => w u * P u))]) al
    _ ≤ G2 * zb (fun u => ‖gradient Q u‖^2):=za1 S T
    _ ≤ ((1 : ℝ) / 2) * G2 * zb (fun u => P u^2):=by
      have:=qu J ap; linarith
  have a1 : zb (fun u => (P u - w u)^2) ≤ 4 * pi * r^2 :=
   (zas (f:=fun u => (P u - w u)^2) (g:=fun _ => r^2 * (1 : ℝ)) ((V.sub l).pow 2) qw fun u o => by
     rw [qak,← sq_abs (P u - w u),abs_sub_comm]
     exact sq_le_sq' (by linarith [qax (w u - P u)]) (a8 u o)).trans_eq
    (by rw [zK,za2]; ring)
  have D : |zb (fun u => w u * (P u - w u))| ≤
    sqrt W2 * (sqrt (4 * pi) * r) :=
   (abs_le_sqrt ((za1 l (V.sub l)).trans (qu a1 K))).trans_eq
    (by rw [sqrt_mul K,sqrt_mul (by positivity),sqrt_sq a5.le])
  have a2 : zb (fun u => P u^2) ≤
    (sqrt W2 + sqrt (4 * pi) * r)^2:=by
   have h1 : qr (fun u => w u^2) (sphere 0 1):=l.pow 2
   have h2 : qr (fun u => 2 * (w u * (P u - w u))) (sphere 0 1) :=
    continuousOn_const.mul (l.mul (V.sub l))
   have h3 : qr (fun u => (P u - w u)^2) (sphere 0 1):=(V.sub l).pow 2
   rw [show (fun u => P u^2) = fun u => (w u^2 + 2 * (w u * (P u - w u))) + (P u - w u)^2
     by ext; ring,
    z9 (f:=fun u => w u^2 + 2 * (w u * (P u - w u)))
     (g:=fun u => (P u - w u)^2) (h1.add h2) h3,
    z9 (f:=fun u => w u^2) (g:=fun u => 2 * (w u * (P u - w u))) h1 h2,
    zK]
   have:=(le_abs_self _).trans D
   have aF : (sqrt (4 * pi) * r)^2 = 4 * pi * r^2:=by
    rw [mul_pow,sq_sqrt (by positivity)]
   linarith [sq_sqrt K]
  have Y : W2 - 4 * pi * r * (sqrt W2 + 1) ≤ zb (fun u => w u * P u):=by
   have aE : W2 - zb (fun u => w u * P u) =
     zb (fun u => -(w u * (P u - w u))):=by
    rw [← zbu (f:=fun u => w u^2) (g:=fun u => w u * P u) (l.pow 2) (l.mul V)]
    exact zT fun _ _ => by ring
   have B : zb (fun u => -(w u * (P u - w u))) ≤
     sqrt W2 * (sqrt (4 * pi) * r):=by
    rw [show (fun u => -(w u * (P u - w u))) = fun u => (-1) * (w u * (P u - w u)) by ext; ring,
     zK]
    linarith [(neg_le_abs _).trans D]
   have ay : sqrt (4 * pi) ≤ 4 * pi:=by
    have hp : (1 : ℝ) ≤ 4 * pi:=by linarith [pi_gt_three]
    nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * pi),
     sqrt_nonneg (4 * pi)]
   have : sqrt W2 * (sqrt (4 * pi) * r) ≤
     4 * pi * r * (sqrt W2 + 1):=by
    calc
     sqrt W2 * (sqrt (4 * pi) * r)
      ≤ sqrt W2 * (4 * pi * r) :=
       qu (qv ay a5.le) (sqrt_nonneg W2)
     _ ≤ (sqrt W2 + 1) * (4 * pi * r) :=
       qv (by linarith) (by positivity)
     _ = 4 * pi * r * (sqrt W2 + 1):=by ring
   linarith
  rcases le_total (W2 - 4 * pi * r * (sqrt W2 + 1)) 0 with a6 | hge
  · rw [max_eq_right a6,zero_pow (by norm_num)]; exact qai (qai (by norm_num) ap) (qE _)
  · rw [max_eq_left hge]; exact (sq_le_sq' (by linarith) Y).trans (a7.trans (qu a2 (by positivity)))
 have ah : W2^2 ≤ ((1 : ℝ) / 2) * G2 * sqrt W2^2:=by
  have av : Tendsto (fun r : ℝ => (max (W2 - 4 * pi * r * (sqrt W2 + 1)) 0)^2)
    (nhdsWithin 0 (Ioi 0))
    (nhds ((max (W2 - 4 * pi * 0 * (sqrt W2 + 1)) 0)^2)) :=
   (((continuous_const.sub ((continuous_const.mul qS).mul qx)).max
    qx).pow 2).continuousAt.continuousWithinAt
  have au : Tendsto (fun r : ℝ => ((1 : ℝ) / 2) * G2 * (sqrt W2 + sqrt (4 * pi) * r)^2)
    (nhdsWithin 0 (Ioi 0))
    (nhds (((1 : ℝ) / 2) * G2 * (sqrt W2 + sqrt (4 * pi) * 0)^2)) :=
   (continuous_const.mul ((continuous_const.add
    (continuous_const.mul qS)).pow 2)).continuousAt.continuousWithinAt
  have a6:=le_of_tendsto_of_tendsto av au (q9 qab aj); simpa [max_eq_left K] using a6
 rw [sq_sqrt K] at ah
 have aa : W2 ≤ ((1 : ℝ) / 2) * G2:=by
  by_cases G : W2 = 0
  · rw [G]; positivity
  · exact le_of_mul_le_mul_right (by linarith) (qaI K (Ne.symm G))
 simpa only [W2,G2,a0] using aa
private noncomputable def zh (i : Fin 3) : qa:=single i 1
private noncomputable def zH (a b c : ℝ) : qa := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a,b,c]
private lemma zI (a b c : ℝ) :
  zH a b c 0 = a ∧ zH a b c 1 = b ∧ zH a b c 2 = c :=
 ⟨rfl,rfl,rfl⟩
private lemma zak (x y : qa) :
  inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2:=by
 rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct,sum_univ_three,mul_comm]
private lemma zal (x : qa) :
  ‖x‖^2 = x 0^2 + x 1^2 + x 2^2:=by
 rw [← qt,zak]; ring
private lemma zdu (x : qa) :
  x = x 0 • zh 0 + x 1 • zh 1 + x 2 • zh 2:=by
 ext i
 fin_cases i <;> simp [zh]
private lemma za6 {ν : qa} (D : ‖ν‖ = 1) : ∃ e i : qa,‖e‖ = 1 ∧ ‖i‖ = 1 ∧
   inner ℝ e i = 0 ∧ inner ℝ e ν = 0 ∧ inner ℝ i ν = 0:=by
 have G : ∃ w : qa,w ≠ 0 ∧ inner ℝ w ν = 0:=by
  by_cases B : ν 0 = 0 ∧ ν 1 = 0
  · refine ⟨zh 0,?_,?_⟩
    · intro h
      have:=qa1 (fun z : qa => z 0) h
      simp [zh] at this
    · rw [zak]; simp [zh,B.1]
  · refine ⟨zH (-ν 1) (ν 0) 0,?_,?_⟩
    · intro h; apply B
      have K:=qa1 (fun z : qa => z 0) h; have I:=qa1 (fun z : qa => z 1) h; simp [zH] at K I
      exact ⟨I,by linarith⟩
    · rw [zak]; simp [zH]; ring
 rcases G with ⟨w,J,u⟩; let e : qa:=‖w‖⁻¹ • w
 have k : ‖e‖ = 1:=by
  rw [qat,qau,norm_norm,qF (norm_ne_zero_iff.mpr J)]
 have j : inner ℝ e ν = 0:=by
  rw [qy,u,qal]
 let i : qa:=zH (ν 1 * e 2 - ν 2 * e 1) (ν 2 * e 0 - ν 0 * e 2) (ν 0 * e 1 - ν 1 * e 0)
 have o : ‖i‖^2 = 1:=by
  have H : e 0^2 + e 1^2 + e 2^2 = 1:=by
   rw [← zal,k,one_pow]
  have r : ν 0^2 + ν 1^2 + ν 2^2 = 1:=by
   rw [← zal,D,one_pow]
  have A : e 0 * ν 0 + e 1 * ν 1 + e 2 * ν 2 = 0:=by
   rwa [← zak]
  rw [zal]; simp only [i,zI]
  calc
   (ν 1 * e 2 - ν 2 * e 1)^2 + (ν 2 * e 0 - ν 0 * e 2)^2 +
     (ν 0 * e 1 - ν 1 * e 0)^2
    = (ν 0^2 + ν 1^2 + ν 2^2) * (e 0^2 + e 1^2 + e 2^2) -
     (e 0 * ν 0 + e 1 * ν 1 + e 2 * ν 2)^2:=by ring
   _ = 1:=by rw [r,H,A]; ring
 have l : ‖i‖ = 1:=by
  nlinarith [qD i]
 refine ⟨e,i,k,l,?_,j,?_⟩
 · rw [zak]; simp only [i,zI]; ring
 · rw [zak]; simp only [i,zI]; ring
private lemma zau {l k e : qa} (P : ‖l‖ = 1) (N : ‖k‖ = 1) (J : ‖e‖ = 1)
  (H : inner ℝ l k = 0) (G : inner ℝ l e = 0) (D : inner ℝ k e = 0)
  (x : qa) :
  x = inner ℝ x l • l + inner ℝ x k • k + inner ℝ x e • e:=by
 let M : Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of fun i j => (![l,k,e] : Fin 3 → qa) i j
 have A : M * M.transpose = 1:=by
  ext i j
  rw [Matrix.mul_apply,sum_univ_three]
  have O : l 0^2 + l 1^2 + l 2^2 = 1:=by rw [← zal,P,one_pow]
  have K : k 0^2 + k 1^2 + k 2^2 = 1:=by rw [← zal,N,one_pow]
  have I : e 0^2 + e 1^2 + e 2^2 = 1:=by rw [← zal,J,one_pow]
  rw [zak] at H G D
  fin_cases i <;> fin_cases j <;> simp [M] <;> linarith
 have B : M.transpose * M = 1:=mul_eq_one_comm.mp A
 have o : ∀ i j : Fin 3,
   l i * l j + k i * k j + e i * e j = if i = j then 1 else 0:=by
  intro i j
  have:=congr_fun (congr_fun B i) j
  rw [Matrix.mul_apply,sum_univ_three] at this; simpa [M,Matrix.one_apply] using this
 ext i
 simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,zak]
 fin_cases i
 · have w : l 0 * l 0 + k 0 * k 0 + e 0 * e 0 = 1:=by simpa using o 0 0
   have u : l 1 * l 0 + k 1 * k 0 + e 1 * e 0 = 0:=by simpa using o 1 0
   have r : l 2 * l 0 + k 2 * k 0 + e 2 * e 0 = 0:=by simpa using o 2 0
   change x 0 = (x 0 * l 0 + x 1 * l 1 + x 2 * l 2) * l 0 +
    (x 0 * k 0 + x 1 * k 1 + x 2 * k 2) * k 0 +
    (x 0 * e 0 + x 1 * e 1 + x 2 * e 2) * e 0
   linear_combination -x 0 * w - x 1 * u - x 2 * r
 · have w : l 0 * l 1 + k 0 * k 1 + e 0 * e 1 = 0:=by simpa using o 0 1
   have u : l 1 * l 1 + k 1 * k 1 + e 1 * e 1 = 1:=by simpa using o 1 1
   have r : l 2 * l 1 + k 2 * k 1 + e 2 * e 1 = 0:=by simpa using o 2 1
   change x 1 = (x 0 * l 0 + x 1 * l 1 + x 2 * l 2) * l 1 +
    (x 0 * k 0 + x 1 * k 1 + x 2 * k 2) * k 1 +
    (x 0 * e 0 + x 1 * e 1 + x 2 * e 2) * e 1
   linear_combination -x 0 * w - x 1 * u - x 2 * r
 · have w : l 0 * l 2 + k 0 * k 2 + e 0 * e 2 = 0:=by simpa using o 0 2
   have u : l 1 * l 2 + k 1 * k 2 + e 1 * e 2 = 0:=by simpa using o 1 2
   have r : l 2 * l 2 + k 2 * k 2 + e 2 * e 2 = 1:=by simpa using o 2 2
   change x 2 = (x 0 * l 0 + x 1 * l 1 + x 2 * l 2) * l 2 +
    (x 0 * k 0 + x 1 * k 1 + x 2 * k 2) * k 2 +
    (x 0 * e 0 + x 1 * e 1 + x 2 * e 2) * e 2
   linear_combination -x 0 * w - x 1 * u - x 2 * r
private lemma zdv (B : qa →L[ℝ] qa →L[ℝ] ℝ) {l k e : qa} (M : ‖l‖ = 1) (K : ‖k‖ = 1) (J : ‖e‖ = 1)
  (I : inner ℝ l k = 0) (H : inner ℝ l e = 0) (G : inner ℝ k e = 0) :
  B l l + B k k + B e e = ∑ i : Fin 3,B (zh i) (zh i):=by
 have r : ∀ i j : Fin 3, inner ℝ (zh i) l * inner ℝ (zh j) l + inner ℝ (zh i) k * inner ℝ (zh j) k +
   inner ℝ (zh i) e * inner ℝ (zh j) e =
   inner ℝ (zh i) (zh j):=by
  intro i j
  conv_rhs => rw [zau M K J I H G (zh j)]
  simp only [inner_add_right,real_inner_smul_right]; ring
 have w : ∀ u : qa,B u u =
   ∑ i : Fin 3,∑ j : Fin 3,(u i * u j) * B (zh i) (zh j):=by
  intro u
  conv_lhs => rw [zdu u]
  simp only [map_add,map_smul,add_apply, smul_apply,smul_eq_mul,sum_univ_three]; ring
 have o : ∀ u : qa,∀ i : Fin 3,u i = inner ℝ (zh i) u:=by
  intro u i
  fin_cases i <;> simp [zak,zh]
 have A : ∀ i j : Fin 3,inner ℝ (zh i) (zh j) = if i = j then 1 else 0:=by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [zak,zh]
 rw [w l,w k,w e,← sum_add_distrib,← sum_add_distrib]
 refine qaT rfl fun i _ => ?_
 rw [← sum_add_distrib,← sum_add_distrib]
 have D : ∑ j : Fin 3, ((l i * l j) * B (zh i) (zh j) + (k i * k j) * B (zh i) (zh j) +
    (e i * e j) * B (zh i) (zh j)) =
   ∑ j : Fin 3,(if i = j then (1 : ℝ) else 0) * B (zh i) (zh j):=by
  refine qaT rfl fun j _ => ?_
  rw [← add_mul,← add_mul,o l i,o l j,o k i,o k j, o e i,o e j,r i j,A i j]
 rw [D]
 simp
private noncomputable def zo (u v w : qa) : ℝ := u 0 * (v 1 * w 2 - v 2 * w 1) -
 u 1 * (v 0 * w 2 - v 2 * w 0) +
 u 2 * (v 0 * w 1 - v 1 * w 0)
private lemma zcn (A : qa →L[ℝ] qa) :
  A.det = zo (A (zh 0)) (A (zh 1)) (A (zh 2)):=by
 let b:=EuclideanSpace.basisFun (Fin 3) ℝ; change LinearMap.det A.toLinearMap = _
 rw [← LinearMap.det_toMatrix b.toBasis,Matrix.det_fin_three]
 have e : ∀ i j : Fin 3,
   LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j = A (zh j) i:=by
  intro i j; simp [b,LinearMap.toMatrix_apply,zh]
 simp only [e,zo]; ring
private lemma zeO {l k e : qa} (K : ‖l‖ = 1) (I : ‖k‖ = 1) (G : ‖e‖ = 1)
  (B : inner ℝ l k = 0) (A : inner ℝ l e = 0) (w : inner ℝ k e = 0) :
  |zo l k e| = 1:=by
 let M : Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of fun i j => (![l,k,e] : Fin 3 → qa) i j
 have r : M.det = zo l k e:=by
  rw [Matrix.det_fin_three]; simp [M,zo]; ring
 have o : M * M.transpose = 1:=by
  ext i j
  rw [Matrix.mul_apply,sum_univ_three]
  have J : l 0^2 + l 1^2 + l 2^2 = 1:=by rw [← zal,K,one_pow]
  have H : k 0^2 + k 1^2 + k 2^2 = 1:=by rw [← zal,I,one_pow]
  have D : e 0^2 + e 1^2 + e 2^2 = 1:=by rw [← zal,G,one_pow]
  rw [zak] at B A w
  fin_cases i <;> fin_cases j <;> simp [M] <;> linarith
 have u : M.det^2 = 1:=by
  have:=qa1 Matrix.det o
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at this; nlinarith
 rw [← r]
 exact (sq_eq_one_iff.mp u).elim (fun h => by rw [h,abs_one]) (fun h => by rw [h,abs_neg,abs_one])
private lemma zbi {j i e : qa} (B : ‖j‖ = 1) (A : ‖i‖ = 1) (r : ‖e‖ = 1)
  (o : inner ℝ j i = 0) (l : inner ℝ j e = 0) (k : inner ℝ i e = 0)
  (u v w : qa) :
  zo u v w = zo j i e * (inner ℝ u j * (inner ℝ v i * inner ℝ w e - inner ℝ v e * inner ℝ w i) -
    inner ℝ u i * (inner ℝ v j * inner ℝ w e - inner ℝ v e * inner ℝ w j) +
    inner ℝ u e * (inner ℝ v j * inner ℝ w i - inner ℝ v i * inner ℝ w j)):=by
 conv_lhs =>
  rw [zau B A r o l k u, zau B A r o l k v, zau B A r o l k w]
 simp only [zo,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
private lemma zbT (x : qa) {r : ℝ} (k : 0 ≤ r) : volume (ball x r) =
   ofReal ((4 / 3) * pi * r^3):=by
 rw [EuclideanSpace.volume_ball]
 have i : Fintype.card (Fin 3) = 3:=by simp
 rw [i]
 have o : Gamma ((3 : ℝ) / 2 + 1) = (3 / 4) * sqrt pi:=by
  have w : ((3 : ℝ) / 2 : ℝ) ≠ 0:=by norm_num
  have u : ((1 : ℝ) / 2 : ℝ) ≠ 0:=by norm_num
  rw [Gamma_add_one w,show ((3 : ℝ) / 2 : ℝ) = (1 : ℝ) / 2 + 1 by norm_num,
   Gamma_add_one u,Gamma_one_half_eq]
  ring
 rw [show (↑(3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num,o]
 have j : 0 < sqrt pi:=sqrt_pos.mpr pi_pos
 have e : sqrt pi^3 / ((3 / 4) * sqrt pi) = (4 / 3) * pi:=by
  have l : sqrt pi^2 = pi:=sq_sqrt pi_pos.le; field_simp [j.ne']; nlinarith
 rw [e,← ofReal_pow k, ← ofReal_mul (pow_nonneg k 3)]
 congr 1
 ring
private lemma zdw :
  (qb : WithTop ℕ∞) + 1 ≤ (qb : WithTop ℕ∞):=by
 change (qb : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ (qb : WithTop ℕ∞)
 rw [← WithTop.coe_add,top_add]
private lemma z6 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (e : ContDiff ℝ qb f) :
  ContDiff ℝ qb (fderiv ℝ f) :=
 e.fderiv_right (m:=qb) zdw
private lemma zaZ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
  (e : qp ℝ qb f x) :
  qp ℝ qb (fderiv ℝ f) x :=
 e.fderiv_right (m:=qb) zdw
private lemma zbj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → F} {t : ℝ} (e : qp ℝ qb f t) :
  qp ℝ qb (deriv f) t:=by
 have heq : deriv f = fun s => fderiv ℝ f s 1:=funext fun s => rfl; rw [heq]
 exact (zaZ e).clm_apply contDiffAt_const
private lemma zY {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (e : ContDiff ℝ qb f) :
  Differentiable ℝ f :=
 e.differentiable (by simp)
private lemma zM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
  (e : qp ℝ qb f x) :
  qq ℝ f x :=
 e.differentiableAt (by simp)
private lemma zbk {f : ℝ → ℝ} {e : ℝ} (j : qp ℝ qb f e) :
  ∀ᶠ t : ℝ in nhds e,qq ℝ f t:=by
 have k : qp ℝ (1 : ℕ) f e:=j.of_le (by simp)
 filter_upwards [k.eventually (by simp)] with t i
 exact i.differentiableAt qah
private lemma zac (y v : qa) (t : ℝ) :
  qj (fun s : ℝ => y + s • v) v t:=by
 simpa only [one_smul] using ((qV t).smul_const v).const_add y
private lemma zdx (y v : qa) (t : ℝ) :
  qj (fun s : ℝ => y - s • v) (-v) t:=by
 simpa only [one_smul] using ((qV t).smul_const v).const_sub y
private lemma zbB {f : ℝ → ℝ} {d : ℝ} (l : qj f d 0) (i : f 0 = 0)
  (j : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),f t ≤ 0) : d ≤ 0:=by
 refine le_of_tendsto l.tendsto_slope_zero_right ?_
 filter_upwards [j,qab] with t e k
 change 0 < t at k; simp only [zero_add,i,sub_zero,smul_eq_mul]
 exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr k.le) e
private lemma zco {f : ℝ → ℝ} {d : ℝ} (l : qj f d 0) (j : f 0 = 0) (i : d < 0) :
  ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),f t < 0:=by
 filter_upwards [l.tendsto_slope_zero_right.eventually (gt_mem_nhds i), qab] with t k e
 change 0 < t at e; simp only [zero_add,j,sub_zero,smul_eq_mul] at k
 have:=mul_lt_mul_of_pos_left k e
 rwa [← qaj,qG e.ne',one_mul,qal] at this
private lemma zdy {f : ℝ → ℝ} {d : ℝ} (l : qj f d 0) (j : f 0 = 0) (i : 0 < d) :
  ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),0 < f t:=by
 filter_upwards [l.tendsto_slope_zero_right.eventually (lt_mem_nhds i), qab] with t k e
 change 0 < t at e; simp only [zero_add,j,sub_zero,smul_eq_mul] at k
 have:=mul_lt_mul_of_pos_left k e
 rwa [← qaj,qG e.ne',one_mul,qal] at this
private lemma zcp {j U : Set qa} {y c : qa} {g : qa → ℝ} (e : qe j U y g) :
  qe {x | x + c ∈ j} {x | x + c ∈ U} (y - c) (fun x => g (x + c)):=by
 refine ⟨e.1.preimage (continuous_id.add qx),by simp [e.2.1],
  e.2.2.1.comp (contDiff_id.add qT),?_,fun x k => e.2.2.2.2 (x + c) k⟩
 have i : fderiv ℝ (fun x => g (x + c)) (y - c) = fderiv ℝ g y:=by
  have o : qi g (fderiv ℝ g y) ((y - c) + c):=by
   simpa using (e.2.2.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have l : qi (fun x : qa => x + c) (qh) (y - c):=by
   simpa using (q0 (y - c)).add_const c
  exact (o.comp (y - c) l).fderiv
 rw [i]; exact e.2.2.2.1
private lemma zeP (g : qa → ℝ) (y c : qa) (r : ContDiff ℝ qb g) :
  levelSetMeanCurvature (fun x => g (x + c)) (y - c) = levelSetMeanCurvature g y:=by
 have j : ∀ z : qa,fderiv ℝ (fun x => g (x + c)) z = fderiv ℝ g (z + c):=by
  intro z; have o:=(r.differentiable (by simp)).differentiableAt.hasFDerivAt (x:=z + c)
  have l : qi (fun x : qa => x + c) (qh) z:=by
   simpa using (q0 z).add_const c
  exact (o.comp z l).fderiv
 have e : gradient (fun x => g (x + c)) (y - c) = gradient g y:=by
  apply ext_inner_right ℝ
  intro w; rw [gradient,gradient,qaW, qaW,j,sub_add_cancel]
 have k : fderiv ℝ (fderiv ℝ (fun x => g (x + c))) (y - c) =
   fderiv ℝ (fderiv ℝ g) y:=by
  have heq : fderiv ℝ (fun x => g (x + c)) = fun z => fderiv ℝ g (z + c):=funext j; rw [heq]
  have i : ContDiff ℝ qb (fderiv ℝ g):=z6 r
  have o : qi (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) ((y - c) + c):=by
   rw [sub_add_cancel]; exact (zY i).differentiableAt.hasFDerivAt
  have l : qi (fun x : qa => x + c) (qh) (y - c) := (q0 (y - c)).add_const c
  exact (o.comp (y - c) l).fderiv
 simp only [levelSetMeanCurvature,e,k]
private lemma zav (e : Set qa) (c : qa) :
  frontier {x : qa | x + c ∈ e} = {x : qa | x + c ∈ frontier e} :=
 ((Homeomorph.addRight c).preimage_frontier e).symm
private lemma zeQ (e : Set qa) (c : qa) :
  interior {x : qa | x + c ∈ e} = {x : qa | x + c ∈ interior e} :=
 ((Homeomorph.addRight c).preimage_interior e).symm
private lemma zbl {i : Set qa} (e : qd i) (c : qa) :
  qd {x : qa | x + c ∈ i}:=by
 refine ⟨?_,?_,?_,?_⟩
 · have heq : {x : qa | x + c ∈ i} = (fun x => x - c) '' i:=by
    ext x; simp [sub_eq_iff_eq_add]
   rw [heq]; exact e.1.image (continuous_id.sub qx)
 · intro x l y k a b w u j; change (a • x + b • y) + c ∈ i
   have : (a • x + b • y) + c = a • (x + c) + b • (y + c):=by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,j,qao]
   rw [this]; exact e.2.1 l k w u j
 · rcases e.2.2.1 with ⟨p,o⟩
   refine ⟨p - c,?_⟩
   rw [zeQ]; simpa using o
 · intro y k; rw [zav] at k; rcases e.2.2.2 (y + c) k with ⟨U,g,r⟩
   refine ⟨{x | x + c ∈ U},fun x => g (x + c),?_⟩
   simpa using zcp (c:=c) r
private lemma zdz (e : Set qa) (c : qa) :
  volume {x : qa | x + c ∈ e} = volume e :=
 MeasureTheory.measure_preimage_add_right volume c e
private lemma za7 {k U : Set qa} {y : qa} {g : qa → ℝ}
  (e : IsClosed k) (A : y ∈ frontier k) (j : qe k U y g) :
  g y = 0:=by
 have l : y ∈ k:=e.closure_eq ▸ A.1; have w : g y ≤ 0:=(j.2.2.2.2 y j.2.1).mp l; by_contra r
 have u : g y < 0:=qaI w r
 have i : IsOpen (U ∩ {x | g x < 0}) := j.1.inter (isOpen_lt j.2.2.1.continuous qx)
 have o : U ∩ {x | g x < 0} ⊆ k:=fun x B => (j.2.2.2.2 x B.1).mpr B.2.le
 exact A.2 (mem_interior.mpr ⟨U ∩ {x | g x < 0},o,i,j.2.1,u⟩)
private lemma zZ {e U : Set qa} {y : qa} {g : qa → ℝ} (i : qe e U y g) :
  gradient g y ≠ 0:=by
 intro h; apply i.2.2.2.1
 ext w
 change fderiv ℝ g y w = 0; rw [← qaW]; change inner ℝ (gradient g y) w = 0; rw [h,inner_zero_left]
private lemma zaL {g : qa → ℝ} {y : qa} (e : qq ℝ g y) (w : qa) :
  fderiv ℝ g y w = inner ℝ (gradient g y) w :=
 (e.hasGradientAt.hasFDerivAt.fderiv ▸ rfl)
private lemma zdA {i U : Set qa} {y : qa} {g : qa → ℝ}
  (e : IsClosed i) (j : Convex ℝ i) (H : y ∈ frontier i)
  (u : qe i U y g) (x : qa) (J : x ∈ i) :
  inner ℝ (x - y) (‖gradient g y‖⁻¹ • gradient g y) ≤ 0:=by
 have D : g y = 0:=za7 e H u; have l : y ∈ i:=e.closure_eq ▸ H.1
 have I : qq ℝ g y:=(u.2.2.1.differentiable (by simp)).differentiableAt
 have w : qj (fun t : ℝ => g (y + t • (x - y)))
   (inner ℝ (gradient g y) (x - y)) 0:=by
  have N : qi g (fderiv ℝ g y) (y + (0 : ℝ) • (x - y)):=by
   simpa using I.hasFDerivAt
  have M:=N.comp_hasDerivAt 0 (zac y (x - y) 0); rwa [zaL I] at M
 have G : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),g (y + t • (x - y)) ≤ 0:=by
  have k : qs (fun t : ℝ => y + t • (x - y)) 0 := (zac y (x - y) 0).continuousAt
  have K : ∀ᶠ t : ℝ in nhds (0 : ℝ),y + t • (x - y) ∈ U :=
   k.preimage_mem_nhds (by simpa using u.1.mem_nhds u.2.1)
  filter_upwards [qac K,Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t A o
  have r : y + t • (x - y) ∈ i:=by
   have:=j l J (a:=1 - t) (b:=t) (by linarith [o.2]) o.1.le (by ring)
   convert this using 1
   module
  exact (u.2.2.2.2 _ A).mp r
 have B : inner ℝ (gradient g y) (x - y) ≤ 0 := zbB w (by simp [D]) G; rw [qz,qA]
 exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (qD _)) B
private lemma zdB {o U : Set qa} {y w : qa} {g : qa → ℝ}
  (i : IsClosed o) (P : y ∈ frontier o) (l : qe o U y g)
  (H : ‖w‖ = 1) (u : ∀ x ∈ o,inner ℝ (x - y) w ≤ 0) :
  w = ‖gradient g y‖⁻¹ • gradient g y:=by
 set ν : qa:=‖gradient g y‖⁻¹ • gradient g y; have D : gradient g y ≠ 0:=zZ l
 have e : 0 < ‖gradient g y‖:=norm_pos_iff.mpr D
 have k : ‖ν‖ = 1:=by
  simp [ν,norm_smul,inv_mul_cancel₀ e.ne']
 by_contra J
 have S : inner ℝ w ν < 1:=by
  have N : inner ℝ w ν ≤ 1:=by
   calc
    inner ℝ w ν ≤ ‖w‖ * ‖ν‖:=real_inner_le_norm w ν
    _ = 1:=by rw [H,k,qak]
  refine qaI N fun heq => J ?_
  have Q : ‖w - ν‖^2 = 0:=by
   rw [norm_sub_sq_real,H,k,heq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [qD (w - ν)]))
 let v : qa:=w - ν; have K : g y = 0:=za7 i P l
 have O : qq ℝ g y:=(l.2.2.1.differentiable (by simp)).differentiableAt
 have M : inner ℝ (gradient g y) v < 0:=by
  have : gradient g y = ‖gradient g y‖ • ν:=by
   simp [ν,smul_smul,mul_inv_cancel₀ e.ne']
  rw [this,qy]
  have j : inner ℝ ν v = inner ℝ w ν - 1:=by
   rw [show v = w - ν from rfl,qK,qA ν w, qt,k,one_pow]
  rw [j]; nlinarith
 have G : qj (fun t : ℝ => g (y + t • v)) (inner ℝ (gradient g y) v) 0:=by
  have W : qi g (fderiv ℝ g y) (y + (0 : ℝ) • v):=by simpa using O.hasFDerivAt
  have V:=W.comp_hasDerivAt 0 (zac y v 0); rwa [zaL O] at V
 have A:=zco G (by simp [K]) M
 have T : ∀ᶠ t : ℝ in nhds (0 : ℝ),y + t • v ∈ U := (zac y v 0).continuousAt.preimage_mem_nhds
   (by simpa using l.1.mem_nhds l.2.1)
 rcases (Eventually.and A (Eventually.and (qac T) qab)).exists with ⟨t,hgt,htU,htpos⟩
 change 0 < t at htpos; have B : y + t • v ∈ o:=(l.2.2.2.2 _ htU).mpr hgt.le; have r:=u _ B
 rw [add_sub_cancel_left,qy] at r
 have I : inner ℝ v w = 1 - inner ℝ w ν:=by
  rw [show v = w - ν from rfl,qJ,qt,H,one_pow, qA ν w]
 rw [I] at r; nlinarith
private noncomputable def zg (e : Set qa) (y : qa) : qa := open Classical in
 if h : y ∈ frontier e ∧ ∃ (U : Set qa) (g : qa → ℝ),qe e U y g then
  let g:=h.2.choose_spec.choose
  ‖gradient g y‖⁻¹ • gradient g y
 else 0
private lemma zae {i U : Set qa} {y : qa} {g : qa → ℝ} (j : qd i) (l : y ∈ frontier i)
  (r : qe i U y g) :
  zg i y = ‖gradient g y‖⁻¹ • gradient g y:=by
 have e : y ∈ frontier i ∧ ∃ (U' : Set qa) (g' : qa → ℝ),
   qe i U' y g':=⟨l,U,g,r⟩
 simp only [zg,dif_pos e]
 have k : qe i e.2.choose y e.2.choose_spec.choose := e.2.choose_spec.choose_spec
 have o : 0 < ‖gradient e.2.choose_spec.choose y‖ := norm_pos_iff.mpr (zZ k)
 refine zdB j.1.isClosed l r ?_
  (zdA j.1.isClosed j.2.1 l k)
 rw [qat,qau,norm_norm,qF o.ne']
private lemma zD {i : Set qa} (e : qd i) {y : qa} (j : y ∈ frontier i) :
  ‖zg i y‖ = 1:=by
 rcases e.2.2.2 y j with ⟨U,g,k⟩; rw [zae e j k,qat,qau,norm_norm, qF (norm_ne_zero_iff.mpr (zZ k))]
private lemma zaC {i : Set qa} (e : qd i) {y x : qa} (j : y ∈ frontier i) (l : x ∈ i) :
  inner ℝ (x - y) (zg i y) ≤ 0:=by
 rcases e.2.2.2 y j with ⟨U,g,k⟩; rw [zae e j k]; exact zdA e.1.isClosed e.2.1 j k x l
private lemma zdC {j : Set qa} (e : qd j) {y w : qa} (k : y ∈ frontier j) (o : ‖w‖ = 1)
  (i : ∀ x ∈ j,inner ℝ (x - y) w ≤ 0) :
  w = zg j y:=by
 rcases e.2.2.2 y k with ⟨U,g,l⟩; rw [zae e k l]; exact zdB e.1.isClosed k l o i
private lemma zdD {i : Set qa} (e : qd i)
  (c : qa) {y : qa} (k : y ∈ frontier {x : qa | x + c ∈ i}) :
  zg {x : qa | x + c ∈ i} y = zg i (y + c):=by
 have j : y + c ∈ frontier i:=by rwa [zav] at k
 symm
 refine zdC (zbl e c) k (zD e j) ?_
 intro x l
 have : x - y = (x + c) - (y + c):=by abel
 rw [this]; exact zaC e j l
private lemma zdE {e : Set qa} (j : qd e) {y : qa} (w : y ∈ frontier e) :
  ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),y - t • zg e y ∈ interior e:=by
 rcases j.2.2.2 y w with ⟨U,g,i⟩; have u:=zae j w i; have B:=za7 j.1.isClosed w i
 have o : 0 < ‖gradient g y‖:=norm_pos_iff.mpr (zZ i)
 have H : qq ℝ g y:=(zY i.2.2.1).differentiableAt
 have r : qj (fun t : ℝ => g (y - t • zg e y)) (-‖gradient g y‖) 0:=by
  have K : qi g (fderiv ℝ g y) (y - (0 : ℝ) • zg e y):=by
   simpa using H.hasFDerivAt
  have J:=K.comp_hasDerivAt 0 (zdx y (zg e y) 0)
  have k : fderiv ℝ g y (-zg e y) = -‖gradient g y‖:=by
   rw [zaL H,u,qN,qz, qt]; field_simp [o.ne']
  rwa [k] at J
 have l:=zco r (by simp [B]) (neg_neg_of_pos o)
 have I : ∀ᶠ t : ℝ in nhds (0 : ℝ),y - t • zg e y ∈ U :=
  (zdx y (zg e y) 0).continuousAt.preimage_mem_nhds (by simpa using i.1.mem_nhds i.2.1)
 filter_upwards [l,qac I] with t D A
 refine mem_interior.mpr ⟨U ∩ {z | g z < 0},fun z G => (i.2.2.2.2 z G.1).mpr G.2.le,
  i.1.inter (isOpen_lt i.2.2.1.continuous qx),A,D⟩
private lemma zaM {k U : Set qa} {y : qa} {g : qa → ℝ} (i : qe k U y g) :
  IsOpen (U ∩ {z | fderiv ℝ g z ≠ 0}) ∧ y ∈ U ∩ {z | fderiv ℝ g z ≠ 0} ∧
  ∀ z ∈ U ∩ {z | fderiv ℝ g z ≠ 0},
   qe k (U ∩ {w | fderiv ℝ g w ≠ 0}) z g:=by
 have j : Continuous (fderiv ℝ g) := (z6 i.2.2.1).continuous
 have e : IsOpen (U ∩ {z | fderiv ℝ g z ≠ 0}) := i.1.inter (isOpen_ne.preimage j)
 refine ⟨e,⟨i.2.1,i.2.2.2.1⟩,fun z l => ⟨e,l,i.2.2.1,l.2,fun x o => i.2.2.2.2 x o.1⟩⟩
private lemma zcq {k U : Set qa} {y : qa} {g : qa → ℝ} (e : IsClosed k) (A : qe k U y g) :
  ∀ z ∈ U ∩ {w | fderiv ℝ g w ≠ 0},z ∈ frontier k ↔ g z = 0:=by
 rcases zaM A with ⟨J,_,i⟩; intro z D; constructor
 · exact fun G => za7 e G (i z D)
 · intro u; have l : z ∈ k:=(A.2.2.2.2 z D.1).mpr u.le
   refine ⟨subset_closure l,fun j => ?_⟩
   have N : qq ℝ g z:=(A.2.2.1.differentiable (by simp)).differentiableAt
   have K : 0 < ‖gradient g z‖:=norm_pos_iff.mpr (zZ (i z D))
   have B : qj (fun t : ℝ => g (z + t • gradient g z)) (‖gradient g z‖^2) 0:=by
    have Q : qi g (fderiv ℝ g z) (z + (0 : ℝ) • gradient g z):=by
     simpa using N.hasFDerivAt
    have P:=Q.comp_hasDerivAt 0 (zac z (gradient g z) 0); rwa [zaL N,qt] at P
   have o:=zdy B (by simp [u]) (sq_pos_of_pos K)
   have r : ∀ᶠ t : ℝ in nhds (0 : ℝ),z + t • gradient g z ∈ interior k ∩ U :=
    (zac z (gradient g z) 0).continuousAt.preimage_mem_nhds
     (by simpa using (isOpen_interior.inter A.1).mem_nhds ⟨j,D.1⟩)
   rcases (Eventually.and o (qac r)).exists with ⟨t,O,H,I⟩
   have M : g (z + t • gradient g z) ≤ 0:=(A.2.2.2.2 _ I).mp (qa2 H); linarith
private lemma zdF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {F : E × ℝ → ℝ} {x₀ : E} {e : ℝ}
  (hF : qp ℝ qb F (x₀,e)) (a1 : F (x₀,e) = 0)
  (X : fderiv ℝ F (x₀,e) (0,1) ≠ 0) :
  ∃ w : E → ℝ,qp ℝ qb w x₀ ∧ w x₀ = e ∧ (∀ᶠ x in nhds x₀,F (x,w x) = 0) ∧
   (∀ᶠ p : E × ℝ in nhds (x₀,e),F p = 0 → p.2 = w p.1):=by
 let G : E × ℝ → E × ℝ:=fun p => (p.1,F p); have J : qp ℝ qb G (x₀,e) := contDiffAt_fst.prodMk hF
 have Y : qq ℝ F (x₀,e):=hF.differentiableAt (by simp); let L:=fderiv ℝ F (x₀,e); let c : ℝ:=L (0,1)
 have hc : c ≠ 0:=X; let A : (E × ℝ) →L[ℝ] (E × ℝ):=(fst ℝ E ℝ).prod L
 let B : (E × ℝ) →L[ℝ] (E × ℝ) := (fst ℝ E ℝ).prod (c⁻¹ • (snd ℝ E ℝ -
    L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (fst ℝ E ℝ))))
 have a3 : ∀ p : E × ℝ,A (B p) = p:=by
  rintro ⟨x,s⟩
  have k : ∀ r : ℝ,L (x,r) = L (x,0) + r * c:=by
   intro r
   have : (x,r) = (x,0) + r • ((0 : E),(1 : ℝ)):=by simp
   rw [this,map_add,qas,qar]
  refine Prod.ext rfl ?_
  change L (x,c⁻¹ * (s - L (x,0))) = s; rw [k]; field_simp [hc]; ring
 have a2 : ∀ p : E × ℝ,B (A p) = p:=by
  rintro ⟨x,r⟩
  have k : L (x,r) = L (x,0) + r * c:=by
   have : (x,r) = (x,0) + r • ((0 : E),(1 : ℝ)):=by simp
   rw [this,map_add,qas,qar]
  refine Prod.ext rfl ?_
  change c⁻¹ * (L (x,r) - L (x,0)) = r; rw [k]; field_simp [hc]; ring
 let eA : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  { toLinearEquiv :=
     { toLinearMap:=A.toLinearMap
       invFun:=B
       left_inv:=a2
       right_inv:=a3 }
    continuous_toFun:=A.continuous
    continuous_invFun:=B.continuous }
 have l : qi G (eA : (E × ℝ) →L[ℝ] (E × ℝ)) (x₀,e) := hasFDerivAt_fst.prodMk Y.hasFDerivAt
 have i : (qb : WithTop ℕ∞) ≠ 0:=by simp
 let o:=J.toOpenPartialHomeomorph G l i
 have O : (x₀,e) ∈ o.source:=J.mem_toOpenPartialHomeomorph_source l i
 have N : G (x₀,e) ∈ o.target := J.image_mem_toOpenPartialHomeomorph_target l i
 have H : qp ℝ qb (J.localInverse l i) (G (x₀,e)) := J.to_localInverse l i
 have S : G (x₀,e) = (x₀,0):=by simp [G,a1]
 let w : E → ℝ:=fun x => (J.localInverse l i (x,0)).2
 have K : qp ℝ qb w x₀:=by
  have V : qp ℝ qb (fun x : E => (x,(0 : ℝ))) x₀ := contDiffAt_id.prodMk contDiffAt_const
  have U : qp ℝ qb (J.localInverse l i) (x₀,0):=S ▸ H; exact contDiffAt_snd.comp x₀ (U.comp x₀ V)
 have T : w x₀ = e:=by
  change (J.localInverse l i (x₀,0)).2 = e; rw [← S,J.localInverse_apply_image l i]
 have M : ∀ᶠ x : E in nhds x₀,F (x,w x) = 0:=by
  have D : o.target ∈ nhds (x₀,(0 : ℝ)):=S ▸ o.open_target.mem_nhds N
  have W : ∀ᶠ x : E in nhds x₀,(x,(0 : ℝ)) ∈ o.target :=
   (continuous_id.prodMk qx).continuousAt.preimage_mem_nhds D
  filter_upwards [W] with x hx
  have j : o (o.symm (x,0)) = (x,0):=o.right_inv hx
  have I : (o : E × ℝ → E × ℝ) = G:=J.toOpenPartialHomeomorph_coe l i; rw [I] at j
  have V:=qa1 Prod.fst j; have U:=qa1 Prod.snd j; dsimp [G] at V U
  have Q : o.symm (x,0) = (x,w x):=Prod.ext V rfl; rwa [Q] at U
 have P : ∀ᶠ p : E × ℝ in nhds (x₀,e),F p = 0 → p.2 = w p.1:=by
  filter_upwards [o.open_source.mem_nhds O] with p hp a0
  have u : o.symm (o p) = p:=o.left_inv hp
  have I : (o : E × ℝ → E × ℝ) = G:=J.toOpenPartialHomeomorph_coe l i; rw [I] at u
  have Z : G p = (p.1,0):=by simp [G,a0]
  rw [Z] at u; exact (qa1 Prod.snd u).symm
 exact ⟨w,K,T,M,P⟩
private lemma za8 {T U : Set qa} {y w : qa} {g : qa → ℝ} (X : qd T) (hy : y ∈ frontier T)
  (S : qe T U y g) (hw : inner ℝ w (zg T y) = 0) :
  ∃ e : ℝ → ℝ,qp ℝ qb e 0 ∧ e 0 = 0 ∧ deriv e 0 = 0 ∧
   deriv (deriv e) 0 = -‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y w w ∧
   (∀ᶠ t : ℝ in nhds 0,y + t • w + e t • zg T y ∈ frontier T):=by
 set ν:=zg T y; have j : ν = ‖gradient g y‖⁻¹ • gradient g y:=zae X hy S
 have D : 0 < ‖gradient g y‖:=norm_pos_iff.mpr (zZ S); have aa : g y = 0:=za7 X.1.isClosed hy S
 let F : ℝ × ℝ → ℝ:=fun p => g (y + p.1 • w + p.2 • ν)
 have hF : ContDiff ℝ qb F := S.2.2.1.comp ((contDiff_const.add (contDiff_fst.smul qT)).add
   (contDiff_snd.smul qT))
 have ag : F (0,0) = 0:=by simp [F,aa]
 have hd : qq ℝ g y:=(S.2.2.1.differentiable (by simp)).differentiableAt
 have ae : fderiv ℝ F (0,0) (0,1) = ‖gradient g y‖:=by
  have h1 : qi g (fderiv ℝ g y) (y + (0 : ℝ) • w + (0 : ℝ) • ν):=by
   simpa using hd.hasFDerivAt
  have h2 : qj (fun s : ℝ => y + (0 : ℝ) • w + s • ν) ν 0 := zac (y + (0 : ℝ) • w) ν 0
  have h3 : qj (fun s : ℝ => F (0,s)) (fderiv ℝ g y ν) 0:=h1.comp_hasDerivAt 0 h2
  have h4 : qj (fun s : ℝ => F (0,s)) (fderiv ℝ F (0,0) (0,1)) 0:=by
   have hp : qj (fun s : ℝ => ((0 : ℝ),s)) (0,1) 0 := (qZ (0 : ℝ) (0 : ℝ)).prodMk (qV (0 : ℝ))
   exact (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [h4.unique h3,zaL hd,j,qz, qt]; field_simp [D.ne']
 rcases zdF hF.contDiffAt ag (by rw [ae]; exact D.ne') with ⟨e,i,V,l,_⟩
 let k : ℝ → qa:=fun t => y + t • w + e t • ν
 have G : k 0 = y:=by simp [k,V]
 have O : qq ℝ e 0:=i.differentiableAt (by simp)
 have r : qj k (w + deriv e 0 • ν) 0:=by
  have ha : qj (fun t : ℝ => y + t • w) w 0:=by
   exact zac y w (0 : ℝ)
  have hb : qj (fun t : ℝ => e t • ν) (deriv e 0 • ν) 0 := O.hasDerivAt.smul_const ν
  exact ha.add hb
 have u : (fun t => g (k t)) =ᶠ[nhds 0] fun _ => (0 : ℝ):=l
 have K : deriv (fun t => g (k t)) 0 = 0:=by
  rw [u.deriv_eq]; simp
 have I : qj (fun t => g (k t)) (fderiv ℝ g y (w + deriv e 0 • ν)) 0 :=
  (show qi g (fderiv ℝ g y) (k 0) from G.symm ▸ hd.hasFDerivAt).comp_hasDerivAt 0 r
 have A : deriv e 0 = 0:=by
  have h0 : fderiv ℝ g y (w + deriv e 0 • ν) = 0:=I.deriv.symm.trans K; rw [zaL hd,qI,qz] at h0
  have ab : inner ℝ (gradient g y) w = 0:=by
   have : gradient g y = ‖gradient g y‖ • ν:=by
    simp [j,smul_smul,mul_inv_cancel₀ D.ne']
   rw [this,qy,qA,hw,qal]
  have a5 : inner ℝ (gradient g y) ν = ‖gradient g y‖:=by
   rw [j,qz,qt]; field_simp [D.ne']
  rw [ab,a5,zero_add] at h0; exact (mul_eq_zero.mp h0).resolve_right D.ne'
 have o : qj k w 0:=by simpa [A] using r
 have a1 : deriv (fun t => g (k t)) =ᶠ[nhds 0]
   fun t => fderiv ℝ g (k t) (w + deriv e t • ν):=by
  filter_upwards [zbk i] with t a6
  have a3 : qj k (w + deriv e t • ν) t:=by
   have ha : qj (fun s : ℝ => y + s • w) w t:=by
    exact zac y w t
   exact ha.add (a6.hasDerivAt.smul_const ν)
  have ac : qi g (fderiv ℝ g (k t)) (k t) :=
   (S.2.2.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (ac.comp_hasDerivAt t a3).deriv
 have J : deriv (deriv (fun t => g (k t))) 0 = 0:=by
  rw [(u.deriv).deriv_eq]; simp
 have N : qq ℝ (deriv e) 0 := (zbj i).differentiableAt (by simp)
 have M : qj (fun t => fderiv ℝ g (k t)) (fderiv ℝ (fderiv ℝ g) y w) 0:=by
  have a8 : qi (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (k 0):=by
   rw [G]; exact (zY (z6 S.2.2.1)).differentiableAt.hasFDerivAt
  exact a8.comp_hasDerivAt 0 o
 have Q : qj (fun t => w + deriv e t • ν) (deriv (deriv e) 0 • ν) 0:=by
  exact (N.hasDerivAt.smul_const ν).const_add w
 have B : qj (fun t => fderiv ℝ g (k t) (w + deriv e t • ν))
   (fderiv ℝ (fderiv ℝ g) y w w + fderiv ℝ g y (deriv (deriv e) 0 • ν)) 0:=by
  have W:=M.clm_apply Q; rw [G,A,qap,qam] at W; exact W
 have P : deriv (deriv e) 0 = -‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y w w:=by
  have h0 : fderiv ℝ (fderiv ℝ g) y w w + fderiv ℝ g y (deriv (deriv e) 0 • ν) = 0:=by
   rw [← B.deriv,← a1.deriv_eq,J]
  rw [qas,qar,zaL hd,j,qz, qt] at h0
  have Z : ‖gradient g y‖⁻¹ * ‖gradient g y‖^2 = ‖gradient g y‖:=by
   field_simp [D.ne']
  rw [Z] at h0; field_simp [D.ne']; linarith
 have ad : ∀ᶠ t : ℝ in nhds 0,k t ∈ frontier T:=by
  rcases zaM S with ⟨a0,Y,_⟩; have H : qs k 0:=o.continuousAt
  have a4 : ∀ᶠ t : ℝ in nhds 0,k t ∈ U ∩ {z | fderiv ℝ g z ≠ 0} :=
   H.preimage_mem_nhds (G ▸ a0.mem_nhds Y)
  filter_upwards [a4,l] with t ht a9
  exact (zcq X.1.isClosed S (k t) ht).mpr a9
 exact ⟨e,i,V,A,P,ad⟩
private noncomputable def zE (ν : qa) : qa →L[ℝ] qa := qh - (innerSL ℝ ν).smulRight ν
private lemma zad (ν w : qa) :
  zE ν w = w - inner ℝ ν w • ν:=rfl
private lemma zaq {ν : qa} (e : ‖ν‖ = 1) (w : qa) :
  inner ℝ (zE ν w) ν = 0:=by
 rw [zad,qJ,qy,qt, e,one_pow,qA ν w,qak,sub_self]
private lemma zbC {ν w : qa} (e : inner ℝ w ν = 0) :
  zE ν w = w:=by
 rw [zad,qA,e,qap,qan]
private lemma zbm {g : qa → ℝ} {y : qa} (D : ContDiff ℝ qb g) (k : gradient g y ≠ 0) (v : qa) :
  qi (fun z => ‖gradient g z‖⁻¹ • gradient g z)
   ((fderiv ℝ (fun z => ‖gradient g z‖⁻¹ • gradient g z) y)) y ∧
  ∀ w : qa,inner ℝ w (‖gradient g y‖⁻¹ • gradient g y) = 0 →
   inner ℝ (fderiv ℝ (fun z => ‖gradient g z‖⁻¹ • gradient g z) y v) w =
    ‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y v w:=by
 have e : ContDiff ℝ qb (gradient g):=by
  change ContDiff ℝ qb (qg ∘ fderiv ℝ g); exact qg.contDiff.comp (z6 D)
 have i : qp ℝ qb (fun z => ‖gradient g z‖⁻¹ • gradient g z) y:=by
  have G : qp ℝ qb (fun z => ‖gradient g z‖) y := (contDiffAt_norm ℝ k).comp y e.contDiffAt
  exact (G.inv (norm_ne_zero_iff.mpr k)).smul e.contDiffAt
 refine ⟨(i.differentiableAt (by simp)).hasFDerivAt,fun w B => ?_⟩
 have j : qi (gradient g) (qg.toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ g) y)) y:=by
  have A : qi (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y := ((z6 D).differentiable
    (by simp)).differentiableAt.hasFDerivAt
  exact qg.toContinuousLinearMap.hasFDerivAt.comp y A
 have l : qq ℝ (fun z => ‖gradient g z‖⁻¹) y := (((contDiffAt_norm ℝ k).comp y e.contDiffAt).inv
   (norm_ne_zero_iff.mpr k)).differentiableAt (by simp)
 have o : qi (fun z => ‖gradient g z‖⁻¹ • gradient g z) _ y := l.hasFDerivAt.smul j; rw [o.fderiv]
 change inner ℝ (‖gradient g y‖⁻¹ • qg (fderiv ℝ (fderiv ℝ g) y v) +
   fderiv ℝ (fun z => ‖gradient g z‖⁻¹) y v • gradient g y) w = _
 rw [qH,qy,qy, qaW]
 have r : inner ℝ (gradient g y) w = 0:=by
  have u : 0 < ‖gradient g y‖:=norm_pos_iff.mpr k; rw [qz,qA] at B
  exact (mul_eq_zero.mp B).resolve_left (inv_ne_zero u.ne')
 rw [r,qal,qam]
private lemma zdG {g : qa → ℝ} {y : qa} (D : ContDiff ℝ qb g) (l : gradient g y ≠ 0) (v : qa) :
  inner ℝ (fderiv ℝ (fun z => ‖gradient g z‖⁻¹ • gradient g z) y v)
   (‖gradient g y‖⁻¹ • gradient g y) = 0:=by
 let N : qa → qa:=fun z => ‖gradient g z‖⁻¹ • gradient g z
 have e : Continuous (gradient g) := (qg.contDiff.comp (z6 D)).continuous
 have u : qi N (fderiv ℝ N y) y:=(zbm D l v).1
 have o : qj (fun t : ℝ => inner ℝ (N (y + t • v)) (N (y + t • v)))
   (2 * inner ℝ (fderiv ℝ N y v) (N y)) 0:=by
  have r : qj (fun t : ℝ => N (y + t • v)) (fderiv ℝ N y v) 0:=by
   have I : qi N (fderiv ℝ N y) (y + (0 : ℝ) • v):=by simpa using u
   have H : qj (fun t : ℝ => y + t • v) v 0:=zac y v 0; exact I.comp_hasDerivAt 0 H
  have w:=r.inner ℝ r
  have A : y + (0 : ℝ) • v = y:=by simp
  rw [A,qA (N y),← two_mul] at w; simpa only [real_inner_comm] using w
 have B : (fun t : ℝ => inner ℝ (N (y + t • v)) (N (y + t • v))) =ᶠ[nhds 0] fun _ => 1:=by
  have i : qs (fun t : ℝ => y + t • v) 0 := (zac y v 0).continuousAt
  have j : qs (fun t : ℝ => gradient g (y + t • v)) 0 :=
   ContinuousAt.comp (g:=gradient g) (f:=fun t : ℝ => y + t • v) (by simpa using e.continuousAt) i
  have k : ∀ᶠ t : ℝ in nhds (0 : ℝ),gradient g (y + t • v) ≠ 0 :=
   j.eventually (isOpen_ne.mem_nhds (by simpa using l))
  filter_upwards [k] with t G
  rw [qt]; simp [N,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr G)]
 have J : 2 * inner ℝ (fderiv ℝ N y v) (N y) = 0:=by
  rw [← o.deriv,B.deriv_eq]; simp
 linarith
private noncomputable def zp (e : Set qa) (y : qa) : qa →L[ℝ] qa := open Classical in
 if h : y ∈ frontier e ∧ ∃ (U : Set qa) (g : qa → ℝ),qe e U y g then
  let g:=h.2.choose_spec.choose; let N : qa → qa:=fun z => ‖gradient g z‖⁻¹ • gradient g z
  (fderiv ℝ N y).comp (zE (zg e y))
 else 0
private lemma zaw {J U : Set qa} {y : qa} {g : qa → ℝ} (I : qd J) (hy : y ∈ frontier J)
  (hg : qe J U y g) (v w : qa) :
  inner ℝ (zp J y v) w = ‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y (zE (zg J y) v)
     (zE (zg J y) w):=by
 have k : y ∈ frontier J ∧ ∃ (U' : Set qa) (g' : qa → ℝ),
   qe J U' y g':=⟨hy,U,g,hg⟩
 have i : qe J k.2.choose y k.2.choose_spec.choose := k.2.choose_spec.choose_spec
 set e:=k.2.choose_spec.choose; set ν:=zg J y; have a1 : ‖ν‖ = 1:=zD I hy
 have G : ν = ‖gradient e y‖⁻¹ • gradient e y:=zae I hy i
 have al : ν = ‖gradient g y‖⁻¹ • gradient g y:=zae I hy hg
 have o : ∀ u : qa,inner ℝ u ν = 0 → ‖gradient e y‖⁻¹ * fderiv ℝ (fderiv ℝ e) y u u =
    ‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y u u:=by
  intro u hu; rcases za8 I hy hg hu with ⟨r,j,a0,D,M,ai⟩
  let l : ℝ → qa:=fun t => y + t • u + r t • ν
  have H : l 0 = y:=by simp [l,a0]
  have B : (fun t => e (l t)) =ᶠ[nhds 0] fun _ => (0 : ℝ):=by
   rcases zaM i with ⟨ag,ae,_⟩
   have Z : qs l 0:=by
    have aa:=(j.differentiableAt (by simp)).continuousAt
    exact ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
     (aa.smul continuousAt_const))
   have hm:=Z.preimage_mem_nhds (by rw [H]; exact ag.mem_nhds ae)
   filter_upwards [hm,ai] with t ht af
   exact (zcq I.1.isClosed i (l t) ht).mp af
  have Y : deriv (fun t => e (l t)) =ᶠ[nhds 0]
    fun t => fderiv ℝ e (l t) (u + deriv r t • ν):=by
   filter_upwards [zbk j] with t ab
   have a2 : qj l (u + deriv r t • ν) t:=by
    have ha : qj (fun s : ℝ => y + s • u) u t:=by
     exact zac y u t
    exact ha.add (ab.hasDerivAt.smul_const ν)
   have ah : qi e (fderiv ℝ e (l t)) (l t) := (zY i.2.2.1).differentiableAt.hasFDerivAt
   exact (ah.comp_hasDerivAt t a2).deriv
  have A : qj l u 0:=by
   have ha : qj (fun s : ℝ => y + s • u) u 0:=zac y u 0
   have hb : qj (fun s : ℝ => r s • ν) (deriv r 0 • ν) 0 := (zM j).hasDerivAt.smul_const ν
   have hc : qj l (u + deriv r 0 • ν) 0:=ha.add hb; rwa [D,qap,qam] at hc
  have a9 : qj (fun t => fderiv ℝ e (l t)) (fderiv ℝ (fderiv ℝ e) y u) 0:=by
   have ac : qi (fderiv ℝ e) (fderiv ℝ (fderiv ℝ e) y) (l 0):=by
    rw [H]; exact (zY (z6 i.2.2.1)).differentiableAt.hasFDerivAt
   exact ac.comp_hasDerivAt 0 A
  have K : qq ℝ (deriv r) 0 := (zbj j).differentiableAt (by simp)
  have O : qj (fun t => u + deriv r t • ν) (deriv (deriv r) 0 • ν) 0:=by
   exact (K.hasDerivAt.smul_const ν).const_add u
  have W : qj (fun t => fderiv ℝ e (l t) (u + deriv r t • ν))
    (fderiv ℝ (fderiv ℝ e) y u u + fderiv ℝ e y (deriv (deriv r) 0 • ν)) 0:=by
   have Q:=a9.clm_apply O; rw [H,D,qap,qam] at Q; exact Q
  have h0 : fderiv ℝ (fderiv ℝ e) y u u + fderiv ℝ e y (deriv (deriv r) 0 • ν) = 0:=by
   rw [← W.deriv,← Y.deriv_eq,(B.deriv).deriv_eq]; simp
  have S : 0 < ‖gradient e y‖:=norm_pos_iff.mpr (zZ i)
  have aj : qq ℝ e y:=(i.2.2.1.differentiable (by simp)).differentiableAt
  rw [qas,qar,zaL aj,G,qz, qt,
   show ‖gradient e y‖⁻¹ * ‖gradient e y‖^2 = ‖gradient e y‖ by field_simp [S.ne']]
   at h0
  have h1 : deriv (deriv r) 0 = -‖gradient e y‖⁻¹ * fderiv ℝ (fderiv ℝ e) y u u:=by
   field_simp [S.ne']; linarith
  linarith [h1,M]
 have V : IsSymmSndFDerivAt ℝ e y :=
  i.2.2.1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
 have T : IsSymmSndFDerivAt ℝ g y :=
  hg.2.2.1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
 set vT:=zE ν v; set wT:=zE ν w; have a5 : inner ℝ vT ν = 0:=zaq a1 v
 have a4 : inner ℝ wT ν = 0:=zaq a1 w
 have a7 : inner ℝ (vT + wT) ν = 0:=by rw [qH,a5,a4,qam]
 have a8 : ‖gradient e y‖⁻¹ * fderiv ℝ (fderiv ℝ e) y vT wT =
   ‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y vT wT:=by
  have P:=o (vT + wT) a7; have an:=o vT a5; have am:=o wT a4
  simp only [map_add,add_apply,V.eq wT vT,T.eq wT vT] at P; linarith
 simp only [zp,dif_pos k,comp_apply]
 have N : w = wT + inner ℝ ν w • ν:=by simp [wT,zad]
 conv_lhs => rw [N]
 rw [qI,qz]
 have X : inner ℝ (fderiv ℝ (fun z => ‖gradient e z‖⁻¹ • gradient e z) y vT) ν = 0:=by
  rw [G]; exact zdG i.2.2.1 (zZ i) vT
 have a6 : inner ℝ (fderiv ℝ (fun z => ‖gradient e z‖⁻¹ • gradient e z) y vT) wT =
   ‖gradient e y‖⁻¹ * fderiv ℝ (fderiv ℝ e) y vT wT :=
  (zbm i.2.2.1 (zZ i) vT).2 wT (by rwa [← G])
 rw [X,qal,qam,a6,a8]
private lemma zaD {i : Set qa} (e : qd i) {y : qa} (j : y ∈ frontier i) (v : qa) :
  inner ℝ (zp i y v) (zg i y) = 0:=by
 rcases e.2.2.2 y j with ⟨U,g,k⟩; rw [zaw e j k]
 have : zE (zg i y) (zg i y) = 0:=by
  rw [zad,qt,zD e j,one_pow, qao,sub_self]
 simp [this]
private lemma zcr {i : Set qa} (e : qd i) {y : qa} (j : y ∈ frontier i) :
  zp i y (zg i y) = 0:=by
 apply ext_inner_right ℝ
 intro w; rcases e.2.2.2 y j with ⟨U,g,k⟩; rw [zaw e j k]
 have : zE (zg i y) (zg i y) = 0:=by
  rw [zad,qt,zD e j,one_pow, qao,sub_self]
 simp [this]
private lemma za9 {i : Set qa} (e : qd i) {y : qa} (j : y ∈ frontier i) (v w : qa) :
  inner ℝ (zp i y v) w = inner ℝ (zp i y w) v:=by
 rcases e.2.2.2 y j with ⟨U,g,k⟩
 rw [zaw e j k v w,zaw e j k w v,
  (k.2.2.1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq]
private lemma zcs {l U : Set qa} {y v : qa} {g : qa → ℝ} (k : qd l) (u : y ∈ frontier l)
  (o : qe l U y g) (B : inner ℝ v (zg l y) = 0) :
  zp l y v = fderiv ℝ (fun z => ‖gradient g z‖⁻¹ • gradient g z) y v:=by
 apply ext_inner_right ℝ
 intro w; set ν:=zg l y; have r : ‖ν‖ = 1:=zD k u
 have j : ν = ‖gradient g y‖⁻¹ • gradient g y:=zae k u o; rw [zaw k u o v w,zbC B]; set wT:=zE ν w
 have A : inner ℝ wT ν = 0:=zaq r w
 have i : w = wT + inner ℝ ν w • ν:=by simp [wT,zad]
 conv_rhs => rw [i]
 have e : inner ℝ (fderiv ℝ (fun z => ‖gradient g z‖⁻¹ • gradient g z) y v) ν = 0:=by
  rw [j]; exact zdG o.2.2.1 (zZ o) v
 rw [qI,qz,e, qal,qam, (zbm o.2.2.1 (zZ o) v).2 wT (by rwa [← j])]
private lemma zdH {Ω : Set qa} (u : qd Ω) {y : qa} (hy : y ∈ frontier Ω) (v : qa) :
  0 ≤ inner ℝ (zp Ω y v) v:=by
 rcases u.2.2.2 y hy with ⟨U,g,hg⟩; set ν:=zg Ω y; have a2 : ‖ν‖ = 1:=zD u hy; set w:=zE ν v
 have hw : inner ℝ w ν = 0:=zaq a2 v; rw [zaw u hy hg v v]
 rcases za8 u hy hg hw with ⟨k,o,a0,T,I,a9⟩
 have l : ∀ᶠ t : ℝ in nhds 0,k t ≤ 0:=by
  filter_upwards [a9] with t W
  have Q:=zaC u hy (u.1.isClosed.closure_eq ▸ W.1)
  have a5 : y + t • w + k t • ν - y = t • w + k t • ν:=by abel
  rw [a5,qH,qy,qy,hw, qt,a2,one_pow,qal,zero_add,qak] at Q; exact Q
 have K : deriv (deriv k) 0 ≤ 0:=by
  by_contra S
  push Not at S
  have Z : qj (deriv k) (deriv (deriv k) 0) 0 := (zM (zbj o)).hasDerivAt
  have G : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),0 < deriv k t := zdy Z T S
  have e : ∀ᶠ t : ℝ in nhds 0,qq ℝ k t:=zbk o; rw [Metric.eventually_nhds_iff] at e l
  rcases e with ⟨P,j,H⟩; rcases l with ⟨O,i,Y⟩
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at G; rcases G with ⟨N,D,X⟩
  let M : ℝ:=min (N / 2) (min P O / 2); have J : 0 < M:=lt_min (half_pos D) (half_pos (lt_min j i))
  have ab : M < P:=qaG (qaF _ _) (qaH (half_lt_self (lt_min j i)) (qaE _ _))
  have a3 : M < O:=qaG (qaF _ _) (qaH (half_lt_self (lt_min j i)) (qaF _ _))
  have aa : M < N:=qaG (qaE _ _) (half_lt_self D)
  have B : qr k (Icc 0 M):=fun t W => ((H (by
    rw [qaC,qan,qaw W.1]; linarith [W.2])).continuousAt
    ).continuousWithinAt
  have A : DifferentiableOn ℝ k (Ioo 0 M):=fun t W =>
   (H (by rw [qaC,qan,qav W.1]; linarith [W.2])).differentiableWithinAt
  rcases exists_deriv_eq_slope k J B A with ⟨ξ,V,r⟩
  have a1 : 0 < deriv k ξ := X (by rw [qaC,qan,qav V.1]; linarith [V.2]) V.1
  have a8 : k M ≤ 0 := Y (by rw [qaC,qan,qav J]; exact a3)
  rw [a0,qan,qan] at r
  have : 0 < k M:=by
   have:=mul_pos a1 J
   rwa [r,div_mul_cancel₀ _ J.ne'] at this
  linarith
 have a7 : 0 ≤ ‖gradient g y‖⁻¹:=inv_nonneg.mpr (qD _)
 have : 0 ≤ ‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y w w:=by linarith [I,K]
 exact this
private lemma zct {l U : Set qa} {y j e : qa} {g : qa → ℝ} (k : qd l) (D : y ∈ frontier l)
  (G : qe l U y g)
  (A : ‖j‖ = 1) (w : ‖e‖ = 1) (K : inner ℝ j e = 0)
  (r : inner ℝ j (zg l y) = 0) (o : inner ℝ e (zg l y) = 0) :
  inner ℝ (zp l y j) j + inner ℝ (zp l y e) e =
   2 * levelSetMeanCurvature g y:=by
 set ν:=zg l y; have H : ‖ν‖ = 1:=zD k D; have B : ν = ‖gradient g y‖⁻¹ • gradient g y:=zae k D G
 have J : 0 < ‖gradient g y‖:=norm_pos_iff.mpr (zZ G); rw [zaw k D G j j,zaw k D G e e, zbC r,zbC o]
 have I:=zdv (fderiv ℝ (fderiv ℝ g) y) A w H K r o
 have u : fderiv ℝ (fderiv ℝ g) y ν ν =
   ‖gradient g y‖⁻¹^2 * fderiv ℝ (fderiv ℝ g) y (gradient g y) (gradient g y):=by
  rw [B,qas,qas]
  change ‖gradient g y‖⁻¹ * (‖gradient g y‖⁻¹ *
   fderiv ℝ (fderiv ℝ g) y (gradient g y) (gradient g y)) = _
  ring
 simp only [levelSetMeanCurvature]
 change _ = 2 * (((∑ i : Fin 3,fderiv ℝ (fderiv ℝ g) y (zh i) (zh i)) -
  ‖gradient g y‖⁻¹^2 * fderiv ℝ (fderiv ℝ g) y (gradient g y) (gradient g y)) /
  (2 * ‖gradient g y‖))
 rw [← I,← u]; field_simp [J.ne']; ring
private lemma zbn {o U : Set qa} {y : qa} {g : qa → ℝ} (r : qd o) (w : y ∈ frontier o)
  (B : qe o U y g) :
  meanCurvature o y = levelSetMeanCurvature g y:=by
 have e : y ∈ frontier o ∧ ∃ (U' : Set qa) (g' : qa → ℝ),
   qe o U' y g':=⟨w,U,g,B⟩
 simp only [meanCurvature,dif_pos e]
 have A : qe o e.2.choose y e.2.choose_spec.choose := e.2.choose_spec.choose_spec
 rcases za6 (zD r w) with ⟨G,D,j,i,u,l,k⟩; have I:=zct r w A j i u l k; have H:=zct r w B j i u l k
 linarith
private lemma zbU {j : Set qa} (e : qd j)
  (c : qa) {y : qa} (o : y ∈ frontier {x : qa | x + c ∈ j}) :
  meanCurvature {x : qa | x + c ∈ j} y = meanCurvature j (y + c):=by
 have k : y + c ∈ frontier j:=by rwa [zav] at o
 rcases e.2.2.2 (y + c) k with ⟨U,g,l⟩
 have i : qe {x | x + c ∈ j} {x | x + c ∈ U} y
   (fun x => g (x + c)):=by
  simpa using zcp (c:=c) l
 rw [zbn (zbl e c) o i, zbn e k l]; simpa using zeP g (y + c) c l.2.2.1
private noncomputable def zbD (e : Set qa) (y : qa) : ℝ := ∑ i : Fin 3,‖zp e y (zh i)‖^2
private noncomputable def zP (e : Set qa) (y : qa) : ℝ :=
 2 * meanCurvature e y^2 - (1 / 2) * zbD e y
private noncomputable def z1 (e : Set qa) (y : qa) : ℝ := 4 * (meanCurvature e y^2 - zP e y)
private noncomputable def zv (e : Set qa) (y : qa) : ℝ := meanCurvature e y - sqrt (z1 e y) / 2
private noncomputable def zk (e : Set qa) (y : qa) : ℝ := meanCurvature e y + sqrt (z1 e y) / 2
private lemma zeR {o : Set qa} (j : qd o) {y i e : qa} (D : y ∈ frontier o)
  (l : ‖i‖ = 1) (k : ‖e‖ = 1) (H : inner ℝ i e = 0)
  (w : inner ℝ i (zg o y) = 0) (r : inner ℝ e (zg o y) = 0) :
  let S:=zp o y; let a:=inner ℝ (S i) i; let b:=inner ℝ (S i) e; let d:=inner ℝ (S e) e
  a + d = 2 * meanCurvature o y ∧
  a * d - b^2 = zP o y ∧
  (a - d)^2 + 4 * b^2 = z1 o y:=by
 set ν:=zg o y; have I : ‖ν‖ = 1:=zD j D; set S:=zp o y; set a:=inner ℝ (S i) i
 set b:=inner ℝ (S i) e; set d:=inner ℝ (S e) e
 have J : a + d = 2 * meanCurvature o y:=by
  rcases j.2.2.2 y D with ⟨U,g,Q⟩; rw [zbn j D Q]; exact zct j D Q l k H w r
 let B : qa →L[ℝ] qa →L[ℝ] ℝ := ((((innerSL ℝ).comp S).flip).comp S).flip
 have V : ∀ u : qa,B u u = ‖S u‖^2:=by
  intro u; change inner ℝ (S u) (S u) = ‖S u‖^2; exact qt (S u)
 have N : zbD o y = ‖S i‖^2 + ‖S e‖^2 + ‖S ν‖^2:=by
  have:=zdv B l k I H w r
  simp only [V] at this; exact this.symm
 have P : ‖S i‖^2 = a^2 + b^2:=by
  have A:=zau l k I H w r (S i); rw [zaD j D i,qap,qam] at A
  have:=qa1 (fun z => inner ℝ (S i) z) A
  simp only [real_inner_self_eq_norm_sq,inner_add_right,real_inner_smul_right] at this
  change ‖S i‖^2 = a * a + b * b at this
  linarith [show a * a = a^2 by ring,show b * b = b^2 by ring]
 have O : ‖S e‖^2 = b^2 + d^2:=by
  have A:=zau l k I H w r (S e); rw [zaD j D e,qap,qam,za9 j D e i] at A
  have:=qa1 (fun z => inner ℝ (S e) z) A
  rw [qt,qI,qz, qz,za9 j D e i] at this; change ‖S e‖^2 = b * b + d * d at this
  linarith [show b * b = b^2 by ring,show d * d = d^2 by ring]
 have M : ‖S ν‖^2 = 0:=by
  have W : S ν = 0:=zcr j D; simp [W]
 have G : zbD o y = a^2 + 2 * b^2 + d^2:=by
  rw [N,P,O,M]; ring
 have T : a * d - b^2 = zP o y:=by
  simp only [zP,G]
  linarith [show (a + d)^2 = 4 * meanCurvature o y^2 by rw [J]; ring]
 have K : (a - d)^2 + 4 * b^2 = z1 o y:=by
  simp only [z1]; rw [← T]
  linarith [show (a + d)^2 = 4 * meanCurvature o y^2 by rw [J]; ring]
 exact ⟨J,T,K⟩
private lemma zaU {i e : qa} (u : ‖i‖ = 1) (r : ‖e‖ = 1) (l : inner ℝ i e = 0) (s t : ℝ) :
  ‖s • i + t • e‖^2 = s^2 + t^2:=by
 have k : inner ℝ e i = 0:=by rwa [qA]
 have o : inner ℝ i i = 1:=by rw [qt,u,one_pow]
 have j : inner ℝ e e = 1:=by rw [qt,r,one_pow]
 rw [← qt,qH,qI,qI]; simp only [real_inner_smul_left,real_inner_smul_right,o,j,l,k]; ring
private lemma zX {G : Set qa} (N : qd G) {y : qa} (hy : y ∈ frontier G) :
  let H:=meanCurvature G y; let K:=zP G y; let i:=zv G y; let e:=zk G y
  0 ≤ i ∧ i ≤ H ∧ H ≤ e ∧ e ≤ 2 * H ∧ 0 ≤ K ∧ K ≤ H^2 ∧
  i + e = 2 * H ∧ i * e = K ∧ (e - i)^2 = 4 * (H^2 - K) ∧
  (∃ o r : qa,‖o‖ = 1 ∧ ‖r‖ = 1 ∧ inner ℝ o r = 0 ∧
   inner ℝ o (zg G y) = 0 ∧ inner ℝ r (zg G y) = 0 ∧
   zp G y o = i • o ∧ zp G y r = e • r):=by
 rcases za6 (zD N hy) with ⟨k,j,w,u,I,D,B⟩; rcases zeR N hy w u I D B with ⟨ap,hK,a4⟩; set ν:=zg G y
 have am : ‖ν‖ = 1:=zD N hy; set S:=zp G y; set a:=inner ℝ (S k) k; set b:=inner ℝ (S k) j
 set d:=inner ℝ (S j) j; set H:=meanCurvature G y; set K:=zP G y; set i:=zv G y; set e:=zk G y
 have Z : 0 ≤ z1 G y:=by rw [← a4]; positivity
 have a1 : sqrt (z1 G y)^2 = z1 G y:=sq_sqrt Z; have av : 0 ≤ sqrt (z1 G y):=sqrt_nonneg _
 have a0 : i + e = 2 * H:=by simp only [i,e,zv,zk]; ring
 have O : i * e = K:=by
  simp only [i,e,zv,zk]
  have : H^2 - sqrt (z1 G y)^2 / 4 = K:=by
   rw [a1]; simp only [z1,H,K]; ring
  linarith [show (H - sqrt (z1 G y) / 2) * (H + sqrt (z1 G y) / 2) =
   H^2 - sqrt (z1 G y)^2 / 4 by ring]
 have a5 : (e - i)^2 = 4 * (H^2 - K):=by
  simp only [i,e,zv,zk]
  calc
   (H + sqrt (z1 G y) / 2 - (H - sqrt (z1 G y) / 2))^2
    = sqrt (z1 G y)^2:=by ring
   _ = 4 * (H^2 - K):=a1
 have X : S k = a • k + b • j:=by
  have:=zau w u am I D B (S k)
  rwa [zaD N hy k,qap,qam] at this
 have W : S j = b • k + d • j:=by
  have:=zau w u am I D B (S j)
  rwa [zaD N hy j,qap,qam,za9 N hy j k] at this
 have aq : ∃ o r : qa,‖o‖ = 1 ∧ ‖r‖ = 1 ∧ inner ℝ o r = 0 ∧
   inner ℝ o ν = 0 ∧ inner ℝ r ν = 0 ∧ S o = i • o ∧ S r = e • r:=by
  have ac : inner ℝ j k = 0:=by rwa [qA]
  by_cases a7 : b = 0
  · have U : sqrt (z1 G y) = |a - d|:=by
     rw [← a4,a7]; simp [sqrt_sq_eq_abs]
    by_cases aj : a ≤ d
    · have ah : i = a:=by
       simp only [i,zv,U,abs_of_nonpos (sub_nonpos.mpr aj)]; linarith
      have ag : e = d:=by linarith
      exact ⟨k,j,w,u,I,D,B, by simp [X,a7,ah],by simp [W,a7,ag]⟩
    · push Not at aj
      have ah : i = d:=by
       simp only [i,zv,U,abs_of_pos (sub_pos.mpr aj)]; linarith
      have ag : e = a:=by linarith
      exact ⟨j,k,u,w,ac,B,D, by simp [W,a7,ah],by simp [X,a7,ag]⟩
  · let l : qa:=b • k + (e - a) • j; have J : ‖l‖^2 = b^2 + (e - a)^2 := zaU w u I b (e - a)
    have A : 0 < ‖l‖:=by
     have : 0 < ‖l‖^2:=by rw [J]; positivity
     nlinarith [qD l]
    let r : qa:=‖l‖⁻¹ • l; let o : qa:=‖l‖⁻¹ • ((e - a) • k - b • j)
    have a6 : (e - a) * (e - d) = b^2:=by
     have : e^2 - (a + d) * e + (a * d - b^2) = 0:=by
      rw [ap,hK,← a0,← O]; ring
     linarith
    have ar : S l = e • l:=by
     have ay : b * b + (e - a) * d = e * (e - a):=by nlinarith [a6]
     calc
      S l = b • (a • k + b • j) + (e - a) • (b • k + d • j):=by
        simp only [l,map_add,map_smul,X,W]
      _ = (e * b) • k + (b * b + (e - a) * d) • j:=by module
      _ = (e * b) • k + (e * (e - a)) • j:=by rw [ay]
      _ = e • l:=by simp only [l]; module
    have a8 : S r = e • r:=by
     change S (‖l‖⁻¹ • l) = e • (‖l‖⁻¹ • l); rw [qas,ar,smul_comm]
    have au : S ((e - a) • k - b • j) = i • ((e - a) • k - b • j):=by
     have V : a + d = i + e:=ap.trans a0.symm
     have aA : (e - a) * a - b * b = i * (e - a):=by
      have T : d = i + e - a:=by linarith [V]
      have ax : (e - a) * (a - i) = b^2:=by
       calc
        (e - a) * (a - i) = (e - a) * (e - d):=by rw [T]; ring
        _ = b^2:=a6
      linear_combination ax
     have az : (e - a) * b - b * d = -(i * b):=by
      have T : d = i + e - a:=by linarith [V]
      rw [T]; ring
     calc
      S ((e - a) • k - b • j)
       = (e - a) • (a • k + b • j) - b • (b • k + d • j):=by
        simp only [map_sub,map_smul,X,W]
      _ = ((e - a) * a - b * b) • k + ((e - a) * b - b * d) • j:=by module
      _ = (i * (e - a)) • k + (-(i * b)) • j:=by rw [aA,az]
      _ = i • ((e - a) • k - b • j):=by module
    have Y : S o = i • o:=by
     change S (‖l‖⁻¹ • ((e - a) • k - b • j)) = i • (‖l‖⁻¹ • ((e - a) • k - b • j))
     rw [qas,au,smul_comm]
    have aa : ‖r‖ = 1:=by
     rw [qat,qau,norm_norm,qF A.ne']
    have ab : ‖o‖ = 1:=by
     have aB : ‖(e - a) • k - b • j‖^2 = ‖l‖^2:=by
      rw [J,sub_eq_add_neg,← neg_smul, zaU w u I (e - a) (-b)]; ring
     have aw : ‖(e - a) • k - b • j‖ = ‖l‖:=by
      nlinarith [qD ((e - a) • k - b • j),A]
     rw [qat,qau,norm_norm,aw,qF A.ne']
    have a3 : inner ℝ o r = 0:=by
     have ao : inner ℝ k k = 1:=by rw [qt,w,one_pow]
     have an : inner ℝ j j = 1:=by rw [qt,u,one_pow]
     change inner ℝ (‖l‖⁻¹ • ((e - a) • k - b • j)) (‖l‖⁻¹ • (b • k + (e - a) • j)) = 0
     rw [qy,qz,qJ,qI, qI]; simp only [real_inner_smul_left,real_inner_smul_right,ao,an,I,ac]; ring
    have Q : inner ℝ o ν = 0:=by
     simp [o,inner_sub_left,real_inner_smul_left,D,B]
    have P : inner ℝ r ν = 0:=by
     simp [r,l,inner_add_left,real_inner_smul_left,D,B]
    exact ⟨o,r,ab,aa,a3,Q,P,Y,a8⟩
 rcases aq with ⟨o,r,a2,ai,a3,Q,P,Y,a8⟩
 have M : 0 ≤ i:=by
  have:=zdH N hy o
  rwa [Y,qy,qt,a2,one_pow,qak] at this
 have ad : i ≤ H:=by simp only [i,zv]; linarith
 have ae : H ≤ e:=by simp only [e,zk]; linarith
 have a9 : e ≤ 2 * H:=by linarith
 have ak : 0 ≤ K:=by rw [← O]; exact qai M (M.trans (ad.trans ae))
 have al : K ≤ H^2:=by have h0:=qE (e - i); linarith [a5]
 exact ⟨M,ad,ae,a9,ak,al,a0,O,a5, o,r,a2,ai,a3,Q,P,Y,a8⟩
private lemma zcu {j : Set qa} (k : qd j) {y v : qa} (I : y ∈ frontier j) :
  inner ℝ (zp j y v) v ≤ zk j y * ‖v‖^2:=by
 rcases (zX k I).2.2.2.2.2.2.2.2.2 with ⟨i,e,r,o,D,w,u,H,G⟩; have l:=zX k I
 have A : zv j y ≤ zk j y:=l.2.1.trans l.2.2.1; have J : 0 ≤ zk j y:=l.1.trans A
 have K : ‖zg j y‖ = 1:=zD k I; have B:=zau r o K D w u v
 have O : zp j y v =
   (zv j y * inner ℝ v i) • i + (zk j y * inner ℝ v e) • e:=by
  conv_lhs => rw [B]
  simp [map_add,map_smul,H,G,zcr k I,smul_smul,mul_comm]
 have N : inner ℝ (zp j y v) v =
   zv j y * inner ℝ v i^2 + zk j y * inner ℝ v e^2:=by
  rw [O]; simp [inner_add_left,real_inner_smul_left,real_inner_comm i v,real_inner_comm e v]; ring
 have M : ‖v‖^2 =
   inner ℝ v i^2 + inner ℝ v e^2 + inner ℝ v (zg j y)^2:=by
  have:=qa1 (fun z => inner ℝ v z) B
  simpa [real_inner_self_eq_norm_sq,inner_add_right,real_inner_smul_right,sq] using this
 rw [N,M]; nlinarith [qE (inner ℝ v i),qE (inner ℝ v e), qE (inner ℝ v (zg j y))]
private lemma zeS {o : Set qa} (A : qd o)
  {y v : qa} (U : y ∈ frontier o) (Z : inner ℝ v (zg o y) = 0)
  {R Hbar : ℝ} (S : 0 ≤ R) (Q : R * Hbar = 1) :
  ‖v - R • zp o y v‖ ≤
   R * (|meanCurvature o y - Hbar| + (zk o y - zv o y) / 2) * ‖v‖:=by
 rcases (zX A U).2.2.2.2.2.2.2.2.2 with ⟨k,j,u,r,w,K,J,P,O⟩; have G:=zX A U; set i:=zv o y
 set e:=zk o y; set H:=meanCurvature o y; have X : i ≤ e:=G.2.1.trans G.2.2.1
 have W : i + e = 2 * H:=G.2.2.2.2.2.2.1; set M:=R * (|H - Hbar| + (e - i) / 2)
 have l : 0 ≤ M:=qai S (by linarith [qax (H - Hbar)])
 have a1 : |1 - R * i| ≤ M:=by
  have : 1 - R * i = R * ((Hbar - H) + (e - i) / 2):=by
   calc
    1 - R * i = R * Hbar - R * (H - (e - i) / 2):=by
      rw [Q]; congr 2; linarith
    _ = R * ((Hbar - H) + (e - i) / 2):=by ring
  rw [this,qay,qaw S]
  refine qu ?_ S
  rw [abs_le]; have V:=neg_abs_le (H - Hbar); have N:=le_abs_self (H - Hbar)
  constructor <;> linarith
 have a0 : |1 - R * e| ≤ M:=by
  have : 1 - R * e = R * ((Hbar - H) - (e - i) / 2):=by
   calc
    1 - R * e = R * Hbar - R * (H + (e - i) / 2):=by
      rw [Q]; congr 2; linarith
    _ = R * ((Hbar - H) - (e - i) / 2):=by ring
  rw [this,qay,qaw S]
  refine qu ?_ S
  rw [abs_le]; have V:=neg_abs_le (H - Hbar); have N:=le_abs_self (H - Hbar)
  constructor <;> linarith
 have I:=zau u r (zD A U) w K J v; rw [Z,qap,qam] at I
 have Y : v - R • zp o y v =
   ((1 - R * i) * inner ℝ v k) • k + ((1 - R * e) * inner ℝ v j) • j:=by
  conv_lhs => rw [I]
  simp only [map_add,map_smul,P,O,smul_add,smul_smul]
  module
 have B : ‖v - R • zp o y v‖^2 =
   (1 - R * i)^2 * inner ℝ v k^2 + (1 - R * e)^2 * inner ℝ v j^2:=by
  rw [Y,zaU u r w]; ring
 have D : ‖v‖^2 = inner ℝ v k^2 + inner ℝ v j^2:=by
  have:=qa1 (fun z => inner ℝ v z) I
  simpa [real_inner_self_eq_norm_sq,inner_add_right,real_inner_smul_right,sq] using this
 have a3 : (1 - R * i)^2 ≤ M^2:=sq_le_sq.mpr (by rwa [qaw l])
 have a2 : (1 - R * e)^2 ≤ M^2:=sq_le_sq.mpr (by rwa [qaw l])
 have T : ‖v - R • zp o y v‖^2 ≤ (M * ‖v‖)^2:=by
  rw [B,mul_pow,D]; nlinarith [qE (inner ℝ v k),qE (inner ℝ v j)]
 nlinarith [qD (v - R • zp o y v),qai l (qD v)]
private lemma zcv {ν u v w : qa} (l : ‖ν‖ = 1)
  (G : inner ℝ u ν = 0) (D : inner ℝ v ν = 0) (B : inner ℝ w ν = 0) :
  zo u v w = 0:=by
 rcases za6 l with ⟨A,r,i,e,o,k,j⟩; rw [zbi i e l o k j u v w,G,D,B]; ring
private lemma zeT {j : Set qa} (k : qd j) {y i e : qa} (I : y ∈ frontier j)
  (T : inner ℝ i (zg j y) = 0) (S : inner ℝ e (zg j y) = 0) :
  zo (zp j y i) e (zg j y) + zo i (zp j y e) (zg j y) =
   2 * meanCurvature j y * zo i e (zg j y):=by
 rcases (zX k I).2.2.2.2.2.2.2.2.2 with ⟨B,A,o,l,D,w,r,O,N⟩; have M:=(zX k I).2.2.2.2.2.2.1
 set ν:=zg j y; have G : ‖ν‖ = 1:=zD k I
 have H : inner ℝ ν ν = 1:=by rw [qt,G,one_pow]
 have K : inner ℝ ν B = 0:=by rwa [qA]
 have J : inner ℝ ν A = 0:=by rwa [qA]
 have Q : ∀ u,inner ℝ (zp j y u) B = zv j y * inner ℝ u B:=by
  intro u; rw [za9 k I,O,qy,qA B u]
 have P : ∀ u,inner ℝ (zp j y u) A = zk j y * inner ℝ u A:=by
  intro u; rw [za9 k I,N,qy,qA A u]
 rw [zbi o l G D w r (zp j y i) e ν, zbi o l G D w r i (zp j y e) ν, zbi o l G D w r i e ν]
 rw [zaD k I i,zaD k I e]; simp only [T,S,K,J,H,Q,P,← M]; ring
private lemma zeU {j : Set qa} (o : qd j) {y i e : qa} (I : y ∈ frontier j)
  (U : inner ℝ i (zg j y) = 0) (T : inner ℝ e (zg j y) = 0) (s : ℝ) :
  zo (i + s • zp j y i) (e + s • zp j y e) (zg j y) = (1 + s * zv j y) * (1 + s * zk j y) *
    zo i e (zg j y):=by
 rcases (zX o I).2.2.2.2.2.2.2.2.2 with ⟨l,k,w,r,D,B,A,N,M⟩; set ν:=zg j y; have H : ‖ν‖ = 1:=zD o I
 have G : inner ℝ ν ν = 1:=by rw [qt,H,one_pow]
 have K : inner ℝ ν l = 0:=by rwa [qA]
 have J : inner ℝ ν k = 0:=by rwa [qA]
 have S : ∀ u,inner ℝ (zp j y u) l = zv j y * inner ℝ u l:=by
  intro u; rw [za9 o I,N,qy,qA l u]
 have Q : ∀ u,inner ℝ (zp j y u) k = zk j y * inner ℝ u k:=by
  intro u; rw [za9 o I,M,qy,qA k u]
 rw [zbi w r H D B A (i + s • zp j y i) (e + s • zp j y e) ν, zbi w r H D B A i e ν]
 have P : inner ℝ (zp j y i) ν = 0:=zaD o I i; have O : inner ℝ (zp j y e) ν = 0:=zaD o I e
 simp only [inner_add_left,real_inner_smul_left,U,T,P,O,K,J,G,S,Q]; ring
private lemma z7 {e : Set qa} (l : qd e) : qr (meanCurvature e) (frontier e) ∧
  qr (zP e) (frontier e) ∧
  qr (zv e) (frontier e) ∧
  qr (zk e) (frontier e):=by
 have W : qr (meanCurvature e) (frontier e):=by
  intro y Q; rcases l.2.2.2 y Q with ⟨U,g,D⟩; rcases zaM D with ⟨M,G,r⟩
  have j : Continuous (gradient g) := (qg.contDiff.comp (z6 D.2.2.1)).continuous
  have u : Continuous (fderiv ℝ (fderiv ℝ g)) := (z6 (z6 D.2.2.1)).continuous
  have V : ‖gradient g y‖ ≠ 0:=norm_ne_zero_iff.mpr (zZ D)
  have I : qs (levelSetMeanCurvature g) y:=by
   unfold levelSetMeanCurvature
   have T : Continuous fun z => ∑ i : Fin 3,fderiv ℝ (fderiv ℝ g) z (single i 1)
      (single i 1) :=
    continuous_finsetSum _ fun i _ => ((u.clm_apply qx).clm_apply qx)
   have X : Continuous fun z =>
     fderiv ℝ (fderiv ℝ g) z (gradient g z) (gradient g z) :=
    (u.clm_apply j).clm_apply j
   have S : Continuous fun z => ‖gradient g z‖:=j.norm
   refine ContinuousAt.div ?_ ?_ (mul_ne_zero two_ne_zero V)
   · exact T.continuousAt.sub
      (((S.continuousAt.inv₀ V).pow 2).mul X.continuousAt)
   · exact continuousAt_const.mul S.continuousAt
  refine I.continuousWithinAt.congr_of_eventuallyEq ?_ (zbn l Q D)
  filter_upwards [qac (M.mem_nhds G),qab] with z O o
  exact zbn l o (r z O)
 have K : ∀ i : Fin 3,
   qr (fun z => zp e z (zh i)) (frontier e):=by
  intro i y Q; rcases l.2.2.2 y Q with ⟨U,g,D⟩; rcases zaM D with ⟨M,G,r⟩
  let N : qa → qa:=fun z => ‖gradient g z‖⁻¹ • gradient g z
  have k : ContDiff ℝ qb (gradient g) := qg.contDiff.comp (z6 D.2.2.1)
  have A : qp ℝ qb N y := (((contDiffAt_norm ℝ (zZ D)).comp y k.contDiffAt).inv
    (norm_ne_zero_iff.mpr (zZ D))).smul k.contDiffAt
  have J : qs (fderiv ℝ N) y:=(zaZ A).continuousAt; have B : qs N y:=A.continuousAt
  have a0 : qs (fun z => zE (N z) (zh i)) y:=by
   have Z : qs (fun z => inner ℝ (N z) (zh i)) y := B.inner continuousAt_const
   have Y : qs (fun z => inner ℝ (N z) (zh i) • N z) y:=Z.smul B
   exact ContinuousAt.sub continuousAt_const Y
  have a1 : qs (fun z => fderiv ℝ N z (zE (N z) (zh i))) y := J.clm_apply a0
  have heq : ∀ z ∈ (U ∩ {w | fderiv ℝ g w ≠ 0}) ∩ frontier e,
    zp e z (zh i) = fderiv ℝ N z (zE (N z) (zh i)):=by
   rintro z ⟨O,o⟩; have P : zg e z = N z:=zae l o (r z O)
   have H : zh i = zE (zg e z) (zh i) +
     inner ℝ (zg e z) (zh i) • zg e z:=by
    simp [zad]
   conv_lhs => rw [H]
   rw [map_add,qas,zcr l o,smul_zero,qam, zcs l o (r z O) (zaq (zD l o) (zh i)),P]
  refine a1.continuousWithinAt.congr_of_eventuallyEq ?_ (heq y ⟨G,Q⟩)
  filter_upwards [qac (M.mem_nhds G),qab] with z O o
  exact heq z ⟨O,o⟩
 have a2 : qr (zbD e) (frontier e) := qae _ fun i _ => ((K i).norm).pow 2
 have hK : qr (zP e) (frontier e) :=
  (continuousOn_const.mul (W.pow 2)).sub (continuousOn_const.mul a2)
 have hD : qr (fun y => sqrt (z1 e y)) (frontier e) :=
  continuous_sqrt.comp_continuousOn (continuousOn_const.mul ((W.pow 2).sub hK))
 exact ⟨W,hK,W.sub (hD.div_const 2),W.add (hD.div_const 2)⟩
private noncomputable def zs (e : Set qa) (x : qa) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ t • (‖x‖⁻¹ • x) ∈ e}
private noncomputable def zj (e : Set qa) (x : qa) : qa := zs e x • (‖x‖⁻¹ • x)
private lemma zaE {i : Set qa} (G : qd i) {w B : ℝ} (r : 0 < w) (az : closedBall (0 : qa) w ⊆ i)
  (ap : i ⊆ closedBall (0 : qa) B) :
  (∀ (t : ℝ) (x : qa),0 < t → zs i (t • x) = zs i x) ∧
  (∀ x : qa,x ≠ 0 → w ≤ zs i x ∧ zs i x ≤ B) ∧
  (∀ u ∈ qc,∀ t : ℝ,0 ≤ t → (t • u ∈ i ↔ t ≤ zs i u) ∧ (t • u ∈ interior i ↔ t < zs i u) ∧
   (t • u ∈ frontier i ↔ t = zs i u)) ∧
  (∀ x : qa,x ∈ i ↔ (x = 0 ∨ ‖x‖ ≤ zs i (‖x‖⁻¹ • x))) ∧
  (∀ x : qa,x ∈ interior i ↔ (x = 0 ∨ ‖x‖ < zs i (‖x‖⁻¹ • x))) ∧
  (∀ x : qa,x ∈ frontier i ↔ (x ≠ 0 ∧ ‖x‖ = zs i (‖x‖⁻¹ • x))) ∧
  qo ℝ qb (zs i) {x : qa | x ≠ 0} ∧
  qo ℝ qb (zj i) {x : qa | x ≠ 0} ∧
  qo ℝ qb (fun x => zg i (zj i x)) {x : qa | x ≠ 0}:=by
 have X : (0 : qa) ∈ interior i := mem_interior.mpr ⟨ball 0 w,ball_subset_closedBall.trans az,
   isOpen_ball,mem_ball_self r⟩
 have aq : ∀ (t : ℝ) (x : qa),0 < t → zs i (t • x) = zs i x:=by
  intro t x ht
  have : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x:=by
   rw [qat,qC ht.le,mul_inv,qaq]
   congr 1; field_simp [ht.ne']
  simp only [zs,this]
 have H : ∀ u : qa,‖u‖ = 1 → w ≤ zs i u ∧ zs i u ≤ B ∧ ∀ t : ℝ,0 ≤ t → (t • u ∈ i ↔ t ≤ zs i u) ∧
    (t • u ∈ interior i ↔ t < zs i u) ∧
    (t • u ∈ frontier i ↔ t = zs i u):=by
  intro u hu
  have K : ‖u‖⁻¹ • u = u:=by simp [hu]
  let S : Set ℝ:={t : ℝ | 0 ≤ t ∧ t • u ∈ i}
  have J : BddAbove S:=by
   refine ⟨B,fun t ht => ?_⟩
   have h1 : ‖t • u‖ ≤ B:=by simpa using ap ht.2
   rwa [qat,hu,qak,qC ht.1] at h1
  have a3 : w ∈ S := ⟨r.le,az (by simp [norm_smul,hu,abs_of_pos r])⟩; have ai : S.Nonempty:=⟨w,a3⟩
  have a2 : IsClosed S := (isClosed_le qx qS).inter (G.1.isClosed.preimage (continuous_id.smul qx))
  have Q : sSup S ∈ S:=a2.csSup_mem ai J
  have aA : w ≤ zs i u:=by
   simp only [zs,K]; exact le_csSup J a3
  have aQ : zs i u ≤ B:=by
   simp only [zs,K]
   exact csSup_le ai fun t ht => by
    have h1 : ‖t • u‖ ≤ B:=by simpa using ap ht.2
    rwa [qat,hu,qak,qC ht.1] at h1
  have a1 : zs i u = sSup S:=by simp [zs,K,S]
  refine ⟨aA,aQ,fun t ht => ?_⟩
  have h1 : t • u ∈ i ↔ t ≤ sSup S:=by
   constructor
   · exact fun hm => le_csSup J ⟨ht,hm⟩
   · intro ax; have O : 0 < sSup S:=qaH r (a1 ▸ aA)
     have aV : 0 ≤ (1 : ℝ) - t / sSup S:=by rw [sub_nonneg,div_le_one O]; exact ax
     have aU : 0 ≤ t / sSup S:=div_nonneg ht O.le
     have:=G.2.1 (qa2 X) Q.2 aV aU (by ring)
     simpa [smul_smul,div_mul_cancel₀ _ O.ne'] using this
  have h2 : t • u ∈ interior i ↔ t < sSup S:=by
   constructor
   · intro aN; rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds aN) with ⟨ε,aJ,hb⟩
     have hm : (t + ε / 2) • u ∈ i:=qa2 (hb (by
      rw [mem_ball,qaA, show (t + ε / 2) • u - t • u = (ε / 2) • u by module,
       qat,hu,qak,qC (half_pos aJ).le]
      linarith))
     have:=le_csSup J ⟨by linarith,hm⟩
     linarith
   · intro ax; have O : 0 < sSup S:=qaH r (a1 ▸ aA)
     have:=G.2.1.add_smul_sub_mem_interior Q.2 X
      (t:=(1 : ℝ) - t / sSup S) ⟨by rw [sub_pos,div_lt_one O]; exact ax,
       by linarith [div_nonneg ht O.le]⟩
     have heq_pt : sSup S • u + ((1 : ℝ) - t / sSup S) • ((0 : qa) - sSup S • u) =
       t • u:=by
      have aO : sSup S - ((1 : ℝ) - t / sSup S) * sSup S = t:=by
       field_simp [O.ne']; ring
      calc
       sSup S • u + ((1 : ℝ) - t / sSup S) • ((0 : qa) - sSup S • u)
        = (sSup S - ((1 : ℝ) - t / sSup S) * sSup S) • u:=by module
       _ = t • u:=by rw [aO]
     rwa [heq_pt] at this
  have h3 : t • u ∈ frontier i ↔ t = sSup S:=by
   rw [frontier,G.1.isClosed.closure_eq,Set.mem_sdiff,h1,h2]
   exact ⟨fun ⟨a,b⟩ => le_antisymm a (not_lt.mp b),fun h => ⟨h.le,by simp [h]⟩⟩
  rw [a1]; exact ⟨h1,h2,h3⟩
 have e : ∀ x : qa,x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1:=fun x I => by
  rw [qat,qau,norm_norm,qF (norm_ne_zero_iff.mpr I)]
 have l : ∀ x : qa,x ≠ 0 → zs i (‖x‖⁻¹ • x) = zs i x :=
  fun x I => aq ‖x‖⁻¹ x (inv_pos.mpr (norm_pos_iff.mpr I))
 have a5 : ∀ x : qa,x ≠ 0 → w ≤ zs i x ∧ zs i x ≤ B:=by
  intro x I; rw [← l x I]; exact ⟨(H _ (e x I)).1,(H _ (e x I)).2.1⟩
 have a4 : ∀ x : qa,x ∈ i ↔ (x = 0 ∨ ‖x‖ ≤ zs i (‖x‖⁻¹ • x)):=by
  intro x
  by_cases I : x = 0
  · simp [I,interior_subset X]
  · simp only [I,false_or]
    have Z : ‖x‖ • (‖x‖⁻¹ • x) = x:=by
     rw [qaq,qG (norm_ne_zero_iff.mpr I),qao]
    conv_lhs => rw [← Z]
    exact ((H _ (e x I)).2.2 ‖x‖ (qD x)).1
 have Y : ∀ x : qa,x ∈ interior i ↔ (x = 0 ∨ ‖x‖ < zs i (‖x‖⁻¹ • x)):=by
  intro x
  by_cases I : x = 0
  · simp [I,X]
  · simp only [I,false_or]
    have Z : ‖x‖ • (‖x‖⁻¹ • x) = x:=by
     rw [qaq,qG (norm_ne_zero_iff.mpr I),qao]
    conv_lhs => rw [← Z]
    exact ((H _ (e x I)).2.2 ‖x‖ (qD x)).2.1
 have ak : ∀ x : qa,x ∈ frontier i ↔ (x ≠ 0 ∧ ‖x‖ = zs i (‖x‖⁻¹ • x)):=by
  intro x; rw [frontier,G.1.isClosed.closure_eq,Set.mem_sdiff,a4,Y]
  by_cases I : x = 0
  · simp [I]
  · simp only [I,false_or,not_lt]; exact ⟨fun ⟨a,b⟩ => ⟨I,le_antisymm a b⟩,fun ⟨_,h⟩ => ⟨h.le,h.ge⟩⟩
 have P : qo ℝ qb (zs i) {x : qa | x ≠ 0}:=by
  intro x₀ j; change x₀ ≠ 0 at j; let D : qa:=‖x₀‖⁻¹ • x₀; have av : ‖D‖ = 1:=e x₀ j
  let k : ℝ:=zs i x₀; have M : 0 < k:=qaH r (a5 x₀ j).1; let o : qa:=k • D
  have A : o ∈ frontier i:=by
   have:=((H D av).2.2 k M.le).2.2
   rw [l x₀ j] at this; exact this.mpr rfl
  rcases G.2.2.2 o A with ⟨U,g,hg⟩; let F : qa × ℝ → ℝ:=fun p => g (p.2 • (‖p.1‖⁻¹ • p.1))
  have a9 : qp ℝ qb (fun x : qa => ‖x‖⁻¹ • x) x₀ :=
   ((contDiffAt_norm ℝ j).inv (norm_ne_zero_iff.mpr j)).smul contDiffAt_id
  have a0 : qp ℝ qb (fun p : qa × ℝ => ‖p.1‖⁻¹ • p.1) (x₀,k) :=
   (((contDiffAt_norm ℝ j).comp (x₀,k) contDiffAt_fst).inv
    (norm_ne_zero_iff.mpr j)).smul contDiffAt_fst
  have aj : qp ℝ qb F (x₀,k) := hg.2.2.1.contDiffAt.comp (x₀,k) (contDiffAt_snd.smul a0)
  have aW : F (x₀,k) = 0:=za7 G.1.isClosed A hg
  have ag : 0 < fderiv ℝ F (x₀,k) (0,1):=by
   have hd : qq ℝ g o:=(hg.2.2.1.differentiable (by simp)).differentiableAt
   have h1 : qj (fun s : ℝ => F (x₀,s)) (fderiv ℝ g o D) k:=by
    have hs : qj (fun s : ℝ => s • D) D k:=by
     simpa only [one_smul] using (qV k).smul_const D
    exact hd.hasFDerivAt.comp_hasDerivAt k hs
   have h2 : qj (fun s : ℝ => F (x₀,s)) (fderiv ℝ F (x₀,k) (0,1)) k:=by
    have hp : qj (fun s : ℝ => (x₀,s)) (0,1) k := (qZ k x₀).prodMk (qV k)
    exact (aj.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt k hp
   rw [h2.unique h1,zaL hd]; have aR : 0 < ‖gradient g o‖:=norm_pos_iff.mpr (zZ hg)
   have aE : zg i o = ‖gradient g o‖⁻¹ • gradient g o := zae G A hg
   have a8 : w • zg i o ∈ closedBall (0 : qa) w:=by
    rw [qO,qaB,qat,qC r.le, zD G A,qak]
   have aG:=zaC G A (az a8); rw [qJ,qy,qt, zD G A,one_pow,qak] at aG
   have an : w ≤ inner ℝ o (zg i o):=by linarith
   have ao : 0 < inner ℝ D (zg i o):=by
    simp only [o,real_inner_smul_left] at an; exact pos_of_mul_pos_right (qaH r an) M.le
   rw [aE,qz,qA] at ao; exact pos_of_mul_pos_right ao (inv_nonneg.mpr aR.le)
  rcases zdF aj aW ag.ne' with ⟨τ,W,am,a6,_⟩; rcases zaM hg with ⟨ay,ar,_⟩
  have af : qs (fun x : qa => τ x • (‖x‖⁻¹ • x)) x₀ := W.continuousAt.smul a9.continuousAt
  have al : τ =ᶠ[nhds x₀] zs i:=by
   have h1 : ∀ᶠ x in nhds x₀,τ x • (‖x‖⁻¹ • x) ∈ U ∩ {z | fderiv ℝ g z ≠ 0} :=
    af.preimage_mem_nhds (by simpa [am,D,o] using ay.mem_nhds ar)
   have h2 : ∀ᶠ x in nhds x₀,0 < τ x :=
    W.continuousAt.eventually (lt_mem_nhds (by rw [am]; exact M))
   have h3 : ∀ᶠ x in nhds x₀,x ≠ 0:=isOpen_ne.mem_nhds j
   filter_upwards [h1,h2,h3,a6] with x au aF a7 aL
   have aS : τ x • (‖x‖⁻¹ • x) ∈ frontier i := (zcq G.1.isClosed hg _ au).mpr aL
   have heq:=(((H _ (e x a7)).2.2 (τ x) aF.le).2.2).mp aS; rwa [l x a7] at heq
  exact (W.congr_of_eventuallyEq al.symm).contDiffWithinAt
 have aa : qo ℝ qb (fun x : qa => ‖x‖⁻¹ • x) {x : qa | x ≠ 0} :=
  fun x I => (((contDiffAt_norm ℝ I).inv (norm_ne_zero_iff.mpr I)).smul
   contDiffAt_id).contDiffWithinAt
 have V : qo ℝ qb (zj i) {x : qa | x ≠ 0} := P.smul aa
 have ab : qo ℝ qb (fun x => zg i (zj i x))
   {x : qa | x ≠ 0}:=by
  intro x₀ j; change x₀ ≠ 0 at j
  have A : zj i x₀ ∈ frontier i:=by
   have M : 0 ≤ zs i x₀:=r.le.trans (a5 x₀ j).1
   have:=((H _ (e x₀ j)).2.2 (zs i x₀) M).2.2
   rw [l x₀ j] at this; exact this.mpr rfl
  rcases G.2.2.2 (zj i x₀) A with ⟨U,g,hg⟩; rcases zaM hg with ⟨ay,ar,aH⟩
  let N : qa → qa:=fun z => ‖gradient g z‖⁻¹ • gradient g z
  have T : ContDiff ℝ qb (gradient g) := qg.contDiff.comp (z6 hg.2.2.1)
  have aB : qp ℝ qb N (zj i x₀) := (((contDiffAt_norm ℝ (zZ hg)).comp _ T.contDiffAt).inv
    (norm_ne_zero_iff.mpr (zZ hg))).smul T.contDiffAt
  have ah : qp ℝ qb (zj i) x₀ := V.contDiffAt (isOpen_ne.mem_nhds j)
  have aT : (fun x => N (zj i x)) =ᶠ[nhds x₀]
    fun x => zg i (zj i x):=by
   have h1:=ah.continuousAt.preimage_mem_nhds (ay.mem_nhds ar)
   filter_upwards [h1,isOpen_ne.mem_nhds j] with x au a7
   have aK : zj i x ∈ frontier i:=by
    have aM : 0 ≤ zs i x:=r.le.trans (a5 x a7).1
    have:=((H _ (e x a7)).2.2 (zs i x) aM).2.2
    rw [l x a7] at this; exact this.mpr rfl
   exact (zae G aK (aH _ au)).symm
  exact ((aB.comp x₀ ah).congr_of_eventuallyEq aT.symm).contDiffWithinAt
 exact ⟨aq,a5,fun u hu => (H u (by simpa using hu)).2.2, a4,Y,ak,P,V,ab⟩
private noncomputable def zax : (ℝ × ℝ) × ℝ ≃ᵐ qa :=
 ((((MeasurableEquiv.finTwoArrow.symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
  MeasurableEquiv.prodComm).trans
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
private lemma zdI (p : (ℝ × ℝ) × ℝ) :
  zax p = zH p.1.1 p.1.2 p.2:=by
 ext i
 fin_cases i <;> rfl
private lemma zdJ :
  MeasurePreserving zax volume volume:=by
 have k:=(MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.prod
  (MeasurePreserving.id (volume (α:=ℝ)))
 have e:=Measure.measurePreserving_swap.comp k
 have j:=(MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
 have i : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume
   volume:=PiLp.volume_preserving_toLp (Fin 3)
 exact i.comp (j.comp e)
private lemma zcw (D : Set (ℝ × ℝ)) (N : ql D)
  {e : ℝ × ℝ → ℝ} (B : Measurable e) {G : (ℝ × ℝ) × ℝ → ENNReal} (P : Measurable G) :
  ∫⁻ q in {q : qa | (q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1)}, G ((q 0,q 1),q 2) =
  ∫⁻ p in D,∫⁻ s in Ioc 0 (e p),G (p,s):=by
 let S : Set ((ℝ × ℝ) × ℝ):={r | r.1 ∈ D ∧ r.2 ∈ Ioc 0 (e r.1)}
 have M : ql S := (N.preimage measurable_fst).inter ((measurableSet_lt q8 measurable_snd).inter
    (measurableSet_le measurable_snd (B.comp measurable_fst)))
 have u : zax ⁻¹'
   {q : qa | (q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1)} = S:=by
  ext ⟨⟨a,b⟩,c⟩; simp [zdI,zI,S,mem_Ioc]
 have I:=zdJ.symm
 have k : ∫⁻ q : qa,S.indicator G (zax.symm q) = ∫⁻ r,S.indicator G r :=
  I.lintegral_comp_emb zax.symm.measurableEmbedding (S.indicator G)
 have o : ∫⁻ q in {q : qa | (q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1)},
   G ((q 0,q 1),q 2) = ∫⁻ q : qa,S.indicator G (zax.symm q):=by
  have J : ql {q : qa | (q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1)}:=by
   rw [show {q : qa | (q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1)} =
    zax.symm ⁻¹' S by ext q; simp [← u]]
   exact M.preimage zax.symm.measurable
  rw [← MeasureTheory.lintegral_indicator J]
  refine qa1 _ (funext fun q => ?_)
  have O : zax.symm q = ((q 0,q 1),q 2):=by
   apply zax.injective
   rw [zax.apply_symm_apply,zdI]
   ext i; fin_cases i <;> rfl
  rw [O]
  by_cases h : ((q 0,q 1),q 2) ∈ S
  · have K : (q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1):=by
     simpa [S,mem_Ioc] using h
    simp [h,K]
  · have K : ¬((q 0,q 1) ∈ D ∧ 0 < q 2 ∧ q 2 ≤ e (q 0,q 1)):=by
     simpa [S,mem_Ioc] using h
    simp [h,K]
 rw [o,k,show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl,
  lintegral_prod _ (P.indicator M).aemeasurable,
  ← MeasureTheory.lintegral_indicator N]
 congr 1; ext p
 by_cases A : p ∈ D
 · have j : (fun s => S.indicator G (p,s)) =
     (Ioc 0 (e p)).indicator (fun s => G (p,s)):=by
    ext s; by_cases w : s ∈ Ioc 0 (e p)
    · have l : (p,s) ∈ S:=⟨A,w⟩; rw [indicator_of_mem l,indicator_of_mem w]
    · have l : (p,s) ∉ S:=fun h => w h.2; rw [indicator_of_notMem l,indicator_of_notMem w]
   simp [A,j,MeasureTheory.lintegral_indicator measurableSet_Ioc]
 · have j : (fun s => S.indicator G (p,s)) = fun _ => 0:=by
    ext s; have H : (p,s) ∉ S:=fun h => A h.1; exact indicator_of_notMem H G
   simp [A,j]
private lemma zdK (o j l i k e : ℝ) (A : o ≤ j) (B : l ≤ i) (_h3 : k ≤ e) : volume
   {q : qa | q 0 ∈ Icc o j ∧ q 1 ∈ Icc l i ∧ q 2 ∈ Icc k e} =
   ofReal ((j - o) * (i - l) * (e - k)):=by
 let S : Set ((ℝ × ℝ) × ℝ):=(Icc o j ×ˢ Icc l i) ×ˢ Icc k e
 have u : zax ⁻¹'
   {q : qa | q 0 ∈ Icc o j ∧ q 1 ∈ Icc l i ∧ q 2 ∈ Icc k e} = S:=by
  ext ⟨⟨x,y⟩,z⟩
  change x ∈ Icc o j ∧ y ∈ Icc l i ∧ z ∈ Icc k e ↔ (x ∈ Icc o j ∧ y ∈ Icc l i) ∧ z ∈ Icc k e
  tauto
 have w : ql S := (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
 have r : ql
   {q : qa | q 0 ∈ Icc o j ∧ q 1 ∈ Icc l i ∧ q 2 ∈ Icc k e}:=by
  have p0:=(qaZ 2 (fun _ : Fin 3 => ℝ) 0).measurable
  have p1:=(qaZ 2 (fun _ : Fin 3 => ℝ) 1).measurable
  have p2:=(qaZ 2 (fun _ : Fin 3 => ℝ) 2).measurable
  exact (measurableSet_Icc.preimage p0).inter
   ((measurableSet_Icc.preimage p1).inter (measurableSet_Icc.preimage p2))
 rw [← zdJ.measure_preimage r.nullMeasurableSet,u]; have _:=w
 change (volume.prod volume) ((Icc o j ×ˢ Icc l i) ×ˢ Icc k e) = _; rw [Measure.prod_prod]
 change (volume.prod volume) (Icc o j ×ˢ Icc l i) * volume (Icc k e) = _
 rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc]
 rw [← ofReal_mul (sub_nonneg.mpr A), ← ofReal_mul (qai (sub_nonneg.mpr A) (sub_nonneg.mpr B))]
private lemma zaN {w : qa → qa} (u : Differentiable ℝ w) (o j l i k e : ℝ)
  (D : o ≤ j) (B : l ≤ i) (A : k ≤ e)
  (r : (j - o) * (i - l) * (e - k) = 0) :
  volume (w ''
   {q : qa | q 0 ∈ Icc o j ∧ q 1 ∈ Icc l i ∧ q 2 ∈ Icc k e}) = 0:=by
 refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
  volume u.differentiableOn ?_
 rw [zdK o j l i k e D B A,r,ENNReal.ofReal_zero]
private noncomputable def zf (θ e : ℝ) : qa := zH (sin θ * cos e) (sin θ * sin e) (cos θ)
private noncomputable def zN (θ e : ℝ) : qa := zH (cos θ * cos e) (cos θ * sin e) (-sin θ)
private noncomputable def zS (e : ℝ) : qa := zH (-sin e) (cos e) 0
private def zA : Set (ℝ × ℝ) := Ioo 0 pi ×ˢ Ioo 0 (2 * pi)
private noncomputable def zw (F : qa → ℝ) : ℝ := ∫ p in zA,F (zf p.1 p.2) * sin p.1
private lemma zdL (θ e : ℝ) :
  zo (zN θ e) (zS e) (zf θ e) = 1:=by
 have j:=q3 θ; have i:=q3 e; simp only [zo,zf,zN,zS,zI]
 calc
  cos θ * cos e * (cos e * cos θ - 0 * (sin θ * sin e)) -
    cos θ * sin e * (-sin e * cos θ - 0 * (sin θ * cos e)) +
    -sin θ * (-sin e * (sin θ * sin e) -
     cos e * (sin θ * cos e))
   = (sin θ^2 + cos θ^2) * (sin e^2 + cos e^2):=by ring
  _ = 1:=by rw [j,i,qak]
private lemma zB (θ e : ℝ) : ‖zf θ e‖ = 1 ∧ ‖zN θ e‖ = 1 ∧ ‖zS e‖ = 1 ∧
  inner ℝ (zN θ e) (zf θ e) = 0 ∧
  inner ℝ (zS e) (zf θ e) = 0 ∧
  inner ℝ (zN θ e) (zS e) = 0:=by
 have j:=q3 θ; have i:=q3 e
 have o : ‖zf θ e‖^2 = 1:=by
  rw [zal]; simp only [zf,zI]
  calc
   (sin θ * cos e)^2 + (sin θ * sin e)^2 + cos θ^2
    = sin θ^2 * (sin e^2 + cos e^2) + cos θ^2:=by ring
   _ = 1:=by rw [i,qak,j]
 have l : ‖zN θ e‖^2 = 1:=by
  rw [zal]; simp only [zN,zI]
  calc
   (cos θ * cos e)^2 + (cos θ * sin e)^2 + (-sin θ)^2
    = cos θ^2 * (sin e^2 + cos e^2) + sin θ^2:=by ring
   _ = 1:=by rw [i,qak,add_comm,j]
 have k : ‖zS e‖^2 = 1:=by
  rw [zal]; simp only [zS,zI]; linarith [i]
 exact ⟨by nlinarith [qD (zf θ e)],
  by nlinarith [qD (zN θ e)],
  by nlinarith [qD (zS e)],
  by rw [zak]; simp only [zf,zN,zI]; linear_combination cos θ * sin θ * i,
  by rw [zak]; simp only [zf,zS,zI]; ring,
  by rw [zak]; simp only [zN,zS,zI]; ring⟩
private lemma zdM (a b c : ℝ) :
  zH a b c = a • zh 0 + b • zh 1 + c • zh 2 :=
 zdu (zH a b c)
private lemma zdN {x : qa} (l : x ≠ 0) :
  qi (fun z : qa => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x:=by
 have e : 0 < ‖x‖:=norm_pos_iff.mpr l
 have i : qi (fun z : qa => ‖z‖^2) ((2 : ℝ) • innerSL ℝ x) x:=by
  have o:=(q0 x).inner ℝ (q0 x)
  refine (o.congr_of_eventuallyEq (qaa fun z => (qt z).symm)).congr_fderiv ?_
  apply qaX; intro v; change inner ℝ x v + inner ℝ v x = 2 * inner ℝ x v; rw [qA v x]; ring
 have j : qj sqrt ((2 * ‖x‖)⁻¹) (‖x‖^2):=by
  convert hasDerivAt_sqrt (sq_pos_of_pos e).ne' using 1
  rw [sqrt_sq e.le]; ring
 have k:=j.comp_hasFDerivAt x i
 have heq : (sqrt ∘ fun z : qa => ‖z‖^2) = fun z : qa => ‖z‖ := funext fun z => sqrt_sq (qD z)
 rw [heq] at k
 refine k.congr_fderiv (qaX fun v => ?_)
 simp only [smul_apply,innerSL_apply_apply,smul_eq_mul]
 change (2 * ‖x‖)⁻¹ * (2 * inner ℝ x v) = ‖x‖⁻¹ * inner ℝ x v; field_simp [e.ne']
private lemma zbV (θ e : ℝ) : zf θ e = (sin θ * cos e) • zh 0 +
   (sin θ * sin e) • zh 1 + cos θ • zh 2 :=
 zdM _ _ _
private lemma zaF :
  ContDiff ℝ qb (fun p : ℝ × ℝ => zf p.1 p.2):=by
 have heq : (fun p : ℝ × ℝ => zf p.1 p.2) = fun p => (sin p.1 * cos p.2) • zh 0 +
   (sin p.1 * sin p.2) • zh 1 + cos p.1 • zh 2 :=
  funext fun p => zbV p.1 p.2
 rw [heq]
 exact ((((contDiff_sin.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd)).smul qT).add
  (((contDiff_sin.comp contDiff_fst).mul (contDiff_sin.comp contDiff_snd)).smul qT)).add
  ((contDiff_cos.comp contDiff_fst).smul qT)
private lemma zcx (θ e : ℝ) :
  qj (fun t => zf t e) (zN θ e) θ:=by
 have heq : (fun t => zf t e) = fun t => (sin t * cos e) • zh 0 +
   (sin t * sin e) • zh 1 + cos t • zh 2 :=
  funext fun t => zbV t e
 rw [heq]
 have h : qj (fun t => (sin t * cos e) • zh 0 +
   (sin t * sin e) • zh 1 + cos t • zh 2) _ θ :=
  ((((qX θ).mul_const (cos e)).smul_const (zh 0)).add
   (((qX θ).mul_const (sin e)).smul_const (zh 1))).add
   ((qY θ).smul_const (zh 2))
 convert h using 1
 exact zdM _ _ _
private lemma zcy (θ e : ℝ) :
  qj (fun t => zf θ t) (sin θ • zS e) e:=by
 have heq : (fun t => zf θ t) = fun t => (sin θ * cos t) • zh 0 +
   (sin θ * sin t) • zh 1 + cos θ • zh 2 :=
  funext fun t => zbV θ t
 rw [heq]
 have h : qj (fun t => (sin θ * cos t) • zh 0 +
   (sin θ * sin t) • zh 1 + cos θ • zh 2) _ e :=
  ((((qY e).const_mul (sin θ)).smul_const (zh 0)).add
   (((qX e).const_mul (sin θ)).smul_const (zh 1))).add
   ((qZ e (cos θ)).smul_const (zh 2))
 convert h using 1
 ext i; fin_cases i <;> simp [zS,zh,zI]
private lemma zbW (q : qa) : qi (fun x : qa => zf (x 0) (x 1))
   ((qf (0 : Fin 3)).smulRight (zN (q 0) (q 1)) + (qf (1 : Fin 3)).smulRight
     (sin (q 0) • zS (q 1))) q:=by
 have heq : (fun x : qa => zf (x 0) (x 1)) = fun x => (sin (x 0) * cos (x 1)) • zh 0 +
   (sin (x 0) * sin (x 1)) • zh 1 + cos (x 0) • zh 2 :=
  funext fun x => zbV (x 0) (x 1)
 rw [heq]; have e : qi (fun x : qa => x 0) (qf (0 : Fin 3)) q := (qf (0 : Fin 3)).hasFDerivAt
 have j : qi (fun x : qa => x 1) (qf (1 : Fin 3)) q := (qf (1 : Fin 3)).hasFDerivAt
 have o:=((qX (q 0)).comp_hasFDerivAt q e).mul ((qY (q 1)).comp_hasFDerivAt q j)
 have l:=((qX (q 0)).comp_hasFDerivAt q e).mul ((qX (q 1)).comp_hasFDerivAt q j)
 have k:=(qY (q 0)).comp_hasFDerivAt q e
 have h : qi (fun x : qa => (sin (x 0) * cos (x 1)) • zh 0 +
   (sin (x 0) * sin (x 1)) • zh 1 + cos (x 0) • zh 2) _ q :=
  ((o.smul_const (zh 0)).add (l.smul_const (zh 1))).add (k.smul_const (zh 2))
 refine h.congr_fderiv (qaX fun v => ?_)
 ext i; fin_cases i <;> simp [zN,zS,zh,zI] <;> ring
private lemma zdO : InjOn (fun p : ℝ × ℝ => zf p.1 p.2) zA:=by
 rintro ⟨j,i⟩ o ⟨k,e⟩ r heq; have I : cos j = cos k:=qa1 (fun z : qa => z 2) heq
 have w : j = k := Real.injOn_cos ⟨o.1.1.le,o.1.2.le⟩ ⟨r.1.1.le,r.1.2.le⟩ I; subst w
 have H : 0 < sin j:=q1 o.1.1 o.1.2
 have l : cos i = cos e := mul_left_cancel₀ H.ne' (qa1 (fun z : qa => z 0) heq)
 have G : sin i = sin e := mul_left_cancel₀ H.ne' (qa1 (fun z : qa => z 1) heq)
 have u : i = e:=by
  rcases le_or_gt i pi with h1p | h1p <;> rcases le_or_gt e pi with h2p | h2p
  · exact Real.injOn_cos ⟨o.2.1.le,h1p⟩ ⟨r.2.1.le,h2p⟩ l
  · have B : 0 ≤ sin i:=sin_nonneg_of_nonneg_of_le_pi o.2.1.le h1p
    have A : sin e < 0:=by
     have:=q1 (by linarith : 0 < e - pi) (by linarith [r.2.2] : e - pi < pi)
     rw [Real.sin_sub_pi] at this; linarith
    linarith
  · have A : 0 ≤ sin e:=sin_nonneg_of_nonneg_of_le_pi r.2.1.le h2p
    have B : sin i < 0:=by
     have:=q1 (by linarith : 0 < i - pi) (by linarith [o.2.2] : i - pi < pi)
     rw [Real.sin_sub_pi] at this; linarith
    linarith
  · have D : cos (2 * pi - i) = cos (2 * pi - e):=by
     rw [Real.cos_two_pi_sub,Real.cos_two_pi_sub,l]
    have:=Real.injOn_cos ⟨by linarith [o.2.2],by linarith⟩
     ⟨by linarith [r.2.2],by linarith⟩ D
    linarith
 exact Prod.ext rfl u
private lemma zbE (u : qa) (S : ‖u‖ = 1) :
  ∃ θ ∈ Icc 0 pi,∃ j ∈ Ico 0 (2 * pi),zf θ j = u:=by
 have Q : u 0^2 + u 1^2 + u 2^2 = 1:=by rw [← zal,S,one_pow]
 have I : u 2 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [qE (u 0),qE (u 1)],
   by nlinarith [qE (u 0),qE (u 1)]⟩
 let θ : ℝ:=arccos (u 2); have r : θ ∈ Icc 0 pi:=⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
 have e : cos θ = u 2:=Real.cos_arccos I.1 I.2; have l : 0 ≤ sin θ:=q2 r
 have A : sin θ^2 = u 0^2 + u 1^2:=by
  have:=q3 θ; rw [e] at this; linarith
 by_cases J : sin θ = 0
 · have N : u 0 = 0:=by nlinarith [qE (u 0),qE (u 1)]
   have M : u 1 = 0:=by nlinarith [qE (u 0),qE (u 1)]
   refine ⟨θ,r,0,⟨le_rfl,by positivity⟩,?_⟩
   ext i; fin_cases i <;> simp [zf,zH,J,N,M,e]
 · have K : 0 < sin θ:=qaI l (Ne.symm J); let a : ℝ:=u 0 / sin θ; let b : ℝ:=u 1 / sin θ
   have V : a^2 + b^2 = 1:=by
    simp only [a,b]; field_simp [K.ne']; linarith
   have H : a ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [qE b],by nlinarith [qE b]⟩
   by_cases U : 0 ≤ b
   · let j:=arccos a
     have w : j ∈ Ico 0 (2 * pi) :=
      ⟨Real.arccos_nonneg a,qaG (Real.arccos_le_pi a) (by linarith [pi_pos])⟩
     have k : cos j = a:=Real.cos_arccos H.1 H.2
     have o : sin j = b:=by
      have T : 0 ≤ sin j :=
       sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg a) (Real.arccos_le_pi a)
      have O : sin j^2 = b^2:=by
       have:=q3 j; rw [k] at this; linarith
      nlinarith
     refine ⟨θ,r,j,w,?_⟩
     have D : sin θ * a = u 0:=mul_div_cancel₀ _ K.ne'
     have B : sin θ * b = u 1:=mul_div_cancel₀ _ K.ne'
     ext i; fin_cases i <;> simp [zf,zH,k,o,e,D,B]
   · push Not at U
     let j:=2 * pi - arccos a
     have G : 0 < arccos a:=by
      refine qaI (Real.arccos_nonneg a) fun W => ?_
      have : a = 1:=by rw [← Real.cos_arccos H.1 H.2,← W,cos_zero]
      nlinarith
     have w : j ∈ Ico 0 (2 * pi) := ⟨by linarith [Real.arccos_le_pi a],by linarith⟩
     have k : cos j = a:=by rw [Real.cos_two_pi_sub]; exact Real.cos_arccos H.1 H.2
     have o : sin j = b:=by
      have P : sin j ≤ 0:=by
       rw [show sin j = -sin (arccos a) from Real.sin_two_pi_sub _]
       linarith [sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg a) (Real.arccos_le_pi a)]
      have O : sin j^2 = b^2:=by
       have:=q3 j; rw [k] at this; linarith
      nlinarith
     refine ⟨θ,r,j,w,?_⟩
     have D : sin θ * a = u 0:=mul_div_cancel₀ _ K.ne'
     have B : sin θ * b = u 1:=mul_div_cancel₀ _ K.ne'
     ext i; fin_cases i <;> simp [zf,zH,k,o,e,D,B]
private lemma z8 {F : qa → ℝ} (i : qr F (qc)) : IntegrableOn
   (fun p : ℝ × ℝ => F (zf p.1 p.2) * sin p.1) zA:=by
 have e : qr (fun p : ℝ × ℝ => F (zf p.1 p.2) * sin p.1)
   (Icc 0 pi ×ˢ Icc 0 (2 * pi)) :=
  (i.comp zaF.continuous.continuousOn fun p _ => by
   simp [(zB p.1 p.2).1]).mul
   (continuous_sin.comp qP).continuousOn
 exact (e.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono qaD qaD)
private lemma zba {F G : qa → ℝ} (k : qr F (qc)) (j : qr G (qc)) (e : ∀ u ∈ qc,F u ≤ G u) :
  zw F ≤ zw G:=by
 refine setIntegral_mono_on (z8 k) (z8 j) (measurableSet_Ioo.prod q7) fun p i => ?_
 exact qv (e _ (by simp [(zB p.1 p.2).1])) (q1 i.1.1 i.1.2).le
private lemma zbX (c : ℝ) (F : qa → ℝ) :
  zw (fun u => c * F u) = c * zw F:=by
 unfold zw; simp_rw [qaj]; exact qaf c _
private noncomputable def zn (e : Set qa) (u : qa) : ℝ := zs e u^2 / inner ℝ u (zg e (zj e u))
private lemma zaV {r : Set qa} (B : qd r) {l k : ℝ} (j : 0 < l) (o : 0 < k)
  (ay : closedBall (0 : qa) l ⊆ r)
  (av : r ⊆ closedBall (0 : qa) k) :
  let i:=zs r; let e:=zj r; let ν:=zg r
  (∀ u ∈ qc,e u = i u • u ∧ e u ∈ frontier r ∧
   l / k ≤ inner ℝ u (ν (e u)) ∧ inner ℝ u (ν (e u)) ≤ 1 ∧ 0 < zn r u) ∧
  (∀ u ∈ qc,fderiv ℝ i u u = 0) ∧
  (∀ u ∈ qc,∀ w : qa,inner ℝ w u = 0 → fderiv ℝ e u w = fderiv ℝ i u w • u + i u • w) ∧
  (∀ u ∈ qc,∀ w : qa, inner ℝ (fderiv ℝ e u w) (ν (e u)) = 0 ∧
   fderiv ℝ (fun x => ν (e x)) u w = zp r (e u) (fderiv ℝ e u w)) ∧
  (∀ u ∈ qc,∀ w : qa,inner ℝ w u = 0 →
   fderiv ℝ i u w = -i u * inner ℝ w (ν (e u)) / inner ℝ u (ν (e u))) ∧
  (∀ θ D : ℝ, zo (fderiv ℝ e (zf θ D) (zN θ D)) (fderiv ℝ e (zf θ D) (zS D)) (ν (e (zf θ D))) =
   zn r (zf θ D)):=by
 rcases zaE B j ay av with ⟨a1,a3,Z,_,_,_,V,a9,aE⟩; set i:=zs r; set e:=zj r; set ν:=zg r
 have I : ∀ u ∈ qc,u ≠ 0:=fun u M h0 => by simp [h0] at M
 have h1 : ∀ u ∈ qc,e u = i u • u ∧ e u ∈ frontier r ∧
   l / k ≤ inner ℝ u (ν (e u)) ∧ inner ℝ u (ν (e u)) ≤ 1 ∧ 0 < zn r u:=by
  intro u M
  have P : ‖u‖ = 1:=by simpa using M
  have S : e u = i u • u:=by change i u • (‖u‖⁻¹ • u) = i u • u; simp [P]
  have ab:=a3 u (I u M); have A : 0 < i u:=qaH j ab.1
  have K : e u ∈ frontier r:=by
   rw [S]; exact ((Z u M (i u) A.le).2.2).mpr rfl
  have a6 : l • ν (e u) ∈ r:=ay (by
   rw [qO,qaB,qat,qC j.le, zD B K,qak])
  have ar:=zaC B K a6; rw [qJ,qy,qt, zD B K,one_pow,qak,S,qy] at ar
  have a2 : l / k ≤ inner ℝ u (ν (e u)):=by
   rw [div_le_iff₀ o]
   have aB : l ≤ i u * inner ℝ u (ν (e u)):=by
    have aL : l - i u * inner ℝ u (ν (e u)) ≤ 0:=by
     rwa [show e u = i u • u from S]
    linarith
   have au : 0 < inner ℝ u (ν (e u)) := pos_of_mul_pos_right (qaH j aB) A.le
   calc
    l ≤ i u * inner ℝ u (ν (e u)):=aB
    _ ≤ k * inner ℝ u (ν (e u)):=qv ab.2 au.le
    _ = inner ℝ u (ν (e u)) * k:=mul_comm _ _
  have al : inner ℝ u (ν (e u)) ≤ 1:=by
   calc
    inner ℝ u (ν (e u)) ≤ ‖u‖ * ‖ν (e u)‖:=real_inner_le_norm _ _
    _ = 1:=by rw [P,zD B K,qak]
  have hJ : 0 < zn r u := div_pos (sq_pos_of_pos A) (qaH (div_pos j o) a2); exact ⟨S,K,a2,al,hJ⟩
 have h2 : ∀ u ∈ qc,fderiv ℝ i u u = 0:=by
  intro u M; have hd : qq ℝ i u := zM (V.contDiffAt (isOpen_ne.mem_nhds (I u M)))
  have hs : qj (fun t : ℝ => t • u) u 1:=by
   simpa only [one_smul] using (qV (1 : ℝ)).smul_const u
  have aO : qi i (fderiv ℝ i u) ((1 : ℝ) • u):=by simpa using hd.hasFDerivAt
  have a8:=aO.comp_hasDerivAt 1 hs; have ak : qj (fun t : ℝ => i (t • u)) (fderiv ℝ i u u) 1:=a8
  have aM : (fun t : ℝ => i (t • u)) =ᶠ[nhds 1] fun _ => i u:=by
   filter_upwards [lt_mem_nhds one_pos] with t ht; exact a1 t u ht
  rw [← ak.deriv,aM.deriv_eq,deriv_const]
 have h3 : ∀ u ∈ qc,∀ w : qa,inner ℝ w u = 0 →
   fderiv ℝ e u w = fderiv ℝ i u w • u + i u • w:=by
  intro u M w aq
  have P : ‖u‖ = 1:=by simpa using M
  have X:=I u M
  have az : qi i (fderiv ℝ i u) u := (zM (V.contDiffAt (isOpen_ne.mem_nhds X))).hasFDerivAt
  have a0 : qi (fun x : qa => ‖x‖) (innerSL ℝ u) u:=by
   simpa only [P,inv_one,one_smul] using zdN X
  have a7 : qi (fun x : qa => ‖x‖⁻¹) (-(innerSL ℝ u)) u:=by
   have hc:=(hasDerivAt_inv (by rw [P]; exact qah)).comp_hasFDerivAt u a0
   refine hc.congr_fderiv (qaX fun z => ?_)
   simp [P]
  have Y : qi (fun x : qa => ‖x‖⁻¹ • x) _ u := a7.smul (q0 u); have ad : qi e _ u:=az.smul Y
  have a4 : qi e _ u:=ad; rw [a4.fderiv]
  have aI : inner ℝ u w = 0:=by rwa [qA]
  simp [P,aI,smul_add,add_comm]
 have h4 : ∀ u ∈ qc,∀ w : qa, inner ℝ (fderiv ℝ e u w) (ν (e u)) = 0 ∧
   fderiv ℝ (fun x => ν (e x)) u w = zp r (e u) (fderiv ℝ e u w):=by
  intro u M w; have X:=I u M; have K:=(h1 u M).2.1; rcases B.2.2.2 (e u) K with ⟨U,g,hg⟩
  rcases zaM hg with ⟨aw,ap,ac⟩
  have T : qi e (fderiv ℝ e u) u := (zM (a9.contDiffAt (isOpen_ne.mem_nhds X))).hasFDerivAt
  have aA : qi g (fderiv ℝ g (e u)) (e u) := (zY hg.2.2.1).differentiableAt.hasFDerivAt
  have Q : (fun x => g (e x)) =ᶠ[nhds u] fun _ => 0:=by
   filter_upwards [T.continuousAt.preimage_mem_nhds (aw.mem_nhds ap),
    isOpen_ne.mem_nhds X] with x ag O
   have ae : ‖x‖⁻¹ • x ∈ qc:=by
    simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr O)]
   have af : e x ∈ frontier r:=by
    have ah : 0 ≤ i x:=j.le.trans (a3 x O).1
    have heq : i (‖x‖⁻¹ • x) = i x:=a1 ‖x‖⁻¹ x (inv_pos.mpr (norm_pos_iff.mpr O))
    exact ((Z _ ae (i x) ah).2.2).mpr heq.symm
   exact za7 B.1.isClosed af (ac _ ag)
  have h0 : fderiv ℝ g (e u) (fderiv ℝ e u w) = 0:=by
   have hc : fderiv ℝ (fun x => g (e x)) u = (fderiv ℝ g (e u)).comp (fderiv ℝ e u) :=
    (aA.comp u T).fderiv
   have hz : fderiv ℝ (fun x => g (e x)) u = 0:=by rw [Q.fderiv_eq]; simp
   have aP : fderiv ℝ g (e u) (fderiv ℝ e u w) = fderiv ℝ (fun x => g (e x)) u w:=by
    rw [hc]; rfl
   rw [aP,hz]; rfl
  have J : inner ℝ (fderiv ℝ e u w) (ν (e u)) = 0:=by
   rw [zaL aA.differentiableAt] at h0; dsimp only [ν]; rw [zae B K hg,qz,qA,h0,qal]
  let N : qa → qa:=fun z => ‖gradient g z‖⁻¹ • gradient g z
  have an : (fun x => ν (e x)) =ᶠ[nhds u] fun x => N (e x):=by
   filter_upwards [T.continuousAt.preimage_mem_nhds (aw.mem_nhds ap),
    isOpen_ne.mem_nhds X] with x ag O
   have ae : ‖x‖⁻¹ • x ∈ qc:=by
    simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr O)]
   have af : e x ∈ frontier r:=by
    have ah : 0 ≤ i x:=j.le.trans (a3 x O).1
    have heq : i (‖x‖⁻¹ • x) = i x:=a1 ‖x‖⁻¹ x (inv_pos.mpr (norm_pos_iff.mpr O))
    exact ((Z _ ae (i x) ah).2.2).mpr heq.symm
   exact zae B af (ac _ ag)
  have aN : qi N (fderiv ℝ N (e u)) (e u) := (zbm hg.2.2.1 (zZ hg) 0).1
  have a5 : fderiv ℝ (fun x => ν (e x)) u w = zp r (e u) (fderiv ℝ e u w):=by
   have aa : fderiv ℝ (fun x => N (e x)) u = (fderiv ℝ N (e u)).comp (fderiv ℝ e u) :=
    (aN.comp u T).fderiv
   have aQ : fderiv ℝ (fun x => ν (e x)) u = fderiv ℝ (fun x => N (e x)) u:=an.fderiv_eq
   rw [aQ,aa,comp_apply,zcs B K hg J]
  exact ⟨J,a5⟩
 have h5 : ∀ u ∈ qc,∀ w : qa,inner ℝ w u = 0 →
   fderiv ℝ i u w = -i u * inner ℝ w (ν (e u)) / inner ℝ u (ν (e u)):=by
  intro u M w aq; have J:=(h4 u M w).1; rw [h3 u M w aq,qH,qy,qy] at J
  have hc : 0 < inner ℝ u (ν (e u)) := qaH (div_pos j o) (h1 u M).2.2.1; rw [eq_div_iff hc.ne']
  linarith
 have h6 : ∀ θ D : ℝ, zo (fderiv ℝ e (zf θ D) (zN θ D))
    (fderiv ℝ e (zf θ D) (zS D)) (ν (e (zf θ D))) =
   zn r (zf θ D):=by
  intro θ D; rcases zB θ D with ⟨aK,_,_,aj,ai,_⟩; set u:=zf θ D
  have W : u ∈ qc:=by simp [u,aK]
  set H:=fderiv ℝ e u (zN θ D); set G:=fderiv ℝ e u (zS D)
  have aD : zo H G u = i u^2:=by
   have : zo H G u =
     i u^2 * zo (zN θ D) (zS D) u:=by
    rw [show H = _ from h3 u W _ aj,show G = _ from h3 u W _ ai]
    simp only [zo,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
   rw [this,zdL θ D,qak]
  set n:=ν (e u); have hn : ‖n‖ = 1:=zD B (h1 u W).2.1; set c:=inner ℝ u n
  have hc : 0 < c:=qaH (div_pos j o) (h1 u W).2.2.1; let uT : qa:=u - c • n
  have aJ : inner ℝ uT n = 0:=by
   simp [uT,inner_sub_left,real_inner_smul_left,hn,c]
  have ax : zo H G u = zo H G uT + c * zo H G n:=by
   conv_lhs => rw [show u = uT + c • n by simp [uT]]
   simp only [zo,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  rw [zcv hn (h4 u W _).1 (h4 u W _).1 aJ,zero_add] at ax; unfold zn; rw [eq_div_iff hc.ne']
  linarith
 exact ⟨h1,h2,h3,h4,h5,h6⟩
private lemma zeV {Ω : Set qa} (am : qd Ω) (a7 : volume Ω = 1) {a4 k : ℝ} (D : 0 < a4)
  (aq : closedBall (0 : qa) a4 ⊆ Ω)
  (a9 : Ω ⊆ closedBall (0 : qa) k) :
  zw (fun u => zs Ω u^3) = 3:=by
 rcases zaE am D aq a9 with ⟨_,N,ag,a2,_,_,M,_,_⟩; set ρ:=zs Ω
 let e : qa → qa:=fun q => q 2 • zf (q 0) (q 1); let T : ℝ × ℝ → ℝ:=fun p => ρ (zf p.1 p.2)
 have A : Continuous T := M.continuousOn.comp_continuous zaF.continuous fun p h0 => by
   have:=(zB p.1 p.2).1; simp [h0] at this
 let l : Set qa:={q : qa | (q 0,q 1) ∈ zA ∧ 0 < q 2 ∧ q 2 ≤ T (q 0,q 1)}
 have r : ql l:=by
  have Z : Measurable (fun q : qa => (q 0,q 1)) := (qaZ 2 (fun _ : Fin 3 => ℝ) 0).measurable.prodMk
    (qaZ 2 (fun _ : Fin 3 => ℝ) 1).measurable
  have ah : Measurable (fun q : qa => q 2) := (qaZ 2 (fun _ : Fin 3 => ℝ) 2).measurable
  exact ((measurableSet_Ioo.prod q7).preimage Z).inter ((measurableSet_lt q8 ah).inter
    (measurableSet_le ah (A.measurable.comp Z)))
 let o : qa → qa →L[ℝ] qa:=fun q => (qf (2 : Fin 3)).smulRight (zf (q 0) (q 1)) +
   q 2 • ((qf (0 : Fin 3)).smulRight (zN (q 0) (q 1)) + (qf (1 : Fin 3)).smulRight
     (sin (q 0) • zS (q 1)))
 have w : ∀ q : qa,qi e (o q) q:=fun q => by
  have h:=((qf (2 : Fin 3)).hasFDerivAt (x:=q)).smul (zbW q)
  exact h.congr_fderiv (qaX fun v => by simp [o,add_comm])
 have I : ∀ q ∈ l,|(o q).det| = q 2^2 * sin (q 0):=by
  intro q hq; rw [zcn]
  have av : o q (zh 0) = q 2 • zN (q 0) (q 1):=by simp [o,zh]
  have au : o q (zh 1) = (q 2 * sin (q 0)) • zS (q 1):=by
   simp [o,zh,smul_smul]
  have ar : o q (zh 2) = zf (q 0) (q 1):=by simp [o,zh]
  rw [av,au,ar]
  have aj : zo (q 2 • zN (q 0) (q 1)) ((q 2 * sin (q 0)) • zS (q 1)) (zf (q 0) (q 1)) =
    q 2^2 * sin (q 0) *
     zo (zN (q 0) (q 1)) (zS (q 1)) (zf (q 0) (q 1)):=by
   simp only [zo,PiLp.smul_apply,smul_eq_mul]; ring
  rw [aj,zdL,qak, qaw (qai (qE _) (q1 hq.1.1.1 hq.1.1.2).le)]
 have H : InjOn e l:=by
  intro q₁ h1 q₂ h2 heq
  have hn : q₁ 2 = q₂ 2:=by
   have:=qa1 norm heq
   simp only [e,norm_smul,(zB _ _).1,mul_one,
    norm_of_nonneg h1.2.1.le,norm_of_nonneg h2.2.1.le] at this
   exact this
  have hu : zf (q₁ 0) (q₁ 1) = zf (q₂ 0) (q₂ 1) :=
   smul_right_injective qa h1.2.1.ne' (by dsimp only [e] at heq; rwa [← hn] at heq)
  have Z:=zdO h1.1 h2.1 hu
  ext i; fin_cases i
  · exact qa1 Prod.fst Z
  · exact qa1 Prod.snd Z
  · exact hn
 have K : zh 0 ≠ 0:=fun h => by
  have:=qa1 (fun z : qa => z 0) h; simp [zh] at this
 have G : 0 ≤ k:=(D.le.trans (N (zh 0) K).1).trans (N (zh 0) K).2
 have j : Differentiable ℝ e:=fun q => (w q).differentiableAt
 let N1 : Set qa := {q | q 0 ∈ Icc 0 0 ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 k}
 let N2 : Set qa := {q | q 0 ∈ Icc pi pi ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 k}
 let N3 : Set qa := {q | q 0 ∈ Icc 0 pi ∧ q 1 ∈ Icc 0 0 ∧ q 2 ∈ Icc 0 k}
 have a0 : volume (e '' N1 ∪ e '' N2 ∪ e '' N3) = 0 := measure_union_null (measure_union_null
    (zaN j 0 0 0 (2 * pi) 0 k le_rfl (by positivity) G (by ring))
    (zaN j pi pi 0 (2 * pi) 0 k le_rfl
     (by positivity) G (by ring)))
   (zaN j 0 pi 0 0 0 k pi_pos.le le_rfl G (by ring))
 have S : e '' l ⊆ Ω:=by
  rintro _ ⟨q,hq,rfl⟩; exact ((ag _ (by simp [(zB _ _).1]) (q 2) hq.2.1.le).1).mpr hq.2.2
 have W : Ω ⊆ e '' l ∪ (e '' N1 ∪ e '' N2 ∪ e '' N3):=by
  intro x hx
  by_cases Y : x = 0
  · right; left; left
    exact ⟨0,⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,by positivity⟩,⟨le_rfl,G⟩⟩,by simp [e,Y]⟩
  · have an : ‖‖x‖⁻¹ • x‖ = 1:=by
     rw [qat,qau,norm_norm,qF (norm_ne_zero_iff.mpr Y)]
    rcases zbE (‖x‖⁻¹ • x) an with ⟨θ,ab,φ,O,a8⟩
    have B : e (zH θ φ ‖x‖) = x:=by
     simp only [e,zI,a8,smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr Y),one_smul]
    have ac : ‖x‖ ≤ T (θ,φ):=by
     simpa [T,a8] using ((a2 x).mp hx).resolve_left Y
    have X : ‖x‖ ≤ k:=by simpa using a9 hx
    by_cases a6 : θ = 0
    · right; left; left
      exact ⟨zH θ φ ‖x‖, ⟨by simp [zI,a6],⟨O.1,O.2.le⟩,⟨qD x,X⟩⟩,B⟩
    · by_cases U : θ = pi
      · right; left; right
        exact ⟨zH θ φ ‖x‖, ⟨by simp [zI,U],⟨O.1,O.2.le⟩,⟨qD x,X⟩⟩,B⟩
      · by_cases a5 : φ = 0
        · right; right
          exact ⟨zH θ φ ‖x‖, ⟨ab,by simp [zI,a5],⟨qD x,X⟩⟩,B⟩
        · left
          exact ⟨zH θ φ ‖x‖, ⟨⟨⟨qaI ab.1 (Ne.symm a6),qaI ab.2 U⟩, ⟨qaI O.1 (Ne.symm a5),O.2⟩⟩,
            norm_pos_iff.mpr Y,ac⟩,B⟩
 have Q : volume (e '' l) = 1:=by
  apply le_antisymm
  · rw [← a7]; exact qa3 S
  · calc (1 : ENNReal) = volume Ω:=a7.symm
     _ ≤ volume (e '' l ∪ (e '' N1 ∪ e '' N2 ∪ e '' N3)) :=
       qa3 W
     _ ≤ volume (e '' l) +
        volume (e '' N1 ∪ e '' N2 ∪ e '' N3) :=
       measure_union_le _ _
     _ = volume (e '' l):=by rw [a0,qam]
 have J:=MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
  volume r (fun q _ => (w q).hasFDerivWithinAt) H
  (fun _ => (1 : ENNReal))
 simp only [MeasureTheory.setLIntegral_one,mul_one] at J
 rw [Q, q5 r (fun q hq => by rw [I q hq]), show ∫⁻ q in l,ofReal (q 2^2 * sin (q 0)) =
   ∫⁻ p in zA,∫⁻ s in Ioc 0 (T p),ofReal (s^2 * sin p.1) from
   zcw zA (measurableSet_Ioo.prod q7) A.measurable
    (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).mul
     (continuous_sin.measurable.comp (measurable_fst.comp measurable_fst))))] at J
 have a3 : ∀ p ∈ zA, ∫⁻ s in Ioc 0 (T p),ofReal (s^2 * sin p.1) =
   ofReal (((1 / 3) * T p^3) * sin p.1):=by
  intro p Z; have ap : 0 ≤ sin p.1:=(q1 Z.1.1 Z.1.2).le
  have V : 0 ≤ T p:=D.le.trans (N _ fun h0 => by
   have:=(zB p.1 p.2).1; simp [h0] at this).1
  have ak : IntegrableOn
    (fun s : ℝ => s^2 * sin p.1) (Ioc 0 (T p)) :=
   ((continuous_pow 2).mul qx).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← qa4 ak (qaa fun s => qai (qE s) ap), ← qaP V,qaN, integral_pow]
  congr 1; ring
 rw [q5 (s:=zA) (measurableSet_Ioo.prod q7) a3] at J
 have P : qr (fun u => (1 / 3) * ρ u^3) (qc) :=
  continuousOn_const.mul ((M.continuousOn.mono fun u hu h0 => by simp [h0] at hu).pow 3)
 have ai : ∀ᵐ p ∂(volume.restrict zA),
   0 ≤ ((1 / 3 : ℝ) * T p^3) * sin p.1:=by
  refine q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) ?_
  intro p Z
  have V : 0 ≤ T p:=D.le.trans (N _ fun h0 => by
   have:=(zB p.1 p.2).1; simp [h0] at this).1
  exact qai (qai (by norm_num) (pow_nonneg V 3)) (q1 Z.1.1 Z.1.2).le
 rw [← qa4 (z8 P) ai] at J
 have ad : zw (fun u => (1 / 3) * ρ u^3) = 1:=by
  have:=qa1 ENNReal.toReal J.symm
  rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (q6 ai)] at this
 rw [zbX] at ad; linarith
private lemma zeW {o : Set qa} (S : qd o) {aF ay : ℝ} (T : 0 < aF) (U : 0 < ay)
  (aT : closedBall (0 : qa) aF ⊆ o)
  (aG : o ⊆ closedBall (0 : qa) ay) :
  zw (zn o) =
   zw (fun u => meanCurvature o (zj o u) * zs o u^3):=by
 rcases zaE S T aT aG with ⟨_,_,_,_,_,_,a6,J,I⟩; rcases zaV S T U aT aG with ⟨h1,_,_,h4,_,h6⟩
 set ρ:=zs o; set Φ:=zj o; set ν:=zg o; let A : ℝ × ℝ → qa:=fun p => Φ (zf p.1 p.2)
 let N : ℝ × ℝ → qa:=fun p => ν (Φ (zf p.1 p.2))
 have r : ∀ p : ℝ × ℝ,zf p.1 p.2 ≠ 0:=fun p h0 => by
  have:=(zB p.1 p.2).1; simp [h0] at this
 have j : ContDiff ℝ qb A:=J.comp_contDiff zaF r; have H : ContDiff ℝ qb N:=I.comp_contDiff zaF r
 let Aθ : ℝ × ℝ → qa:=fun p => fderiv ℝ A p (1,0); let Aφ : ℝ × ℝ → qa:=fun p => fderiv ℝ A p (0,1)
 let Nθ : ℝ × ℝ → qa:=fun p => fderiv ℝ N p (1,0); let Nφ : ℝ × ℝ → qa:=fun p => fderiv ℝ N p (0,1)
 have ar : ContDiff ℝ qb Aθ:=(z6 j).clm_apply qT; have ap : ContDiff ℝ qb Aφ:=(z6 j).clm_apply qT
 have G : ∀ p : ℝ × ℝ,Aθ p = fderiv ℝ Φ (zf p.1 p.2) (zN p.1 p.2):=by
  intro p
  have a2 : qj (fun t => A (t,p.2)) (Aθ p) p.1 :=
   (zY j).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 ((qV p.1).prodMk (qZ p.1 p.2))
  have af:=(zM (J.contDiffAt (isOpen_ne.mem_nhds (r p)))).hasFDerivAt
  have aY:=af.comp_hasDerivAt p.1 (zcx p.1 p.2)
  have a1 : qj (fun t => A (t,p.2))
    (fderiv ℝ Φ (zf p.1 p.2) (zN p.1 p.2)) p.1:=aY
  exact a2.unique a1
 have B : ∀ p : ℝ × ℝ,
   Aφ p = sin p.1 • fderiv ℝ Φ (zf p.1 p.2) (zS p.2):=by
  intro p
  have a2 : qj (fun t => A (p.1,t)) (Aφ p) p.2 :=
   (zY j).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 ((qZ p.2 p.1).prodMk (qV p.2))
  have af:=(zM (J.contDiffAt (isOpen_ne.mem_nhds (r p)))).hasFDerivAt
  have a1:=af.comp_hasDerivAt p.2 (zcy p.1 p.2); simpa [map_smul] using a2.unique a1
 have al : ∀ p : ℝ × ℝ,Nθ p = zp o (A p) (Aθ p):=by
  intro p
  have a2 : qj (fun t => N (t,p.2)) (Nθ p) p.1 :=
   (zY H).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 ((qV p.1).prodMk (qZ p.1 p.2))
  have ae:=(zM (I.contDiffAt (isOpen_ne.mem_nhds (r p)))).hasFDerivAt
  have a1:=ae.comp_hasDerivAt p.1 (zcx p.1 p.2)
  rw [a2.unique a1,G p,(h4 _ (by simp [(zB p.1 p.2).1]) _).2]
 have ak : ∀ p : ℝ × ℝ,Nφ p = zp o (A p) (Aφ p):=by
  intro p
  have a2 : qj (fun t => N (p.1,t)) (Nφ p) p.2 :=
   (zY H).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 ((qZ p.2 p.1).prodMk (qV p.2))
  have ae:=(zM (I.contDiffAt (isOpen_ne.mem_nhds (r p)))).hasFDerivAt
  have a1:=ae.comp_hasDerivAt p.2 (zcy p.1 p.2)
  rw [a2.unique a1,B p,qas,qas, (h4 _ (by simp [(zB p.1 p.2).1]) _).2]
 have V : ∀ {w l k : ℝ × ℝ → qa}, ContDiff ℝ qb w → ContDiff ℝ qb l → ContDiff ℝ qb k →
   ContDiff ℝ qb (fun p => zo (w p) (l p) (k p)):=by
  intro w l k c1 c2 c3
  have ci : ∀ {f : ℝ × ℝ → qa},ContDiff ℝ qb f → ∀ i : Fin 3,
    ContDiff ℝ qb (fun p => f p i):=fun cf i =>
   (qf i).contDiff.comp cf
  unfold zo
  exact (((ci c1 0).mul (((ci c2 1).mul (ci c3 2)).sub ((ci c2 2).mul (ci c3 1)))).sub
   ((ci c1 1).mul (((ci c2 0).mul (ci c3 2)).sub ((ci c2 2).mul (ci c3 0))))).add
   ((ci c1 2).mul (((ci c2 0).mul (ci c3 1)).sub ((ci c2 1).mul (ci c3 0))))
 have O : ∀ {w l k : ℝ → qa} {ax aw av : qa} {t : ℝ}, qj w ax t → qj l aw t → qj k av t →
   qj (fun s => zo (w s) (l s) (k s)) (zo ax (l t) (k t) + zo (w t) aw (k t) +
     zo (w t) (l t) av) t:=by
  intro w l k ax aw av t aQ aa a9
  have hi : ∀ {f : ℝ → qa} {d : qa},qj f d t → ∀ i : Fin 3,
    qj (fun s => f s i) (d i) t:=fun {f d} hd i =>
    (((qf i).hasFDerivAt (x:=f t)).comp_hasDerivAt t hd : qj (fun s => f s i) (d i) t)
  unfold zo
  have h : qj (fun s => w s 0 * (l s 1 * k s 2 - l s 2 * k s 1) -
    w s 1 * (l s 0 * k s 2 - l s 2 * k s 0) +
    w s 2 * (l s 0 * k s 1 - l s 1 * k s 0)) _ t :=
   (((hi aQ 0).mul (((hi aa 1).mul (hi a9 2)).sub ((hi aa 2).mul (hi a9 1)))).sub
    ((hi aQ 1).mul (((hi aa 0).mul (hi a9 2)).sub ((hi aa 2).mul (hi a9 0))))).add
    ((hi aQ 2).mul (((hi aa 0).mul (hi a9 1)).sub ((hi aa 1).mul (hi a9 0))))
  refine h.congr_deriv ?_; simp only [Pi.mul_apply,Pi.sub_apply]; ring
 let P : ℝ × ℝ → ℝ:=fun p => zo (A p) (N p) (Aφ p)
 let Q : ℝ × ℝ → ℝ:=fun p => zo (A p) (N p) (Aθ p); have aj : ContDiff ℝ qb P:=V j H ap
 have ai : ContDiff ℝ qb Q:=V j H ar; let dP : ℝ × ℝ → ℝ:=fun p => fderiv ℝ P p (1,0)
 let dQ : ℝ × ℝ → ℝ:=fun p => fderiv ℝ Q p (0,1)
 have Z : ∀ θ e : ℝ,qj (fun t => P (t,e)) (dP (θ,e)) θ:=fun θ e =>
  (zY aj).differentiableAt.hasFDerivAt.comp_hasDerivAt θ ((qV θ).prodMk (qZ θ e))
 have X : ∀ θ e : ℝ,qj (fun t => Q (θ,t)) (dQ (θ,e)) e:=fun θ e =>
  (zY ai).differentiableAt.hasFDerivAt.comp_hasDerivAt e ((qZ e θ).prodMk (qV e))
 have aK : ∀ p : ℝ × ℝ, dP p - dQ p = 2 * (meanCurvature o (Φ (zf p.1 p.2)) * ρ (zf p.1 p.2)^3 -
     zn o (zf p.1 p.2)) * sin p.1:=by
  rintro ⟨θ,e⟩; let p : ℝ × ℝ:=(θ,e)
  have aP : qj (fun t => A (t,e)) (Aθ p) θ := (zY j).differentiableAt.hasFDerivAt.comp_hasDerivAt θ
    ((qV θ).prodMk (qZ θ e))
  have aO : qj (fun t => A (θ,t)) (Aφ p) e := (zY j).differentiableAt.hasFDerivAt.comp_hasDerivAt e
    ((qZ e θ).prodMk (qV e))
  have aN : qj (fun t => N (t,e)) (Nθ p) θ := (zY H).differentiableAt.hasFDerivAt.comp_hasDerivAt θ
    ((qV θ).prodMk (qZ θ e))
  have aM : qj (fun t => N (θ,t)) (Nφ p) e := (zY H).differentiableAt.hasFDerivAt.comp_hasDerivAt e
    ((qZ e θ).prodMk (qV e))
  have ao : qj (fun t => Aφ (t,e))
    (fderiv ℝ (fderiv ℝ A) p (1,0) (0,1)) θ:=by
   have aJ:=(zY (z6 j)).differentiableAt.hasFDerivAt (x:=p)
   have hc:=aJ.comp_hasDerivAt θ ((qV θ).prodMk (qZ θ e))
   simpa [Aφ] using hc.clm_apply (qZ θ ((0 : ℝ),(1 : ℝ)))
  have aq : qj (fun t => Aθ (θ,t))
    (fderiv ℝ (fderiv ℝ A) p (0,1) (1,0)) e:=by
   have aJ:=(zY (z6 j)).differentiableAt.hasFDerivAt (x:=p)
   have hc:=aJ.comp_hasDerivAt e ((qZ e θ).prodMk (qV e))
   simpa [Aθ] using hc.clm_apply (qZ e ((1 : ℝ),(0 : ℝ)))
  have aR : fderiv ℝ (fderiv ℝ A) p (1,0) (0,1) =
    fderiv ℝ (fderiv ℝ A) p (0,1) (1,0) :=
   (j.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq (1,0) (0,1)
  change dP p - dQ p = _; rw [(Z θ e).unique (O aP aN ao), (X θ e).unique (O aO aM aq),aR]
  set u:=zf θ e
  have ab : u ∈ qc:=by simp [u,(zB θ e).1]
  have a8 : A p ∈ frontier o:=(h1 u ab).2.1
  have M : inner ℝ (Aθ p) (ν (A p)) = 0:=by rw [G p]; exact (h4 u ab _).1
  have K : inner ℝ (Aφ p) (ν (A p)) = 0:=by
   rw [B p,qy,(h4 u ab _).1,qal]
  have aL : zo (Aθ p) (Aφ p) (ν (A p)) = zn o u * sin θ:=by
   rw [G p,B p]
   have : zo (fderiv ℝ Φ u (zN θ e)) (sin θ • fderiv ℝ Φ u (zS e)) (ν (A p)) =
     sin θ * zo (fderiv ℝ Φ u (zN θ e))
      (fderiv ℝ Φ u (zS e)) (ν (A p)):=by
    simp only [zo,PiLp.smul_apply,smul_eq_mul]; ring
   rw [this,h6 θ e,mul_comm]
  have az : zo (Aθ p) (N p) (Aφ p) - zo (Aφ p) (N p) (Aθ p) =
    -2 * zo (Aθ p) (Aφ p) (ν (A p)):=by
   change zo (Aθ p) (ν (A p)) (Aφ p) - zo (Aφ p) (ν (A p)) (Aθ p) = _; simp only [zo]; ring
  set h:=inner ℝ (A p) (ν (A p)); let AT : qa:=A p - h • ν (A p)
  have aX : inner ℝ AT (ν (A p)) = 0:=by
   have b3 : ‖ν (A p)‖ = 1:=zD S a8; simp [AT,h,inner_sub_left,real_inner_smul_left,b3]
  have a4 : zo (A p) (Nθ p) (Aφ p) - zo (A p) (Nφ p) (Aθ p) =
    h * (zo (zp o (A p) (Aθ p)) (Aφ p) (ν (A p)) +
     zo (Aθ p) (zp o (A p) (Aφ p)) (ν (A p))):=by
   rw [al p,ak p]; have b2:=zcv (zD S a8) aX (zaD S a8 (Aθ p)) K
   have b1:=zcv (zD S a8) aX (zaD S a8 (Aφ p)) M
   have aS : zo (AT + h • ν (A p)) (zp o (A p) (Aθ p)) (Aφ p) -
     zo (AT + h • ν (A p)) (zp o (A p) (Aφ p)) (Aθ p) =
     zo AT (zp o (A p) (Aθ p)) (Aφ p) -
     zo AT (zp o (A p) (Aφ p)) (Aθ p) +
     h * (zo (zp o (A p) (Aθ p)) (Aφ p) (ν (A p)) +
      zo (Aθ p) (zp o (A p) (Aφ p)) (ν (A p))):=by
    simp only [zo,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
   have au : A p = AT + h • ν (A p):=by simp [AT]
   calc
    zo (A p) (zp o (A p) (Aθ p)) (Aφ p) -
      zo (A p) (zp o (A p) (Aφ p)) (Aθ p)
     = zo (AT + h • ν (A p)) (zp o (A p) (Aθ p)) (Aφ p) -
      zo (AT + h • ν (A p)) (zp o (A p) (Aφ p)) (Aθ p):=by
       conv_lhs => arg 1; arg 1; rw [au]
       conv_lhs => arg 2; arg 1; rw [au]
    _ = _:=by rw [aS,b2,b1]; ring
  rw [zeT S a8 M K] at a4
  have b4 : h * zn o u = ρ u^3:=by
   have hc : 0 < inner ℝ u (ν (A p)) := qaH (div_pos T U) (h1 u ab).2.2.1
   have aI : h = ρ u * inner ℝ u (ν (A p)):=by
    change inner ℝ (A p) (ν (A p)) = _; have b6 : A p = ρ u • u:=(h1 u ab).1
    calc
     inner ℝ (A p) (ν (A p)) = inner ℝ (ρ u • u) (ν (A p)):=by rw [b6]
     _ = ρ u * inner ℝ u (ν (A p)):=qy _ _ _
   rw [aI]; unfold zn; change (ρ u * inner ℝ u (ν (A p))) * (ρ u^2 / inner ℝ u (ν (A p))) = ρ u^3
   field_simp [hc.ne']
  have aV : zo (Aθ p) (N p) (Aφ p) + zo (A p) (Nθ p) (Aφ p) +
     zo (A p) (N p) (fderiv ℝ (fderiv ℝ A) p (0,1) (1,0)) -
    (zo (Aφ p) (N p) (Aθ p) + zo (A p) (Nφ p) (Aθ p) +
     zo (A p) (N p) (fderiv ℝ (fderiv ℝ A) p (0,1) (1,0))) =
    (zo (Aθ p) (N p) (Aφ p) - zo (Aφ p) (N p) (Aθ p)) +
    (zo (A p) (Nθ p) (Aφ p) - zo (A p) (Nφ p) (Aθ p)):=by ring
  rw [aV,az,a4,aL]
  calc
   -2 * (zn o u * sin θ) +
     h * (2 * meanCurvature o (A p) * (zn o u * sin θ))
    = 2 * (meanCurvature o (A p) * (h * zn o u) - zn o u) * sin θ:=by ring
   _ = 2 * (meanCurvature o (Φ u) * ρ u^3 - zn o u) * sin θ:=by rw [b4]
 have ah : Continuous dP:=((z6 aj).clm_apply qT).continuous
 have ag : Continuous dQ:=((z6 ai).clm_apply qT).continuous
 have Y : IntegrableOn dP zA :=
  (ah.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (prod_mono qaD qaD)
 have W : IntegrableOn dQ zA :=
  (ag.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (prod_mono qaD qaD)
 have ad : ∫ p in zA,dP p = 0:=by
  unfold zA
  have aD : IntegrableOn (fun q : ℝ × ℝ => dP q.swap) (Ioo 0 (2 * pi) ×ˢ Ioo 0 pi)
    (volume.prod volume):=Y.swap
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
   ← setIntegral_prod_swap,setIntegral_prod _ aD]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun e _ => ?_
  dsimp only [Prod.swap_prod_mk]
  rw [← q4, ← qaP pi_pos.le, qaR (fun θ _ => Z θ e)
    ((ah.comp (continuous_id.prodMk qx)).intervalIntegrable 0 pi)]
  have b5 : P (0,e) = 0:=by simp [P,B (0,e),sin_zero,zo]
  have aW : P (pi,e) = 0:=by simp [P,B (pi,e),sin_pi,zo]
  rw [aW,b5,sub_self]
 have ac : ∫ p in zA,dQ p = 0:=by
  unfold zA
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, setIntegral_prod _ W]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
  rw [← q4, ← qaP (by positivity : (0 : ℝ) ≤ 2 * pi),
   qaR (fun e _ => X θ e) ((ag.comp (continuous_const.prodMk qS)).intervalIntegrable 0 (2 * pi))]
  have aB : zf θ (2 * pi) = zf θ 0:=by
   simp [zf,cos_two_pi,sin_two_pi]
  have aC : zN θ (2 * pi) = zN θ 0:=by
   simp [zN,cos_two_pi,sin_two_pi]
  have aE : Q (θ,2 * pi) = Q (θ,0):=by
   simp only [Q,G,A,N,aB,aC]
  rw [aE,sub_self]
 have a5 : ∫ p in zA,(dP p - dQ p) = 0:=by
  rw [integral_sub Y W,ad,ac,sub_self]
 simp_rw [aK] at a5
 have D : qc ⊆ {x | x ≠ 0}:=fun u hu h0 => by simp [h0] at hu
 have am : qr (zn o) (qc):=fun u hu =>
  ((((a6.contDiffAt (isOpen_ne.mem_nhds (D hu))).continuousAt.pow 2).div
   (continuousAt_id.inner (I.contDiffAt (isOpen_ne.mem_nhds (D hu))).continuousAt)
   (qaH (div_pos T U) (h1 u hu).2.2.1).ne')).continuousWithinAt
 have an : qr (fun u => meanCurvature o (Φ u) * ρ u^3)
   (qc) :=
  ((z7 S).1.comp (J.continuousOn.mono D)
   fun u hu => (h1 u hu).2.1).mul ((a6.continuousOn.mono D).pow 3)
 have aA : (fun p : ℝ × ℝ => 2 * (meanCurvature o (Φ (zf p.1 p.2)) * ρ (zf p.1 p.2)^3 -
    zn o (zf p.1 p.2)) * sin p.1) =
   fun p : ℝ × ℝ => 2 * (meanCurvature o (Φ (zf p.1 p.2)) * ρ (zf p.1 p.2)^3 * sin p.1 -
     zn o (zf p.1 p.2) * sin p.1):=by ext p; ring
 rw [aA,qaf, integral_sub (z8 an) (z8 am)] at a5; unfold zw; linarith
private lemma zdP {k : Set qa} (H : qd k) {D r : ℝ} (o : 0 < D) (B : 0 < r)
  (M : closedBall (0 : qa) D ⊆ k)
  (G : k ⊆ closedBall (0 : qa) r) {σ : ℝ} (T : |σ| = 1) :
  let Q : qa → qa:=fun q => zj k (zf (q 0) (q 1)) + (σ * q 2) • zg k (zj k (zf (q 0) (q 1)))
  Differentiable ℝ Q ∧
  ∀ q : qa,(q 0,q 1) ∈ zA → |(fderiv ℝ Q q).det| = |1 + σ * q 2 * zv k (zj k (zf (q 0) (q 1)))| *
    |1 + σ * q 2 * zk k (zj k (zf (q 0) (q 1)))| *
    zn k (zf (q 0) (q 1)) * sin (q 0):=by
 rcases zaE H o M G with ⟨_,_,_,_,_,_,_,A,w⟩; rcases zaV H o B M G with ⟨h1,_,_,S,_,h6⟩; set e:=zj k
 set ν:=zg k; let Q : qa → qa:=fun q => e (zf (q 0) (q 1)) + (σ * q 2) • ν (e (zf (q 0) (q 1)))
 let S0 : qa → qa →L[ℝ] qa:=fun q => (proj (0 : Fin 3)).smulRight (zN (q 0) (q 1)) +
   (proj (1 : Fin 3)).smulRight (sin (q 0) • zS (q 1))
 have N : ∀ q : qa,
   let u:=zf (q 0) (q 1)
   qi Q ((fderiv ℝ e u).comp (S0 q) + ((σ • proj (2 : Fin 3)).smulRight (ν (e u)) +
     (σ * q 2) • ((fderiv ℝ (fun x => ν (e x)) u).comp (S0 q)))) q:=by
  intro q; set u:=zf (q 0) (q 1)
  have K : u ≠ 0:=fun h0 => by
   have a0 : ‖u‖ = 1:=(zB (q 0) (q 1)).1; simp [h0] at a0
  have P:=(zM (A.contDiffAt (isOpen_ne.mem_nhds K))).hasFDerivAt
  have O:=(zM (w.contDiffAt (isOpen_ne.mem_nhds K))).hasFDerivAt
  have U : qi (fun x : qa => σ * x 2) (σ • qf (2 : Fin 3)) q :=
   ((qf (2 : Fin 3)).hasFDerivAt (x:=q)).const_mul σ
  have a1:=P.comp q (zbW q); have Z:=U.smul (O.comp q (zbW q))
  refine (a1.add Z).congr_fderiv (qaX fun v => ?_)
  change fderiv ℝ e u (S0 q v) + ((σ * q 2) • fderiv ℝ (fun x => ν (e x)) u (S0 q v) +
    (σ * v 2) • ν (e u)) =
   fderiv ℝ e u (S0 q v) + ((σ * v 2) • ν (e u) +
     (σ * q 2) • fderiv ℝ (fun x => ν (e x)) u (S0 q v))
  abel
 refine ⟨fun q => (N q).differentiableAt,fun q hq => ?_⟩
 set u:=zf (q 0) (q 1)
 have l : u ∈ qc:=by simp [u,(zB (q 0) (q 1)).1]
 have V : e u ∈ frontier k:=(h1 u l).2.1
 set L:=(fderiv ℝ e u).comp (S0 q) + ((σ • proj (2 : Fin 3)).smulRight (ν (e u)) +
   (σ * q 2) • ((fderiv ℝ (fun x => ν (e x)) u).comp (S0 q)))
 rw [(N q).fderiv,zcn]; set j:=fderiv ℝ e u (zN (q 0) (q 1)); set i:=fderiv ℝ e u (zS (q 1))
 have Y : L (zh 0) = j + (σ * q 2) • zp k (e u) j:=by
  simp [L,S0,zh,j,(S u l _).2]
 have X : L (zh 1) = sin (q 0) • (i + (σ * q 2) • zp k (e u) i):=by
  simp [L,S0,zh,i,map_smul,(S u l _).2,smul_add, smul_comm (σ * q 2) (sin (q 0))]
 have W : L (zh 2) = σ • ν (e u):=by simp [L,S0,zh]
 rw [Y,X,W]
 have I : zo (j + (σ * q 2) • zp k (e u) j)
   (sin (q 0) • (i + (σ * q 2) • zp k (e u) i)) (σ • ν (e u)) =
   σ * sin (q 0) * zo (j + (σ * q 2) • zp k (e u) j)
    (i + (σ * q 2) • zp k (e u) i) (ν (e u)):=by
  simp only [zo,PiLp.smul_apply,smul_eq_mul]; ring
 rw [I,zeU H V (S u l _).1 (S u l _).1 (σ * q 2), h6 (q 0) (q 1)]
 have J : 0 ≤ sin (q 0):=(q1 hq.1.1 hq.1.2).le; have hJ : 0 ≤ zn k u:=(h1 u l).2.2.2.2.le
 rw [qay,qay,qay,qay,T,one_mul,qaw J,qaw hJ]; ring
private lemma zeX {o : Set qa} (I : qd o) {K e : ℝ} (H : 0 < K) (a2 : 0 < e)
  (ah : closedBall (0 : qa) K ⊆ o)
  (Z : o ⊆ closedBall (0 : qa) e) :
  zw (fun u => zP o (zj o u) * zn o u) = 4 * pi:=by
 rcases zaE I H ah Z with ⟨_,ar,bb,_,_,_,aC,T,aD⟩; rcases zaV I H a2 ah Z with ⟨W,_,_,_,_,_⟩
 set ρ:=zs o; set l:=zj o; set ν:=zg o
 let O : qa → qa:=fun q => l (zf (q 0) (q 1)) + ((1 : ℝ) * q 2) • ν (l (zf (q 0) (q 1)))
 rcases zdP I H a2 ah Z (show |(1 : ℝ)| = 1 by norm_num) with
  ⟨hΨ_diff,hΨ_det⟩
 have B : qc ⊆ {x | x ≠ 0}:=fun u hu h0 => by simp [h0] at hu
 have a5 : qr (zn o) (qc):=fun u hu =>
  ((((aC.contDiffAt (isOpen_ne.mem_nhds (B hu))).continuousAt.pow 2).div
   (continuousAt_id.inner (aD.contDiffAt (isOpen_ne.mem_nhds (B hu))).continuousAt)
   (qaH (div_pos H a2) (W u hu).2.2.1).ne')).continuousWithinAt
 have aw : qr (fun u => meanCurvature o (l u) * zn o u)
   (qc) :=
  ((z7 I).1.comp (T.continuousOn.mono B) fun u hu => (W u hu).2.1).mul a5
 have av : qr (fun u => zP o (l u) * zn o u)
   (qc) :=
  ((z7 I).2.1.comp (T.continuousOn.mono B) fun u hu => (W u hu).2.1).mul a5
 set A:=zw (zn o); set M:=zw (fun u => meanCurvature o (l u) * zn o u)
 set G:=zw (fun u => zP o (l u) * zn o u)
 have X : ∀ t : ℝ,2 * e < t → (4 / 3) * pi * (t - e)^3 - (4 / 3) * pi * (e + 1)^3 ≤
    A * t + M * t^2 + (G / 3) * t^3 ∧
   A * t + M * t^2 + (G / 3) * t^3 ≤ (4 / 3) * pi * (t + e)^3:=by
  intro t ht
  have Q : 0 < t:=by linarith
  let E : Set qa:={q : qa | (q 0,q 1) ∈ zA ∧ 0 < q 2 ∧ q 2 ≤ t}
  have a6 : ql E:=by
   have hp : Measurable (fun q : qa => (q 0,q 1)) :=
    (qaZ 2 (fun _ : Fin 3 => ℝ) 0).measurable.prodMk (qaZ 2 (fun _ : Fin 3 => ℝ) 1).measurable
   have bc : Measurable (fun q : qa => q 2) := (qaZ 2 (fun _ : Fin 3 => ℝ) 2).measurable
   exact ((measurableSet_Ioo.prod q7).preimage hp).inter
    ((measurableSet_lt q8 bc).inter (measurableSet_le bc q8))
  have be : InjOn O E:=by
   intro q₁ ao q₂ an heq; set k:=zf (q₁ 0) (q₁ 1); set j:=zf (q₂ 0) (q₂ 1)
   have U : k ∈ qc:=by simp [k,(zB _ _).1]
   have P : j ∈ qc:=by simp [j,(zB _ _).1]
   have ap : l k ∈ frontier o:=(W k U).2.1; have aa : l j ∈ frontier o:=(W j P).2.1
   have aV : l k - l j = q₂ 2 • ν (l j) - q₁ 2 • ν (l k):=by
    simp only [O,one_mul] at heq
    calc
     l k - l j = (l j + q₂ 2 • ν (l j)) - q₁ 2 • ν (l k) - l j:=by
       rw [← heq]; abel
     _ = q₂ 2 • ν (l j) - q₁ 2 • ν (l k):=by abel
   have bT : ‖l k - l j‖^2 ≤ 0:=by
    rw [← qt]
    have hi : inner ℝ (l k - l j) (l k - l j) = q₂ 2 * inner ℝ (l k - l j) (ν (l j)) +
       q₁ 2 * inner ℝ (l j - l k) (ν (l k)):=by
     conv_lhs => rw [show inner ℝ (l k - l j) (l k - l j) =
      inner ℝ (l k - l j) (q₂ 2 • ν (l j) - q₁ 2 • ν (l k)) by rw [← aV]]
     rw [qK,qz,qz, show inner ℝ (l k - l j) (ν (l k)) = -inner ℝ (l j - l k) (ν (l k)) by
       rw [← inner_neg_left]; congr 1; abel]
     ring
    rw [hi]; have bV:=zaC I aa (I.1.isClosed.closure_eq ▸ ap.1)
    have bU:=zaC I ap (I.1.isClosed.closure_eq ▸ aa.1); nlinarith [ao.2.1,an.2.1]
   have a0 : l k = l j := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [qD (l k - l j)]))
   have b9 : q₁ 2 = q₂ 2:=by
    dsimp only [O] at heq; rw [one_mul,one_mul,a0,add_right_inj] at heq
    have hi:=qa1 (fun z => inner ℝ z (ν (l j))) heq; have bz : ‖ν (l j)‖ = 1:=zD I aa
    change inner ℝ (q₁ 2 • ν (l j)) (ν (l j)) = inner ℝ (q₂ 2 • ν (l j)) (ν (l j)) at hi
    rwa [qy,qy,qt,bz,one_pow,qak,qak] at hi
   have aM : ρ k = ρ j:=by
    have:=qa1 norm a0
    rw [(W k U).1,(W j P).1,qat,qat,
     (show ‖k‖ = 1 by simpa using U),(show ‖j‖ = 1 by simpa using P),
     qak,qak,
     qC (H.le.trans (ar k (B U)).1),
     qC (H.le.trans (ar j (B P)).1)] at this
    exact this
   have b5 : k = j:=by
    rw [(W k U).1,(W j P).1,aM] at a0; exact smul_right_injective qa (qaH H (ar j (B P)).1).ne' a0
   have aI:=zdO ao.1 an.1 b5
   ext i; fin_cases i
   · exact qa1 Prod.fst aI
   · exact qa1 Prod.snd aI
   · exact b9
  have aJ:=MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
   volume a6 (fun q _ => (hΨ_diff q).hasFDerivAt.hasFDerivWithinAt) be
   (fun _ => (1 : ENNReal))
  simp only [MeasureTheory.setLIntegral_one,mul_one] at aJ
  let detF : (ℝ × ℝ) × ℝ → ℝ:=fun r =>
   let u:=zf r.1.1 r.1.2
   (1 + 2 * meanCurvature o (l u) * r.2 + zP o (l u) * r.2^2) * zn o u * sin r.1.1
  have aq : ∀ q ∈ E,|(fderiv ℝ O q).det| = detF ((q 0,q 1),q 2):=by
   intro q hq; rw [hΨ_det q hq.1]; set u:=zf (q 0) (q 1)
   have N : u ∈ qc:=by simp [u,(zB _ _).1]
   have J:=zX I (W u N).2.1; have c0 : 0 ≤ zv o (l u):=J.1
   have bZ : 0 ≤ zk o (l u):=J.1.trans (J.2.1.trans J.2.2.1); simp only [one_mul]
   rw [qaw (by nlinarith [hq.2.1]),qaw (by nlinarith [hq.2.1])]
   have aQ : (1 + q 2 * zv o (l u)) * (1 + q 2 * zk o (l u)) =
     1 + 2 * meanCurvature o (l u) * q 2 + zP o (l u) * q 2^2:=by
    rw [← J.2.2.2.2.2.2.1,← J.2.2.2.2.2.2.2.1]; ring
   rw [aQ]
  have a3 : Measurable (fun r => ofReal (detF r)):=by
   refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
   have bI : Continuous (fun p : ℝ × ℝ => zn o (zf p.1 p.2)) :=
    a5.comp_continuous zaF.continuous fun p => by
     simp [(zB p.1 p.2).1]
   have bG : Continuous (fun p : ℝ × ℝ => meanCurvature o (l (zf p.1 p.2))) :=
    ((z7 I).1.comp (T.continuousOn.mono B) fun u hu => (W u hu).2.1).comp_continuous zaF.continuous
     fun p => by simp [(zB p.1 p.2).1]
   have bF : Continuous (fun p : ℝ × ℝ => zP o (l (zf p.1 p.2))) :=
    ((z7 I).2.1.comp (T.continuousOn.mono B)
     fun u hu => (W u hu).2.1).comp_continuous zaF.continuous
     fun p => by simp [(zB p.1 p.2).1]
   exact (((continuous_const.add ((continuous_const.mul (bG.comp qP)).mul
    qQ)).add ((bF.comp qP).mul (continuous_snd.pow 2))).mul
    (bI.comp qP)).mul (continuous_sin.comp (continuous_fst.comp qP))
  have aG : volume (O '' E) =
    ofReal (A * t + M * t^2 + (G / 3) * t^3):=by
   rw [aJ,q5 a6 fun q hq => by rw [aq q hq],
    zcw zA (measurableSet_Ioo.prod q7) q8 a3]
   have aB : ∀ p ∈ zA, ∫⁻ s in Ioc 0 t,ofReal (detF (p,s)) = ofReal ((t * zn o (zf p.1 p.2) +
      t^2 * (meanCurvature o (l (zf p.1 p.2)) * zn o (zf p.1 p.2)) +
      (t^3 / 3) * (zP o (l (zf p.1 p.2)) *
       zn o (zf p.1 p.2))) * sin p.1):=by
    intro p hp; set u:=zf p.1 p.2
    have N : u ∈ qc:=by simp [u,(zB _ _).1]
    have J:=zX I (W u N).2.1; have bC : 0 ≤ meanCurvature o (l u):=J.1.trans J.2.1
    have bB : 0 ≤ zP o (l u):=J.2.2.2.2.1; have bk : 0 ≤ zn o u:=(W u N).2.2.2.2.le
    have aP : 0 ≤ sin p.1:=(q1 hp.1.1 hp.1.2).le
    let F1 : ℝ → ℝ:=fun s => (s + meanCurvature o (l u) * s^2 + zP o (l u) * (s^3 / 3)) *
      (zn o u * sin p.1)
    have bD : ∀ s : ℝ,qj F1 (detF (p,s)) s:=fun s => by
     have ha:=((qV s).add ((qW 2 s).const_mul (meanCurvature o (l u)))).add
      (((qW 3 s).div_const 3).const_mul (zP o (l u)))
     refine (ha.mul_const (zn o u * sin p.1)).congr_deriv ?_
     dsimp only [detF,u]; norm_num; ring
    have a4 : Continuous (fun s : ℝ => detF (p,s)):=by
     dsimp only [detF]; fun_prop
    have aA : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),0 ≤ detF (p,s):=by
     rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
     exact qaa fun s hs => by
      have : 0 ≤ s:=hs.1.le; exact qai (qai (by positivity) bk) aP
    rw [← qa4 (a4.integrableOn_Icc.mono_set Ioc_subset_Icc_self) aA, ← qaP Q.le,
     qaR (fun s _ => bD s) (a4.intervalIntegrable 0 t)]
    congr 1; simp only [F1]; ring
   rw [q5 (s:=zA) (measurableSet_Ioo.prod q7) aB]
   let sumF : qa → ℝ:=fun u => t * zn o u + t^2 * (meanCurvature o (l u) * zn o u) +
     (t^3 / 3) * (zP o (l u) * zn o u)
   have ay : qr sumF (qc) := ((continuousOn_const.mul a5).add (continuousOn_const.mul aw)).add
     (continuousOn_const.mul av)
   have al : ∀ᵐ p ∂(volume.restrict zA),
     0 ≤ sumF (zf p.1 p.2) * sin p.1:=by
    refine q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) ?_
    intro p hp; set u:=zf p.1 p.2
    have N : u ∈ qc:=by simp [u,(zB _ _).1]
    have J:=zX I (W u N).2.1; have bC : 0 ≤ meanCurvature o (l u):=J.1.trans J.2.1
    have bB : 0 ≤ zP o (l u):=J.2.2.2.2.1; have bk : 0 ≤ zn o u:=(W u N).2.2.2.2.le
    have aP : 0 ≤ sin p.1:=(q1 hp.1.1 hp.1.2).le; exact qai (by dsimp [sumF]; positivity) aP
   rw [← qa4 (z8 ay) al]
   congr 1
   have bm:=(z8 a5).const_mul t; have bl:=(z8 aw).const_mul (t^2)
   have bE:=(z8 av).const_mul (t^3 / 3)
   have bg : (fun p : ℝ × ℝ => sumF (zf p.1 p.2) * sin p.1) = fun p : ℝ × ℝ =>
      t * (zn o (zf p.1 p.2) * sin p.1) +
      t^2 * (meanCurvature o (l (zf p.1 p.2)) * zn o (zf p.1 p.2) * sin p.1) +
      (t^3 / 3) * (zP o (l (zf p.1 p.2)) *
       zn o (zf p.1 p.2) * sin p.1):=by ext p; simp only [sumF]; ring
   have aL:=integral_add bm bl; have au:=integral_add (bm.add bl) bE
   simp only [Pi.add_apply,integral_const_mul] at aL au; rw [bg,au,aL]
   change t * A + t^2 * M + (t^3 / 3) * G = _; ring
  have Y : 0 ≤ A * t + M * t^2 + (G / 3) * t^3:=by
   have c6 : 0 ≤ A:=q6 (by
    exact q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) fun p hp =>
     qai (W _ (by simp [(zB _ _).1])).2.2.2.2.le (q1 hp.1.1 hp.1.2).le)
   have c4 : 0 ≤ M:=q6 (by
    refine q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) ?_
    intro p hp
    have N : zf p.1 p.2 ∈ qc:=by
     simp [(zB _ _).1]
    have J:=zX I (W _ N).2.1
    exact qai (qai (J.1.trans J.2.1) (W _ N).2.2.2.2.le) (q1 hp.1.1 hp.1.2).le)
   have c5 : 0 ≤ G:=q6 (by
    refine q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) ?_
    intro p hp
    have N : zf p.1 p.2 ∈ qc:=by
     simp [(zB _ _).1]
    have J:=zX I (W _ N).2.1
    exact qai (qai J.2.2.2.2.1 (W _ N).2.2.2.2.le) (q1 hp.1.1 hp.1.2).le)
   positivity
  have bx : A * t + M * t^2 + (G / 3) * t^3 ≤ (4 / 3) * pi * (t + e)^3:=by
   have bh : ∀ ε : ℝ,0 < ε →
     A * t + M * t^2 + (G / 3) * t^3 ≤ (4 / 3) * pi * (t + e + ε)^3:=by
    intro ε aO
    have am : O '' E ⊆ ball (0 : qa) (t + e + ε):=by
     rintro _ ⟨q,hq,rfl⟩
     have N : zf (q 0) (q 1) ∈ qc:=by
      simp [(zB _ _).1]
     have bf:=(W _ N).2.1
     have bK : ‖l (zf (q 0) (q 1))‖ ≤ e:=by
      simpa using Z (I.1.isClosed.closure_eq ▸ bf.1)
     rw [mem_ball,qaB]
     calc
      ‖O q‖ ≤ ‖l (zf (q 0) (q 1))‖ +
         ‖((1 : ℝ) * q 2) • ν (l (zf (q 0) (q 1)))‖:=qaz _ _
      _ = ‖l (zf (q 0) (q 1))‖ + q 2:=by
        rw [one_mul,qat,qC hq.2.1.le,
         zD I bf,qak]
      _ < t + e + ε:=by linarith [hq.2.2]
    have hm:=qa3 (μ:=volume) am; rw [aG,zbT 0 (by linarith : 0 ≤ t + e + ε)] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
   have V : Tendsto (fun ε : ℝ => (4 / 3) * pi * (t + e + ε)^3)
     (nhdsWithin 0 (Ioi 0)) (nhds ((4 / 3) * pi * (t + e)^3)):=by
    have hc : Continuous (fun ε : ℝ => (4 / 3) * pi * (t + e + ε)^3) :=
     continuous_const.mul ((continuous_const.add qS).pow 3)
    have h0 : (4 / 3) * pi * (t + e + 0)^3 = (4 / 3) * pi * (t + e)^3:=by ring
    exact h0 ▸ (hc.tendsto 0).mono_left qac
   exact ge_of_tendsto V (Eventually.mono qab bh)
  let N1 : Set qa := {q | q 0 ∈ Icc 0 0 ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 t}
  let N2 : Set qa := {q | q 0 ∈ Icc pi pi ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 t}
  let N3 : Set qa := {q | q 0 ∈ Icc 0 pi ∧ q 1 ∈ Icc 0 0 ∧ q 2 ∈ Icc 0 t}
  have bA : volume (O '' N1 ∪ O '' N2 ∪ O '' N3) = 0 := measure_union_null (measure_union_null
     (zaN hΨ_diff 0 0 0 (2 * pi) 0 t le_rfl (by positivity) Q.le (by ring))
     (zaN hΨ_diff pi pi 0 (2 * pi) 0 t le_rfl (by positivity) Q.le (by ring)))
    (zaN hΨ_diff 0 pi 0 0 0 t pi_pos.le le_rfl Q.le (by ring))
  have ba : K ≤ e:=by
   have hm : K • zh 0 ∈ closedBall (0 : qa) K:=by
    rw [qO,qaB,qat,qC H.le]; simp [zh]
   have:=Z (ah hm)
   rw [qO,qaB,qat,qC H.le] at this; simpa [zh] using this
  have ag : ball (0 : qa) (t - e) ⊆
    O '' E ∪ ball (0 : qa) (e + 1) ∪ (O '' N1 ∪ O '' N2 ∪ O '' N3):=by
   intro x hx
   by_cases b3 : ‖x‖ < e + 1
   · left; right; simpa using b3
   · push Not at b3
     have ax : o.Nonempty:=⟨0,ah (mem_closedBall_self H.le)⟩
     rcases I.1.exists_isMinOn ax
      ((continuous_const.sub qS).norm.pow 2).continuousOn with ⟨y,hyΩ,hymin⟩
     have bP : ‖y‖ ≤ e:=by simpa using Z hyΩ
     set s:=‖x - y‖
     have D : 0 < s:=by
      have : ‖x‖ ≤ ‖x - y‖ + ‖y‖:=by simpa using qaz (x - y) y
      linarith
     have a1 : s ≤ t:=by
      have bQ : ‖x‖ < t - e:=by simpa using hx
      calc
       ‖x - y‖ ≤ ‖x‖ + ‖y‖:=norm_sub_le x y
       _ ≤ t:=by linarith
     have aj : y ≠ 0:=by
      intro h0
      have S : 0 < ‖x‖:=by linarith
      have az : (K / ‖x‖) • x ∈ o:=ah (by
       rw [qO,qaB,qat, qC (div_nonneg H.le S.le), div_mul_cancel₀ _ S.ne'])
      have bd : ‖x - y‖^2 ≤ ‖x - (K / ‖x‖) • x‖^2:=hymin az; rw [h0,qan] at bd
      have bH : 0 < 1 - K / ‖x‖:=by rw [sub_pos,div_lt_one S]; linarith
      have aR : ‖x - (K / ‖x‖) • x‖ = ‖x‖ - K:=by
       rw [show x - (K / ‖x‖) • x = (1 - K / ‖x‖) • x by rw [sub_smul,qao],
        qat,qC bH.le,sub_mul,one_mul,
        div_mul_cancel₀ _ S.ne']
      rw [aR] at bd; nlinarith
     have b2 : y ∈ frontier o:=by
      refine ⟨subset_closure hyΩ,fun bv => ?_⟩
      rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds bv) with ⟨ε,aO,hb⟩
      let η:=min (1 / 2) (ε / (2 * s))
      have bt : 0 < η:=lt_min (by norm_num) (div_pos aO (by positivity))
      have hz : y + η • (x - y) ∈ o:=qa2 (hb (by
       rw [mem_ball,qaA,add_sub_cancel_left,qat, qC bt.le]
       calc
        η * s ≤ (ε / (2 * s)) * s :=
          qv (qaF _ _) D.le
        _ = ε / 2:=by field_simp [D.ne']
        _ < ε:=half_lt_self aO))
      have aS : s^2 ≤ ‖x - (y + η • (x - y))‖^2:=hymin hz
      have aR : ‖x - (y + η • (x - y))‖ = (1 - η) * s:=by
       rw [show x - (y + η • (x - y)) = (1 - η) • (x - y) by module,
        qat,qC (by linarith [qaE (1 / 2) (ε / (2 * s))])]
      rw [aR] at aS
      have b0 : 0 < η:=by dsimp only [η]; positivity
      have bo : η ≤ 1 / 2:=qaE _ _; have bN : s^2 ≤ ((1 - η) * s)^2:=aS
      have bL : 0 < s^2:=sq_pos_of_pos D
      have bO : (1 - η)^2 < 1:=by nlinarith
      nlinarith
     let w : qa:=s⁻¹ • (x - y)
     have hw : ‖w‖ = 1:=by
      rw [qat,qau,qC D.le,qF D.ne']
     have b7 : ∀ z ∈ o,inner ℝ (z - y) w ≤ 0:=by
      intro z hz; let f : ℝ → ℝ:=fun τ => ‖(x - y) - τ • (z - y)‖^2 - s^2
      have aT : ∀ᶠ τ : ℝ in nhdsWithin 0 (Ioi 0),0 ≤ f τ:=by
       filter_upwards [Ioo_mem_nhdsGT one_pos] with τ aY
       have hm : y + τ • (z - y) ∈ o:=by
        have:=I.2.1 hyΩ hz (show 0 ≤ 1 - τ by linarith [aY.2]) aY.1.le (by ring)
        convert this using 1; module
       have aS : s^2 ≤ ‖x - (y + τ • (z - y))‖^2:=hymin hm
       have heq_v : x - (y + τ • (z - y)) = (x - y) - τ • (z - y):=by abel
       dsimp [f]; rw [← heq_v]; linarith
      have aU : f = fun τ =>
        -2 * inner ℝ (z - y) (x - y) * τ + ‖z - y‖^2 * τ^2:=by
       ext τ; dsimp [f]; rw [norm_sub_sq_real,qat,qB,mul_pow,sq_abs, qz,qA (x - y) (z - y)]; ring
      have bj : qj (fun τ => -f τ) (2 * inner ℝ (z - y) (x - y)) 0:=by
       rw [aU]
       have bJ:=((qV (0 : ℝ)).const_mul (-2 * inner ℝ (z - y) (x - y))).add
        ((qW 2 (0 : ℝ)).const_mul (‖z - y‖^2))
       refine bJ.neg.congr_deriv ?_; norm_num
      have bM:=zbB bj (by simp [f,s]) (Eventually.mono aT fun _ h => neg_nonpos.mpr h); rw [qz]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr D.le) (by linarith)
     have b4 : w = ν y:=zdC I b2 hw b7
     have bw : x = y + s • ν y:=by
      rw [← b4]; simp [w,smul_smul,mul_inv_cancel₀ D.ne']
     let u : qa:=‖y‖⁻¹ • y
     have b6 : ‖u‖ = 1:=by
      rw [qat,qau,norm_norm,qF (norm_ne_zero_iff.mpr aj)]
     have b1 : l u = y:=by
      have N : u ∈ qc:=by simp [b6]
      have ak : ‖y‖ • u = y:=by
       simp [u,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr aj)]
      have aZ : ‖y‖ = ρ u:=((bb u N ‖y‖ (qD y)).2.2).mp (by rwa [ak]); rw [(W u N).1,← aZ,ak]
     rcases zbE u b6 with ⟨θ,aN,φ,ae,b8⟩
     have ab : O (zH θ φ s) = x:=by simp [O,zI,b8,b1,bw]
     by_cases aF : θ = 0
     · right; left; left
       exact ⟨zH θ φ s,⟨by simp [zI,aF],⟨ae.1,ae.2.le⟩,
        ⟨D.le,a1⟩⟩,ab⟩
     · by_cases ai : θ = pi
       · right; left; right
         exact ⟨zH θ φ s,⟨by simp [zI,ai],⟨ae.1,ae.2.le⟩,
          ⟨D.le,a1⟩⟩,ab⟩
       · by_cases aE : φ = 0
         · right; right
           exact ⟨zH θ φ s,⟨aN,by simp [zI,aE],
            ⟨D.le,a1⟩⟩,ab⟩
         · left; left
           exact ⟨zH θ φ s, ⟨⟨⟨qaI aN.1 (Ne.symm aF),qaI aN.2 ai⟩,
             ⟨qaI ae.1 (Ne.symm aE),ae.2⟩⟩,D,a1⟩,ab⟩
  have ac : volume (ball (0 : qa) (t - e)) ≤ volume (O '' E) +
     volume (ball (0 : qa) (e + 1)):=by
   calc
    volume (ball (0 : qa) (t - e))
     ≤ volume
       (O '' E ∪ ball (0 : qa) (e + 1) ∪ (O '' N1 ∪ O '' N2 ∪ O '' N3)) :=
      qa3 ag
    _ ≤ volume (O '' E ∪ ball (0 : qa) (e + 1)) +
       volume (O '' N1 ∪ O '' N2 ∪ O '' N3) :=
      measure_union_le _ _
    _ = volume (O '' E ∪ ball (0 : qa) (e + 1)):=by
      rw [bA,qam]
    _ ≤ volume (O '' E) +
       volume (ball (0 : qa) (e + 1)) :=
      measure_union_le _ _
  rw [zbT 0 (by linarith : 0 ≤ t - e),aG, zbT 0 (by linarith : 0 ≤ e + 1),
   ← ENNReal.ofReal_add Y (by positivity)] at ac
  have bq := (ENNReal.ofReal_le_ofReal_iff (add_nonneg Y (by positivity))).mp ac
  exact ⟨by linarith,bx⟩
 have aK : G / 3 = (4 / 3) * pi:=by
  apply le_antisymm
  · have V : Tendsto
      (fun t : ℝ => (4 / 3) * pi * (1 + e / t)^3 - A / t^2 - M / t)
      atTop (nhds ((4 / 3) * pi * (1 + 0)^3 - 0 - 0)) :=
     ((tendsto_const_nhds.mul ((tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)).pow 3)).sub
      (tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num)))).sub
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    simpa using ge_of_tendsto V (by
     filter_upwards [Filter.eventually_gt_atTop (2 * e)] with t ht
     have Q : 0 < t:=by linarith
     have bi:=div_le_div_of_nonneg_right (X t ht).2 (pow_pos Q 3).le
     have hl : (A * t + M * t^2 + (G / 3) * t^3) / t^3 =
       A / t^2 + M / t + G / 3:=by field_simp [Q.ne']
     have hr : ((4 / 3) * pi * (t + e)^3) / t^3 =
       (4 / 3) * pi * (1 + e / t)^3:=by field_simp [Q.ne']
     linarith)
  · have V : Tendsto
      (fun t : ℝ => (4 / 3) * pi * (1 - e / t)^3 -
       ((4 / 3) * pi * (e + 1)^3) / t^3 - A / t^2 - M / t)
      atTop (nhds ((4 / 3) * pi * (1 - 0)^3 - 0 - 0 - 0)) :=
     (((tendsto_const_nhds.mul ((tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)).pow 3)).sub
      (tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num)))).sub
      (tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num)))).sub
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    simpa using le_of_tendsto V (by
     filter_upwards [Filter.eventually_gt_atTop (2 * e)] with t ht
     have Q : 0 < t:=by linarith
     have bi:=div_le_div_of_nonneg_right (X t ht).1 (pow_pos Q 3).le
     have hr : (A * t + M * t^2 + (G / 3) * t^3) / t^3 =
       A / t^2 + M / t + G / 3:=by field_simp [Q.ne']
     have hl : ((4 / 3) * pi * (t - e)^3 - (4 / 3) * pi * (e + 1)^3) / t^3 =
       (4 / 3) * pi * (1 - e / t)^3 -
        ((4 / 3) * pi * (e + 1)^3) / t^3:=by field_simp [Q.ne']
     linarith)
 linarith
private lemma zdQ {f : ℝ → ℝ} (X : qp ℝ qb f 0)
  (Q : deriv f 0 = 0) (G : ∀ᶠ t : ℝ in nhds 0,f 0 ≤ f t) :
  0 ≤ deriv (deriv f) 0:=by
 by_contra D
 push Not at D
 have K : qj (deriv f) (deriv (deriv f) 0) 0 := (zM (zbj X)).hasDerivAt; have l:=zco K Q D
 have e:=zbk X; rw [Metric.eventually_nhds_iff] at e G; rcases e with ⟨B,j,o⟩; rcases G with ⟨A,i,J⟩
 rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at l; rcases l with ⟨w,k,I⟩
 let u:=min (w / 2) (min B A / 2); have r : 0 < u:=lt_min (half_pos k) (half_pos (lt_min j i))
 have W : u < B:=qaG (qaF _ _) (qaH (half_lt_self (lt_min j i)) (qaE _ _))
 have N : u < A:=qaG (qaF _ _) (qaH (half_lt_self (lt_min j i)) (qaF _ _))
 have V : u < w:=qaG (qaE _ _) (half_lt_self k)
 have U : qr f (Icc 0 u):=fun t O => ((o (by
   rw [qaC,qan,qaw O.1]; linarith [O.2])).continuousAt
   ).continuousWithinAt
 have T : DifferentiableOn ℝ f (Ioo 0 u):=fun t O =>
  (o (by rw [qaC,qan,qav O.1]; linarith [O.2])).differentiableWithinAt
 rcases exists_deriv_eq_slope f r U T with ⟨Y,H,P⟩
 have M : deriv f Y < 0 := I (by rw [qaC,qan,qav H.1]; linarith [H.2]) H.1
 have S : f 0 ≤ f u:=J (by rw [qaC,qan,qav r]; exact N)
 rw [qan] at P
 have : f u - f 0 < 0:=by
  have:=mul_neg_of_neg_of_pos M r
  rwa [P,div_mul_cancel₀ _ r.ne'] at this
 linarith
private lemma zcz {f : ℝ → ℝ} {d : ℝ} (w : qj f d 0)
  (j : ∀ᶠ t : ℝ in nhds 0,f 0 ≤ f t) : d = 0:=by
 have D : 0 ≤ d:=by
  have o : qj (fun t => f 0 - f t) (-d) 0:=w.const_sub (f 0)
  have:=zbB o (sub_self _) (Eventually.mono (qac j) fun _ k => sub_nonpos.mpr k)
  linarith
 have B : d ≤ 0:=by
  have l : qj (fun t : ℝ => -t) (-1) 0:=(qV (0 : ℝ)).neg
  have r : qj f d (-(0 : ℝ)):=by simpa only [neg_zero] using w
  have A : qj (fun t : ℝ => f (-t)) (-d) 0:=by
   have u : qj (fun t : ℝ => f (-t)) (d * -1) 0:=r.comp (0 : ℝ) l
   simpa only [mul_neg,mul_one] using u
  have i : qj (fun t => f 0 - f (-t)) d 0:=by
   simpa only [neg_neg] using A.const_sub (f 0)
  have e : ∀ᶠ t : ℝ in nhds (0 : ℝ),f 0 ≤ f (-t) :=
   (continuous_neg.tendsto (0 : ℝ)).eventually (by rwa [neg_zero])
  exact zbB i (by simp) (Eventually.mono (qac e) fun _ k => sub_nonpos.mpr k)
 linarith
private lemma zdR {O : Set qa} (A : qd O) {c y : qa} (hy : y ∈ frontier O) (ae : y ≠ c)
  (Q : ∀ z ∈ frontier O,‖y - c‖^2 ≤ ‖z - c‖^2) :
  ∃ B : ℝ,(B = 1 ∨ B = -1) ∧ y - c = (B * ‖y - c‖) • zg O y ∧
   B * ‖y - c‖ * zk O y ≤ 1:=by
 set s:=‖y - c‖; have hs : 0 < s:=norm_pos_iff.mpr (sub_ne_zero.mpr ae); set ν:=zg O y
 have N : ‖ν‖ = 1:=zD A hy; rcases A.2.2.2 y hy with ⟨U,g,hg⟩
 have G : ∀ w : qa,inner ℝ w ν = 0 → inner ℝ (y - c) w = 0:=by
  intro w hw; rcases za8 A hy hg hw with ⟨j,i,l,k,_,W⟩; let K : ℝ → qa:=fun t => y + t • w + j t • ν
  have V : qj K w 0:=by
   have h : qj K (w + deriv j 0 • ν) 0 := (zac y w 0).add ((zM i).hasDerivAt.smul_const ν)
   rwa [k,qap,qam] at h
  have a4 : qj (fun t => inner ℝ (K t - c) (K t - c))
    (2 * inner ℝ (y - c) w) 0:=by
   have P : qj (fun t => K t - c) w 0:=V.sub_const c; have hi:=P.inner ℝ P
   have h0 : K 0 - c = y - c:=by simp [K,l]
   exact hi.congr_deriv (by rw [h0,qA w (y - c),← two_mul])
  have h0:=zcz a4 (by
   filter_upwards [W] with t ht
   simpa [K,l,real_inner_self_eq_norm_sq] using Q (K t) ht)
  linarith
 rcases za6 N with ⟨a8,a7,a1,a0,ak,T,S⟩
 have a3 : y - c = inner ℝ (y - c) ν • ν:=by
  have:=zau a1 a0 N ak T S (y - c)
  rwa [G a8 T,G a7 S,qap,qap,zero_add,zero_add] at this
 set a:=inner ℝ (y - c) ν
 have u : |a| = s:=by
  have:=qa1 norm a3
  rw [qat,N,qak,qB] at this; exact this.symm
 let B : ℝ:=a / s
 have a9 : B = 1 ∨ B = -1:=by
  rcases eq_or_eq_neg_of_abs_eq u with ha | ha
  · left; simp [B,ha,div_self hs.ne']
  · right; simp [B,ha,neg_div,div_self hs.ne']
 have J : a = B * s:=by simp [B,div_mul_cancel₀ _ hs.ne']
 rcases (zX A hy).2.2.2.2.2.2.2.2.2 with ⟨_,e,_,I,_,_,o,_,a6⟩
 rcases za8 A hy hg o with ⟨j,i,l,k,M,W⟩
 have D : ‖gradient g y‖⁻¹ * fderiv ℝ (fderiv ℝ g) y e e = zk O y:=by
  have:=zaw A hy hg e e
  rw [zbC o,a6,qy,qt, I,one_pow,qak] at this; exact this.symm
 let f : ℝ → ℝ:=fun t => (a + j t)^2 + t^2
 have X : ∀ t : ℝ,‖(y + t • e + j t • ν) - c‖^2 = f t:=by
  intro t
  have hv : (y + t • e + j t • ν) - c = t • e + (a + j t) • ν:=by
   calc
    (y + t • e + j t • ν) - c = (y - c) + t • e + j t • ν:=by abel
    _ = a • ν + t • e + j t • ν:=by rw [a3]
    _ = t • e + (a + j t) • ν:=by module
  rw [hv,zaU I N o]; dsimp [f]; ring
 have Y : qp ℝ qb f 0 := ((contDiffAt_const.add i).pow 2).add (contDiffAt_id.pow 2)
 have H : deriv f =ᶠ[nhds 0] fun t => 2 * (a + j t) * deriv j t + 2 * t:=by
  filter_upwards [zbk i] with t ag
  have h1 : qj (fun r => (a + j r)^2) (2 * (a + j t) * deriv j t) t:=by
   have hp:=(ag.hasDerivAt.const_add a).pow 2
   refine hp.congr_deriv ?_; simp [mul_comm]
  have h2 : qj (fun r : ℝ => r^2) (2 * t) t:=by
   have hp:=qW 2 t
   refine hp.congr_deriv ?_; simp [mul_comm]
  have h3 : qj f (2 * (a + j t) * deriv j t + 2 * t) t:=h1.add h2; exact h3.deriv
 have a5 : deriv f 0 = 0:=by rw [H.self_of_nhds]; dsimp only; rw [k]; ring
 have Z : deriv (deriv f) 0 = 2 * a * deriv (deriv j) 0 + 2:=by
  rw [H.deriv_eq]
  have aj : qj (fun t => 2 * (a + j t)) (2 * deriv j 0) 0 :=
   ((zM i).hasDerivAt.const_add a).const_mul 2
  have ai : qj (deriv j) (deriv (deriv j) 0) 0 := (zM (zbj i)).hasDerivAt
  have ah : qj (fun t : ℝ => 2 * t) 2 0:=by
   simpa using (qV (0 : ℝ)).const_mul 2
  have h : qj (fun t => 2 * (a + j t) * deriv j t + 2 * t) _ 0 := (aj.mul ai).add ah
  rw [h.deriv,l,k]; ring
 have ad:=zdQ Y a5 (by
  filter_upwards [W] with t ht
  have hm:=Q _ ht; rw [X t] at hm
  have h0 : f 0 = s^2:=by dsimp [f]; rw [l,qam,← sq_abs,u]; ring
  linarith)
 rw [Z,show deriv (deriv j) 0 = -zk O y by linarith [M,D],J] at ad
 exact ⟨B,a9,by rwa [← J],by linarith⟩
private lemma zeY {Hbar k Hm Hp A D : ℝ} (B : 0 ≤ k) (U : k ≤ 1 / 100)
  (I : Hm = Hbar - k) (G : Hp = Hbar + k)
  (j : 0 < Hm) (e : 0 < Hp)
  (S : A ≤ 3 * Hp)
  (i : D ≤ (96 * Hp^3 / Hm) * k)
  (K : 4 * pi ≤ Hp^2 * A)
  (J : 3 * Hm^3 - D / 4 ≤ 4 * pi) :
  (159 : ℝ) / 100 ≤ Hbar ∧ Hbar ≤ (172 : ℝ) / 100 ∧
   (1 : ℝ) / 2 ≤ Hbar⁻¹ ∧ Hbar⁻¹ ≤ 1 ∧ A ≤ 6 ∧ Hp ≤ 2 ∧ D ≤ 400 * k:=by
 have M : (159 : ℝ) / 100 ≤ Hm:=by
  have O:=pi_gt_d2
  have : 4 * pi ≤ 3 * Hp^3:=by nlinarith [qE Hp]
  by_contra P; push Not at P
  have r : Hp < (161 : ℝ) / 100:=by linarith
  have : Hp^3 ≤ ((161 : ℝ) / 100)^3:=qaJ e.le r.le 3; linarith
 have N : Hm ≤ (170 : ℝ) / 100:=by
  have l : Hp ≤ (161 / 159) * Hm:=by linarith
  have H : Hp^3 ≤ ((161 : ℝ) / 159)^3 * Hm^3:=by
   calc
    Hp^3 ≤ ((161 / 159) * Hm)^3:=qaJ e.le l 3
    _ = ((161 : ℝ) / 159)^3 * Hm^3:=by ring
  have X : D / 4 ≤ (26 / 100) * Hm^2:=by
   have a0 : D / 4 ≤ 24 * k * (Hp^3 / Hm):=by
    calc
     D / 4 ≤ ((96 * Hp^3 / Hm) * k) / 4:=by linarith [i]
     _ = 24 * k * (Hp^3 / Hm):=by ring
   have T : Hp^3 / Hm ≤ ((161 : ℝ) / 159)^3 * Hm^2:=by
    rw [div_le_iff₀ j]; linarith [H]
   have Z : 24 * k * (Hp^3 / Hm) ≤ (24 / 100) * (((161 : ℝ) / 159)^3 * Hm^2) :=
    qa5 (by linarith) T (by positivity) (by norm_num)
   have Y : (24 : ℝ) / 100 * ((161 : ℝ) / 159)^3 ≤ 26 / 100:=by norm_num
   nlinarith [qE Hm]
  have O:=pi_lt_d2; by_contra Q; push Not at Q
  have V : ((170 : ℝ) / 100)^2 ≤ Hm^2:=by nlinarith
  nlinarith
 have u : Hp ≤ (172 : ℝ) / 100:=by linarith
 have o : 0 < Hbar:=by linarith
 have w : D ≤ 400 * k:=by
  have W : 96 * Hp^3 / Hm ≤ 400:=by
   rw [div_le_iff₀ j]; have : Hp^3 ≤ ((172 : ℝ) / 100)^3:=qaJ e.le u 3; linarith
  exact i.trans (qv W B)
 exact ⟨by linarith,by linarith,
  by rw [le_inv_comm₀ (by norm_num) o]; linarith,
  inv_le_one_of_one_le₀ (by linarith),by linarith,by linarith,w⟩
private lemma zeZ {e : Set qa} (A : qd e) (aE : volume e = 1) {az j Hm : ℝ} (U : 0 < az) (I : 0 < j)
  (aP : closedBall (0 : qa) az ⊆ e)
  (a7 : e ⊆ closedBall (0 : qa) j)
  (ax : (159 : ℝ) / 100 ≤ Hm)
  (aU : ∀ y ∈ frontier e,Hm ≤ meanCurvature e y) :
  1 ≤ zw (fun u =>
   let k1:=zv e (zj e u); let k2:=zk e (zj e u)
   if k2 = 0 then (0 : ℝ) else
    (k2⁻¹ - (k1 + k2) / (2 * k2^2) + (k1 * k2) / (3 * k2^3)) * zn e u):=by
 have M : 0 < Hm:=by linarith
 rcases zaE A U aP a7 with ⟨_,_,_,_,_,Z,av,H,aw⟩; rcases zaV A U I aP a7 with ⟨h1,_,_,_,_,_⟩
 set ρ:=zs e; set k:=zj e; set ν:=zg e
 have l : qc ⊆ {x | x ≠ 0}:=fun u O h0 => by simp [h0] at O
 have aG : qr (zn e) (qc):=fun u O =>
  ((((av.contDiffAt (isOpen_ne.mem_nhds (l O))).continuousAt.pow 2).div
   (continuousAt_id.inner (aw.contDiffAt (isOpen_ne.mem_nhds (l O))).continuousAt)
   (qaH (div_pos U I) (h1 u O).2.2.1).ne')).continuousWithinAt
 let N : qa → qa:=fun q => k (zf (q 0) (q 1)) - q 2 • ν (k (zf (q 0) (q 1)))
 have a4 : N = fun q =>
   k (zf (q 0) (q 1)) + ((-1 : ℝ) * q 2) • ν (k (zf (q 0) (q 1))):=by
  ext q i; simp [N,sub_eq_add_neg]
 rcases zdP A U I aP a7 (σ:=-1) (by norm_num) with ⟨hΨ_d0,hΨ_det0⟩
 have G : Differentiable ℝ N:=a4 ▸ hΨ_d0
 let β : ℝ × ℝ → ℝ:=fun p =>
  let k2:=zk e (k (zf p.1 p.2))
  if k2 = 0 then 0 else k2⁻¹
 have Q : Measurable β:=by
  have V : Measurable (fun p : ℝ × ℝ => zk e (k (zf p.1 p.2))) :=
   (((z7 A).2.2.2.comp (H.continuousOn.mono l)
    fun u O => (h1 u O).2.1).comp_continuous zaF.continuous
    fun p => by simp [(zB _ _).1]).measurable
  exact Measurable.ite (V (measurableSet_singleton 0)) q8 V.inv
 let E : Set qa:={q | (q 0,q 1) ∈ zA ∧ 0 < q 2 ∧ q 2 ≤ β (q 0,q 1)}
 have a0 : ql E:=by
  have hp : Measurable (fun q : qa => (q 0,q 1)) := ((qf (0 : Fin 3)).continuous.measurable).prodMk
    ((qf (1 : Fin 3)).continuous.measurable)
  have b0 : Measurable (fun q : qa => q 2) := (qf (2 : Fin 3)).continuous.measurable
  exact ((measurableSet_Ioo.prod q7).preimage hp).inter ((measurableSet_lt q8 b0).inter
    (measurableSet_le b0 (Q.comp hp)))
 have an : ∀ q ∈ E,|(fderiv ℝ N q).det| = (1 - q 2 * zv e (k (zf (q 0) (q 1)))) *
    (1 - q 2 * zk e (k (zf (q 0) (q 1)))) *
    zn e (zf (q 0) (q 1)) * sin (q 0):=by
  intro q hq; have hd:=a4 ▸ hΨ_det0 q hq.1; set u:=zf (q 0) (q 1)
  have J : u ∈ qc:=by simp [u,(zB _ _).1]
  have bj:=(h1 u J).2.1; have K:=zX A bj
  have D : 0 < zk e (k u):=by
   by_contra b3; push Not at b3
   have bh : zk e (k u) = 0:=le_antisymm b3 (K.1.trans (K.2.1.trans K.2.2.1))
   have bn : β (q 0,q 1) = 0:=by simp [β,u,bh]
   linarith [hq.2.1,hq.2.2]
  have aL : q 2 ≤ (zk e (k u))⁻¹:=by simpa [β,u,D.ne'] using hq.2.2
  have aQ : 0 ≤ 1 - q 2 * zk e (k u):=by
   have:=qv aL D.le
   rw [qF D.ne'] at this; linarith
  have aR : 0 ≤ 1 - q 2 * zv e (k u):=by
   have aV : zv e (k u) ≤ zk e (k u):=K.2.1.trans K.2.2.1
   have:=qu aV hq.2.1.le
   have bB : q 2 * zk e (k u) ≤ 1:=by linarith
   linarith
  have ao : |1 + -1 * q 2 * zv e (k u)| * |1 + -1 * q 2 * zk e (k u)| =
    (1 - q 2 * zv e (k u)) * (1 - q 2 * zk e (k u)):=by
   have e1 : 1 + -1 * q 2 * zv e (k u) = 1 - q 2 * zv e (k u):=by ring
   have e2 : 1 + -1 * q 2 * zk e (k u) = 1 - q 2 * zk e (k u):=by ring
   rw [e1,e2,qaw aR,qaw aQ]
  change |(fderiv ℝ N q).det| = |1 + -1 * q 2 * zv e (k u)| * |1 + -1 * q 2 * zk e (k u)| *
    zn e u * sin (q 0) at hd
  rw [hd,ao]
 have ac : volume (frontier e) = 0:=by
  let Ψf : qa → qa:=fun q => k (zf (q 0) (q 1))
  have ap : Differentiable ℝ Ψf:=fun q => ((zM (H.contDiffAt (isOpen_ne.mem_nhds fun h0 => by
    have bm : ‖zf (q 0) (q 1)‖ = 1:=(zB _ _).1
    simp [h0] at bm))).hasFDerivAt.comp q (zbW q)).differentiableAt
  let B : Set qa := {q | q 0 ∈ Icc 0 pi ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 0}
  have aZ : frontier e ⊆ Ψf '' B:=by
   intro y hy; rcases (Z y).mp hy with ⟨X,aI⟩; let u:=‖y‖⁻¹ • y
   have ai : ‖u‖ = 1:=by
    rw [qat,qau,norm_norm,qF (norm_ne_zero_iff.mpr X)]
   rcases zbE u ai with ⟨θ,ab,φ,S,a5⟩
   refine ⟨zH θ φ 0,⟨ab,⟨S.1,S.2.le⟩,⟨le_rfl,le_rfl⟩⟩,?_⟩
   have J : u ∈ qc:=by simp [ai]
   have aW : ρ u = ‖y‖:=aI.symm
   simp only [Ψf,zI,a5,(h1 u J).1,u,aW,smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr X),one_smul]
  exact measure_mono_null aZ (zaN ap 0 pi 0 (2 * pi) 0 0 pi_pos.le (by positivity) le_rfl (by ring))
 have o : ∀ u ∈ qc,0 < zk e (k u) ∧
   (zk e (k u))⁻¹ ≤ 2 * j:=by
  intro u O; have K:=zX A (h1 u O).2.1; have br : Hm ≤ meanCurvature e (k u):=(aU _ (h1 u O).2.1)
  have a9 : Hm ≤ zk e (k u):=by linarith [K.2.2.1,K.2.2.2.1]
  have D : 0 < zk e (k u):=qaH M a9
  exact ⟨D,le_of_not_gt fun bi => by
   have ak : 2 * j < Hm⁻¹:=bi.trans_le (inv_anti₀ M a9)
   have ba : (2 * j) * Hm < 1:=by
    have:=mul_lt_mul_of_pos_right ak M
    rwa [qF M.ne'] at this
   have bA : 1 ≤ (4 / 3) * pi * j^3:=by
    have b5 : ∀ ε : ℝ,0 < ε → 1 ≤ (4 / 3) * pi * (j + ε)^3:=fun ε aH => by
     have b1:=qa3 (μ:=volume) (a7.trans (closedBall_subset_ball (by linarith : j < j + ε)))
     have b8 : 0 < j + ε:=add_pos I aH; rw [aE,zbT 0 b8.le,← ENNReal.ofReal_one] at b1
     exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp b1
    have hc : Continuous (fun ε : ℝ => (4 / 3) * pi * (j + ε)^3):=by fun_prop
    have aK : Tendsto (fun ε : ℝ => (4 / 3) * pi * (j + ε)^3)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds ((4 / 3) * pi * j^3)):=by
     have h0 : (4 / 3) * pi * (j + 0)^3 = (4 / 3) * pi * j^3:=by ring
     exact h0 ▸ (hc.tendsto 0).mono_left qac
    exact ge_of_tendsto aK (Eventually.mono qab b5)
   have aT : j < 1 / 3:=by nlinarith [ax]
   have bc : j^3 ≤ ((1 : ℝ) / 3)^3:=qaJ I.le aT.le 3; have bv : pi < 3.15:=pi_lt_d2
   have bq : 0 ≤ j^3:=pow_nonneg I.le 3
   nlinarith⟩
 let Smax : ℝ:=2 * j
 have a2 : 0 ≤ Smax:=by positivity
 let N1 : Set qa:={q | q 0 ∈ Icc 0 0 ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 Smax}
 let N2 : Set qa:={q | q 0 ∈ Icc pi pi ∧ q 1 ∈ Icc 0 (2 * pi) ∧ q 2 ∈ Icc 0 Smax}
 let N3 : Set qa:={q | q 0 ∈ Icc 0 pi ∧ q 1 ∈ Icc 0 0 ∧ q 2 ∈ Icc 0 Smax}
 have bk : volume (N '' N1 ∪ N '' N2 ∪ N '' N3) = 0 := measure_union_null (measure_union_null
    (zaN G 0 0 0 (2 * pi) 0 Smax le_rfl (by positivity) a2 (by ring))
    (zaN G pi pi 0 (2 * pi) 0 Smax le_rfl (by positivity) a2 (by ring)))
   (zaN G 0 pi 0 0 0 Smax pi_pos.le le_rfl a2 (by ring))
 have b7 : e ⊆ N '' E ∪ frontier e ∪ (N '' N1 ∪ N '' N2 ∪ N '' N3):=by
  intro x hx
  by_cases aD : x ∈ frontier e
  · exact Or.inl (Or.inr aD)
  have bd : x ∈ interior e:=by
   by_contra bg; exact aD ⟨subset_closure hx,bg⟩
  have am : IsCompact (frontier e) :=
   A.1.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr A.1.isClosed)
  have au : (frontier e).Nonempty:=⟨k (zf 1 1),(h1 _ (by simp [(zB 1 1).1])).2.1⟩
  rcases am.exists_isMinOn (f:=fun z : qa => ‖z - x‖^2) au
   ((continuous_id.sub qx).norm.pow 2).continuousOn with ⟨y,hyfr,hymin⟩
  have a8 : y ≠ x:=fun h => by subst h; exact hyfr.2 bd
  set s:=‖y - x‖; have aq : 0 < s:=norm_pos_iff.mpr (sub_ne_zero.mpr a8)
  rcases zdR A hyfr a8 (fun z hz => hymin hz) with ⟨ε,aH,hyx_eq,hcurv⟩
  have aX : ε = 1:=by
   rcases aH with ba | hm1
   · exact ba
   · have aY:=zaC A hyfr hx
     have aJ : x - y = s • ν y:=by
      have : y - x = (-s) • ν y:=by rw [hyx_eq,hm1,neg_one_mul]
      rw [← neg_sub,this,neg_smul,neg_neg]
     rw [aJ,qy,qt, zD A hyfr,one_pow,qak] at aY; linarith
  rw [aX,one_mul] at hyx_eq hcurv
  have aJ : x = y - s • ν y:=by apply eq_sub_of_add_eq; rw [← hyx_eq,add_sub_cancel]
  rcases (Z y).mp hyfr with ⟨X,aI⟩; let u:=‖y‖⁻¹ • y
  have ai : ‖u‖ = 1:=by
   rw [qat,qau,norm_norm,qF (norm_ne_zero_iff.mpr X)]
  have J : u ∈ qc:=by simp [ai]
  have aC : k u = y:=by
   rw [(h1 u J).1,← aI]; simp [u,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr X)]
  have w : 0 < zk e (k u):=(o u J).1
  have a6 : s ≤ (zk e (k u))⁻¹:=by
   have b2 : s * zk e (k u) ≤ (zk e (k u))⁻¹ * zk e (k u):=by
    rw [qF w.ne',aC]; exact hcurv
   exact le_of_mul_le_mul_right b2 w
  have T : s ≤ Smax:=a6.trans (o u J).2; rcases zbE u ai with ⟨θ,ab,φ,S,a5⟩
  have a3 : N (zH θ φ s) = x:=by simp [N,zI,a5,aC,aJ]
  by_cases aB : θ = 0
  · exact Or.inr (Or.inl (Or.inl ⟨zH θ φ s,⟨by simp [zI,aB],
     by simp [zI,S.1,S.2.le],by simp [zI,aq.le,T]⟩,a3⟩))
  by_cases af : θ = pi
  · exact Or.inr (Or.inl (Or.inr ⟨zH θ φ s,⟨by simp [zI,af],
     by simp [zI,S.1,S.2.le],by simp [zI,aq.le,T]⟩,a3⟩))
  by_cases aA : φ = 0
  · exact Or.inr (Or.inr ⟨zH θ φ s,⟨by simp [zI,ab.1,ab.2],
     by simp [zI,aA],by simp [zI,aq.le,T]⟩,a3⟩)
  exact Or.inl (Or.inl ⟨zH θ φ s,⟨⟨⟨qaI ab.1 (Ne.symm aB), qaI ab.2 af⟩,⟨qaI S.1 (Ne.symm aA),S.2⟩⟩,
   by simp [zI,aq],
   by simp [zI,β,a5,w.ne',a6]⟩,a3⟩)
 have ah : (1 : ENNReal) ≤ volume (N '' E):=by
  calc
   (1 : ENNReal) = volume e:=aE.symm
   _ ≤ volume (N '' E ∪ frontier e ∪ (N '' N1 ∪ N '' N2 ∪ N '' N3)) :=
     qa3 b7
   _ ≤ volume (N '' E ∪ frontier e) +
      volume (N '' N1 ∪ N '' N2 ∪ N '' N3) :=
     measure_union_le _ _
   _ ≤ volume (N '' E) + volume (frontier e) +
      volume (N '' N1 ∪ N '' N2 ∪ N '' N3):=by
     gcongr; exact measure_union_le _ _
   _ = volume (N '' E):=by rw [ac,bk,qam,qam]
 have aS:=addHaar_image_le_lintegral_abs_det_fderiv
  volume a0 (fun q _ => (G q).hasFDerivAt.hasFDerivWithinAt)
 let detIn : (ℝ × ℝ) × ℝ → ℝ:=fun r => (1 - r.2 * zv e (k (zf r.1.1 r.1.2))) *
   (1 - r.2 * zk e (k (zf r.1.1 r.1.2))) *
   zn e (zf r.1.1 r.1.2) * sin r.1.1
 have W : Measurable (fun r => ofReal (detIn r)):=by
  have aO : Measurable (fun r : (ℝ × ℝ) × ℝ => zv e (k (zf r.1.1 r.1.2))) :=
   (((z7 A).2.2.1.comp (H.continuousOn.mono l) fun u O => (h1 u O).2.1).comp_continuous
    (zaF.continuous.comp qP)
    fun r => by simp [(zB _ _).1]).measurable
  have V : Measurable (fun r : (ℝ × ℝ) × ℝ => zk e (k (zf r.1.1 r.1.2))) :=
   (((z7 A).2.2.2.comp (H.continuousOn.mono l) fun u O => (h1 u O).2.1).comp_continuous
    (zaF.continuous.comp qP)
    fun r => by simp [(zB _ _).1]).measurable
  have b9 : Measurable (fun r : (ℝ × ℝ) × ℝ => zn e (zf r.1.1 r.1.2)) :=
   (aG.comp_continuous (zaF.continuous.comp qP) fun r => by simp [(zB _ _).1]).measurable
  exact ENNReal.measurable_ofReal.comp ((((measurable_const.sub (measurable_snd.mul aO)).mul
    (measurable_const.sub (measurable_snd.mul V))).mul b9).mul
    (continuous_sin.measurable.comp (measurable_fst.comp measurable_fst)))
 let rosF : qa → ℝ:=fun u =>
  let k1:=zv e (k u); let k2:=zk e (k u)
  if k2 = 0 then 0 else
   (k2⁻¹ - (k1 + k2) / (2 * k2^2) + (k1 * k2) / (3 * k2^3)) * zn e u
 have aj : ∀ p ∈ zA, ∫⁻ s in Ioc 0 (β p),ofReal (detIn (p,s)) =
   ofReal (rosF (zf p.1 p.2) * sin p.1):=by
  intro p hp; set u:=zf p.1 p.2
  have J : u ∈ qc:=by simp [u,(zB _ _).1]
  have w : 0 < zk e (k u):=(o u J).1; have K:=zX A (h1 u J).2.1; set k1:=zv e (k u)
  set k2:=zk e (k u)
  have ag : β p = k2⁻¹:=by simp [β,u,k2,w.ne']
  let F1 : ℝ → ℝ:=fun s => (s - ((k1 + k2) / 2) * s^2 + ((k1 * k2) / 3) * s^3) * (zn e u * sin p.1)
  have bl : ∀ s : ℝ,qj F1 (detIn (p,s)) s:=fun s => by
   have ha:=((qV s).sub (((qW 2 s).div_const 2).const_mul (k1 + k2))).add
    (((qW 3 s).div_const 3).const_mul (k1 * k2))
   have hb : qj F1 _ s := (ha.mul_const (zn e u * sin p.1)).congr_of_eventuallyEq
     (qaa fun r => by simp only [F1,Pi.add_apply,Pi.sub_apply]; ring)
   exact hb.congr_deriv (by dsimp only [detIn,u,k1,k2]; norm_num; ring)
  have b6 : Continuous (fun s : ℝ => detIn (p,s)):=by dsimp only [detIn]; fun_prop
  have bf : ∀ᵐ s ∂(volume.restrict (Ioc 0 (β p))),0 ≤ detIn (p,s):=by
   rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
   exact qaa fun s hs => by
    rw [ag] at hs
    have aQ : 0 ≤ 1 - s * k2:=by
     have:=qv hs.2 w.le
     rw [qF w.ne'] at this; linarith
    have aR : 0 ≤ 1 - s * k1:=by
     have aV : k1 ≤ k2:=K.2.1.trans K.2.2.1
     have:=qu aV hs.1.le; linarith
    exact qai (qai (qai aR aQ) (h1 u J).2.2.2.2.le) (q1 hp.1.1 hp.1.2).le
  rw [← qa4 (b6.integrableOn_Icc.mono_set Ioc_subset_Icc_self) bf, ← qaP (by rw [ag]; positivity),
   qaR (fun s _ => bl s) (b6.intervalIntegrable 0 (β p))]
  congr 1; dsimp only [F1,rosF]; rw [if_neg (show zk e (k u) ≠ 0 from w.ne'),ag]
  change _ = ((k2⁻¹ - (k1 + k2) / (2 * k2^2) + k1 * k2 / (3 * k2^3)) * zn e u) * sin p.1
  field_simp [w.ne']; ring
 have ar : qr rosF (qc):=by
  have al:=(z7 A).2.2.1.comp (H.continuousOn.mono l) fun u O => (h1 u O).2.1
  have P:=(z7 A).2.2.2.comp (H.continuousOn.mono l) fun u O => (h1 u O).2.1
  refine ContinuousOn.congr ((((P.inv₀ fun u O => (o u O).1.ne').sub
   ((al.add P).div (continuousOn_const.mul (P.pow 2))
    fun u O => (mul_pos two_pos (pow_pos (o u O).1 2)).ne')).add
   ((al.mul P).div (continuousOn_const.mul (P.pow 3))
    fun u O => (mul_pos (by norm_num : (0 : ℝ) < 3) (pow_pos (o u O).1 3)).ne')).mul aG) fun u O =>
      ?_
  simp [rosF,(o u O).1.ne']
 have Y : ∀ᵐ p ∂(volume.restrict zA),
   0 ≤ rosF (zf p.1 p.2) * sin p.1 :=
  q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) fun p hp => by
   set u:=zf p.1 p.2
   have J : u ∈ qc:=by simp [u,(zB _ _).1]
   have w:=(o u J).1; have K:=zX A (h1 u J).2.1
   have b4 : 0 ≤ (zk e (k u))⁻¹ - (zv e (k u) + zk e (k u)) / (2 * zk e (k u)^2) +
     (zv e (k u) * zk e (k u)) / (3 * zk e (k u)^3):=by
    have aN : 0 < 6 * zk e (k u)^3:=by positivity
    rw [show (zk e (k u))⁻¹ - (zv e (k u) + zk e (k u)) / (2 * zk e (k u)^2) +
      (zv e (k u) * zk e (k u)) / (3 * zk e (k u)^3) =
      (3 * zk e (k u) - zv e (k u)) * zk e (k u) / (6 * zk e (k u)^3) by field_simp [w.ne']; ring]
    exact div_nonneg (qai (by linarith [K.2.1,K.2.2.1]) w.le) aN.le
   simp only [rosF,w.ne',↓reduceIte]; exact qai (qai b4 (h1 u J).2.2.2.2.le) (q1 hp.1.1 hp.1.2).le
 have aa:=ah.trans aS
 rw [q5 a0 (fun q hq => by rw [an q hq]), show ∫⁻ q in E,ofReal (detIn ((q 0,q 1),q 2)) =
   ∫⁻ p in zA,∫⁻ s in Ioc 0 (β p),ofReal (detIn (p,s)) from
   zcw zA (measurableSet_Ioo.prod q7) Q W,
  q5 (s:=zA) (measurableSet_Ioo.prod q7) aj,
  ← qa4 (z8 ar) Y,← ENNReal.ofReal_one] at aa
 exact (ENNReal.ofReal_le_ofReal_iff (q6 Y)).mp aa
private lemma zdS {i : Set qa} (w : qd i) (af : volume i = 1)
  {ae a8 Hbar δ : ℝ} (l : 0 < ae) (G : 0 < a8)
  (Z : closedBall (0 : qa) ae ⊆ i)
  (Q : i ⊆ closedBall (0 : qa) a8)
  (ap : 0 ≤ δ) (ao : δ ≤ 1 / 100)
  (hH : ∀ y ∈ frontier i,|meanCurvature i y - Hbar| ≤ δ) :
  (159 : ℝ) / 100 ≤ Hbar ∧ Hbar ≤ (172 : ℝ) / 100 ∧
  (1 : ℝ) / 2 ≤ Hbar⁻¹ ∧ Hbar⁻¹ ≤ 1 ∧
  zw (zn i) ≤ 6 ∧
  (∀ y ∈ frontier i,0 ≤ zv i y ∧ zv i y ≤ zk i y ∧ zk i y ≤ 4) ∧
  zw (fun u => (zk i (zj i u) - zv i (zj i u))^2 * zn i u) ≤
   400 * δ:=by
 rcases zaE w l Z Q with ⟨_,ag,_,_,_,au,Y,B,ad⟩; rcases zaV w l G Z Q with ⟨P,_,_,_,_,_⟩
 set ρ:=zs i; set K:=zj i; set ν:=zg i
 have e : qc ⊆ {x | x ≠ 0}:=fun u k h0 => by simp [h0] at k
 have T:=zeV w af l Z Q; have a3:=zeW w l G Z Q; have ar:=zeX w l G Z Q; set Hm:=Hbar - δ
 set Hp:=Hbar + δ
 have o : ∀ y ∈ frontier i,Hm ≤ meanCurvature i y ∧ meanCurvature i y ≤ Hp:=fun y hy =>
  ⟨by linarith [(abs_le.mp (hH y hy)).1],by linarith [(abs_le.mp (hH y hy)).2]⟩
 have S : qr (fun u => ρ u^3) (qc) := (Y.continuousOn.mono e).pow 3
 have U : qr (fun u => meanCurvature i (K u) * ρ u^3)
   (qc) :=
  ((z7 w).1.comp (B.continuousOn.mono e) fun u k => (P u k).2.1).mul S
 have J : qr (zn i) (qc):=fun u k =>
  ((((Y.contDiffAt (isOpen_ne.mem_nhds (e k))).continuousAt.pow 2).div
   (continuousAt_id.inner (ad.contDiffAt (isOpen_ne.mem_nhds (e k))).continuousAt)
   (qaH (div_pos l G) (P u k).2.2.1).ne')).continuousWithinAt
 have a6 : qr (fun u => zP i (K u) * zn i u)
   (qc) :=
  ((z7 w).2.1.comp (B.continuousOn.mono e) fun u k => (P u k).2.1).mul J
 set A:=zw (zn i)
 have am : 3 * Hm ≤ A:=by
  have hm : zw (fun u => Hm * ρ u^3) ≤ zw (fun u => meanCurvature i (K u) * ρ u^3) :=
   zba (continuousOn_const.mul S) U fun u k => qv (o _ (P u k).2.1).1
     (pow_nonneg (l.le.trans (ag u (e k)).1) 3)
  rw [zbX,T,← a3] at hm; linarith
 have a7 : A ≤ 3 * Hp:=by
  have hm : zw (fun u => meanCurvature i (K u) * ρ u^3) ≤ zw (fun u => Hp * ρ u^3) :=
   zba U (continuousOn_const.mul S) fun u k => qv (o _ (P u k).2.1).2
     (pow_nonneg (l.le.trans (ag u (e k)).1) 3)
  rw [zbX,T,← a3] at hm; linarith
 have al : 0 ≤ A:=q6 (by
  exact q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) fun p hp =>
   qai (P _ (by simp [(zB _ _).1])).2.2.2.2.le (q1 hp.1.1 hp.1.2).le)
 have X : 4 * pi ≤ Hp^2 * A:=by
  have hm : zw (fun u => zP i (K u) * zn i u) ≤ zw (fun u => Hp^2 * zn i u) :=
   zba a6 (continuousOn_const.mul J) fun u k => by
   have av:=(P u k).2.1; have r:=zX w av; have az : 0 ≤ meanCurvature i (K u):=r.1.trans r.2.1
   have ai : zP i (K u) ≤ Hp^2 := r.2.2.2.2.2.1.trans (qaJ az (o _ av).2 2)
   exact qv ai (P u k).2.2.2.2.le
  rwa [ar,zbX] at hm
 have V : 0 < Hp:=by
  have aJ : 0 < 4 * pi:=by positivity
  have aH : 0 < A:=qaI al fun h0 => by
   rw [← h0,qal] at X; linarith
  linarith
 have aG : (161 : ℝ) / 100 ≤ Hp:=by
  have h3 : 4 * pi ≤ 3 * Hp^3:=by nlinarith [qE Hp]
  have aJ:=pi_gt_d2; by_contra aq; push Not at aq
  have aL : Hp^3 < ((161 : ℝ) / 100)^3:=pow_lt_pow_left₀ aq V.le (by norm_num); linarith
 have j : 0 < Hm:=by linarith
 have W:=zeZ w af l G Z Q (by linarith) (fun y hy => (o y hy).1)
 let defF : qa → ℝ:=fun u => (zk i (K u) - zv i (K u))^2 * zn i u; set D:=zw defF
 have M : qr defF (qc) := ((((z7 w).2.2.2.comp (B.continuousOn.mono e) fun u k => (P u k).2.1).sub
   ((z7 w).2.2.1.comp (B.continuousOn.mono e) fun u k => (P u k).2.1)).pow 2).mul J
 have a0 : D ≤ (96 * Hp^3 / Hm) * δ:=by
  let rosF : qa → ℝ:=fun u =>
   let k1:=zv i (K u); let k2:=zk i (K u)
   if k2 = 0 then 0 else
    (k2⁻¹ - (k1 + k2) / (2 * k2^2) + (k1 * k2) / (3 * k2^3)) * zn i u
  have a2 : ∀ u ∈ qc,
    rosF u ≤ (3 * Hm)⁻¹ * zn i u - (48 * Hp^3)⁻¹ * defF u:=fun u k => by
   have r:=zX w (P u k).2.1; set k1:=zv i (K u); set k2:=zk i (K u); set H:=meanCurvature i (K u)
   have aO : Hm ≤ H:=(o _ (P u k).2.1).1; have aY : H ≤ Hp:=(o _ (P u k).2.1).2
   have ab : Hm ≤ k2:=by linarith [r.2.2.1,r.2.2.2.1]
   have N : 0 < k2:=qaH j ab
   have aF : k2 ≤ 2 * Hp:=by linarith [r.1,r.2.2.2.1]
   have aj : 0 < H:=qaH j aO
   have ay : (k2⁻¹ - (k1 + k2) / (2 * k2^2) + (k1 * k2) / (3 * k2^3)) =
     (3 * H)⁻¹ - (k2 - H)^2 / (3 * H * k2^2):=by
    have a4 : k1 = 2 * H - k2:=by dsimp only [k1,k2,H]; unfold zv zk; ring
    rw [a4]; field_simp [N.ne',aj.ne']; ring
   have aw : (k2 - H)^2 = (k2 - k1)^2 / 4:=by
    have a4 : k1 = 2 * H - k2:=by dsimp only [k1,k2,H]; unfold zv zk; ring
    rw [a4]; ring
   have aE : (3 * H)⁻¹ ≤ (3 * Hm)⁻¹:=inv_anti₀ (by positivity) (by linarith)
   have aD : (48 * Hp^3)⁻¹ * (k2 - k1)^2 ≤ (k2 - H)^2 / (3 * H * k2^2):=by
    have ax : 12 * H * k2^2 ≤ 48 * Hp^3:=by
     have aU : k2^2 ≤ 4 * Hp^2:=by nlinarith
     nlinarith [qE k2]
    rw [aw,show ((k2 - k1)^2 / 4) / (3 * H * k2^2) = (k2 - k1)^2 / (12 * H * k2^2) by ring,
     show (48 * Hp^3)⁻¹ * (k2 - k1)^2 = (k2 - k1)^2 / (48 * Hp^3) by ring]
    exact div_le_div_of_nonneg_left (qE _) (by positivity) ax
   simp only [rosF,k2,N.ne',↓reduceIte,defF]; rw [ay]; nlinarith [(P u k).2.2.2.2.le]
  have a9 : qr rosF (qc):=by
   have a5:=(z7 w).2.2.1.comp (B.continuousOn.mono e) fun u k => (P u k).2.1
   have O:=(z7 w).2.2.2.comp (B.continuousOn.mono e) fun u k => (P u k).2.1
   have N : ∀ u ∈ qc,0 < zk i (K u):=fun u k => by
    have r:=zX w (P u k).2.1; linarith [r.2.2.1,r.2.2.2.1,(o _ (P u k).2.1).1]
   refine ContinuousOn.congr ((((O.inv₀ fun u k => (N u k).ne').sub
    ((a5.add O).div (continuousOn_const.mul (O.pow 2))
     fun u k => (mul_pos two_pos (pow_pos (N u k) 2)).ne')).add
    ((a5.mul O).div (continuousOn_const.mul (O.pow 3))
     fun u k => (mul_pos (by norm_num : (0 : ℝ) < 3) (pow_pos (N u k) 3)).ne')).mul J) fun u k => by
    simp [rosF,(N u k).ne']
  have hm:=zba a9 ((continuousOn_const.mul J).sub (continuousOn_const.mul M)) a2
  have I : zw (fun u => (3 * Hm)⁻¹ * zn i u - (48 * Hp^3)⁻¹ * defF u) =
    (3 * Hm)⁻¹ * A - (48 * Hp^3)⁻¹ * D:=by
   unfold zw
   have heq : (fun p : ℝ × ℝ => ((3 * Hm)⁻¹ * zn i (zf p.1 p.2) -
      (48 * Hp^3)⁻¹ * defF (zf p.1 p.2)) * sin p.1) =
     fun p => (3 * Hm)⁻¹ * (zn i (zf p.1 p.2) * sin p.1) -
      (48 * Hp^3)⁻¹ * (defF (zf p.1 p.2) * sin p.1):=by ext p; ring
   rw [heq,integral_sub ((z8 J).const_mul _) ((z8 M).const_mul _), qaf,qaf]; rfl
  have aR : 1 ≤ A / (3 * Hm) - D / (48 * Hp^3):=by
   have aK : zw rosF ≤ (3 * Hm)⁻¹ * A - (48 * Hp^3)⁻¹ * D:=I ▸ hm; have aW : 1 ≤ zw rosF:=W
   simp only [div_eq_inv_mul]; linarith
  have aZ : A / (3 * Hm) ≤ Hp / Hm:=by
   rw [div_le_div_iff₀ (by positivity) j]; nlinarith [a7,j]
  have aC : D / (48 * Hp^3) ≤ 2 * δ / Hm:=by
   have : Hp / Hm - 1 = 2 * δ / Hm:=by field_simp [j.ne']; ring
   linarith
  have aQ : 0 < 48 * Hp^3:=by positivity
  calc
   D ≤ 2 * δ / Hm * (48 * Hp^3):=(div_le_iff₀ aQ).mp aC
   _ = (96 * Hp^3 / Hm) * δ:=by ring
 have ac : 3 * Hm^3 - D / 4 ≤ 4 * pi:=by
  have aI : ∀ u ∈ qc,
    Hm^2 * zn i u - (1 / 4) * defF u ≤ zP i (K u) * zn i u:=fun u k => by
   have r:=zX w (P u k).2.1
   have aC : Hm^2 ≤ meanCurvature i (K u)^2 := qaJ j.le (o _ (P u k).2.1).1 2
   have b0 : zP i (K u) = meanCurvature i (K u)^2 -
     (zk i (K u) - zv i (K u))^2 / 4:=by
    have aX : (zk i (K u) - zv i (K u))^2 =
      4 * (meanCurvature i (K u)^2 - zP i (K u)):=r.2.2.2.2.2.2.2.2.1
    linarith
   dsimp only [defF]; nlinarith [(P u k).2.2.2.2.le]
  have hm:=zba ((continuousOn_const.mul J).sub (continuousOn_const.mul M)) a6 aI
  have I : zw (fun u => Hm^2 * zn i u - (1 / 4) * defF u) =
    Hm^2 * A - (1 / 4) * D:=by
   unfold zw
   have heq : (fun p : ℝ × ℝ =>
     (Hm^2 * zn i (zf p.1 p.2) - (1 / 4) * defF (zf p.1 p.2)) * sin p.1) =
     fun p => Hm^2 * (zn i (zf p.1 p.2) * sin p.1) -
      (1 / 4) * (defF (zf p.1 p.2) * sin p.1):=by ext p; ring
   rw [heq,integral_sub ((z8 J).const_mul _) ((z8 M).const_mul _), qaf,qaf]; rfl
  have aK : Hm^2 * A - (1 / 4) * D ≤ 4 * pi:=ar ▸ I ▸ hm; nlinarith [am,qE Hm]
 rcases zeY ap ao rfl rfl j V a7 a0 X ac with ⟨aB,aA,aN,aM,aP,_hHp2,ak⟩
 refine ⟨aB,aA,aN,aM,aP,fun y hy => ?_,ak⟩
 have r:=zX w hy
 exact ⟨r.1,r.2.1.trans r.2.2.1,by linarith [r.2.2.2.1,(o y hy).2]⟩
private lemma ze0 {K : Set qa} (D : qd K) (aN : ∀ y ∈ frontier K,zk K y ≤ 4)
  {k yW : qa} (T : k ∈ frontier K) (aP : yW ∈ K)
  (aw : ∀ z ∈ K,inner ℝ (z - k) (-zg K k) ≤ inner ℝ (yW - k) (-zg K k)) :
  (1 : ℝ) / 6 < inner ℝ (yW - k) (-zg K k):=by
 set i:=zg K k; have G : ‖i‖ = 1:=zD D T; let h : qa → ℝ:=fun z => inner ℝ (z - k) (-i)
 have al : ∀ z ∈ K,0 ≤ h z:=fun z hz => by
  dsimp [h]; rw [qN]; linarith [zaC D T hz]
 have a9 : K.Nonempty:=⟨yW,aP⟩; have aH : Continuous h:=(continuous_id.sub qx).inner qx; set W:=h yW
 by_contra aF; push Not at aF
 rcases za6 G with ⟨e,_,he,_,_,a2,_⟩
 let gf : qa → ℝ:=fun z => inner ℝ (z - k) e + 5 * (h z - W / 2)^2
 have am : Continuous gf := ((continuous_id.sub qx).inner qx).add
   (continuous_const.mul ((aH.sub qx).pow 2))
 rcases D.1.exists_isMaxOn a9 am.continuousOn with ⟨zs,O,A⟩
 have M : zs ∈ frontier K:=by
  refine ⟨subset_closure O,fun ay => ?_⟩
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ay) with ⟨ε,aO,hb⟩
  have hm : zs + (ε / 2) • e ∈ K:=qa2 (hb (by
   rw [mem_ball,qaA,add_sub_cancel_left,qat,he,qak, qC (half_pos aO).le]; linarith))
  have aS : gf (zs + (ε / 2) • e) ≤ gf zs:=A hm
  have aU : h (zs + (ε / 2) • e) = h zs:=by
   dsimp [h]; rw [show zs + (ε / 2) • e - k = (zs - k) + (ε / 2) • e by abel,
    qH,qy,qN,qN,a2,neg_zero,qal,qam]
  have bb : gf (zs + (ε / 2) • e) = gf zs + ε / 2:=by
   dsimp [gf]; rw [aU,show zs + (ε / 2) • e - k = (zs - k) + (ε / 2) • e by abel,
    qH,qy,qt,he,one_pow,qak]
   ring
  linarith
 set a:=10 * (h zs - W / 2)
 have av : |a| ≤ 5 / 6:=by
  rw [abs_le]; have h1 : 0 ≤ h zs:=al zs O; have h2 : h zs ≤ W:=aw zs O; have h3 : W ≤ 1 / 6:=aF
  dsimp only [a]; constructor <;> linarith
 let V : qa:=e - a • i
 have a5 : ‖V‖^2 = 1 + a^2:=by
  have b0 : V = (1 : ℝ) • e + (-a) • i:=by simp [V,sub_eq_add_neg]
  rw [b0,zaU he G a2]; ring
 have o : 0 < ‖V‖:=by
  have : 0 < ‖V‖^2:=by rw [a5]; positivity
  nlinarith [qD V]
 have ax : ‖V‖^2 ≤ 61 / 36:=by
  have : a^2 ≤ (5 / 6 : ℝ)^2:=sq_le_sq.mpr (by rw [qaw (by norm_num : (0 : ℝ) ≤ 5 / 6)]; exact av)
  linarith
 have H : ∀ d : qa,
   gf (zs + d) = gf zs + inner ℝ d V + 5 * inner ℝ d (-i)^2:=by
  intro d
  have aV : h (zs + d) = h zs + inner ℝ d (-i):=by
   dsimp [h]; rw [show zs + d - k = (zs - k) + d by abel,qH]
  dsimp [gf,V,a]
  rw [aV,show zs + d - k = (zs - k) + d by abel,qH,
   qK,qz,qN]
  ring
 set j:=zg K zs; have S : ‖j‖ = 1:=zD D M; rcases D.2.2.2 zs M with ⟨U,g,hg⟩
 have N : ∀ u : qa,inner ℝ u j = 0 → inner ℝ u V = 0:=by
  intro u hu; rcases za8 D M hg hu with ⟨B,l,I,J,_,an⟩
  let f : ℝ → ℝ:=fun t => -gf (zs + (t • u + B t • j))
  have P : qj (fun t => t • u + B t • j) u 0:=by
   have b7 : qj (fun t : ℝ => t • u) u 0:=by
    simpa only [one_smul] using (qV (0 : ℝ)).smul_const u
   have b3:=b7.add ((zM l).hasDerivAt.smul_const j); rwa [J,qap,qam] at b3
  have aa : qj f (-inner ℝ u V) 0:=by
   have a0 : f = fun t => -(gf zs + inner ℝ (t • u + B t • j) V +
     5 * inner ℝ (t • u + B t • j) (-i)^2):=funext fun t => by dsimp only [f]; rw [H]
   rw [a0]
   have h1 : qj (fun t => inner ℝ (t • u + B t • j) V) (inner ℝ u V) 0:=by
    simpa using P.inner ℝ (qZ (0 : ℝ) V)
   have h2 : qj (fun t => inner ℝ (t • u + B t • j) (-i)) (inner ℝ u (-i)) 0:=by
    simpa using P.inner ℝ (qZ (0 : ℝ) (-i))
   have h3:=((qZ (0 : ℝ) (gf zs)).add h1).add ((h2.pow 2).const_mul 5)
   refine h3.neg.congr_deriv ?_; simp [I]
  have h0:=zcz aa (by
   filter_upwards [an] with t ht
   have hm : zs + (t • u + B t • j) ∈ K :=
    D.1.isClosed.closure_eq ▸ (by simpa [add_assoc] using ht.1)
   have aE : gf (zs + (t • u + B t • j)) ≤ gf zs:=A hm
   dsimp only [f]; simp only [I,zero_smul,add_zero,neg_le_neg_iff]; exact aE)
  linarith
 have a6 : V = inner ℝ V j • j:=by
  rcases za6 S with ⟨ag,af,au,ar,b5,ae,ad⟩
  have:=zau au ar S b5 ae ad V
  have b6 : inner ℝ V ag = 0:=by rw [qA]; exact N ag ae
  have b2 : inner ℝ V af = 0:=by rw [qA]; exact N af ad
  rw [b6,b2] at this; simpa using this
 have a4 : 0 ≤ inner ℝ V j:=by
  have aX : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),gf (zs + (-t) • j) - gf zs ≤ 0:=by
   filter_upwards [zdE D M] with t ht
   have hm : zs + (-t) • j ∈ K:=by
    rw [neg_smul,← sub_eq_add_neg]; exact qa2 ht
   have aE : gf (zs + (-t) • j) ≤ gf zs:=A hm; linarith
  have a0 : (fun t : ℝ => gf (zs + (-t) • j) - gf zs) =
    fun t => -inner ℝ j V * t + 5 * inner ℝ j (-i)^2 * t^2:=by
   ext t; rw [H]; simp [real_inner_smul_left]; ring
  have aL : qj (fun t : ℝ => gf (zs + (-t) • j) - gf zs) (-inner ℝ j V) 0:=by
   rw [a0]
   refine (((qV (0 : ℝ)).const_mul (-inner ℝ j V)).add
    ((qW 2 (0 : ℝ)).const_mul (5 * inner ℝ j (-i)^2))).congr_deriv ?_
   norm_num
  have:=zbB aL (by simp) aX
  rw [qA] at this; linarith
 have ac : inner ℝ j V = ‖V‖:=by
  have:=qa1 norm a6
  rw [qat,S,qak,qC a4,qA] at this; exact this.symm
 let w : qa:=‖V‖⁻¹ • (a • e + i)
 have X : ‖w‖ = 1:=by
  have aQ : ‖a • e + (1 : ℝ) • i‖^2 = ‖V‖^2:=by
   rw [zaU he G a2,a5]; ring
  have aR : ‖a • e + i‖ = ‖V‖:=by
   rw [qao] at aQ; nlinarith [qD (a • e + i),o]
  rw [qat,qau,norm_norm,aR,qF o.ne']
 have ah : inner ℝ w V = 0:=by
  have aD : inner ℝ i e = 0:=by rwa [qA]
  have aY : inner ℝ e e = 1:=by rw [qt,he,one_pow]
  have ai : inner ℝ i i = 1:=by rw [qt,G,one_pow]
  change inner ℝ (‖V‖⁻¹ • (a • e + i)) (e - a • i) = 0; rw [qy,qH,qK,qK]
  simp only [real_inner_smul_left,real_inner_smul_right,aY,ai,a2,aD]; ring
 have ab : inner ℝ w j = 0:=by
  rw [a6,qz,show inner ℝ V j = ‖V‖ by rw [qA]; exact ac] at ah
  exact (mul_eq_zero.mp ah).resolve_left o.ne'
 have az : inner ℝ w (-i) = -‖V‖⁻¹:=by
  simp [w,inner_neg_right,inner_add_left,real_inner_smul_left,a2, G]
 rcases za8 D M hg ab with ⟨B,l,I,J,a8,an⟩
 have Q : -4 ≤ deriv (deriv B) 0:=by
  have aC:=zaw D M hg w w; rw [zbC ab] at aC; have aA:=zcu D M (v:=w); rw [X,one_pow,qak] at aA
  linarith [a8,aC,aA,aN zs M]
 set c0:=inner ℝ j (-i); let f : ℝ → ℝ:=fun t => -(‖V‖ * B t + 5 * (-‖V‖⁻¹ * t + c0 * B t)^2)
 have ao : qp ℝ qb f 0 := ((contDiffAt_const.mul l).add (contDiffAt_const.mul
   (((contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul l)).pow 2))).neg
 have a1 : deriv f =ᶠ[nhds 0] fun t =>
   -(‖V‖ * deriv B t + 10 * (-‖V‖⁻¹ * t + c0 * B t) * (-‖V‖⁻¹ + c0 * deriv B t)):=by
  filter_upwards [zbk l] with t aq
  have aG : qj (fun r => -‖V‖⁻¹ * r) (-‖V‖⁻¹) t:=by
   simpa using (qV t).const_mul (-‖V‖⁻¹)
  have b8:=aG.add (aq.hasDerivAt.const_mul c0)
  have ak : qj (fun r => -‖V‖⁻¹ * r + c0 * B r) (-‖V‖⁻¹ + c0 * deriv B t) t :=
   aG.add (aq.hasDerivAt.const_mul c0)
  have Y : qj f _ t := ((aq.hasDerivAt.const_mul ‖V‖).add ((ak.pow 2).const_mul 5)).neg
  rw [Y.deriv]; norm_num; ring
 have aI : deriv f 0 = 0:=by rw [a1.self_of_nhds]; dsimp only; rw [I,J]; ring
 have ap : deriv (deriv f) 0 = -(‖V‖ * deriv (deriv B) 0 + 10 * ‖V‖⁻¹^2):=by
  rw [a1.deriv_eq]; have aK:=(zM l).hasDerivAt; have a3:=(zM (zbj l)).hasDerivAt
  have aT : qj (fun t => -‖V‖⁻¹ * t) (-‖V‖⁻¹) 0:=by
   simpa using (qV (0 : ℝ)).const_mul (-‖V‖⁻¹)
  have ha : qj (fun t => 10 * (-‖V‖⁻¹ * t + c0 * B t))
    (10 * (-‖V‖⁻¹ + c0 * deriv B 0)) 0 :=
   ((aT.add (aK.const_mul c0)).const_mul 10)
  have hb : qj (fun t => -‖V‖⁻¹ + c0 * deriv B t) (c0 * deriv (deriv B) 0) 0 :=
   (a3.const_mul c0).const_add (-‖V‖⁻¹)
  have Y : qj (fun t =>
    -(‖V‖ * deriv B t + 10 * (-‖V‖⁻¹ * t + c0 * B t) * (-‖V‖⁻¹ + c0 * deriv B t))) _ 0 :=
   ((a3.const_mul ‖V‖).add (ha.mul hb)).neg
  rw [Y.deriv,I,J]; ring
 have ai:=zdQ ao aI (by
  filter_upwards [an] with t ht
  have hm : zs + (t • w + B t • j) ∈ K :=
   D.1.isClosed.closure_eq ▸ (by simpa [add_assoc] using ht.1)
  have Z : gf (zs + (t • w + B t • j)) ≤ gf zs:=A hm; rw [H] at Z
  simp only [inner_add_left,real_inner_smul_left,ah,ac,az] at Z
  dsimp [f,c0]; rw [I]; linarith)
 rw [ap] at ai
 have h1 : 10 * ‖V‖⁻¹^2 ≤ 4 * ‖V‖:=by nlinarith [Q,o]
 have h2 : 10 ≤ 4 * ‖V‖^3:=by
  have:=qv h1 (qE ‖V‖)
  field_simp [o.ne'] at this; linarith
 have h3 : 100 ≤ 16 * (‖V‖^2)^3:=by nlinarith [o]
 have h4 : (‖V‖^2)^3 ≤ ((61 : ℝ) / 36)^3 := qaJ (qE ‖V‖) ax 3; linarith
private lemma zdT {k : Set qa} (j : qd k) (ay : ∀ y ∈ frontier k,zk k y ≤ 4)
  {i : qa} (o : i ∈ frontier k) :
  closedBall (i - ((1 : ℝ) / 24) • zg k i) ((1 : ℝ) / 24) ⊆ k:=by
 set e:=zg k i; have B : ‖e‖ = 1:=zD j o; let h : qa → ℝ:=fun z => inner ℝ (z - i) (-e)
 have ak : ∀ z ∈ k,0 ≤ h z:=fun z hz => by
  dsimp [h]; rw [qN]; linarith [zaC j o hz]
 have a3 : k.Nonempty:=⟨i,j.1.isClosed.closure_eq ▸ o.1⟩
 have ad : Continuous h:=(continuous_id.sub qx).inner qx
 rcases j.1.exists_isMaxOn a3 ad.continuousOn with ⟨yW,aA,aq⟩; set W:=h yW
 have ar : (1 : ℝ) / 6 < W:=ze0 j ay o aA (fun z hz => aq hz)
 have H : IsCompact (frontier k):=j.1.of_isClosed_subset isClosed_frontier
  (frontier_subset_iff_isClosed.mpr j.1.isClosed)
 have M : ∀ z ∈ frontier k,
   ((1 : ℝ) / 12) * (1 - inner ℝ (zg k z) e) ≤ h z:=by
  let bf : qa → ℝ:=fun z => h z - ((1 : ℝ) / 12) * (1 - inner ℝ (zg k z) e)
  have af : qr (zg k) (frontier k):=by
   intro y hy; rcases j.2.2.2 y hy with ⟨U,g,hg⟩; rcases zaM hg with ⟨aj,ag,a0⟩
   have am : qs (fun z => ‖gradient g z‖⁻¹ • gradient g z) y :=
    (zbm hg.2.2.1 (zZ hg) 0).1.continuousAt
   refine am.continuousWithinAt.congr_of_eventuallyEq ?_ (zae j hy hg)
   filter_upwards [qac (aj.mem_nhds ag),qab] with z hz aQ
   exact zae j aQ (a0 z hz)
  have ao : qr bf (frontier k) := ad.continuousOn.sub (continuousOn_const.mul
    (continuousOn_const.sub (af.inner qw)))
  rcases H.exists_isMinOn ⟨i,o⟩ ao with ⟨zs,u,G⟩; set l:=zg k zs; have ac : ‖l‖ = 1:=zD j u
  let w : qa:=zE l e; have hw : inner ℝ w l = 0:=zaq ac e; rcases j.2.2.2 zs u with ⟨U,g,hg⟩
  rcases zaM hg with ⟨aj,ag,a0⟩; rcases za8 j u hg hw with ⟨ψ,a2,V,ae,_,aL⟩
  let I : ℝ → qa:=fun t => zs + t • w + ψ t • l
  have J : qj I w 0:=by
   have hc : qj I (w + deriv ψ 0 • l) 0 := (zac zs w 0).add ((zM a2).hasDerivAt.smul_const l)
   rwa [ae,qap,qam] at hc
  let N : qa → qa:=fun z => ‖gradient g z‖⁻¹ • gradient g z
  have aO : qi N (fderiv ℝ N zs) zs := (zbm hg.2.2.1 (zZ hg) 0).1
  have ab : qj (fun t => N (I t)) (zp k zs w) 0:=by
   rw [zcs j u hg hw]
   have b0 : qi N (fderiv ℝ N zs) (I 0):=by simp [I,V]; exact aO
   exact b0.comp_hasDerivAt 0 J
  have aa : (fun t => h (I t) - ((1 : ℝ) / 12) * (1 - inner ℝ (N (I t)) e)) =ᶠ[nhds 0]
    fun t => bf (I t):=by
   filter_upwards [aL,J.continuousAt.preimage_mem_nhds
    (by simp [I,V]; exact aj.mem_nhds ag)] with t htf htU
   dsimp only [bf,N]; rw [zae j htf (a0 _ htU)]
  have an : qj (fun t => bf (I t))
    (inner ℝ w (-e) + ((1 : ℝ) / 12) * inner ℝ (zp k zs w) e) 0:=by
   have aJ : qj (fun t => h (I t)) (inner ℝ w (-e)) 0:=by
    have aM:=(J.sub_const i).inner ℝ (qZ (0 : ℝ) (-e))
    rw [inner_zero_right,zero_add] at aM; exact aM
   have aH : qj (fun t => inner ℝ (N (I t)) e)
     (inner ℝ (zp k zs w) e) 0:=by
    simpa using ab.inner ℝ (qZ (0 : ℝ) e)
   have aC:=aJ.sub (((qZ (0 : ℝ) (1 : ℝ)).sub aH).const_mul ((1 : ℝ) / 12))
   have ah : qj (fun t => h (I t) - ((1 : ℝ) / 12) * (1 - inner ℝ (N (I t)) e))
     (inner ℝ w (-e) + ((1 : ℝ) / 12) * inner ℝ (zp k zs w) e) 0:=by
    refine aC.congr_deriv ?_; ring
   exact ah.congr_of_eventuallyEq aa.symm
  have h0:=zcz an (by
   filter_upwards [aL] with t ht; simpa [I,V] using G ht)
  have aS : inner ℝ w (-e) = -‖w‖^2:=by
   have aE : e = w + inner ℝ l e • l:=by simp [w,zad]
   rw [qN]; conv_lhs => rw [aE]
   rw [qI,qz,hw,qal,qam, qt]
  have aZ : inner ℝ (zp k zs w) e = inner ℝ (zp k zs w) w:=by
   conv_lhs => rw [show e = w + inner ℝ l e • l by simp [w,zad]]
   rw [qI,qz,zaD j u w,qal,qam]
  rw [aS,aZ] at h0
  have b5 : inner ℝ (zp k zs w) w ≤ 4 * ‖w‖^2 := (zcu j u).trans (qv (ay zs u) (qE ‖w‖))
  have aT : w = 0:=norm_eq_zero.mp (by nlinarith [qD w])
  have Z : e = inner ℝ l e • l:=sub_eq_zero.mp (show e - _ = 0 from aT)
  have a8 : |inner ℝ l e| = 1:=by
   have:=qa1 norm Z
   rw [B,qat,ac,qak,qB] at this; exact this.symm
  have a9 : 0 ≤ bf zs:=by
   rcases eq_or_eq_neg_of_abs_eq a8 with hc1 | hc1
   · dsimp [bf]; rw [hc1,sub_self,qal,qan]; exact ak zs (j.1.isClosed.closure_eq ▸ u.1)
   · have X : l = -e:=by rw [Z,hc1,neg_one_smul,neg_neg]
     have aY : W ≤ h zs:=by
      have:=zaC j u aA
      change inner ℝ (yW - zs) l ≤ 0 at this
      rw [X,show yW - zs = (yW - i) - (zs - i) by abel,qJ] at this; dsimp [W,h]; linarith
     dsimp [bf]; rw [hc1]; linarith [ar]
  intro z hz
  have:=a9.trans (G hz); dsimp [bf] at this; linarith
 let c : qa:=i - ((1 : ℝ) / 24) • e
 have al : ∀ z ∈ frontier k,(1 : ℝ) / 24 ≤ ‖z - c‖:=by
  by_contra aG; push Not at aG
  rcases aG with ⟨z₀,Y,aw⟩
  rcases H.exists_isMinOn ⟨z₀,Y⟩
   ((continuous_id.sub qx).norm.pow 2).continuousOn with ⟨z₁,hz₁,hz₁_min⟩
  set D:=‖z₁ - c‖
  have Q : D < 1 / 24:=by
   have aW : D^2 ≤ ‖z₀ - c‖^2:=hz₁_min Y; nlinarith [qD (z₁ - c),qD (z₀ - c)]
  set α:=inner ℝ (zg k z₁) e; have K:=zaC j hz₁ (j.1.isClosed.closure_eq ▸ o.1); have aN:=M z₁ hz₁
  by_cases aD : z₁ = c
  · subst aD
    have ba : h c = 1 / 24:=by
     simp [h,c,real_inner_smul_left,B]
    have b4 : ((1 : ℝ) / 24) * α ≤ 0:=by
     rw [show i - c = ((1 : ℝ) / 24) • e by simp [c],qy,
      qA] at K
     exact K
    linarith
  · rcases zdR j hz₁ aD (fun z hz => hz₁_min hz) with ⟨ε,az,hzc,_⟩; set t:=ε * D
    have a5 : |t| < 1 / 24:=by
     have a6 : 0 ≤ D:=qD (z₁ - c); have aX : D < 1 / 24:=Q
     rcases az with rfl | rfl <;> simp only [t,one_mul,neg_one_mul,abs_neg,
       abs_of_nonneg a6] <;> linarith
    have ap : α ≤ 24 * t:=by
     have aR : i - z₁ = ((1 : ℝ) / 24) • e - t • zg k z₁:=by
      calc
       i - z₁ = (i - c) - (z₁ - c):=by abel
       _ = ((1 : ℝ) / 24) • e - t • zg k z₁:=by rw [hzc]; simp [c]
     rw [aR,qJ,qy,qy, qt,zD j hz₁,one_pow,qak, show inner ℝ e (zg k z₁) = α from qA _ _] at K
     linarith
    have aI : h z₁ = 1 / 24 - t * α:=by
     have aP : z₁ - i = t • zg k z₁ - ((1 : ℝ) / 24) • e:=by
      calc
       z₁ - i = (z₁ - c) - (i - c):=by abel
       _ = t • zg k z₁ - ((1 : ℝ) / 24) • e:=by rw [hzc]; simp [c]
     dsimp [h]; rw [aP,qN,qJ,qy, qy,qt,B,one_pow,qak]; ring
    rw [aI] at aN; have aV : t < 1 / 24:=(abs_lt.mp a5).2
    have b1 : 0 < (1 : ℝ) / 12 - t:=by linarith
    have bd:=qu ap b1.le; have aW : 0 < (t - 1 / 24)^2:=sq_pos_of_ne_zero (by linarith); nlinarith
 have O : ball c (1 / 24) ⊆ k:=by
  rcases (Eventually.and (zdE j o)
   (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 24))).exists with ⟨t,hti,ht0,ht1⟩
  let p0 : qa:=i - t • e
  have T : p0 ∈ ball c (1 / 24):=by
   rw [mem_ball,qaA, show p0 - c = ((1 : ℝ) / 24 - t) • e by simp [p0,c]; module,
    qat,B,qak,qC (by linarith)]
   linarith
  intro x hx; by_contra aB; let S : Set ℝ:={r : ℝ | r ∈ Icc 0 1 ∧ p0 + r • (x - p0) ∈ k}
  have au : S.Nonempty:=⟨0,⟨le_rfl,zero_le_one⟩,by simpa using qa2 hti⟩
  have P : BddAbove S:=⟨1,fun _ hr => hr.1.2⟩
  have av : IsClosed S:=isClosed_Icc.inter
   (j.1.isClosed.preimage (continuous_const.add (continuous_id.smul qx)))
  have hm:=av.csSup_mem au P; set r0:=sSup S
  have A : r0 < 1:=qaI hm.1.2 fun h1 => aB (by simpa [h1] using hm.2)
  have aK : p0 + r0 • (x - p0) ∈ frontier k:=by
   refine ⟨subset_closure hm.2,fun hi => ?_⟩
   have am : qs (fun r : ℝ => p0 + r • (x - p0)) r0 := (zac p0 (x - p0) r0).continuousAt
   rcases Metric.mem_nhds_iff.mp (am.preimage_mem_nhds (isOpen_interior.mem_nhds hi)) with ⟨ε,az,hb⟩
   let r1:=min 1 (r0 + ε / 2)
   have ai : r1 ∈ S:=⟨⟨hm.1.1.trans (le_min A.le (by linarith)),qaE _ _⟩, qa2 (hb (by
     rw [mem_ball,qaC,qaw (sub_nonneg.mpr (le_min A.le (by linarith)))]
     linarith [qaF 1 (r0 + ε / 2)]))⟩
   linarith [le_csSup P ai,lt_min A (by linarith : r0 < r0 + ε / 2)]
  have a7 : p0 + r0 • (x - p0) ∈ ball c (1 / 24):=by
   have:=(convex_ball c ((1 : ℝ) / 24)) T hx (show 0 ≤ 1 - r0 by linarith) hm.1.1 (by ring)
   convert this using 1; module
  rw [mem_ball,qaA] at a7; linarith [al _ aK]
 rw [← closure_ball c (by norm_num)]; exact closure_minimal O j.1.isClosed
private lemma ze1 {O : Set qa} (X : qd O) (P : volume O = 1)
  (a0 : closedBall (0 : qa) ((1 : ℝ) / 24) ⊆ O) :
  O ⊆ closedBall (0 : qa) 5000:=by
 intro y hy; rw [qO,qaB]; by_contra a1; push Not at a1
 set L:=‖y‖
 have W : 0 < L:=by linarith
 let k : qa:=L⁻¹ • y
 have o : ‖k‖ = 1:=by
  rw [qat,qau,qC W.le,qF W.ne']
 rcases za6 o with ⟨j,e,w,r,N,V,U⟩
 let A : qa →L[ℝ] qa := (proj (0 : Fin 3)).smulRight j + (proj (1 : Fin 3)).smulRight e +
  (proj (2 : Fin 3)).smulRight k
 have M : |A.det| = 1:=by
  rw [zcn,show A (zh 0) = j by simp [A,zh],
   show A (zh 1) = e by simp [A,zh],
   show A (zh 2) = k by simp [A,zh]]
  exact zeO w r o N V U
 have K : Function.Injective A:=by
  intro u v Y
  have h : A (u - v) = 0:=by rw [map_sub,Y,sub_self]
  have a5 : inner ℝ e j = 0:=by rwa [qA]
  have a3 : inner ℝ k j = 0:=by rwa [qA]
  have a2 : inner ℝ k e = 0:=by rwa [qA]
  have h0:=qa1 (fun z => inner ℝ z j) h; have h1:=qa1 (fun z => inner ℝ z e) h
  have h2:=qa1 (fun z => inner ℝ z k) h
  simp [A,inner_add_left,real_inner_smul_left, w,r,o,N,V,U,a5,a3,a2] at h0 h1 h2
  ext i; fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith
  · change u 2 = v 2; linarith
 let B : Set qa:={q | q 0 ∈ Icc (-(1 / 96 : ℝ)) (1 / 96) ∧
  q 1 ∈ Icc (-(1 / 96 : ℝ)) (1 / 96) ∧ q 2 ∈ Icc 0 (L / 2)}
 have D : ql B:=by
  have p0:=(qaZ 2 (fun _ : Fin 3 => ℝ) 0).measurable
  have p1:=(qaZ 2 (fun _ : Fin 3 => ℝ) 1).measurable
  have p2:=(qaZ 2 (fun _ : Fin 3 => ℝ) 2).measurable
  exact (measurableSet_Icc.preimage p0).inter
   ((measurableSet_Icc.preimage p1).inter (measurableSet_Icc.preimage p2))
 have G : A '' B ⊆ O:=by
  rintro _ ⟨q,⟨T,S,Q⟩,rfl⟩; let t : ℝ:=q 2 / L; have Z : 0 ≤ t:=div_nonneg Q.1 W.le
  have a9 : t ≤ 1 / 2:=by rw [div_le_iff₀ W]; linarith [Q.2]
  let z : qa:=(1 - t)⁻¹ • (q 0 • j + q 1 • e)
  have I : z ∈ O:=a0 (by
   rw [qO,qaB,qat, qC (inv_nonneg.mpr (by linarith))]
   have aa : ‖q 0 • j + q 1 • e‖^2 ≤ (1 / 48 : ℝ)^2:=by
    rw [zaU w r N]; nlinarith [T.1,T.2,S.1,S.2]
   have a7 : (1 - t)⁻¹ ≤ 2:=by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
   nlinarith [qD (q 0 • j + q 1 • e)])
  have J:=X.2.1 I hy (by linarith : 0 ≤ 1 - t) Z (by ring)
  have heq : (1 - t) • z + t • y = A q:=by
   have h1 : (1 - t) • z = q 0 • j + q 1 • e:=by
    dsimp [z]; rw [qaq,qG (by linarith : 1 - t ≠ 0),qao]
   have h2 : t • y = q 2 • k:=by simp [t,k,smul_smul,div_eq_mul_inv]
   rw [h1,h2]; simp [A]
  rwa [heq] at J
 have H:=MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
  volume D (fun _ _ => A.hasFDerivAt.hasFDerivWithinAt)
  K.injOn (fun _ => (1 : ENNReal))
 simp only [MeasureTheory.setLIntegral_one,M,ENNReal.ofReal_one,mul_one] at H
 have l : volume B ≤ 1:=by
  rw [← H,← P]; exact qa3 G
 rw [zdK (-(1 / 96)) (1 / 96) (-(1 / 96)) (1 / 96) 0 (L / 2)
  (by norm_num) (by norm_num) (by linarith),← ENNReal.ofReal_one] at l
 linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp l]
private lemma zdU {s : ℝ} (j : 0 ≤ s) (k : s ≤ 2 * pi / 3) :
  (2 / 5 : ℝ) * s ≤ sin s:=by
 rcases le_or_gt s (pi / 2) with h | h
 · have l : (2 / 5 : ℝ) ≤ 2 / pi:=by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_d2]
   exact (qv l j).trans (Real.mul_le_sin j h)
 · have e : sin (2 * pi / 3) ≤ sin s:=by
    rw [← sin_pi_sub s,← sin_pi_sub (2 * pi / 3)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
   have i : sin (2 * pi / 3) = sqrt 3 / 2:=by
    rw [← sin_pi_sub,show pi - 2 * pi / 3 = pi / 3 by ring,
     Real.sin_pi_div_three]
   have r : (21 / 25 : ℝ) ≤ sqrt 3 / 2:=by
    have:=le_sqrt_of_sq_le (show ((42 : ℝ) / 25)^2 ≤ 3 by norm_num); linarith
   have o : (2 / 5 : ℝ) * (2 * pi / 3) ≤ sin (2 * pi / 3):=by
    rw [i]; linarith [pi_lt_d2]
   exact ((qu k (by norm_num)).trans o).trans e
private lemma ze2 {f : qa → ℝ} (I : qo ℝ qb f {x : qa | x ≠ 0}) :
  ∃ c : ℝ,zw (fun u => (f u - c)^2) ≤
   600 * zw (fun u => ‖fderiv ℝ f u‖^2):=by
 have j : ∀ {h : qa → ℝ},qr h (qc) →
   zw h = zb h:=by
  intro h hh
  have O : ∀ θ J,zf θ J = za θ J:=fun θ J => by
   ext i; fin_cases i <;> simp [zf,za,zH,zQ,zc]
  have X : IntegrableOn
    (fun p : ℝ × ℝ => h (zf p.1 p.2) * sin p.1) zA :=
   z8 hh
  unfold zw zA zb; change ∫ p in Ioo 0 pi ×ˢ Ioo 0 (2 * pi),_ ∂volume.prod volume = _
  rw [setIntegral_prod _ X]
  simp_rw [← q4, ← qaP pi_pos.le, ← qaP (mul_pos two_pos pi_pos).le, O,qaN]
 have o : qo ℝ qb zd zx:=fun x D => by
  have k : x ≠ 0:=fun A => by simp [zx,A] at D; norm_num at D
  exact (((contDiffAt_id.norm ℝ k).inv (norm_ne_zero_iff.mpr k)).smul
   contDiffAt_id).contDiffWithinAt
 have l : MapsTo zd zx {x : qa | x ≠ 0}:=fun x D A => by
  have k : x ≠ 0:=fun h => by simp [zx,h] at D; norm_num at D
  have:=zG.mp (zW k)
  simp [A] at this
 let g : qa → ℝ:=fun x => f (zd x)
 have T : zq g:=⟨I.comp o l,fun t u e ht => by
  have G : 0 < t:=by linarith
  dsimp [g,zd]
  rw [qat,qB,qav G,zG.mp e,qak, qaq,qF G.ne',qao,inv_one,qao]⟩
 let c : ℝ:=(4 * pi)⁻¹ * zb g; let w : qa → ℝ:=fun x => g x - c
 have Z : zq w := ⟨T.1.sub contDiffOn_const,fun t u e ht => by dsimp [w]; rw [T.2 t u e ht]⟩
 have K : zb w = 0:=by
  rw [zbu T.continuousOn_sphere qw, show (fun _ : qa => c) = fun _ => c * 1 by ext; ring,zK,za2]
  dsimp [c]; field_simp [pi_ne_zero]; ring
 have Q : ∀ u ∈ qc,g u = f u:=fun u e => by
  dsimp [g,zd]; rw [zG.mp e,inv_one,qao]
 have S : ∀ u ∈ qc,‖fderiv ℝ w u‖ ≤ ‖fderiv ℝ f u‖:=by
  intro u e; have r : ‖u‖ = 1:=zG.mp e
  have k : u ≠ 0:=fun A => by simp [A] at r
  have M:=zbM k
  have U : zd u = u:=by simp [zd,r]
  have W : qi f (fderiv ℝ f u) (zd u):=by
   rw [U]; exact ((I.contDiffAt (isOpen_ne.mem_nhds k)).differentiableAt (by simp)).hasFDerivAt
  have V : qi w ((fderiv ℝ f u).comp (‖u‖⁻¹ • qh -
     ((‖u‖^2)⁻¹ • innerSL ℝ (‖u‖⁻¹ • u)).smulRight u)) u:=by
   exact (W.comp u M).sub_const c
  rw [V.fderiv]
  refine qaU _ (qD _) fun v => ?_
  refine (le_opNorm (fderiv ℝ f u) _).trans (qu ?_ (qD _))
  simp only [r,inv_one,one_pow,one_smul]; change ‖v - inner ℝ u v • u‖ ≤ ‖v‖
  have N : ‖v - inner ℝ u v • u‖^2 = ‖v‖^2 - inner ℝ u v^2:=by
   rw [norm_sub_sq_real,qat,qB,r,qak,sq_abs, qM,qA v u]; ring
  exact le_of_sq_le_sq (by linarith [N,qE (inner ℝ u v)]) (qD v)
 have Y : qr f (qc) := I.continuousOn.mono fun u e A => by simp [A] at e
 have B : qr (fun u => ‖fderiv ℝ f u‖) (qc):=fun u e => ((zaZ (I.contDiffAt (isOpen_ne.mem_nhds
   fun A => by simp [A] at e))).continuousAt.norm).continuousWithinAt
 have H : qr (fun u => ‖fderiv ℝ w u‖) (qc):=fun u e =>
  (((Z.contDiffAt2 (zbg e)).fderiv_right (m:=1) (by norm_num)).continuousAt.norm).continuousWithinAt
 refine ⟨c,?_⟩
 rw [j (h:=fun u => (f u - c)^2) ((Y.sub qw).pow 2),
  zT (g:=fun u => w u^2) (fun u e => by dsimp only [w]; rw [Q u e]),
  j (h:=fun u => ‖fderiv ℝ f u‖^2) (B.pow 2)]
 have hp:=zeN Z K
 have P : zb (fun u => ‖fderiv ℝ w u‖^2) ≤ zb (fun u => ‖fderiv ℝ f u‖^2) :=
  zas (H.pow 2) (B.pow 2) fun u e =>
   sq_le_sq' (by linarith [qD (fderiv ℝ w u),qD (fderiv ℝ f u)]) (S u e)
 have a1 : 0 ≤ zb (fun u => ‖fderiv ℝ f u‖^2):=zaA fun _ _ => qE _; linarith
private lemma zdV (θ₁ e φ₁ i : ℝ) :
  ‖zf θ₁ φ₁ - zf e i‖ ≤ |θ₁ - e| + |sin e| * |φ₁ - i|:=by
 have k : ‖zf θ₁ φ₁ - zf e φ₁‖ ≤ |θ₁ - e|:=by
  have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f:=fun t => zf t φ₁) (C:=1)
   (fun t _ => (zcx t φ₁).hasDerivWithinAt)
   (fun t _ => by rw [(zB t φ₁).2.1]) convex_univ (mem_univ e) (mem_univ θ₁)
  simpa only [norm_eq_abs,one_mul] using this
 have j : ‖zf e φ₁ - zf e i‖ ≤ |sin e| * |φ₁ - i|:=by
  have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f:=fun t => zf e t) (C:=|sin e|)
   (fun t _ => (zcy e t).hasDerivWithinAt)
   (fun t _ => by rw [qat,(zB e t).2.2.1,qak,qB])
   convex_univ (mem_univ i) (mem_univ φ₁)
  simpa only [norm_eq_abs] using this
 exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k j)
private lemma ze3 {Z : qa → qa} (hZ : qo ℝ qb Z {x : qa | x ≠ 0})
  {L E Y : ℝ} (hL : 1 ≤ L) (aU : 0 < Y) (aT : Y ≤ 1)
  (az : ∀ u ∈ qc,‖fderiv ℝ Z u‖ ≤ L)
  (aP : zw (fun u => ‖Z u‖^2) ≤ E)
  (aE : E < (Y / 2)^2 * ((Y / (8 * L))^2 / 400)) :
  ∀ v ∈ qc,‖Z v‖ ≤ Y:=by
 intro v hv; by_contra aR; push Not at aR
 let s : ℝ:=Y / (8 * L)
 have av : 0 < s:=by positivity
 have aM : s ≤ 1 / 8:=by dsimp [s]; rw [div_le_iff₀ (by positivity)]; linarith
 have ay : ∀ u ∈ qc,‖u - v‖ ≤ s → Y / 2 ≤ ‖Z u‖:=by
  intro u hu aJ
  have aK : ‖u‖ = 1:=by simpa using hu
  have au : ‖v‖ = 1:=by simpa using hv
  let K : ℝ → qa:=fun t => v + t • (u - v)
  have a7 : ∀ t ∈ Icc (0 : ℝ) 1,(1 / 2 : ℝ) ≤ ‖K t‖:=fun t ht => by
   have a4:=norm_sub_norm_le v (K t)
   rw [show v - K t = -(t • (u - v)) by dsimp [K]; abel,norm_neg,au,
    qat,qC ht.1] at a4
   have b0 : 0 ≤ t:=ht.1; have aZ : t ≤ 1:=ht.2; have b3 : s ≤ 1 / 8:=aM; nlinarith
  let σ : ℝ → qa:=fun t => ‖K t‖⁻¹ • K t
  have X : ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ d : qa,qj (fun r => Z (σ r)) d t ∧ ‖d‖ ≤ 4 * L * ‖u - v‖:=by
   intro t ht; have ar : (1 / 2 : ℝ) ≤ ‖K t‖:=a7 t ht
   have H : 0 < ‖K t‖:=by linarith
   have ag : K t ≠ 0:=fun h0 => by rw [h0,norm_zero] at H; exact lt_irrefl 0 H
   have ad : qj K (u - v) t:=zac v (u - v) t
   have aN : qj (fun r => ‖K r‖) (inner ℝ (σ t) (u - v)) t:=by
    have ax:=(zdN ag).comp_hasDerivAt t ad; have aw : qj (fun r => ‖K r‖) _ t:=ax
    exact aw.congr_deriv (by simp [σ,real_inner_smul_left])
   have aQ : qj (fun r => ‖K r‖⁻¹) (-(inner ℝ (σ t) (u - v)) / ‖K t‖^2) t := aN.inv H.ne'
   set w:=(-(inner ℝ (σ t) (u - v)) / ‖K t‖^2) • K t + ‖K t‖⁻¹ • (u - v)
   have ao : qj σ w t:=(aQ.smul ad).congr_deriv (by dsimp only [w]; abel)
   have a0 : σ t ∈ qc:=by
    simp [σ,norm_smul,inv_mul_cancel₀ H.ne']
   have af : σ t ≠ 0:=fun h0 => by
    rw [mem_sphere,qaB,h0,norm_zero] at a0; norm_num at a0
   have aS:=(zM (hZ.contDiffAt (isOpen_ne.mem_nhds af))).hasFDerivAt
   have aI : ‖w‖ ≤ 4 * ‖u - v‖:=by
    have h1 : ‖(-(inner ℝ (σ t) (u - v)) / ‖K t‖^2) • K t‖ ≤ 2 * ‖u - v‖:=by
     rw [qat,qB,abs_div,abs_neg,abs_sq]
     have b2 : |inner ℝ (σ t) (u - v)| ≤ ‖u - v‖:=by
      calc
       |inner ℝ (σ t) (u - v)| ≤ ‖σ t‖ * ‖u - v‖:=qag _ _
       _ = ‖u - v‖:=by rw [show ‖σ t‖ = 1 by simpa using a0,one_mul]
     have ai : |inner ℝ (σ t) (u - v)| / ‖K t‖^2 * ‖K t‖ =
       |inner ℝ (σ t) (u - v)| / ‖K t‖:=by field_simp [show ‖K t‖ ≠ 0 by linarith]
     rw [ai,div_le_iff₀ (by linarith)]; nlinarith [qD (u - v)]
    have h2 : ‖‖K t‖⁻¹ • (u - v)‖ ≤ 2 * ‖u - v‖:=by
     rw [qat,qau,norm_norm]
     have aA : ‖K t‖⁻¹ ≤ 2:=by rw [inv_le_comm₀ H (by norm_num)]; norm_num; exact ar
     exact qv aA (qD _)
    exact (qaz _ _).trans (by linarith)
   refine ⟨fderiv ℝ Z (σ t) w,aS.comp_hasDerivAt t ao,?_⟩
   calc
    ‖fderiv ℝ Z (σ t) w‖ ≤ ‖fderiv ℝ Z (σ t)‖ * ‖w‖:=le_opNorm _ _
    _ ≤ L * (4 * ‖u - v‖):=qa5 (az _ a0) aI (qD _) (by linarith)
    _ = 4 * L * ‖u - v‖:=by ring
  have aO:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f:=fun r => Z (σ r)) (f':=fun r => deriv (fun τ => Z (σ τ)) r)
   (s:=Icc 0 1) (C:=4 * L * ‖u - v‖)
   (fun t ht => by rcases X t ht with ⟨d,hd,_⟩; rw [hd.deriv]; exact hd.hasDerivWithinAt)
   (fun t ht => by rcases X t ht with ⟨d,hd,b1⟩; rwa [hd.deriv])
   (convex_Icc 0 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  have aq : σ 0 = v:=by simp [σ,K,au]
  have ap : σ 1 = u:=by simp [σ,K,aK]
  simp only [aq,ap,norm_eq_abs,show |(1 : ℝ) - 0| = 1 by norm_num,mul_one] at aO
  have h4 : 4 * L * ‖u - v‖ ≤ Y / 2:=by
   calc
    4 * L * ‖u - v‖ ≤ 4 * L * s:=qu aJ (by positivity)
    _ = Y / 2:=by dsimp [s]; field_simp [show L ≠ 0 by linarith]; ring
  have a4:=norm_sub_norm_le (Z v) (Z u); rw [norm_sub_rev (Z v) (Z u)] at a4; linarith
 rcases zbE v (by simpa using hv) with ⟨k,l,j,N,rfl⟩
 have aj : ∃ e i A o : ℝ,A < o ∧ Ioo e i ×ˢ Ioo A o ⊆ zA ∧
   (∀ p ∈ Ioo e i ×ˢ Ioo A o,‖zf p.1 p.2 - zf k j‖ ≤ s) ∧
   s^2 / 400 ≤ (∫ θ in Ioo e i,sin θ) * (o - A):=by
  have aF:=pi_gt_d2; have aG:=pi_lt_d2
  by_cases h1 : k ≤ pi / 2
  · let e:=k + s / 4; let i:=k + s / 2
    have U : 0 < e:=by dsimp [e]; linarith [l.1]
    have T : 0 < i:=by dsimp [i]; linarith [l.1]
    have a3 : i < 2 * pi / 3:=by dsimp [i]; linarith
    let B:=s / (2 * i)
    have M : 0 < B:=by positivity
    let A:=if j ≤ pi then j else j - min 1 B; let o:=if j ≤ pi then j + min 1 B else j
    have a5 : o - A = min 1 B:=by by_cases hc : j ≤ pi <;> simp [A,o,hc]
    refine ⟨e,i,A,o,by linarith [lt_min one_pos M],?_,?_,?_⟩
    · rintro ⟨θ,φ⟩ ⟨G,O⟩
      refine ⟨⟨by linarith [G.1],by linarith [G.2]⟩,?_⟩
      by_cases hc : j ≤ pi <;> simp [A,o,hc] at O
      · exact ⟨by linarith [N.1],by linarith [qaE 1 B]⟩
      · exact ⟨by linarith [qaE 1 B],by linarith [N.2]⟩
    · rintro ⟨θ,φ⟩ ⟨G,O⟩
      have ah : |θ - k| ≤ s / 2:=by
       have am : e < θ:=G.1; have al : θ < i:=G.2
       dsimp only [e,i] at am al; exact abs_le.mpr ⟨by linarith,by linarith⟩
      have ak : |φ - j| ≤ B:=by
       by_cases hc : j ≤ pi <;> simp [A,o,hc] at O
       · rw [qav (sub_pos.mpr O.1)]; linarith [qaF 1 B]
       · rw [abs_of_neg (sub_neg.mpr O.2)]; linarith [qaF 1 B]
      have W : |sin k| ≤ i:=by
       rw [qaw (q2 l)]; exact (Real.sin_le l.1).trans (by dsimp [i]; linarith)
      calc
       ‖zf θ φ - zf k j‖
        ≤ |θ - k| + |sin k| * |φ - j|:=zdV θ k φ j
       _ ≤ s / 2 + i * B:=add_le_add ah
         (qa5 W ak (qax _) T.le)
       _ = s:=by dsimp [B]; field_simp [T.ne']; ring
    · have I : (s / 4) * ((2 / 5) * e) ≤ ∫ θ in Ioo e i,sin θ:=by
       calc
        (s / 4) * ((2 / 5) * e)
         = ∫ _ in Ioo e i,(2 / 5 : ℝ) * e:=by
          rw [MeasureTheory.setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Ioo,
           ENNReal.toReal_ofReal (by dsimp [e,i]; linarith),qar]
          dsimp [e,i]; ring
        _ ≤ ∫ θ in Ioo e i,sin θ :=
          setIntegral_mono_on
           (continuous_const.integrableOn_Icc.mono_set qaD)
           (continuous_sin.integrableOn_Icc.mono_set qaD)
           q7 fun θ G =>
            (qu G.1.le (by norm_num)).trans
             (zdU (U.trans G.1).le (G.2.trans a3).le)
      have P : s / (4 * e) ≤ min 1 B:=le_min
       (by rw [div_le_one (by positivity)]; dsimp [e]; linarith [l.1])
       (div_le_div_of_nonneg_left av.le (by positivity) (by dsimp [e,i]; linarith [l.1]))
      rw [a5]
      calc
       s^2 / 400 ≤ ((s / 4) * ((2 / 5) * e)) * (s / (4 * e)):=by
         have : ((s / 4) * ((2 / 5) * e)) * (s / (4 * e)) = s^2 / 40:=by
          field_simp [U.ne']; ring
         rw [this]; nlinarith [qE s]
       _ ≤ (∫ θ in Ioo e i,sin θ) * min 1 B :=
         qa5 I P (by positivity) (le_trans (by positivity) I)
  · push Not at h1
    let e:=k - s / 2; let i:=k - s / 4; let J:=pi - e; let D:=pi - i
    have S : 0 < D:=by dsimp [D,i]; linarith [l.2]
    have Q : 0 < J:=by dsimp [J,e]; linarith [l.2]
    have a2 : J < 2 * pi / 3:=by dsimp [J,e]; linarith
    let B:=s / (2 * J)
    have M : 0 < B:=by positivity
    let A:=if j ≤ pi then j else j - min 1 B; let o:=if j ≤ pi then j + min 1 B else j
    have a5 : o - A = min 1 B:=by by_cases hc : j ≤ pi <;> simp [A,o,hc]
    refine ⟨e,i,A,o,by linarith [lt_min one_pos M],?_,?_,?_⟩
    · rintro ⟨θ,φ⟩ ⟨G,O⟩
      refine ⟨⟨by linarith [G.1],by linarith [G.2,l.2]⟩,?_⟩
      by_cases hc : j ≤ pi <;> simp [A,o,hc] at O
      · exact ⟨by linarith [N.1],by linarith [qaE 1 B]⟩
      · exact ⟨by linarith [qaE 1 B],by linarith [N.2]⟩
    · rintro ⟨θ,φ⟩ ⟨G,O⟩
      have ah : |θ - k| ≤ s / 2:=by
       have am : e < θ:=G.1; have al : θ < i:=G.2
       dsimp only [e,i] at am al; exact abs_le.mpr ⟨by linarith,by linarith⟩
      have ak : |φ - j| ≤ B:=by
       by_cases hc : j ≤ pi <;> simp [A,o,hc] at O
       · rw [qav (sub_pos.mpr O.1)]; linarith [qaF 1 B]
       · rw [abs_of_neg (sub_neg.mpr O.2)]; linarith [qaF 1 B]
      have W : |sin k| ≤ J:=by
       rw [qaw (q2 l),← sin_pi_sub]
       exact (Real.sin_le (by linarith [l.2])).trans (by dsimp [J,e]; linarith)
      calc
       ‖zf θ φ - zf k j‖
        ≤ |θ - k| + |sin k| * |φ - j|:=zdV θ k φ j
       _ ≤ s / 2 + J * B:=add_le_add ah
         (qa5 W ak (qax _) Q.le)
       _ = s:=by dsimp [B]; field_simp [Q.ne']; ring
    · have I : (s / 4) * ((2 / 5) * D) ≤ ∫ θ in Ioo e i,sin θ:=by
       calc
        (s / 4) * ((2 / 5) * D)
         = ∫ _ in Ioo e i,(2 / 5 : ℝ) * D:=by
          rw [MeasureTheory.setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Ioo,
           ENNReal.toReal_ofReal (by dsimp [e,i]; linarith),qar]
          dsimp [e,i]; ring
        _ ≤ ∫ θ in Ioo e i,sin θ :=
          setIntegral_mono_on
           (continuous_const.integrableOn_Icc.mono_set qaD)
           (continuous_sin.integrableOn_Icc.mono_set qaD)
           q7 fun θ G => by
            rw [← sin_pi_sub]
            exact (qu (by dsimp [D]; linarith [G.2])
             (by norm_num)).trans
             (zdU (by dsimp [D] at S; linarith [G.2])
              (by dsimp [J] at a2; linarith [G.1]))
      have P : s / (4 * D) ≤ min 1 B:=le_min
       (by rw [div_le_one (by positivity)]; dsimp [D,i]; linarith [l.2])
       (div_le_div_of_nonneg_left av.le (by positivity) (by dsimp [J,D,e,i]; linarith [l.2]))
      rw [a5]
      calc
       s^2 / 400 ≤ ((s / 4) * ((2 / 5) * D)) * (s / (4 * D)):=by
         have : ((s / 4) * ((2 / 5) * D)) * (s / (4 * D)) = s^2 / 40:=by
          field_simp [S.ne']; ring
         rw [this]; nlinarith [qE s]
       _ ≤ (∫ θ in Ioo e i,sin θ) * min 1 B :=
         qa5 I P (by positivity) (le_trans (by positivity) I)
 rcases aj with ⟨e,i,A,o,aC,V,aa,ab⟩; let Rbox:=Ioo e i ×ˢ Ioo A o
 have a1 : IntegrableOn
   (fun p : ℝ × ℝ => ‖Z (zf p.1 p.2)‖^2 * sin p.1) zA :=
  z8 (((hZ.continuousOn.mono fun u hu h0 => by simp [h0] at hu).norm).pow 2)
 have ac : ∫ p in Rbox,(Y / 2)^2 * sin p.1 =
   (Y / 2)^2 * ((∫ θ in Ioo e i,sin θ) * (o - A)):=by
  rw [qaf]; congr 1
  have ae:=setIntegral_prod_mul (μ:=volume)
   (ν:=volume) (fun θ : ℝ => sin θ) (fun _ : ℝ => (1 : ℝ))
   (Ioo e i) (Ioo A o)
  simp only [mul_one] at ae; dsimp only [Rbox]; change ∫ z in _ ×ˢ _,_ ∂volume.prod volume = _
  rw [ae]; simp [aC.le]
 have aB : (Y / 2)^2 * (s^2 / 400) ≤ E:=by
  have a9 : IntegrableOn
    (fun p : ℝ × ℝ => (Y / 2)^2 * sin p.1) Rbox :=
   (((continuous_sin.comp qP).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (V.trans (prod_mono qaD qaD))).const_mul _
  calc
   (Y / 2)^2 * (s^2 / 400)
    ≤ (Y / 2)^2 * ((∫ θ in Ioo e i,sin θ) * (o - A)) :=
     qu ab (qE _)
   _ = ∫ p in Rbox,(Y / 2)^2 * sin p.1:=ac.symm
   _ ≤ ∫ p in Rbox,‖Z (zf p.1 p.2)‖^2 * sin p.1 :=
     setIntegral_mono_on a9 (a1.mono_set V)
      (measurableSet_Ioo.prod q7) fun p hp =>
       qv
        (qaJ (by positivity)
         (ay _ (by simp [(zB _ _).1]) (aa p hp)) 2)
        (q1 (V hp).1.1 (V hp).1.2).le
   _ ≤ zw (fun u => ‖Z u‖^2) :=
     MeasureTheory.setIntegral_mono_set a1
      (by exact q9 (qad (show ql zA from measurableSet_Ioo.prod q7)) fun p hp =>
            qai (qE _) (q1 hp.1.1 hp.1.2).le)
      (qaa V)
   _ ≤ E:=aP
 linarith
private lemma zdW {i : Set qa} (e : qd i)
  (c : qa) {y : qa} (A : y ∈ frontier {x : qa | x + c ∈ i}) :
  zk {x : qa | x + c ∈ i} y = zk i (y + c):=by
 have o : y + c ∈ frontier i:=by rwa [zav] at A
 have l:=zbl e c
 have j : zp {x : qa | x + c ∈ i} y = zp i (y + c):=by
  rcases e.2.2.2 (y + c) o with ⟨U,g,B⟩
  have G : qe {x | x + c ∈ i} {x | x + c ∈ U} y
    (fun x => g (x + c)):=by simpa using zcp (c:=c) B
  apply qaX; intro v; apply ext_inner_right ℝ; intro w; rw [zaw l A G,zaw e o B,zdD e c A]
  have r : fderiv ℝ (fun x => g (x + c)) = fun z => fderiv ℝ g (z + c):=funext fun z =>
   ((zY B.2.2.1).differentiableAt.hasFDerivAt.comp z ((q0 z).add_const c)).fderiv
  have D : gradient (fun x => g (x + c)) y = gradient g (y + c):=by
   apply ext_inner_right ℝ; intro u; rw [gradient,gradient,qaW, qaW,r]
  have H : fderiv ℝ (fderiv ℝ (fun x => g (x + c))) y = fderiv ℝ (fderiv ℝ g) (y + c):=by
   rw [r]; exact ((zY (z6 B.2.2.1)).differentiableAt.hasFDerivAt.comp y ((q0 y).add_const c)).fderiv
  rw [D,H]
 have k:=zbU e c A; simp only [zk,z1,zP,zbD,j,k]
private lemma ze4 {e : Set qa} (G : qd e) {R δ : ℝ} {r : qa → ℝ} (T : qo ℝ qb r {x | x ≠ 0})
  (B : ∀ x : qa,x ∈ e ↔ x = 0 ∨ ‖x‖ ≤ r (‖x‖⁻¹ • x))
  (K : ∀ x : qa,x ∈ frontier e ↔ x ≠ 0 ∧ ‖x‖ = r (‖x‖⁻¹ • x))
  (i : ∀ u ∈ qc,(1 : ℝ) / 2 ≤ r u)
  (U : ∀ z ∈ frontier e,|meanCurvature e z - R⁻¹| ≤ δ) :
  ∀ u ∈ qc,
   |levelSetMeanCurvature (fun x => ‖x‖ - r (‖x‖⁻¹ • x)) (r u • u) - R⁻¹| ≤ δ:=by
 intro u Q
 have A : ‖u‖ = 1:=by simpa using Q
 let gr : qa → ℝ:=fun x => ‖x‖ - r (‖x‖⁻¹ • x)
 let P : ContDiffBump (0 : qa):=⟨1 / 4,1 / 3,by norm_num,by norm_num⟩
 let gmod : qa → ℝ:=fun x => (1 - P x) * gr x - P x
 have J : qo ℝ qb gr {x : qa | x ≠ 0}:=fun x l => by
  have a2 : qp ℝ qb (fun z : qa => ‖z‖⁻¹ • z) x :=
   ((contDiffAt_norm ℝ l).inv (norm_ne_zero_iff.mpr l)).smul contDiffAt_id
  have S : ‖x‖⁻¹ • x ≠ 0:=fun D => l (by
   have:=qa1 norm D
   simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr l)] at this)
  exact ((contDiffAt_norm ℝ l).sub
   (ContDiffAt.comp (f:=fun z : qa => ‖z‖⁻¹ • z) x
    (T.contDiffAt (isOpen_ne.mem_nhds S)) a2)).contDiffWithinAt
 have k : ContDiff ℝ qb gmod:=by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases l : ‖x‖ < 1 / 4
  · have w : gmod =ᶠ[nhds x] fun _ => (-1 : ℝ):=by
     filter_upwards [isOpen_ball.mem_nhds
      (show x ∈ ball (0 : qa) (1 / 4) by simpa using l)] with z hz
     simp [gmod,P.one_of_mem_closedBall (ball_subset_closedBall hz)]
    exact (contDiffAt_const (c:=(-1 : ℝ))).congr_of_eventuallyEq w
  · have a5 : x ≠ 0:=fun D => l (by simp [D]); have V : qp ℝ qb P x:=P.contDiff.contDiffAt
    exact ((contDiffAt_const.sub V).mul (J.contDiffAt (isOpen_ne.mem_nhds a5))).sub V
 let Urad : Set qa:={x : qa | (1 : ℝ) / 3 < ‖x‖}; have o : IsOpen Urad:=isOpen_lt qx continuous_norm
 set y:=r u • u
 have Y : y ∈ Urad:=by
  change (1 : ℝ) / 3 < ‖y‖; rw [qat,A,qak,qC (by linarith [(i u Q)])]; linarith [(i u Q)]
 have j : ∀ x ∈ Urad,gmod x = gr x:=fun x l => by
  have D : P x = 0:=P.zero_of_le_dist (by
   change (1 : ℝ) / 3 ≤ dist x 0; rw [qaB]; exact le_of_lt l)
  simp [gmod,D]
 have M : fderiv ℝ gmod y ≠ 0:=by
  intro D
  have hs : qj (fun t : ℝ => t • u) u (r u):=by
   simpa only [one_smul] using (qV (r u)).smul_const u
  have a6:=(zY k).differentiableAt.hasFDerivAt.comp_hasDerivAt (r u) hs
  have hd : qj (fun t : ℝ => gmod (t • u)) (fderiv ℝ gmod y u) (r u):=a6
  have w : (fun t : ℝ => gmod (t • u)) =ᶠ[nhds (r u)] fun t => t - r u:=by
   filter_upwards [lt_mem_nhds (by linarith [(i u Q)] : (1 : ℝ) / 3 < r u)]
    with t ht
   have a4 : t • u ∈ Urad:=by
    change (1 : ℝ) / 3 < ‖t • u‖; rwa [qat,A,qak,qC (by linarith)]
   have a3 : ‖t • u‖⁻¹ • (t • u) = u:=by
    rw [qat,A,qak,qC (by linarith),qaq, qF (by linarith),qao]
   rw [j _ a4]; dsimp [gr]; rw [a3,qat,A,qak,qC (by linarith)]
  have h1 : deriv (fun t : ℝ => gmod (t • u)) (r u) = 1:=by
   rw [w.deriv_eq]; exact ((qV (r u)).sub_const (r u)).deriv
  rw [hd.deriv,D,zero_apply] at h1; norm_num at h1
 have a0 : qe e Urad y gmod:=by
  refine ⟨o,Y,k,M,fun x l => ?_⟩
  have Z : 0 < ‖x‖:=lt_trans (by norm_num) (show (1 : ℝ) / 3 < ‖x‖ from l)
  have a1 : x ≠ 0:=fun D => by rw [D,norm_zero] at Z; exact lt_irrefl 0 Z
  rw [j x l,B x]; simp [a1,gr]
 have X : ‖y‖ = r u:=by rw [qat,A,qak,qC (by linarith [i u Q])]
 have W : y ≠ 0:=fun D => by rw [D,norm_zero] at X; linarith [i u Q]
 have O : y ∈ frontier e:=(K y).mpr ⟨W,by
  rw [X]; congr 1; simp [y,smul_smul,inv_mul_cancel₀ (by linarith [i u Q] : r u ≠ 0)]⟩
 have H : levelSetMeanCurvature gr y = levelSetMeanCurvature gmod y:=by
  have w : gr =ᶠ[nhds y] gmod:=by
   filter_upwards [o.mem_nhds Y] with x l; exact (j x l).symm
  have N : fderiv ℝ (fderiv ℝ gr) y = fderiv ℝ (fderiv ℝ gmod) y := w.fderiv.fderiv_eq
  have I : gradient gr y = gradient gmod y:=by simp only [gradient,w.fderiv_eq]
  simp only [levelSetMeanCurvature,I,N]
 rw [H,← zbn G O a0]; exact U _ O
private lemma ze5 {e : Set qa} {η : ℝ} (H : qd e) (aG : 0 < η) (aY : η ≤ 1 / 100)
  (W : ∀ z ∈ frontier e,zk e z ≤ 4)
  (a5 : closedBall (0 : qa) (1 / 2) ⊆ e)
  (V : e ⊆ closedBall (0 : qa) 1)
  (B : ∀ u ∈ qc, (57 : ℝ) / 100 ≤ zs e u ∧ zs e u ≤ (64 : ℝ) / 100)
  (aj : ∀ u ∈ qc, 1 - 2 * η^2 ≤ inner ℝ u (zg e (zj e u)))
  (a0 : ∀ u ∈ qc,‖fderiv ℝ (zs e) u‖ ≤ 4 * η) :
  ∀ u ∈ qc,‖fderiv ℝ (fderiv ℝ (zs e)) u‖ ≤ 40:=by
 have P : ∀ {u : qa},‖u‖ = 1 → ∀ v : qa,‖zE u v‖ ≤ ‖v‖:=by
  intro u J v; have X : inner ℝ (zE u v) u = 0:=zaq J v
  have b4 : ‖v‖^2 = ‖zE u v‖^2 + inner ℝ u v^2:=by
   conv_lhs => rw [show v = zE u v + inner ℝ u v • u by simp [zad],
    ← qt]
   rw [qH,qI,qI,qy, qz,X,show inner ℝ u (zE u v) = 0 by rw [qA]; exact X,
    qt,qt,qat,qB,J,qak,sq_abs]; ring
  nlinarith [qD v,qD (zE u v),qE (inner ℝ u v)]
 rcases zaE H (by norm_num) a5 V with ⟨ai,_,_,_,_,_,a2,_,a1⟩
 rcases zaV H (by norm_num) one_pos a5 V with ⟨aq,aW,aV,aU,_,_⟩
 have ac : qc ⊆ {x | x ≠ 0}:=fun u O h0 => by simp [h0] at O
 set r:=zs e; intro u O
 have J : ‖u‖ = 1:=by simpa using O
 have ab : u ≠ 0:=ac O; have Z : qp ℝ qb r u:=a2.contDiffAt (isOpen_ne.mem_nhds ab)
 have ay : ∀ p q : qa,fderiv ℝ (fderiv ℝ r) u p q = fderiv ℝ (fderiv ℝ r) u q p :=
  (Z.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq
 have S : ∀ v : qa,fderiv ℝ (fderiv ℝ r) u v u = -fderiv ℝ r u v:=fun v => by
  have b7 : (fun x => fderiv ℝ r x x) =ᶠ[nhds u] fun _ => 0:=by
   filter_upwards [isOpen_ne.mem_nhds ab] with x b1
   have hd : qi r (fderiv ℝ r x) ((1 : ℝ) • x):=by
    simpa using (zM (a2.contDiffAt (isOpen_ne.mem_nhds b1))).hasFDerivAt
   have hs : qj (fun t : ℝ => t • x) x 1:=by
    simpa only [one_smul] using (qV (1 : ℝ)).smul_const x
   have b9:=hd.comp_hasDerivAt 1 hs; have hc : qj (fun t : ℝ => r (t • x)) (fderiv ℝ r x x) 1:=b9
   have ao : (fun t : ℝ => r (t • x)) =ᶠ[nhds 1] fun _ => r x:=by
    filter_upwards [lt_mem_nhds one_pos] with t ht; exact ai t x ht
   rw [← hc.deriv,ao.deriv_eq,deriv_const]
  have b8 : qi (fun x => fderiv ℝ r x x) _ u := (zM (zaZ Z)).hasFDerivAt.clm_apply (q0 u)
  have h0 : fderiv ℝ (fun x => fderiv ℝ r x x) u v = 0:=by rw [b7.fderiv_eq]; simp
  rw [b8.fderiv] at h0
  have bo : fderiv ℝ r u v + fderiv ℝ (fderiv ℝ r) u v u = 0:=by simpa using h0
  linarith
 have Y : ∀ w : qa,inner ℝ w u = 0 → ‖w‖ = 1 →
   |fderiv ℝ (fderiv ℝ r) u w w| ≤ 4:=by
  intro w X aa
  have aB : inner ℝ u w = 0:=by rwa [qA]
  let M : ℝ → qa:=fun t => cos t • u + sin t • w
  have I : ∀ t : ℝ,‖M t‖ = 1:=fun t => by
   have b4 : ‖M t‖^2 = 1:=by
    rw [zaU J aa aB,add_comm,q3]
   nlinarith [qD (M t)]
  have ak : ∀ t : ℝ,M t ≠ 0:=fun t h0 => by have:=I t; simp [h0] at this
  have N : M 0 = u:=by simp [M]
  have K : ∀ t : ℝ,qj M (-sin t • u + cos t • w) t:=fun t =>
   ((qY t).smul_const u).add ((qX t).smul_const w)
  have a3 : qj (fun t => -sin t • u + cos t • w) (-u) 0 := (((qX 0).neg.smul_const u).add
    ((qY 0).smul_const w)).congr_deriv (by simp)
  have ae : ∀ t : ℝ,qj (fun s => r (M s))
    (fderiv ℝ r (M t) (-sin t • u + cos t • w)) t:=fun t =>
   ((zM (a2.contDiffAt (isOpen_ne.mem_nhds (ak t)))).hasFDerivAt).comp_hasDerivAt
   t (K t)
  have ad : qj (fun t => fderiv ℝ r (M t) (-sin t • u + cos t • w))
    (fderiv ℝ (fderiv ℝ r) u w w) 0:=by
   have b6 : qi (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) u) (M 0):=by
    rw [N]; exact (zM (zaZ Z)).hasFDerivAt
   have h1 : qj (fun t => fderiv ℝ r (M t)) (fderiv ℝ (fderiv ℝ r) u w) 0 :=
    (b6.comp_hasDerivAt 0 (K 0)).congr_deriv (by simp)
   have af : fderiv ℝ r u u = 0:=aW u O; exact (h1.clm_apply a3).congr_deriv (by simp [N,af])
  let G : ℝ → qa:=fun t => fderiv ℝ r (M t) (-sin t • u + cos t • w) • M t +
    r (M t) • (-sin t • u + cos t • w)
  have a4 : G 0 = fderiv ℝ r u w • u + r u • w:=by simp [G,N]
  have a9 : ∀ t : ℝ,
    G t = fderiv ℝ (zj e) (M t) (-sin t • u + cos t • w):=fun t => by
   have ah : inner ℝ (-sin t • u + cos t • w) (M t) = 0:=by
    have b3 : inner ℝ u u = 1:=by rw [qt,J,one_pow]
    have b2 : inner ℝ w w = 1:=by rw [qt,aa,one_pow]
    dsimp [M]; rw [qH,qI,qI]
    simp only [real_inner_smul_left,real_inner_smul_right,b3,b2,X,aB]; ring
   exact (aV _ (by simp [I t]) _ ah).symm
  have al : qj G
    ((fderiv ℝ (fderiv ℝ r) u w w - r u) • u + (2 * fderiv ℝ r u w) • w) 0 :=
   ((ad.smul (K 0)).add ((ae 0).smul a3)).congr_deriv (by
    rw [N,sin_zero,cos_zero,neg_zero,qap,zero_add,qao, sub_smul,two_mul,add_smul,smul_neg]
    abel)
  have a8 : qj (fun t => zg e (zj e (M t)))
    (zp e (zj e u) (G 0)) 0:=by
   have aQ : qi (fun x => zg e (zj e x))
     (fderiv ℝ (fun x => zg e (zj e x)) u) (M 0):=by
    rw [N]; exact (zM (a1.contDiffAt (isOpen_ne.mem_nhds ab))).hasFDerivAt
   refine (aQ.comp_hasDerivAt 0 (K 0)).congr_deriv ?_
   rw [sin_zero,cos_zero,neg_zero,qap,zero_add,qao]; rw [(aU u O w).2,a4,aV u O w X]
  have az : ∀ t : ℝ,inner ℝ (G t) (zg e (zj e (M t))) = 0 :=
   fun t => by rw [a9 t]; exact (aU _ (by simp [I t]) _).1
  have U:=al.inner ℝ a8; rw [N] at U
  have aD : inner ℝ ((fderiv ℝ (fderiv ℝ r) u w w - r u) • u + (2 * fderiv ℝ r u w) • w)
    (zg e (zj e u)) +
    inner ℝ (G 0) (zp e (zj e u) (G 0)) = 0:=by
   have b5 : deriv (fun t => inner ℝ (G t) (zg e (zj e (M t)))) 0 = 0:=by
    rw [show (fun t => inner ℝ (G t) (zg e (zj e (M t)))) = fun _ => 0 from funext az,deriv_const]
   rw [U.deriv] at b5; linarith
  set n:=zg e (zj e u); set c:=inner ℝ u n
  have aT : (9 / 10 : ℝ) ≤ c:=by have bk:=aj u O; nlinarith
  have ag : |fderiv ℝ r u w| ≤ 4 / 100:=by
   calc
    |fderiv ℝ r u w| ≤ ‖fderiv ℝ r u‖ * ‖w‖:=by
      simpa only [norm_eq_abs] using le_opNorm (fderiv ℝ r u) w
    _ ≤ 4 * η:=by rw [aa,qak]; exact a0 u O
    _ ≤ 4 / 100:=by linarith
  have aK : |inner ℝ w n| ≤ 1:=by
   calc
    |inner ℝ w n| ≤ ‖w‖ * ‖n‖:=qag _ _
    _ = 1:=by rw [aa,zD H (aq u O).2.1,qak]
  have aH : ‖G 0‖^2 ≤ 1 / 2:=by
   rw [a4,zaU J aa aB]
   have aX : fderiv ℝ r u w^2 ≤ (4 / 100 : ℝ)^2 :=
    sq_le_sq.mpr (by rw [qaw (by norm_num : (0 : ℝ) ≤ 4 / 100)]; exact ag)
   nlinarith [(B u O).1,(B u O).2]
  have ba : 0 ≤ inner ℝ (G 0) (zp e (zj e u) (G 0)):=by
   rw [qA]; exact zdH H (aq u O).2.1 _
  have bb : inner ℝ (G 0) (zp e (zj e u) (G 0)) ≤ 2:=by
   rw [qA]
   have:=(zcu H (aq u O).2.1 (v:=G 0)).trans (qv (W _ (aq u O).2.1) (qE _))
   linarith
  rw [qH,qy,qy] at aD
  have D : |fderiv ℝ r u w * inner ℝ w n| ≤ 4 / 100:=by
   rw [qay]; nlinarith [qax (fderiv ℝ r u w),qax (inner ℝ w n)]
  have ap : |c * (fderiv ℝ (fderiv ℝ r) u w w - r u)| ≤ 21 / 10 :=
   abs_le.mpr ⟨by linarith [(abs_le.mp D).1,(abs_le.mp D).2],
    by linarith [(abs_le.mp D).1,(abs_le.mp D).2]⟩
  rw [qay,qav (by linarith)] at ap
  have Q : |fderiv ℝ (fderiv ℝ r) u w w - r u| ≤ 7 / 3:=by
   linarith [qv aT (qax (fderiv ℝ (fderiv ℝ r) u w w - r u))]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp Q).1,(B u O).1],
   by linarith [(abs_le.mp Q).2,(B u O).2]⟩
 have T : ∀ w : qa,inner ℝ w u = 0 →
   |fderiv ℝ (fderiv ℝ r) u w w| ≤ 4 * ‖w‖^2:=fun w X => by
  by_cases aO : w = 0
  · simp [aO]
  · have aL : 0 < ‖w‖:=norm_pos_iff.mpr aO
    have hd:=Y (‖w‖⁻¹ • w) (by rw [qy,X,qal]) (by rw [qat,qau,norm_norm,qF aL.ne'])
    have aC : fderiv ℝ (fderiv ℝ r) u (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) =
      ‖w‖⁻¹^2 * fderiv ℝ (fderiv ℝ r) u w w:=by
     simp only [map_smul,smul_apply,smul_eq_mul]; ring
    rw [aC,qay,qav (by positivity)] at hd
    have:=qu hd (qE ‖w‖)
    field_simp [aL.ne'] at this; linarith
 have a7 : ∀ j i : qa,inner ℝ j u = 0 → inner ℝ i u = 0 →
   |fderiv ℝ (fderiv ℝ r) u j i| ≤ 2 * (‖j‖^2 + ‖i‖^2):=fun j i h1 h2 => by
  have hp:=T (j + i) (by rw [qH,h1,h2,qam]); have hm:=T (j - i) (by rw [qJ,h1,h2,qan])
  have aD : 4 * fderiv ℝ (fderiv ℝ r) u j i = fderiv ℝ (fderiv ℝ r) u (j + i) (j + i) -
     fderiv ℝ (fderiv ℝ r) u (j - i) (j - i):=by
   simp only [map_add,map_sub,add_apply,sub_apply,ay i j]; ring
  have bc : ‖j + i‖^2 + ‖j - i‖^2 = 2 * (‖j‖^2 + ‖i‖^2):=by
   rw [norm_add_sq_real,norm_sub_sq_real]; ring
  have h4 : |4 * fderiv ℝ (fderiv ℝ r) u j i| ≤ 8 * (‖j‖^2 + ‖i‖^2):=by
   rw [aD]; exact (abs_sub _ _).trans ((add_le_add hp hm).trans (by linarith))
  rw [qay,show |(4 : ℝ)| = 4 by norm_num] at h4; linarith
 refine qaU _ (by norm_num) fun A => ?_
 refine qaU _ (by positivity) fun o => ?_
 by_cases ax : A = 0
 · simp [ax]
 · by_cases aw : o = 0
   · simp [aw]
   · have an : 0 < ‖A‖:=norm_pos_iff.mpr ax; have am : 0 < ‖o‖:=norm_pos_iff.mpr aw
     let l:=‖A‖⁻¹ • A; let k:=‖o‖⁻¹ • o
     have aJ : ‖l‖ = 1:=by rw [qat,qau,norm_norm,qF an.ne']
     have aI : ‖k‖ = 1:=by rw [qat,qau,norm_norm,qF am.ne']
     let j:=zE u l; let i:=zE u k; have av : ‖j‖ ≤ 1:=aJ ▸ P J l; have au : ‖i‖ ≤ 1:=aI ▸ P J k
     set s₁:=inner ℝ u l; set s₂:=inner ℝ u k
     have bg : |s₁| ≤ 1:=by
      calc
       |s₁| ≤ ‖u‖ * ‖l‖:=qag _ _
       _ = 1:=by rw [J,aJ,qak]
     have bf : |s₂| ≤ 1:=by
      calc
       |s₂| ≤ ‖u‖ * ‖k‖:=qag _ _
       _ = 1:=by rw [J,aI,qak]
     have aP : fderiv ℝ (fderiv ℝ r) u l k =
       fderiv ℝ (fderiv ℝ r) u j i - s₂ * fderiv ℝ r u j - s₁ * fderiv ℝ r u i:=by
      conv_lhs => rw [show l = j + s₁ • u by simp [j,s₁,zad],
       show k = i + s₂ • u by simp [i,s₂,zad]]
      have af : fderiv ℝ r u u = 0:=aW u O
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul, S j,S u,ay u i,S i,af]; ring
     have aS : |s₂ * fderiv ℝ r u j| ≤ 1:=by
      rw [qay]
      have aX : |fderiv ℝ r u j| ≤ 1 := (show |fderiv ℝ r u j| ≤ ‖fderiv ℝ r u‖ * ‖j‖ by
        simpa only [norm_eq_abs] using le_opNorm (fderiv ℝ r u) j).trans
        ((qa5 (a0 u O) av (qD _) (by positivity)).trans (by linarith))
      nlinarith [qax s₂,qax (fderiv ℝ r u j)]
     have aR : |s₁ * fderiv ℝ r u i| ≤ 1:=by
      rw [qay]
      have aX : |fderiv ℝ r u i| ≤ 1 := (show |fderiv ℝ r u i| ≤ ‖fderiv ℝ r u‖ * ‖i‖ by
        simpa only [norm_eq_abs] using le_opNorm (fderiv ℝ r u) i).trans
        ((qa5 (a0 u O) au (qD _) (by positivity)).trans (by linarith))
      nlinarith [qax s₁,qax (fderiv ℝ r u i)]
     have a6 : |fderiv ℝ (fderiv ℝ r) u l k| ≤ 40:=by
      have hb:=a7 j i (zaq J l) (zaq J k)
      have aN : ‖j‖^2 ≤ 1:=by simpa only [one_pow] using qaJ (qD j) av 2
      have aM : ‖i‖^2 ≤ 1:=by simpa only [one_pow] using qaJ (qD i) au 2
      rw [aP]
      have aA : |fderiv ℝ (fderiv ℝ r) u j i| ≤ 24:=by
       calc
        |fderiv ℝ (fderiv ℝ r) u j i| ≤ 2 * (‖j‖^2 + ‖i‖^2):=hb
        _ ≤ 2 * (1 + 1):=qu (add_le_add aN aM) (by norm_num)
        _ ≤ 24:=by norm_num
      calc
       |fderiv ℝ (fderiv ℝ r) u j i - s₂ * fderiv ℝ r u j - s₁ * fderiv ℝ r u i|
        ≤ |fderiv ℝ (fderiv ℝ r) u j i - s₂ * fderiv ℝ r u j| + |s₁ * fderiv ℝ r u i|:=abs_sub _ _
       _ ≤ (|fderiv ℝ (fderiv ℝ r) u j i| + |s₂ * fderiv ℝ r u j|) + |s₁ * fderiv ℝ r u i| :=
         add_le_add (abs_sub _ _) le_rfl
       _ ≤ (24 + 1) + 1:=add_le_add (add_le_add aA aS) aR
       _ ≤ 40:=by norm_num
     have aC : fderiv ℝ (fderiv ℝ r) u A o =
       ‖A‖ * ‖o‖ * fderiv ℝ (fderiv ℝ r) u l k:=by
      conv_lhs => rw [show A = ‖A‖ • l by simp [l,smul_smul,mul_inv_cancel₀ an.ne'],
       show o = ‖o‖ • k by simp [k,smul_smul,mul_inv_cancel₀ am.ne']]
      simp only [map_smul,smul_apply,smul_eq_mul]; ring
     rw [qB,aC,qay,qav (mul_pos an am)]; have ar : 0 ≤ ‖A‖ * ‖o‖:=qai an.le am.le
     calc
      ‖A‖ * ‖o‖ * |fderiv ℝ (fderiv ℝ r) u l k|
       ≤ ‖A‖ * ‖o‖ * 40:=qu a6 ar
      _ = 40 * ‖A‖ * ‖o‖:=by ring
private lemma ze6 {U R G δ : ℝ} {e : Set qa} (i : qd e)
  (aq : (58 : ℝ) / 100 ≤ R) (aS : R ≤ (63 : ℝ) / 100)
  (P : 0 < G) (ad : G ≤ 1 / 100) (av : 4 * G ≤ U)
  (K : ∀ z ∈ frontier e,‖z - R • zg e z‖ ≤ G)
  (J : ∀ z ∈ frontier e,zk e z ≤ 4)
  (ar : ∀ z ∈ frontier e,|meanCurvature e z - R⁻¹| ≤ δ)
  (l : ∃ z₀,z₀ ∈ frontier e) :
  ∃ r : qa → ℝ, qo ℝ qb r {x : qa | (1 : ℝ) / 4 < ‖x‖} ∧
   (∀ t : ℝ,∀ u : qa,(1 : ℝ) / 4 < ‖u‖ → (1 : ℝ) / 4 < t → r (t • u) = r u) ∧
   (∀ u ∈ qc,|r u - R| ≤ U) ∧
   (∀ u ∈ qc,‖fderiv ℝ r u‖ ≤ U) ∧
   (∀ u ∈ qc,‖fderiv ℝ (fderiv ℝ r) u‖ ≤ 40) ∧
   (∀ u ∈ qc, |levelSetMeanCurvature (fun x => ‖x‖ - r (‖x‖⁻¹ • x)) (r u • u) - R⁻¹| ≤ δ) ∧
   (∀ x : qa,x ∈ e ↔ x = 0 ∨ ‖x‖ ≤ r (‖x‖⁻¹ • x)):=by
 have a0 : 0 < R:=by linarith
 have a4 : qc ⊆ {x | x ≠ 0}:=fun u A h0 => by simp [h0] at A
 have o : ∀ z ∈ frontier e,R - G ≤ ‖z‖ ∧ ‖z‖ ≤ R + G:=fun z hz => by
  have A:=K z hz
  have b7 : ‖R • zg e z‖ = R:=by
   rw [qat,zD i hz,qak,qC a0.le]
  have h1:=norm_sub_norm_le z (R • zg e z); have h2:=norm_sub_norm_le (R • zg e z) z
  rw [norm_sub_rev (R • zg e z) z] at h2
  exact ⟨by linarith,by linarith⟩
 have a2 : ∀ {u : qa},‖u‖ = 1 → ∀ v : qa,‖zE u v‖ ≤ ‖v‖:=by
  intro u N v; have a3 : inner ℝ (zE u v) u = 0:=zaq N v
  have b1 : ‖v‖^2 = ‖zE u v‖^2 + inner ℝ u v^2:=by
   conv_lhs => rw [show v = zE u v + inner ℝ u v • u by simp [zad],
    ← qt]
   rw [qH,qI,qI,qy, qz,a3,show inner ℝ u (zE u v) = 0 by rw [qA]; exact a3,
    qt,qt,qat,qB,N,qak,sq_abs]; ring
  nlinarith [qD v,qD (zE u v),qE (inner ℝ u v)]
 have I : closedBall (0 : qa) (1 / 2) ⊆ e:=by
  rcases l with ⟨z₀,l⟩; let k : qa:=z₀ - ((1 : ℝ) / 24) • zg e z₀
  have a1 : k ∈ e := zdT i J l (mem_closedBall_self (by norm_num))
  have Q : k ∈ ball (0 : qa) (R - G):=by
   rw [mem_ball,qaB, show k = (z₀ - R • zg e z₀) + (R - 1 / 24) • zg e z₀ by
     dsimp [k]; module]
   calc
    ‖(z₀ - R • zg e z₀) + (R - 1 / 24) • zg e z₀‖
     ≤ ‖z₀ - R • zg e z₀‖ + ‖(R - 1 / 24) • zg e z₀‖:=qaz _ _
    _ ≤ G + (R - 1 / 24):=by
      rw [qat,zD i l,qak,qC (by linarith)]; linarith [K z₀ l]
    _ < R - G:=by linarith
  have Y : ball (0 : qa) (R - G) ⊆ e:=by
   intro x hx; by_contra aw; let S : Set ℝ:={t : ℝ | t ∈ Icc 0 1 ∧ k + t • (x - k) ∈ e}
   have aB : S.Nonempty:=⟨0,⟨le_rfl,zero_le_one⟩,by simpa using a1⟩
   have ac : BddAbove S:=⟨1,fun _ ht => ht.1.2⟩
   have aC : IsClosed S:=isClosed_Icc.inter
    (i.1.isClosed.preimage (continuous_const.add (continuous_id.smul qx)))
   have hm:=aC.csSup_mem aB ac; set B:=sSup S
   have H : B < 1:=qaI hm.1.2 fun h1 => aw (by simpa [h1] using hm.2)
   have W : k + B • (x - k) ∈ frontier e:=by
    refine ⟨subset_closure hm.2,fun hi => ?_⟩
    have aM:=(zac k (x - k) B).continuousAt
    rcases Metric.mem_nhds_iff.mp (aM.preimage_mem_nhds (isOpen_interior.mem_nhds hi)) with
     ⟨ε,aZ,hb⟩
    let au:=min 1 (B + ε / 2)
    have al : au ∈ S:=⟨⟨hm.1.1.trans (le_min H.le (by linarith)),qaE _ _⟩, qa2 (hb (by
      rw [mem_ball,qaC,qaw (sub_nonneg.mpr (le_min H.le (by linarith)))]
      linarith [qaF 1 (B + ε / 2)]))⟩
    linarith [le_csSup ac al,lt_min H (by linarith : B < B + ε / 2)]
   have aJ : k + B • (x - k) ∈ ball (0 : qa) (R - G):=by
    have:=(convex_ball (0 : qa) (R - G)) Q hx (show 0 ≤ 1 - B by linarith) hm.1.1 (by ring)
    convert this using 1; module
   rw [mem_ball,qaB] at aJ; linarith [(o _ W).1]
  exact fun x hx => Y (by
   rw [mem_ball,qaB]
   have : ‖x‖ ≤ 1 / 2:=by simpa using hx
   linarith)
 have M : e ⊆ closedBall (0 : qa) 1:=by
  intro x hx; rw [qO,qaB]; by_contra az; push Not at az
  have aj : x ≠ 0:=fun h0 => by rw [h0,norm_zero] at az; linarith
  rcases i.1.isBounded.subset_closedBall 0 with ⟨aY,ap⟩
  rcases zaE i (by norm_num) I ap with ⟨_,_,a6,D,_,_,_,_,_⟩
  have ax : ‖x‖⁻¹ • x ∈ qc:=by
   simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr aj)]
  set t:=zs e (‖x‖⁻¹ • x); have b0 : ‖x‖ ≤ t:=((D x).mp hx).resolve_left aj
  have W : t • (‖x‖⁻¹ • x) ∈ frontier e := ((a6 _ ax t (by linarith)).2.2).mpr rfl
  have am:=(o _ W).2
  rw [qat,show ‖‖x‖⁻¹ • x‖ = 1 by simpa using ax,qak,
   qC (by linarith)] at am
  linarith
 rcases zaE i (by norm_num) I M with ⟨a8,aa,_,D,_,ai,a9,_,_⟩
 rcases zaV i (by norm_num) one_pos I M with ⟨X,aQ,_,_,aP,_⟩; let r : qa → ℝ:=zs e
 have V : ∀ u ∈ qc,|r u - R| ≤ G:=fun u A => by
  have N : ‖u‖ = 1:=by simpa using A
  have aH : 0 < r u:=qaH (by norm_num) (aa u (a4 A)).1; have ab:=o _ (X u A).2.1
  rw [(X u A).1,qat,N,qak,qC aH.le] at ab
  exact abs_le.mpr ⟨by linarith [ab.1],by linarith [ab.2]⟩
 have j : ∀ u ∈ qc,
   (57 : ℝ) / 100 ≤ r u ∧ r u ≤ (64 : ℝ) / 100:=fun u A =>
  ⟨by linarith [(abs_le.mp (V u A)).1],by linarith [(abs_le.mp (V u A)).2]⟩
 have T : ∀ u ∈ qc,
   1 - 2 * G^2 ≤ inner ℝ u (zg e (zj e u)):=fun u A => by
  have N : ‖u‖ = 1:=by simpa using A
  have aA:=(X u A).2.1; have O:=qaJ (qD _) (K _ aA) 2; have aI : ‖zg e (zj e u)‖ = 1:=zD i aA
  have a5 : 0 ≤ r u:=by linarith [(j u A).1]
  have aR : zj e u = r u • u:=(X u A).1; have af : ‖r u • u - R • zg e (zj e u)‖^2 ≤ G^2:=aR ▸ O
  clear O; rename' af => O
  rw [norm_sub_sq_real,qat,qat,N,aI,qak,qak, qC a5,qC a0.le, qy,qz] at O
  have b3 : 2 * R * r u * (1 - inner ℝ u (zg e (zj e u))) ≤ G^2:=by
   linarith [qE (r u - R)]
  have b6 : (1 / 2 : ℝ) ≤ 2 * R * r u:=by nlinarith [aq,(j u A).1]
  nlinarith [(X u A).2.2.2.1]
 have a7 : ∀ u ∈ qc,‖fderiv ℝ r u‖ ≤ 4 * G:=fun u A => by
  have N : ‖u‖ = 1:=by simpa using A
  set n:=zg e (zj e u); have hn : ‖n‖ = 1:=zD i (X u A).2.1; set c:=inner ℝ u n
  have aN : 1 - 2 * G^2 ≤ c:=T u A; have aO : c ≤ 1:=(X u A).2.2.2.1
  have aW : (9 / 10 : ℝ) ≤ c:=by nlinarith
  let nT : qa:=zE u n
  have ag : ‖nT‖^2 = 1 - c^2:=by
   dsimp [nT,zad]
   rw [norm_sub_sq_real,qat,N,qak,qB,sq_abs, qz,hn,show inner ℝ n u = c by rw [qA]]
   ring
  have ah : ‖nT‖ ≤ 2 * G:=by
   have : ‖nT‖^2 ≤ (2 * G)^2:=by rw [ag]; nlinarith
   nlinarith [qD nT]
  refine qaU _ (by positivity) fun v => ?_
  let w : qa:=zE u v; have a3 : inner ℝ w u = 0:=zaq N v; have aF : ‖w‖ ≤ ‖v‖:=a2 N v
  have aK : fderiv ℝ r u v = fderiv ℝ r u w:=by
   conv_lhs => rw [show v = w + inner ℝ u v • u by simp [w,zad]]
   rw [map_add,qas,aQ u A,smul_zero,qam]
  have ae : inner ℝ w n = inner ℝ w nT:=by
   dsimp [nT,zad]; rw [qK,qz,a3,qal,qan]
  have Z : 0 < c:=by linarith
  have a5 : 0 ≤ r u:=by linarith [(j u A).1]
  rw [aK,aP u A w a3,show -r u * inner ℝ w n = -(r u * inner ℝ w n) by ring,
   qB,abs_div,abs_neg,qay,
   qaw a5,qav Z,ae,div_le_iff₀ Z]
  have aL : |inner ℝ w nT| ≤ 2 * G * ‖v‖:=by
   calc
    |inner ℝ w nT| ≤ ‖w‖ * ‖nT‖:=qag _ _
    _ ≤ ‖v‖ * (2 * G):=qa5 aF ah (qD _) (qD _)
    _ = 2 * G * ‖v‖:=by ring
  have b9 : r u * |inner ℝ w nT| ≤ 2 * G * ‖v‖:=by
   calc
    r u * |inner ℝ w nT| ≤ 1 * (2 * G * ‖v‖) :=
      qa5 (by linarith [(j u A).2]) aL (qax _) zero_le_one
    _ = 2 * G * ‖v‖:=one_mul _
  have aV : 0 ≤ G * ‖v‖:=qai P.le (qD v); nlinarith
 have ao:=ze5 i P ad J I M j T a7; have an:=ze4 i a9 D ai (fun u A => by linarith [(j u A).1]) ar
 exact ⟨r, a9.mono (fun x hx h0 => by simp [h0] at hx; norm_num at hx),
  fun t u _ ht => a8 t u (lt_trans (by norm_num) ht),
  fun u A => (V u A).trans (by linarith),
  fun u A => (a7 u A).trans (by linarith),
  ao,an,fun x => D x⟩
private lemma ze7 {e : qa → qa} {K : ℝ} (j : qo ℝ qb e {x | x ≠ 0}) (X : 0 ≤ K)
  (o : zw (fun u => ‖fderiv ℝ e u‖^2) ≤ (2 * 10^23) * K) :
  ∃ a : qa,zw (fun u => ‖e u - a‖^2) ≤ (10^27 : ℝ) * K:=by
 have k : qc ⊆ {x | x ≠ 0}:=fun u D Y => by simp [Y] at D
 let T : ℝ:=10^27
 have l : ∀ i : Fin 3,∃ ci : ℝ,
   zw (fun u => (e u i - ci)^2) ≤ 600 * ((2 * 10^23) * K):=by
  intro i; have N : qo ℝ qb (fun x => e x i) {x | x ≠ 0} := (qf i).contDiff.comp_contDiffOn j
  rcases ze2 N with ⟨ci,V⟩
  refine ⟨ci,V.trans (qu ?_ (by norm_num))⟩
  refine (zba (fun u D => (((zaZ (N.contDiffAt
    (isOpen_ne.mem_nhds (k D)))).continuousAt.norm).pow 2).continuousWithinAt)
   (fun u D => (((zaZ (j.contDiffAt
    (isOpen_ne.mem_nhds (k D)))).continuousAt.norm).pow 2).continuousWithinAt)
   fun u D => ?_).trans o
  have W : fderiv ℝ (fun x => e x i) u = (qf i).comp (fderiv ℝ e u) := ((qf i).hasFDerivAt.comp u
    (zM (j.contDiffAt (isOpen_ne.mem_nhds (k D)))).hasFDerivAt).fderiv
  have U : ‖fderiv ℝ (fun x => e x i) u‖ ≤ ‖fderiv ℝ e u‖:=by
   rw [W]
   refine qaU _ (qD _) fun v => ?_
   exact (PiLp.norm_apply_le (fderiv ℝ e u v) i).trans (le_opNorm _ _)
  exact qaJ (qD _) U 2
 rcases l 0 with ⟨B,I⟩; rcases l 1 with ⟨A,H⟩; rcases l 2 with ⟨w,G⟩; let a : qa:=zH B A w
 have J : zw (fun u => ‖e u - a‖^2) ≤ T * K:=by
  have M : ∀ i : Fin 3,IntegrableOn
    (fun p : ℝ × ℝ => (e (zf p.1 p.2) i - a i)^2 * sin p.1) zA :=
   fun i => z8 ((((qf i).continuous.comp_continuousOn (j.continuousOn.mono k)).sub qw).pow 2)
  have heq : (fun p : ℝ × ℝ => ‖e (zf p.1 p.2) - a‖^2 * sin p.1) =
    fun p => (e (zf p.1 p.2) 0 - a 0)^2 * sin p.1 + (e (zf p.1 p.2) 1 - a 1)^2 * sin p.1 +
     (e (zf p.1 p.2) 2 - a 2)^2 * sin p.1:=by
   ext p; rw [zal]; simp only [PiLp.sub_apply]; ring
  unfold zw at I H G ⊢; have S:=integral_add (M 0) (M 1)
  have r:=integral_add ((M 0).add (M 1)) (M 2); simp only [Pi.add_apply] at S r; rw [heq,r,S]
  have Q : a 0 = B:=rfl; have P : a 1 = A:=rfl; have O : a 2 = w:=rfl; rw [Q,P,O]
  dsimp [T]; linarith
 exact ⟨a,J⟩
private lemma ze8 {j : ℝ} (ai : 0 < j) : ∃ Q : ℝ,0 < Q ∧ Q ≤ j ∧ ∀ (Ω : Set qa) (Hbar G : ℝ), qd Ω →
    volume Ω = 1 →
    0 ≤ G → G ≤ Q →
    (∀ y ∈ frontier Ω,|meanCurvature Ω y - Hbar| ≤ G) →
    (1 : ℝ) / 2 ≤ Hbar⁻¹ ∧ Hbar⁻¹ ≤ 1 ∧
    ∃ (x₀ : qa) (r : qa → ℝ), qo ℝ qb r {x : qa | (1 : ℝ) / 4 < ‖x‖} ∧
     (∀ (t : ℝ) (u : qa),u ∈ qc → (1 : ℝ) / 4 < t → r (t • u) = r u) ∧
     (∀ u ∈ qc,|r u - Hbar⁻¹| ≤ j) ∧
     (∀ u ∈ qc,‖fderiv ℝ r u‖ ≤ j) ∧
     (∀ u ∈ qc,‖fderiv ℝ (fderiv ℝ r) u‖ ≤ 40) ∧
     (∀ u ∈ qc, |levelSetMeanCurvature (fun x => ‖x‖ - r (‖x‖⁻¹ • x)) (r u • u) - Hbar| ≤ G) ∧
     (∀ x : qa,x + x₀ ∈ Ω ↔ (x = 0 ∨ ‖x‖ ≤ r (‖x‖⁻¹ • x))):=by
 let η : ℝ:=min (j / 8) (1 / 100); have a3 : 0 < η:=lt_min (by positivity) (by norm_num)
 have aL : η ≤ j / 8:=qaE _ _; have az : η ≤ 1 / 100:=qaF _ _; let a0 : ℝ:=5 * 10^9
 let a9 : ℝ:=10^27; let J : ℝ:=(η / 2)^2 * ((η / (8 * a0))^2 / 400) / (2 * a9)
 have a4 : 0 < J:=by positivity
 let Q : ℝ:=min j (min (1 / 100) J)
 refine ⟨Q,lt_min ai (lt_min (by norm_num) a4),qaE _ _,?_⟩
 intro Ω Hbar G T aW ak aj hH; have S : G ≤ 1 / 100:=aj.trans ((qaF _ _).trans (qaE _ _))
 have aY : G ≤ J:=aj.trans ((qaF _ _).trans (qaF _ _))
 have ar : ((159 : ℝ) / 100 ≤ Hbar ∧ Hbar ≤ (172 : ℝ) / 100 ∧ (1 : ℝ) / 2 ≤ Hbar⁻¹ ∧ Hbar⁻¹ ≤ 1) ∧
   (frontier Ω).Nonempty ∧ ∀ y ∈ frontier Ω,zk Ω y ≤ 4:=by
  rcases T.2.2.1 with ⟨W,b2⟩
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds b2) with ⟨aU,aE,aT⟩
  rcases T.1.isBounded.subset_closedBall W with ⟨aq,b5⟩; let K : Set qa:={x | x + W ∈ Ω}
  have al:=zbl T W
  have aC : volume K = 1:=by rw [zdz,aW]
  have am : closedBall (0 : qa) (aU / 2) ⊆ K:=fun x hx => show x + W ∈ Ω from qa2 (aT (by
    rw [mem_ball,qaA,add_sub_cancel_right]
    have : ‖x‖ ≤ aU / 2:=by simpa using hx
    linarith))
  have a6 : K ⊆ closedBall (0 : qa) (max aq 1):=fun x hx => by
   have : ‖x‖ ≤ aq:=by simpa [dist_eq_norm] using b5 hx
   simpa using this.trans (le_max_left _ _)
  have bb : ∀ y ∈ frontier K,|meanCurvature K y - Hbar| ≤ G:=fun y hy => by
   rw [zbU T W hy]; exact hH _ (by rwa [zav] at hy)
  rcases zdS al aC (half_pos aE) (qaH one_pos (le_max_right aq 1))
   am a6 ak S bb with ⟨hlo,hhi,hRlo,hRhi,_,hκ₁,_⟩
  rcases zaV al (half_pos aE) (qaH one_pos (le_max_right aq 1)) am a6 with ⟨hb1',_⟩
  have aR : (frontier Ω).Nonempty:=by
   have hf:=(hb1' (zf 1 1) (by simp [(zB 1 1).1])).2.1; rw [zav] at hf; exact ⟨_,hf⟩
  refine ⟨⟨hlo,hhi,hRlo,hRhi⟩,aR,fun y hy => ?_⟩
  have aA : y - W ∈ frontier K:=by rw [zav]; simpa using hy
  have heq:=zdW T W aA; rw [sub_add_cancel] at heq; rw [← heq]; exact (hκ₁ _ aA).2.2
 rcases ar with ⟨⟨br,bs,b6,ae⟩,⟨yb,bv⟩,a2⟩
 refine ⟨b6,ae,?_⟩
 let ap : qa:=yb - ((1 : ℝ) / 24) • zg Ω yb; let e : Set qa:={x | x + ap ∈ Ω}; have i:=zbl T ap
 have a5 : volume e = 1:=by rw [zdz,aW]
 have O : closedBall (0 : qa) ((1 : ℝ) / 24) ⊆ e:=fun x hx => zdT T a2 bv (by
   rw [qO,qaA,add_sub_cancel_right]; simpa using hx)
 have U : e ⊆ closedBall (0 : qa) 5000 := ze1 i a5 O
 have af : ∀ y ∈ frontier e,|meanCurvature e y - Hbar| ≤ G:=fun y hy => by
  rw [zbU T ap hy]; exact hH _ (by rwa [zav] at hy)
 rcases zdS i a5 (by norm_num) (by norm_num) O U ak S af with ⟨_,_,_,_,be,Z,bc⟩
 rcases zaE i (by norm_num) O U with ⟨aF,V,_,_,_,aQ,ad,o,I⟩
 rcases zaV i (by norm_num) (by norm_num) O U with ⟨N,_,bF,bo,bE,_⟩; set R : ℝ:=Hbar⁻¹
 have ao : 0 < R:=by linarith
 have bH : R * Hbar = 1:=qF (by linarith)
 have ax : ∀ {u : qa},‖u‖ = 1 → ∀ v : qa,‖zE u v‖ ≤ ‖v‖ := fun {u} av v => by
   have aB : inner ℝ (zE u v) u = 0:=zaq av v
   have bx : ‖v‖^2 = ‖zE u v‖^2 + inner ℝ u v^2:=by
    conv_lhs => rw [show v = zE u v + inner ℝ u v • u by simp [zad],
     ← qt]
    rw [qH,qI,qI,qy, qz,aB,show inner ℝ u (zE u v) = 0 by rw [qA]; exact aB,qt,
     qt,qat,qB,av,qak,sq_abs]; ring
   nlinarith [qD v,qD (zE u v),qE (inner ℝ u v)]
 let A : qa → qa:=fun x => zj e x - R • zg e (zj e x)
 have H : qo ℝ qb A {x | x ≠ 0} :=
  o.sub ((contDiffOn_const (c:=R)).smul I)
 have ac : ∀ u ∈ qc,
   ‖fderiv ℝ (zj e) u‖ ≤ 7 * 10^8:=by
  intro u D
  have av : ‖u‖ = 1:=by simpa using D
  have X : u ≠ 0:=fun h0 => by simp [h0] at D
  have aZ : fderiv ℝ (zj e) u u = 0:=by
   have hd : qi (zj e) (fderiv ℝ (zj e) u) ((1 : ℝ) • u):=by
    simpa using (zM (o.contDiffAt (isOpen_ne.mem_nhds X))).hasFDerivAt
   have hs : qj (fun t : ℝ => t • u) u 1:=by
    simpa only [one_smul] using (qV (1 : ℝ)).smul_const u
   have bD:=hd.comp_hasDerivAt 1 hs
   have hc : qj (fun t : ℝ => zj e (t • u)) (fderiv ℝ (zj e) u u) 1:=bD
   have bA : (fun t : ℝ => zj e (t • u)) =ᶠ[nhds 1] fun _ => zj e u:=by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    have bw : ‖t • u‖⁻¹ • (t • u) = ‖u‖⁻¹ • u:=by
     rw [qat,qC ht.le,mul_inv,qaq]
     congr 1; field_simp [ht.ne']
    dsimp only [zj]; rw [aF t u ht,bw]
   rw [← hc.deriv,bA.deriv_eq,deriv_const]
  refine qaU _ (by norm_num) fun v => ?_
  let w : qa:=zE u v; have aB : inner ℝ w u = 0:=zaq av v; have bR : ‖w‖ ≤ ‖v‖:=ax av v
  have b1 : fderiv ℝ (zj e) u v = fderiv ℝ (zj e) u w:=by
   conv_lhs => rw [show v = w + inner ℝ u v • u by simp [w,zad]]
   rw [map_add,qas,aZ,smul_zero,qam]
  rw [b1,bF u D w aB,bE u D w aB]; have ah : zs e u ≤ 5000:=(V u X).2
  have ag : 0 ≤ zs e u:=le_trans (by norm_num) (V u X).1
  have aG : (1 : ℝ) / 24 / 5000 ≤ inner ℝ u (zg e (zj e u)) := (N u D).2.2.1
  have P : 0 < inner ℝ u (zg e (zj e u)) := qaH (by norm_num) aG
  have aP : |inner ℝ w (zg e (zj e u))| ≤ ‖w‖:=by
   calc
    |inner ℝ w (zg e (zj e u))|
     ≤ ‖w‖ * ‖zg e (zj e u)‖:=qag _ _
    _ = ‖w‖:=by rw [zD i (N u D).2.1,qak]
  have bN : |-zs e u * inner ℝ w (zg e (zj e u)) /
    inner ℝ u (zg e (zj e u))| ≤ 6 * 10^8 * ‖w‖:=by
   rw [abs_div,qav P,qay,abs_neg,qaw ag,div_le_iff₀ P]; have bY:=qa5 ah aP (qax _) (by norm_num)
   have bX:=qu aG (qai (by norm_num : (0 : ℝ) ≤ 6 * 10^8) (qD w))
   linarith [qD w]
  calc
   ‖(-zs e u * inner ℝ w (zg e (zj e u)) /
      inner ℝ u (zg e (zj e u))) • u + zs e u • w‖
    ≤ |-zs e u * inner ℝ w (zg e (zj e u)) /
      inner ℝ u (zg e (zj e u))| + zs e u * ‖w‖:=by
     convert qaz _ _ using 2
     · rw [qat,av,qak,qB]
     · rw [qat,qC ag]
   _ ≤ 6 * 10^8 * ‖w‖ + 5000 * ‖w‖ :=
     add_le_add bN (qv ah (qD w))
   _ ≤ 7 * 10^8 * ‖v‖:=by linarith [qD w]
 have Y : ∀ u ∈ qc,
   let y:=zj e u
   ‖fderiv ℝ A u‖ ≤ 7 * 10^8 * (R * (|meanCurvature e y - Hbar| + (zk e y - zv e y) / 2)) ∧
   ‖fderiv ℝ A u‖ ≤ a0:=by
  intro u D
  have X : u ≠ 0:=fun h0 => by simp [h0] at D
  set y:=zj e u; have aS:=(N u D).2.1
  have bn:=(zM (o.contDiffAt (isOpen_ne.mem_nhds X))).hasFDerivAt
  have bm:=(zM (I.contDiffAt (isOpen_ne.mem_nhds X))).hasFDerivAt
  have bl : fderiv ℝ A u =
    fderiv ℝ (zj e) u - R • fderiv ℝ (fun x => zg e (zj e x)) u :=
   (bn.sub (bm.const_smul R)).fderiv
  set M:=R * (|meanCurvature e y - Hbar| + (zk e y - zv e y) / 2)
  have b9 : 0 ≤ M:=qai ao.le (by linarith [qax (meanCurvature e y - Hbar),(Z y aS).2.1])
  have h1 : ‖fderiv ℝ A u‖ ≤ 7 * 10^8 * M:=by
   refine qaU _ (by positivity) fun v => ?_
   rw [bl]; change ‖fderiv ℝ (zj e) u v - R • fderiv ℝ (fun x => zg e (zj e x)) u v‖ ≤ _
   rw [(bo u D v).2]
   calc
    ‖fderiv ℝ (zj e) u v - R • zp e y (fderiv ℝ (zj e) u v)‖
     ≤ M * ‖fderiv ℝ (zj e) u v‖ :=
      zeS i aS (bo u D v).1 ao.le bH
    _ ≤ M * (7 * 10^8 * ‖v‖):=qu
      ((le_opNorm _ _).trans
       (qv (ac u D) (qD v))) b9
    _ = 7 * 10^8 * M * ‖v‖:=by ring
  have bI : M ≤ 3:=by
   have bV : |meanCurvature e y - Hbar| ≤ 1 / 100:=(af y aS).trans S; have hk:=Z y aS
   dsimp [M]; nlinarith [ae]
  exact ⟨h1,h1.trans (by dsimp [a0]; linarith)⟩
 have l : qc ⊆ {x | x ≠ 0}:=fun u D h0 => by simp [h0] at D
 have a8 : zw (fun u => ‖fderiv ℝ A u‖^2) ≤ (2 * 10^23) * G:=by
  have bd : qr (fun u => ‖fderiv ℝ A u‖^2) (qc) := fun u D => (((zaZ (H.contDiffAt
    (isOpen_ne.mem_nhds (l D)))).continuousAt.norm).pow 2).continuousWithinAt
  have aI : qr (zn e) (qc):=fun u D =>
   ((((ad.contDiffAt (isOpen_ne.mem_nhds (l D))).continuousAt.pow 2).div
    (continuousAt_id.inner (I.contDiffAt (isOpen_ne.mem_nhds (l D))).continuousAt)
    (qaH (by norm_num) (N u D).2.2.1).ne')).continuousWithinAt
  let defF : qa → ℝ:=fun u => (zk e (zj e u) - zv e (zj e u))^2 * zn e u
  have an : qr defF (qc) := ((((z7 i).2.2.2.comp (o.continuousOn.mono l) fun u D => (N u D).2.1).sub
    ((z7 i).2.2.1.comp (o.continuousOn.mono l) fun u D => (N u D).2.1)).pow 2).mul aI
  let C1 : ℝ:=(7 * 10^8 : ℝ)^2 * 576
  have bz : ∀ u ∈ qc,
    ‖fderiv ℝ A u‖^2 ≤ (2 * C1 * G^2) * zn e u + C1 * defF u:=by
   intro u D
   have bJ : (1 : ℝ) / 576 ≤ zn e u:=by
    unfold zn; have bq : (1 : ℝ) / 24 ≤ zs e u:=(V u (l D)).1
    have bC : inner ℝ u (zg e (zj e u)) ≤ 1:=(N u D).2.2.2.1
    have P : 0 < inner ℝ u (zg e (zj e u)) := qaH (by norm_num) (N u D).2.2.1
    rw [le_div_iff₀ P]; nlinarith
   set a:=|meanCurvature e (zj e u) - Hbar|; set b:=(zk e (zj e u) - zv e (zj e u)) / 2
   have ha : a ≤ G:=af _ (N u D).2.1
   have b3 : 0 ≤ b:=by dsimp [b]; linarith [(Z _ (N u D).2.1).2.1]
   have bO : ‖fderiv ℝ A u‖ ≤ 7 * 10^8 * (G + b) := ((Y u D).1).trans (qu
     (by
      have bG : 0 ≤ a:=qax _
      calc
           R * (a + b) ≤ 1 * (a + b):=qv ae (add_nonneg bG b3)
           _ ≤ G + b:=by linarith) (by norm_num))
   have c0:=qaJ (qD _) bO 2
   have bZ : (G + b)^2 ≤ 2 * G^2 + 4 * b^2:=by
    nlinarith [qE (G - b),qE b]
   have bx : ‖fderiv ℝ A u‖^2 ≤ (7 * 10^8 : ℝ)^2 *
     (2 * G^2 + (zk e (zj e u) - zv e (zj e u))^2):=by
    have bM : 4 * b^2 =
      (zk e (zj e u) - zv e (zj e u))^2:=by
     dsimp [b]; ring
    rw [← bM]; nlinarith
   dsimp [C1,defF]; nlinarith [qE G, qE (zk e (zj e u) - zv e (zj e u))]
  have hm:=zba bd ((continuousOn_const.mul aI).add (continuousOn_const.mul an)) bz
  have bk : zw (fun u => (2 * C1 * G^2) * zn e u + C1 * defF u) =
    (2 * C1 * G^2) * zw (zn e) + C1 * zw defF:=by
   unfold zw
   have heq : (fun p : ℝ × ℝ => ((2 * C1 * G^2) * zn e (zf p.1 p.2) +
      C1 * defF (zf p.1 p.2)) * sin p.1) =
     fun p => (2 * C1 * G^2) * (zn e (zf p.1 p.2) * sin p.1) +
      C1 * (defF (zf p.1 p.2) * sin p.1):=by ext p; ring
   rw [heq,integral_add ((z8 aI).const_mul _) ((z8 an).const_mul _), qaf,qaf]
  have bT : zw (fun u => ‖fderiv ℝ A u‖^2) ≤
    (2 * C1 * G^2) * zw (zn e) + C1 * zw defF:=bk ▸ hm
  have bP : G^2 ≤ G:=by nlinarith
  have aK : 0 < C1:=by dsimp [C1]; norm_num
  calc
   zw (fun u => ‖fderiv ℝ A u‖^2)
    ≤ (2 * C1 * G^2) * 6 + C1 * (400 * G):=by
     linarith [qu be (show 0 ≤ 2 * C1 * G^2 by positivity),
      qu bc aK.le]
   _ ≤ (412 * C1) * G:=by nlinarith
   _ ≤ (2 * 10^23) * G:=qv (by dsimp [C1]; norm_num) ak
 rcases ze7 H ak a8 with ⟨a,b4⟩
 have aH : ∀ v ∈ qc,‖A v - a‖ ≤ η:=by
  refine ze3 (H.sub contDiffOn_const)
   (L:=a0) (E:=a9 * G) (by dsimp [a0]; norm_num) a3 (by linarith)
   (fun u D => ?_) b4 ?_
  · have hd:=(zM (H.contDiffAt (isOpen_ne.mem_nhds (l D)))).hasFDerivAt
    rw [(hd.sub_const a).fderiv]; exact (Y u D).2
  · have ay : 0 < (η / 2)^2 * ((η / (8 * a0))^2 / 400):=by positivity
    have aJ : a9 * J = (η / 2)^2 * ((η / (8 * a0))^2 / 400) / 2:=by
     dsimp [J]; field_simp [show a9 ≠ 0 by dsimp [a9]; norm_num]
    calc
     a9 * G ≤ a9 * J:=qu aY (by dsimp [a9]; norm_num)
     _ = (η / 2)^2 * ((η / (8 * a0))^2 / 400) / 2:=aJ
     _ < (η / 2)^2 * ((η / (8 * a0))^2 / 400):=half_lt_self ay
 have aw : ∀ y ∈ frontier e,‖(y - a) - R • zg e y‖ ≤ η:=by
  intro y hy; rcases (aQ y).mp hy with ⟨bg,bu⟩; let u:=‖y‖⁻¹ • y
  have bi : u ∈ qc:=by
   simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr bg)]
  have bf : zj e u = y:=by
   rw [(N u bi).1,← bu]; simp [u,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr bg)]
  have h:=aH u bi; dsimp [A] at h
  rwa [bf,show y - R • zg e y - a = (y - a) - R • zg e y by abel] at h
 let x₀ : qa:=a + ap; let k : Set qa:={x | x + x₀ ∈ Ω}
 have B : k = {x | x + a ∈ e}:=by ext x; simp [k,e,x₀,add_assoc]
 have aN : qd k:=zbl T x₀
 have a7 : 0 < Hbar:=by linarith
 have b8 : (58 : ℝ) / 100 ≤ R:=(le_inv_comm₀ (by norm_num) a7).mpr (by linarith)
 have b7 : R ≤ (63 : ℝ) / 100:=(inv_le_comm₀ a7 (by norm_num)).mpr (by linarith)
 have aD : ∀ z ∈ frontier k,‖z - R • zg k z‖ ≤ η:=by
  intro z hz
  have b0 : z + a ∈ frontier e:=by rw [B,zav] at hz; exact hz
  have aX : zg k z = zg e (z + a):=by
   rw [B]; exact zdD i a (by rwa [← B])
  simpa [aX] using aw (z + a) b0
 have ab : ∀ z ∈ frontier k,zk k z ≤ 4:=fun z hz => by
  rw [zdW T x₀ hz]; exact a2 _ (by rwa [zav] at hz)
 have au : ∃ z₀,z₀ ∈ frontier k:=⟨zj e (zf 1 1) - a,by
  rw [B,zav]; change (zj e (zf 1 1) - a) + a ∈ frontier e
  rw [sub_add_cancel]; exact (N _ (by simp [(zB 1 1).1])).2.1⟩
 have ba : ∀ z ∈ frontier k,|meanCurvature k z - R⁻¹| ≤ G:=fun z hz => by
  rw [show R⁻¹ = Hbar from inv_inv Hbar,zbU T x₀ hz]; exact hH _ (by rwa [zav] at hz)
 have aM : 4 * η ≤ j:=by
  calc
   4 * η ≤ 4 * (j / 8):=qu aL (by norm_num)
   _ = j / 2:=by ring
   _ ≤ j:=half_le_self ai.le
 rcases ze6 aN b8 b7 a3 az aM aD ab ba au with ⟨r,h1,h2,h3,h4,h5,h6,h7⟩
 have bL : ∀ u ∈ qc,
   |levelSetMeanCurvature (fun x => ‖x‖ - r (‖x‖⁻¹ • x)) (r u • u) - Hbar| ≤ G:=fun u D => by
  have:=h6 u D; rwa [show R⁻¹ = Hbar from inv_inv Hbar] at this
 exact ⟨x₀,r,h1,fun t u D ht => h2 t u (by rw [show ‖u‖ = 1 by simpa using D]; norm_num) ht,
  h3,h4,h5,bL,h7⟩
end OMA.S_mo_74884
theorem OMA.solution : type_of% @OMA.S_mo_74884.main := by
  open OMA.S_mo_74884 in
  rcases zeM with ⟨ε₀, C_sph, hε₀, hCsph, hsph⟩
  rcases ze8 hε₀ with ⟨δ₀, hδ₀, hδε, humb⟩
  let C : ℝ := max (100 * C_sph) ((2 * Real.pi + 1) / δ₀)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨⊤, C, le_top, hC_pos, fun Ω hΩ hvol => ?_⟩
  have hK : IsCompact (frontier Ω) ∧ (frontier Ω).Nonempty := zbI hΩ
  have hφ_c : ContinuousOn (electricPotential Ω) (frontier Ω) :=
    (zd3 hΩ.1).continuousOn
  have hH_c : ContinuousOn (meanCurvature Ω) (frontier Ω) := (z7 hΩ).1
  let fφ : Vec3 → ℝ := fun y => electricPotential Ω y - boundaryAverage Ω (electricPotential Ω)
  let fH : Vec3 → ℝ := fun y => meanCurvature Ω y - boundaryAverage Ω (meanCurvature Ω)
  have hfφ_c : ContinuousOn fφ (frontier Ω) := hφ_c.sub continuousOn_const
  have hfH_c : ContinuousOn fH (frontier Ω) := hH_c.sub continuousOn_const
  let Sφ : Set ℝ := (fun y => |fφ y|) '' frontier Ω
  let SH : Set ℝ := (fun y => |fH y|) '' frontier Ω
  set δ : ℝ := sSup SH
  have hSH_ne : SH.Nonempty := hK.2.image _
  have hSH_bdd : BddAbove SH :=
    (hK.1.image_of_continuousOn (continuous_abs.comp_continuousOn hfH_c)).isBounded.bddAbove
  have hSφ_ne : Sφ.Nonempty := hK.2.image _
  have hδ_nn : 0 ≤ δ := by
    rcases hK.2 with ⟨y₀, hy₀⟩
    exact (abs_nonneg (fH y₀)).trans (le_csSup hSH_bdd ⟨y₀, hy₀, rfl⟩)
  have hH_le : ∀ y ∈ frontier Ω, |fH y| ≤ δ := fun y hy => le_csSup hSH_bdd ⟨y, hy, rfl⟩
  rw [zcT hΩ hfφ_c, zcT hΩ hfH_c,
    ← ENNReal.ofReal_mul hC_pos.le]
  refine ENNReal.ofReal_le_ofReal (csSup_le hSφ_ne ?_)
  rintro _ ⟨y, hy, rfl⟩
  by_cases hsmall : δ ≤ δ₀
  · rcases humb Ω (boundaryAverage Ω (meanCurvature Ω)) δ hΩ hvol hδ_nn hsmall hH_le with
      ⟨hR1, hR2, x₀, r, hcd, hhom, hr0, hr1, hr2, hHrad, hdom⟩
    have hHrad' : ∀ u ∈ Metric.sphere (0 : Vec3) 1,
        |levelSetMeanCurvature (zt r) (r u • u) -
          ((boundaryAverage Ω (meanCurvature Ω))⁻¹)⁻¹| ≤ δ := by
      intro u hu; rw [inv_inv]; exact hHrad u hu
    rcases hsph (boundaryAverage Ω (meanCurvature Ω))⁻¹ δ r hR1 hR2 hδ_nn
      (hsmall.trans hδε) hcd hhom hr0 hr1 hr2 hHrad' with
      ⟨a, r₁, r₂, hr₁, h12, hr₂, hpinch, hin, hout⟩
    have hinΩ : Metric.closedBall (a + x₀) r₁ ⊆ Ω := fun z hz => by
      simpa using (hdom (z - x₀)).mpr (hin (by
        rw [Metric.mem_closedBall, dist_eq_norm, show z - x₀ - a = z - (a + x₀) by abel]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
    have houtΩ : Ω ⊆ Metric.closedBall (a + x₀) r₂ := fun z hz => by
      have h := hout ((hdom (z - x₀)).mp (by simpa using hz))
      rw [Metric.mem_closedBall, dist_eq_norm] at h ⊢
      rwa [show z - (a + x₀) = z - x₀ - a by abel]
    have hosc := zd4 hΩ.1 (a + x₀) hr₁ h12 hr₂ hinΩ houtΩ
    have havg := zcU hΩ hφ_c (by linarith : 0 ≤ 100 * (r₂ - r₁)) hosc y hy
    calc |fφ y| ≤ 100 * (r₂ - r₁) := havg
      _ ≤ 100 * (C_sph * δ) := mul_le_mul_of_nonneg_left hpinch (by norm_num)
      _ = (100 * C_sph) * δ := by ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_nn
  · have hgt : δ₀ < δ := lt_of_not_ge hsmall
    have hosc : ∀ y₁ ∈ frontier Ω, ∀ y₂ ∈ frontier Ω,
        |electricPotential Ω y₁ - electricPotential Ω y₂| ≤ 2 * Real.pi + 1 := fun y₁ _ y₂ _ => by
      have b1 := zcK hΩ.1 hvol y₁
      have b2 := zcK hΩ.1 hvol y₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have havg := zcU hΩ hφ_c (by positivity) hosc y hy
    calc |fφ y| ≤ 2 * Real.pi + 1 := havg
      _ = ((2 * Real.pi + 1) / δ₀) * δ₀ := by field_simp [hδ₀.ne']
      _ ≤ ((2 * Real.pi + 1) / δ₀) * δ :=
          mul_le_mul_of_nonneg_left hgt.le (by positivity)
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_nn
