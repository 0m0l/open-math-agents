import OMAStatements.S_mo_101421
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.Metrizable.ContinuousMap

open scoped Manifold ContDiff Topology Interval
open MeasureTheory Set TopologicalSpace

noncomputable section

namespace OMA.S_mo_101421

private abbrev Line := Multiplicative ℝ

local instance : TopologicalSpace Line := inferInstanceAs (TopologicalSpace ℝ)
local instance : ChartedSpace ℝ Line := inferInstanceAs (ChartedSpace ℝ ℝ)
local instance : IsManifold 𝓘(ℝ, ℝ) ∞ Line :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)
local instance : T2Space Line := inferInstanceAs (T2Space ℝ)
local instance : SecondCountableTopology Line := inferInstanceAs (SecondCountableTopology ℝ)
local instance : MeasurableSpace Line := inferInstanceAs (MeasurableSpace ℝ)
local instance : BorelSpace Line := inferInstanceAs (BorelSpace ℝ)
local instance : LieGroup 𝓘(ℝ, ℝ) ∞ Line where
  contMDiff_mul := (inferInstance : LieAddGroup 𝓘(ℝ, ℝ) ∞ ℝ).contMDiff_add
  contMDiff_inv := (inferInstance : LieAddGroup 𝓘(ℝ, ℝ) ∞ ℝ).contMDiff_neg

private abbrev Test := SmoothTest ℝ Line
private abbrev Dist := Distribution ℝ Line
private abbrev Space := C(ℝ, ℝ)

local instance : IsUniformAddGroup Space := by
  let inclusion : Space →+ UniformOnFun ℝ ℝ {K | IsCompact K} :=
    { toFun := ContinuousMap.toUniformOnFunIsCompact
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsUniformInducing.isUniformAddGroup inclusion
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing

private def realTest (f : Test) : ℝ → ℝ :=
  fun x => f (Multiplicative.ofAdd x)

private theorem realTest_smooth (f : Test) : ContDiff ℝ ∞ (realTest f) :=
  contMDiff_iff_contDiff.mp f.contMDiff

private theorem chartDerivative_line (f : Test) (z : Line) (j : ℕ) (x : ℝ) :
    chartDerivative f z j x = ‖iteratedFDeriv ℝ j (realTest f) x‖ := rfl

/-- Point mass on the additive real line. -/
private def point (a : ℝ) : Dist :=
  ⟨{ toFun := fun f => realTest f a
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }, by
    classical
    refine ⟨{(Multiplicative.ofAdd a, {a})}, 0, 1, ?_, ?_⟩
    · intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨isCompact_singleton, subset_univ _⟩
    · intro f hf
      have h := hf _ (Finset.mem_singleton_self _) 0 le_rfl a (mem_singleton a)
      rwa [chartDerivative_line, norm_iteratedFDeriv_zero] at h⟩

private def intervalMeasure : Measure Line :=
  (volume : Measure ℝ).restrict (Ioc 0 1)

/-- Lebesgue measure restricted to the unit interval, as a distribution. -/
private def intervalMass : Dist :=
  ⟨{ toFun := fun f => ∫ x in (0 : ℝ)..1, realTest f x
     map_add' := by
       intro f g
       exact intervalIntegral.integral_add
         ((realTest_smooth f).continuous.intervalIntegrable 0 1)
         ((realTest_smooth g).continuous.intervalIntegrable 0 1)
     map_smul' := by
       intro r f
       exact intervalIntegral.integral_smul r (realTest f) }, by
    classical
    refine ⟨{(Multiplicative.ofAdd 0, Icc 0 1)}, 0, 1, ?_, ?_⟩
    · intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨isCompact_Icc, subset_univ _⟩
    · intro f hf
      change ‖∫ x in (0 : ℝ)..1, realTest f x‖ ≤ 1
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := 1) (f := realTest f) (fun x hx => by
          have h := hf _ (Finset.mem_singleton_self _) 0 le_rfl x
            (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hx))
          rwa [chartDerivative_line, norm_iteratedFDeriv_zero] at h)
      simpa using h⟩

/-- The negative derivative of the Dirac distribution at zero. -/
private def slope : Dist :=
  ⟨{ toFun := fun f => deriv (realTest f) 0
     map_add' := by
       intro f g
       exact deriv_add ((realTest_smooth f).differentiable (by simp) 0)
         ((realTest_smooth g).differentiable (by simp) 0)
     map_smul' := fun r f => deriv_const_mul_field r }, by
    classical
    refine ⟨{(Multiplicative.ofAdd 0, {0})}, 1, 1, ?_, ?_⟩
    · intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨isCompact_singleton, subset_univ _⟩
    · intro f hf
      have h := hf _ (Finset.mem_singleton_self _) 1 le_rfl 0 (mem_singleton 0)
      rwa [chartDerivative_line, norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at h⟩

/-- Convolving the interval measure with the negative Dirac derivative gives the
difference of the two endpoint masses. -/
private theorem interval_slope :
    IsConvolution intervalMass slope (point 1 - point 0) := by
  intro f
  have hf := realTest_smooth f
  have hg : ContDiff ℝ ∞ (deriv (realTest f)) := (contDiff_infty_iff_deriv.mp hf).2
  refine ⟨⟨fun x => deriv (realTest f) x.toAdd, contMDiff_iff_contDiff.mpr hg⟩, ?_, ?_⟩
  · intro x
    change deriv (realTest f) x.toAdd = deriv (fun y : ℝ => realTest f (x.toAdd + y)) 0
    have hInner : HasDerivAt (fun y : ℝ => x.toAdd + y) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add x.toAdd
    have hOuter : HasDerivAt (realTest f) (deriv (realTest f) x.toAdd) (x.toAdd + 0) := by
      simpa only [add_zero] using (hf.differentiable (by simp) x.toAdd).hasDerivAt
    simpa [Function.comp_def] using (hOuter.comp (0 : ℝ) hInner).deriv.symm
  · change realTest f 1 - realTest f 0 = ∫ x in (0 : ℝ)..1, deriv (realTest f) x
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt) (hg.continuous.intervalIntegrable 0 1)

private def shift (t : Line) (v : Space) : Space :=
  ⟨fun x => v (x + t.toAdd), v.continuous.comp (continuous_id.add continuous_const)⟩

private theorem continuous_shift : Continuous (fun p : Line × Space => shift p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Line × Space) × ℝ => p.1.2 (p.2 + p.1.1.toAdd))
  exact continuous_fst.snd.eval (continuous_snd.add (show
    Continuous (fun p : (Line × Space) × ℝ => p.1.1.toAdd) from continuous_fst.fst))

private def translation : Line →* (Space →L[ℝ] Space) where
  toFun t :=
    { toFun := shift t
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl
      cont := continuous_shift.comp (continuous_const.prodMk continuous_id) }
  map_one' := by ext v x; change v (x + 0) = v x; rw [add_zero]
  map_mul' s t := by
    ext v x
    change v (x + (s.toAdd + t.toAdd)) = v (x + s.toAdd + t.toAdd)
    rw [add_assoc]

private theorem interval_smoothing (v : Space) :
    Differentiable ℝ (fun x => ∫ t in (0 : ℝ)..1, v (t + x)) := by
  have hprim : Differentiable ℝ (fun y : ℝ => ∫ t in (0 : ℝ)..y, v t) := by
    intro y
    exact (v.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.differentiableAt
  have heq : (fun x => ∫ t in (0 : ℝ)..1, v (t + x)) =
      fun x => (∫ t in (0 : ℝ)..(1 + x), v t) - ∫ t in (0 : ℝ)..x, v t := by
    funext x
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    symm
    exact intervalIntegral.integral_interval_sub_left
      (v.continuous.intervalIntegrable 0 (1 + x)) (v.continuous.intervalIntegrable 0 x)
  rw [heq]
  exact (hprim.comp ((differentiable_const (1 : ℝ)).add differentiable_id)).sub hprim

private theorem noExtension : ¬ (type_of% @OMA.S_mo_101421.main) := by
  intro h
  obtain ⟨F, hconv, hmeasure, _⟩ :=
    h ℝ Line ℝ Space translation continuous_shift
  have hpoint (a x : ℝ) (v : Space) : (F (point a) v) x = v (x + a) := by
    have he := hmeasure (point a) (Measure.dirac (Multiplicative.ofAdd a))
      inferInstance ⟨{Multiplicative.ofAdd a}, isCompact_singleton, by simp⟩
      (fun f => by simp [point, realTest]) v (ContinuousMap.evalCLM ℝ x)
    simpa [translation, shift] using he
  have hinterval (x : ℝ) (v : Space) :
      (F intervalMass v) x = ∫ t in (0 : ℝ)..1, v (t + x) := by
    have hfin : IsFiniteMeasure intervalMeasure := by
      change IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 1))
      infer_instance
    have hsupp : ∃ K : Set Line, IsCompact K ∧ intervalMeasure Kᶜ = 0 := by
      let K : Set ℝ := Icc 0 1
      refine ⟨K, ?_, ?_⟩
      · exact (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
      change ((volume : Measure ℝ).restrict (Ioc 0 1)) (Icc (0 : ℝ) 1)ᶜ = 0
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      have hempty : (Icc (0 : ℝ) 1)ᶜ ∩ Ioc 0 1 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ht => ht.1 (Ioc_subset_Icc_self ht.2)
      rw [hempty, measure_empty]
    have he := hmeasure intervalMass intervalMeasure hfin hsupp
      (fun f => intervalIntegral.integral_of_le zero_le_one) v (ContinuousMap.evalCLM ℝ x)
    change (F intervalMass v) x = ∫ t, v (x + t) ∂((volume : Measure ℝ).restrict (Ioc 0 1)) at he
    rw [intervalIntegral.integral_of_le zero_le_one]
    simpa only [add_comm] using he
  let v : Space := ⟨abs, continuous_abs⟩
  have hidentity : F (point 1) - F (point 0) = (F intervalMass).comp (F slope) :=
    (map_sub F (point 1) (point 0)).symm.trans (hconv _ _ _ interval_slope)
  have heq (x : ℝ) : |x + 1| - |x| = ∫ t in (0 : ℝ)..1, (F slope v) (t + x) := by
    have he := congrArg (fun A : Space →L[ℝ] Space => A v x) hidentity
    change (F (point 1) v) x - (F (point 0) v) x = (F intervalMass (F slope v)) x at he
    simpa [hpoint, hinterval, v] using he
  have hd := (interval_smoothing (F slope v)) 0
  rw [← funext heq] at hd
  have hlinear : DifferentiableAt ℝ (fun x : ℝ => |x + 1|) 0 :=
    (differentiableAt_id.add_const 1).abs (by norm_num)
  have habs := hlinear.sub hd
  have heq' : (fun x : ℝ => |x + 1| - (|x + 1| - |x|)) = abs := by
    funext x
    ring
  change DifferentiableAt ℝ (fun x : ℝ => |x + 1| - (|x + 1| - |x|)) 0 at habs
  rw [heq'] at habs
  exact not_differentiableAt_abs_zero habs


end OMA.S_mo_101421

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101421.main) :=
  OMA.S_mo_101421.noExtension
