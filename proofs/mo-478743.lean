import OMAStatements.S_mo_478743
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
The independent inner-function construction adapts mjkang-estrella's MO 364960
proof (PR #217899, blob f8c845c2fdeb57e34c87d6091a767725089501d8) and the formal
statement by deepqntm. The adapted Lean code is under Apache-2.0, as in the
upstream LICENSE and NOTICE. Changes include inlining the two source blocks,
narrowing direct imports and adapting the surrounding transport and namespace
interfaces. The mathematical input is credited to Fu, Guo, Li and Qiu, with
the earlier Richards construction and subsequent countable formulation by
Fu, Li and Zhang. Public board note #2666039 independently identified the
marked-series approach and left analytic realization of the amplitudes open.
Here the modulus is realized by an outer function on one independent inner
coordinate and its argument is absorbed by the independent circular phase.
-/

namespace Hist06.Hardy
open Set Real

noncomputable def halfGap (p : ℝ) (a b : ℂ) : ℝ :=
  (‖a‖^p + ‖b‖^p)/2 - ‖(1/2 : ℝ) • (a+b)‖^p

private theorem averaged_norm_le (a b : ℂ) :
    ‖(1/2 : ℝ) • (a+b)‖ ≤ (‖a‖+‖b‖)/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  linarith [norm_add_le a b]

private theorem convex_average_bound {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x+y)/2)^p ≤ (x^p+y^p)/2 := by
  have h := (convexOn_rpow hp).2 hx hy
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  rw [add_div,add_div]
  simpa only [smul_eq_mul, one_div, ← div_eq_inv_mul] using h

theorem gap_nonnegative {p : ℝ} (hp : 1 ≤ p) (a b : ℂ) : 0 ≤ halfGap p a b := by
  unfold halfGap
  apply sub_nonneg.mpr
  exact (Real.rpow_le_rpow (norm_nonneg _) (averaged_norm_le a b) (by linarith)).trans
    (convex_average_bound hp (norm_nonneg _) (norm_nonneg _))

private theorem gap_positive {p : ℝ} (hp : 1 < p) {a b : ℂ} (hne : a≠b) :
    0 < halfGap p a b := by
  have hp0 : 0 < p := by linarith
  unfold halfGap
  apply sub_pos.mpr
  by_cases hnorm : ‖a‖ = ‖b‖
  · have hpar := parallelogram_law_with_norm ℝ a b
    have hd : 0<‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hh : ‖a+b‖ < 2*‖b‖ := by
      by_contra! hge
      have hx : (2*‖b‖)^2 ≤ ‖a+b‖^2 := by gcongr
      rw [hnorm] at hpar
      nlinarith [sq_pos_of_pos hd]
    have hhalf : ‖(1/2:ℝ) • (a+b)‖ < ‖b‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      linarith
    rw [hnorm]
    have h := Real.rpow_lt_rpow (norm_nonneg _) hhalf hp0
    linarith
  · have h := (strictConvexOn_rpow hp).2 (show ‖a‖∈Ici 0 from norm_nonneg _)
      (show ‖b‖∈Ici 0 from norm_nonneg _) hnorm
      (show 0<(1/2:ℝ) by norm_num) (show 0<(1/2:ℝ) by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have dif : ((‖a‖+‖b‖)/2)^p < (‖a‖^p+‖b‖^p)/2 := by
      rw [add_div,add_div]
      simpa only [smul_eq_mul, one_div, ← div_eq_inv_mul] using h
    exact (Real.rpow_le_rpow (norm_nonneg _) (averaged_norm_le a b) hp0.le).trans_lt dif

private theorem gap_smul (p : ℝ) (t : ℝ) (ht : 0 ≤ t) (a b : ℂ) :
    halfGap p (t•a) (t•b) = t^p*halfGap p a b := by
  have middle : ‖(1/2:ℝ) • (t•a+t•b)‖^p = t^p*‖(1/2:ℝ) • (a+b)‖^p := by
    rw [←smul_add,smul_comm (1/2:ℝ) t,norm_smul,Real.norm_of_nonneg ht,Real.mul_rpow ht (norm_nonneg _)]
  unfold halfGap
  rw [middle]
  simp only [norm_smul,Real.norm_of_nonneg ht,Real.mul_rpow ht (norm_nonneg _)]
  ring

theorem uniform_scalar_gap {p ε : ℝ} (hp : 1 < p) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ a b : ℂ,
      ε*(‖a‖+‖b‖) ≤ ‖a-b‖ → δ*(‖a‖+‖b‖)^p ≤ halfGap p a b := by
  let D := {x : ℂ × ℂ | ‖x.1‖+‖x.2‖=1 ∧ ε ≤ ‖x.1-x.2‖}
  have closed : IsClosed D := by
    exact (isClosed_eq (continuous_fst.norm.add continuous_snd.norm)
      (continuous_const : Continuous (fun _ : ℂ × ℂ => (1:ℝ)))).inter
      (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).norm))
  have bounded : D ⊆ Metric.closedBall (0:ℂ × ℂ) 1 := by
    intro x hx
    obtain ⟨h,_⟩ := hx
    rw [mem_closedBall_zero_iff,Prod.norm_def,sup_le_iff]
    exact ⟨by linarith [norm_nonneg x.2],by linarith [norm_nonneg x.1]⟩
  have compact := (isCompact_closedBall (0:ℂ × ℂ) 1).of_isClosed_subset closed bounded
  have hpos : ∀ x∈D, 0 < halfGap p x.1 x.2 := by
    intro x hx
    apply gap_positive hp
    intro eq
    have hh : ε ≤ ‖x.1-x.2‖ := hx.2
    rw [eq,sub_self,norm_zero] at hh
    linarith
  have mag : ∃ δ > (0:ℝ), ∀ x∈D, δ ≤ halfGap p x.1 x.2 := by
    by_cases hD : D.Nonempty
    · have con : Continuous (fun x : ℂ × ℂ => halfGap p x.1 x.2) := by
        let power := Real.continuous_rpow_const (show 0 ≤ p by linarith)
        have hm : Continuous (fun x : ℂ × ℂ => ‖(1/2:ℝ) • (x.1+x.2)‖) := by fun_prop
        exact (((power.comp continuous_fst.norm).add
          (power.comp continuous_snd.norm)).div_const 2).sub (power.comp hm)
      obtain ⟨x,hx,hh⟩ := compact.exists_isMinOn hD con.continuousOn
      exact ⟨_,hpos x hx,fun y hy => hh hy⟩
    · exact ⟨1,by norm_num,fun y hy => (hD ⟨y,hy⟩).elim⟩
  obtain ⟨δ,hδ,hmin⟩ := mag
  refine ⟨δ,hδ,?_⟩
  intro a b hd
  let r := ‖a‖+‖b‖
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  by_cases hr : r=0
  · change δ*r^p ≤ _
    rw [hr,Real.zero_rpow (by linarith : p≠0),mul_zero]
    exact gap_nonnegative hp.le a b
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  let x := r⁻¹ • a
  let y := r⁻¹ • b
  have hx : (x,y) ∈ D := by
    change ‖r⁻¹ • a‖+‖r⁻¹ • b‖=1 ∧ ε ≤ ‖r⁻¹ • a-r⁻¹ • b‖
    rw [←smul_sub]
    simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0)]
    constructor
    · rw [←mul_add]
      change r⁻¹*r=1
      exact inv_mul_cancel₀ hr
    · rw [inv_mul_eq_div]
      exact (le_div_iff₀ hrp).mpr hd
  have h := hmin (x,y) hx
  have ea : r • x=a := by
    change r • (r⁻¹ • a)=a
    rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  have eb : r • y=b := by
    change r • (r⁻¹ • b)=b
    rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  change δ*r^p ≤ halfGap p a b
  rw [←ea,←eb,gap_smul p r hr0]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr0 p)

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Real

private theorem add_rpow_le {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^p ≤ (2:ℝ)^p*(x^p+y^p) := by
  have hg : x+y ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
  have hz : 0 ≤ max x y := hx.trans (le_max_left x y)
  calc
    _ ≤ (2*max x y)^p := Real.rpow_le_rpow (by positivity) hg hp
    _ = _^p*(max x y)^p := Real.mul_rpow (by norm_num) hz
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total x y with he | he
      · rw [max_eq_right he]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx p)
      · rw [max_eq_left he]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hy p)

theorem power_gap_controls_difference {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ a b : ℂ,
      δ*‖a-b‖^p ≤ δ*(2*ε)^p*(‖a‖^p+‖b‖^p)+halfGap p a b := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨δ,hδ,h⟩ := uniform_scalar_gap hp hε
  refine ⟨δ,hδ,?_⟩
  intro a b
  have S : 0 ≤ ‖a‖+‖b‖ := by positivity
  by_cases he : ε*(‖a‖+‖b‖) ≤ ‖a-b‖
  · have hdist : ‖a-b‖^p ≤ (‖a‖+‖b‖)^p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le a b) hp0
    have hg := (mul_le_mul_of_nonneg_left hdist hδ.le).trans (h a b he)
    exact hg.trans (le_add_of_nonneg_left (by positivity))
  · have hg := Real.rpow_le_rpow (norm_nonneg _) (le_of_lt (lt_of_not_ge he)) hp0
    rw [Real.mul_rpow hε.le S] at hg
    have hb := add_rpow_le hp0 (norm_nonneg a) (norm_nonneg b)
    have hscaled := (mul_le_mul_of_nonneg_left hg hδ.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
        (Real.rpow_nonneg hε.le p)) hδ.le)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hε.le]
    calc
      δ*‖a-b‖^p ≤ δ*(2^p*ε^p)*(‖a‖^p+‖b‖^p) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hscaled
      _ ≤ _ := le_add_of_nonneg_right (gap_nonnegative hp.le a b)

theorem integral_gap_controls_difference {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    ∃ δ > (0:ℝ), ∀ f g : Ω → ℂ,
      MemLp f (ENNReal.ofReal p) μ → MemLp g (ENNReal.ofReal p) μ →
      δ*(∫ t, ‖f t-g t‖^p ∂μ) ≤
        δ*(2*ε)^p*((∫ t, ‖f t‖^p ∂μ)+(∫ t, ‖g t‖^p ∂μ))+
          ((∫ t, ‖f t‖^p ∂μ)+(∫ t, ‖g t‖^p ∂μ))/2 -
            ∫ t, ‖(1/2:ℝ) • (f t+g t)‖^p ∂μ := by
  obtain ⟨δ,hδ,h⟩ := power_gap_controls_difference hp hε
  refine ⟨δ,hδ,?_⟩
  intro f g hf hg
  have hp0 : 0 < p := by linarith
  have int {f : Ω → ℂ} (h : MemLp f (ENNReal.ofReal p) μ) :
      Integrable (fun t => ‖f t‖^p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using h.integrable_norm_rpow (by simp [hp0]) (by simp)
  have a := int hf
  have b := int hg
  have diff := int (hf.sub hg)
  have middle := int ((hf.add hg).const_smul (1/2:ℝ))
  have gap : Integrable (fun t => halfGap p (f t) (g t)) μ := by
    unfold halfGap
    exact ((a.add b).div_const 2).sub middle
  have hmono := integral_mono_ae (diff.const_mul δ)
    (((a.add b).const_mul (δ*(2*ε)^p)).add gap)
    (Filter.Eventually.of_forall fun t => h (f t) (g t))
  have combined : Integrable (fun t => (δ*(2*ε)^p)*(‖f t‖^p+‖g t‖^p)) μ :=
    (a.add b).const_mul _
  change (∫ t, δ*‖f t-g t‖^p ∂μ) ≤
    (∫ t, (δ*(2*ε)^p)*(‖f t‖^p+‖g t‖^p)+halfGap p (f t) (g t) ∂μ) at hmono
  rw [integral_const_mul,integral_add combined gap,integral_const_mul,integral_add a b] at hmono
  unfold halfGap at hmono
  have midI : Integrable (fun t => ‖(1/2:ℝ) • (f t+g t)‖^p) μ := middle
  have avgI : Integrable (fun t => (‖f t‖^p+‖g t‖^p)/2) μ := (a.add b).div_const 2
  rw [integral_sub avgI midI,integral_div,integral_add a b] at hmono
  linarith only [hmono]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Real Filter Topology

private theorem distance_power_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (f g : Ω → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    dist (hf.toLp f) (hg.toLp g) ^ p = ∫ t, ‖f t-g t‖^p ∂μ := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hd := (hf.sub hg).integrable_norm_rpow hp' ENNReal.ofReal_ne_top
  have pn : 0 ≤ p := hp.le
  have hx : (ENNReal.ofReal p).toReal=p := ENNReal.toReal_ofReal pn
  have hbo :
      (∫⁻ t, ‖f t-g t‖ₑ ^ p ∂μ).toReal = ∫ t, ‖f t-g t‖ ^ p ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      apply lintegral_congr
      intro t
      rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
    · exact Eventually.of_forall fun _ => by positivity
    · simpa [hx] using hd.aestronglyMeasurable
  rw [Lp.dist_edist, Lp.edist_toLp_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top,
    hx, ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  exact hbo

/-- A bounded sequence whose midpoint integrals approach their common
upper bound is Cauchy in the complex Lp space. -/
theorem cauchy_of_midpoint_integrals
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p B : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hB : 0 ≤ B) (f : ℕ → Ω → ℂ)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hbound : ∀ n, (∫ t, ‖f n t‖^p ∂μ) ≤ B)
    (hmid : ∀ η>0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      B-η ≤ ∫ t, ‖(1/2:ℝ) • (f m t+f n t)‖^p ∂μ) :
    CauchySeq (fun n => (hf n).toLp (f n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have p0 : 0 < p := by linarith
  let L := ε^p
  have hL : 0 < L := Real.rpow_pos_of_pos hε _
  let α := (L/(4*(B+1)))^(p⁻¹)/2
  have hb : 0 < B+1 := by linarith
  have neu : 0 < L/(4*(B+1)) := by positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have pow : (2*α)^p=L/(4*(B+1)) := by
    rw [show 2*α=(L/(4*(B+1)))^(p⁻¹) by dsimp [α]; ring,
      ← Real.rpow_mul neu.le,inv_mul_cancel₀ p0.ne',rpow_one]
  obtain ⟨δ,hδ,h⟩ := integral_gap_controls_difference (μ:=μ) hp hα
  obtain ⟨N,hN⟩ := hmid (δ*L/2) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [←Real.rpow_lt_rpow_iff dist_nonneg hε.le p0, distance_power_formula p0 _ _ (hf m) (hf n)]
  have hh := h (f m) (f n) (hf m) (hf n)
  have hm' := hbound m
  have hn' := hbound n
  have mid := hN m n hm hn
  have hbnd : (2*α)^p*B < L/4 := by
    rw [pow]
    have he : L/(4*(B+1)) * (B+1)=L/4 := by field_simp
    have ht := mul_lt_mul_of_pos_left (show B < B+1 by linarith) neu
    rw [he] at ht
    exact ht
  have hmain : δ*(2*α)^p*((∫ t, ‖f m t‖^p ∂μ)+(∫ t, ‖f n t‖^p ∂μ)) < δ*L/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hm' hn') (by positivity))
    have hh := mul_lt_mul_of_pos_left hbnd hδ
    nlinarith only [hh]
  apply lt_of_mul_lt_mul_left _ hδ.le
  nlinarith only [hh,hm',hn',mid,hmain]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory AddCircle Filter Set Real
open scoped Topology

abbrev CircleArgument := UnitAddCircle
noncomputable abbrev haar : Measure CircleArgument := haarAddCircle

private lemma continuous_integrable_on_circle {E : Type*} [NormedAddCommGroup E]
    {μ : Measure CircleArgument} [IsFiniteMeasure μ] {f : CircleArgument → E}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A probability kernel averaging the translates of a continuous complex
function is contractive for the integral of its pth norm power. -/
theorem circle_average_power_contraction {p : ℝ} (hp : 1 ≤ p)
    (ν : Measure CircleArgument) [IsProbabilityMeasure ν]
    (f g : CircleArgument → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hmean : ∀ x, g x=∫ y, f (x-y) ∂ν) :
    (∫ x, ‖g x‖^p ∂haar) ≤ ∫ x, ‖f x‖^p ∂haar := by
  have hpow : Continuous (fun x : ℝ => x^p) := Real.continuous_rpow_const (by linarith : 0 ≤ p)
  have hGn : Continuous (fun x : CircleArgument => ‖g x‖^p) := hpow.comp hg.norm
  have hFn : Continuous (fun x : CircleArgument => ‖f x‖^p) := hpow.comp hf.norm
  let H (x y : CircleArgument) := ‖f (x-y)‖^p
  have hH : Continuous (Function.uncurry H) := hFn.comp (continuous_fst.sub continuous_snd)
  have hHintegrable : Integrable (Function.uncurry H) (haar.prod ν) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hloc (x : CircleArgument) : ‖g x‖^p ≤ ∫ y, H x y ∂ν := by
    have hxn : Continuous (fun y : CircleArgument => ‖f (x-y)‖) :=
      hf.norm.comp (continuous_const.sub continuous_id)
    have hxp : Continuous (H x) := hpow.comp hxn
    have jensen := (convexOn_rpow hp).map_integral_le hpow.continuousOn isClosed_Ici
      (Eventually.of_forall (fun _ : CircleArgument => norm_nonneg (_ : ℂ)))
      (continuous_integrable_on_circle (μ:=ν) hxn)
      (continuous_integrable_on_circle (μ:=ν) hxp)
    rw [hmean]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (by linarith)).trans jensen
  calc
    _ ≤ ∫ x, (∫ y, H x y ∂ν) ∂haar :=
      integral_mono_ae (continuous_integrable_on_circle hGn) hHintegrable.integral_prod_left
        (Eventually.of_forall hloc)
    _ = ∫ y, (∫ x, H x y ∂haar) ∂ν := integral_integral_swap hHintegrable
    _ = _ := by
      have htrans (y : CircleArgument) : (∫ x, H x y ∂haar)=∫ x, ‖f x‖^p ∂haar := by
        have ht := measurePreserving_add_right (haar : Measure CircleArgument) (-y)
        simpa [H,Function.comp_def,sub_eq_add_neg] using
          ht.integral_comp (MeasurableEquiv.addRight (-y)).measurableEmbedding
            (fun x : CircleArgument => ‖f x‖^p)
      simp only [htrans,integral_const,probReal_univ,one_smul]

/-- A continuous nonnegative averaging kernel of mass one determines a
probability measure and recovers the weighted complex integral. -/
theorem circle_kernel_contraction {p : ℝ} (hp : 1 ≤ p)
    (K : CircleArgument → ℝ) (hK : Continuous K) (hK0 : ∀ x, 0 ≤ K x)
    (hmass : (∫ x, K x ∂haar)=1)
    (f g : CircleArgument → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hmean : ∀ x, g x=∫ y, K y • f (x-y) ∂haar) :
    (∫ x, ‖g x‖^p ∂haar) ≤ ∫ x, ‖f x‖^p ∂haar := by
  let ν := haar.withDensity (fun y => ENNReal.ofReal (K y))
  let : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (continuous_integrable_on_circle hK)
        (Eventually.of_forall hK0),hmass,ENNReal.ofReal_one]⟩
  apply circle_average_power_contraction hp ν f g hf hg
  intro x
  rw [hmean]
  dsimp [ν]
  rw [integral_withDensity_eq_integral_toReal_smul (hK.measurable.ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hK0 _)]; rfl

end Hist06.Hardy

/-!
# Independent inner functions on the unit disk

Source: https://mathoverflow.net/questions/364960

Question: let `𝔻` be the open unit disk and let `φ : 𝔻 → 𝔻` be an inner function with `φ(0) = 0`.
Can there be another inner function `ψ : 𝔻 → 𝔻` with `ψ(0) = 0` and `⟨φⁿ, ψᵐ⟩ = 0` for all
`n, m ≥ 1`, where `⟨·, ·⟩` is the inner product of the Hardy space `H²(𝔻)`? For `φ(z) = z` there
is no such `ψ` (the condition would say that no `ψᵐ` has a Taylor coefficient of positive index),
so the question is whether such a pair `φ, ψ` exists at all. `main` states that it does.

Since `φ(0) = ψ(0) = 0`, the condition says exactly that the boundary values of `φ` and `ψ`, as
random variables on the unit circle with normalized arc length, are independent, which explains
the title.

Conventions:
* An inner function is holomorphic on `𝔻`, maps `𝔻` into `𝔻`, and has radial limits of modulus `1`
  at almost every point `e^{iθ}` of the unit circle (radial limits of bounded holomorphic functions
  exist almost everywhere by Fatou's theorem).
* The inner product of `f, g ∈ H²(𝔻)` is
  `⟨f, g⟩ = lim_{r → 1⁻} (2π)⁻¹ ∫₀^{2π} f(re^{iθ}) conj(g(re^{iθ})) dθ`; the limit exists for
  bounded holomorphic `f` and `g`, such as `φⁿ` and `ψᵐ`. The question writes a supremum over `r`,
  which agrees with this limit when `f = g` (the integral is then nondecreasing in `r`). The factor
  `(2π)⁻¹` does not affect vanishing and is dropped.
* `ℕ` in the question means the positive integers, since `⟨φ⁰, ψ⁰⟩ = ⟨1, 1⟩ = 1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_364960

open Filter Topology

/-- `φ` is an inner function on the unit disk: holomorphic on `𝔻`, mapping `𝔻` into `𝔻`, with
radial limits of modulus `1` at almost every point `e^{iθ}` of the unit circle. -/
def IsInner (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r : ℝ => φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (𝓝[<] 1) (𝓝 w)

/-- `f` and `g` are orthogonal in `H²(𝔻)`: `∫₀^{2π} f(re^{iθ}) conj(g(re^{iθ})) dθ → 0` as
`r → 1⁻`. -/
def HardyOrthogonal (f g : ℂ → ℂ) : Prop :=
  Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (𝓝[<] 1) (𝓝 0)

end OMA.S_mo_364960

namespace OMA.X_mo_364960

open Set Filter MeasureTheory AddCircle UnitAddTorus Function
open scoped Topology ComplexConjugate BigOperators ENNReal NNReal

abbrev Torus := UnitAddCircle

noncomputable abbrev σ : Measure Torus := AddCircle.haarAddCircle

noncomputable abbrev σPi (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi (fun _ : d => σ)

def winding (j : ℕ) (x : Torus) : UnitAddTorus (Fin 3) :=
  fun i => j ^ i.val • x

theorem winding_continuous (j : ℕ) : Continuous (winding j) :=
  continuous_pi fun _ => continuous_nsmul _

theorem winding_character (j : ℕ) (n : Fin 3 → ℤ) (x : Torus) :
    mFourier n (winding j x) = fourier (∑ i, n i * (j : ℤ)^i.val) x := by
  have h (i : Fin 3) :
      fourier (n i) (winding j x i) = fourier (n i * (j : ℤ)^i.val) x := by
    simp only [fourier_apply, winding, ← Nat.cast_pow, mul_smul, natCast_zsmul]
  simp only [mFourier, ContinuousMap.coe_mk, h]
  have H (s : Finset (Fin 3)) :
      (∏ i ∈ s, fourier (n i * (j : ℤ)^i.val) x) =
        fourier (∑ i ∈ s, n i * (j : ℤ)^i.val) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, fourier_zero]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, fourier_add, ih]
  exact H _

theorem winding_index_eventually_ne_zero {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    ∀ᶠ j : ℕ in atTop, (∑ i, n i * (j : ℤ)^i.val) ≠ 0 := by
  let p : Polynomial ℤ := ∑ i : Fin 3, Polynomial.monomial i.val (n i)
  have hp (i : Fin 3) : p.coeff i.val = n i := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show j.val ≠ i.val from fun he => hji (Fin.ext he)]
    · simp
  have hp0 : p ≠ 0 := by
    intro h
    apply hn
    funext i
    simpa [h] using (hp i).symm
  obtain ⟨B,hB⟩ := (Polynomial.finite_setOfPred_isRoot hp0).bddAbove
  have ht : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_atTop.mp ht (B+1)] with j hj
  intro he
  have hroot : (j : ℤ) ∈ {x | p.IsRoot x} := by
    change p.eval (j:ℤ) = 0
    simpa [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using he
  have := hB hroot
  omega

theorem mean_fourier (n : ℤ) : (∫ x : Torus, fourier n x ∂σ) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) (0 : ℤ)
  rw [fourierCoeff] at h
  simpa [Pi.single_apply, eq_comm] using h

theorem mean_mFourier (n : Fin 3 → ℤ) :
    (∫ x : UnitAddTorus (Fin 3), mFourier n x ∂σPi (Fin 3)) = if n = 0 then 1 else 0 := by
  rw [mFourier, ContinuousMap.coe_mk, integral_fintype_prod_eq_prod]
  simp_rw [mean_fourier]
  split_ifs with hn
  · simp [hn]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem eventually_mean_character (n : Fin 3 → ℤ) :
    ∀ᶠ j : ℕ in atTop,
      (∫ x : Torus, mFourier n (winding j x) ∂σ) =
        ∫ x : UnitAddTorus (Fin 3), mFourier n x ∂σPi (Fin 3) := by
  simp only [winding_character, mean_fourier, mean_mFourier]
  by_cases hn : n = 0
  · simp [hn]
  · filter_upwards [winding_index_eventually_ne_zero hn] with j hj
    simp [hj, hn]

theorem winding_equidistributes (f : C(UnitAddTorus (Fin 3), ℂ)) :
    Tendsto (fun j : ℕ => ∫ x : Torus, f (winding j x) ∂σ) atTop
      (𝓝 (∫ x : UnitAddTorus (Fin 3), f x ∂σPi (Fin 3))) := by
  classical
  let Y := UnitAddTorus (Fin 3)
  let S := Submodule.span ℂ (range (mFourier (d := Fin 3)))
  have hspan (g : C(Y,ℂ)) (hg : g ∈ S) : ∀ᶠ j : ℕ in atTop,
      (∫ x : Torus, g (winding j x) ∂σ) = ∫ x : Y, g x ∂σPi (Fin 3) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n,rfl⟩ := hg
      exact eventually_mean_character n
    | zero =>
      exact Eventually.of_forall fun _ => by
        simp only [ContinuousMap.zero_apply]
        rw [integral_zero, integral_zero]
    | add g h _ _ hg hh =>
      filter_upwards [hg,hh] with j hgj hhj
      simp only [ContinuousMap.add_apply]
      rw [integral_add, integral_add, hgj, hhj]
      all_goals
        apply Continuous.integrable_of_hasCompactSupport
        · first | exact g.continuous.comp (winding_continuous j) |
            exact h.continuous.comp (winding_continuous j) | fun_prop
        · exact HasCompactSupport.of_compactSpace _
    | smul r g _ hg =>
      filter_upwards [hg] with j hgj
      simp only [ContinuousMap.smul_apply]
      rw [integral_smul, integral_smul, hgj]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfc : f ∈ closure (S : Set C(Y,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.mp hfc (ε/3) (by positivity)
  have hgf' : ‖f-g‖ < ε/3 := by
    rw [dist_eq_norm] at hgf
    exact hgf
  have hbd (y : Y) : ‖f y - g y‖ ≤ ‖f-g‖ := (f-g).norm_coe_le_norm y
  have h2 : ‖(∫ y : Y, f y ∂σPi (Fin 3)) - ∫ y : Y, g y ∂σPi (Fin 3)‖ ≤ ‖f-g‖ := by
    rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := σPi (Fin 3)) (Eventually.of_forall hbd))
  filter_upwards [hspan g hg] with j hj
  rw [dist_eq_norm]
  have h1 : ‖(∫ x : Torus, f (winding j x) ∂σ) - ∫ x : Torus, g (winding j x) ∂σ‖ ≤ ‖f-g‖ := by
    have hif : Integrable (fun x : Torus => f (winding j x)) σ :=
      (f.continuous.comp (winding_continuous j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hig : Integrable (fun x : Torus => g (winding j x)) σ :=
      (g.continuous.comp (winding_continuous j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hif hig]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := σ) (Eventually.of_forall fun x => hbd (winding j x)))
  let A := ∫ x : Torus, f (winding j x) ∂σ
  let B := ∫ y : Y, g y ∂σPi (Fin 3)
  let C := ∫ y : Y, f y ∂σPi (Fin 3)
  change ‖A-C‖ < ε
  have hh : ‖A-C‖ ≤ ‖A-B‖ + ‖C-B‖ := by
    rw [norm_sub_rev C B]
    calc
      _ = ‖(A-B)+(B-C)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [hj] at h1
  change ‖A-B‖ ≤ _ at h1
  change ‖C-B‖ ≤ _ at h2
  linarith


noncomputable def phase (x : Torus) : ℂ := AddCircle.toCircle x

theorem phase_continuous : Continuous phase :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

@[simp]
theorem phase_norm (x : Torus) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem phase_nsmul (n : ℕ) (x : Torus) : phase (n • x) = phase x ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact congrArg Subtype.val (AddCircle.toCircle_add _ _)

theorem phase_sphere (x : Torus) : phase x ∈ Metric.sphere 0 1 := by
  simp

theorem analyticOnNhd_diffCont {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) : DiffContOnCl ℂ f (Metric.ball 0 1) :=
  ⟨(h.differentiableOn).mono Metric.ball_subset_closedBall, by
    simpa [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] using h.continuousOn⟩

theorem phase_surjective_on_sphere {z : ℂ} (hz : z ∈ Metric.sphere 0 1) :
    ∃ x : Torus, phase x = z := by
  refine ⟨((Complex.arg z/(2*Real.pi) : ℝ) : Torus), ?_⟩
  have hr : 2*Real.pi * (Complex.arg z/(2*Real.pi)) = Complex.arg z := by
    field_simp [Real.pi_ne_zero]
  have he : phase (((Complex.arg z/(2*Real.pi) : ℝ)) : Torus) =
      circleMap 0 1 (2*Real.pi * (Complex.arg z/(2*Real.pi))) := by
    simp [phase, AddCircle.toCircle, circleMap]
  rw [he, hr]
  simpa [circleMap, mem_sphere_zero_iff_norm.mp hz] using Complex.norm_mul_exp_arg_mul_I z

theorem mean_phase_eq_avg (f : ℂ → ℂ) :
    (∫ x : Torus, f (phase x) ∂σ) = Real.circleAverage f 0 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [inv_one, one_smul, zero_add]
  have h (x : ℝ) : phase (x : Torus) = circleMap 0 1 ((2*Real.pi)*x) := by
    simp [phase, AddCircle.toCircle, circleMap]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (circleMap 0 1 x)) hπ.ne']
  simp [Real.circleAverage]

theorem mean_phase {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) :
    (∫ x : Torus, f (phase x) ∂σ) = f 0 := by
  rw [mean_phase_eq_avg]
  apply DiffContOnCl.circleAverage
  simpa only [abs_one] using analyticOnNhd_diffCont hf

theorem disk_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    {c : ℝ} (hc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ c) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ≤ c := by
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) ⟨0, Metric.mem_ball_self (by norm_num)⟩
    (analyticOnNhd_diffCont hf)
  rw [frontier_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hz
  rw [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hmax
  exact fun y hy => (hmax hy).trans (hc z hz)

noncomputable def mob (a u : ℂ) : ℂ := (a + u)/(1 + conj a * u)

theorem mob_den_ne {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) : 1 + conj a * u ≠ 0 := by
  intro he
  have he' : conj a * u = -1 := by linear_combination he
  have hn := congrArg norm he'
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at hn
  have hl := mul_le_mul_of_nonneg_left hu (norm_nonneg a)
  linarith

theorem mob_norm {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) : ‖mob a u‖ = 1 := by
  have hc : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have he : conj (a + u) * u = 1 + conj a * u := by
    rw [map_add, add_mul, hc, add_comm]
  have he' := congrArg norm he
  simp only [norm_mul, Complex.norm_conj, hu, mul_one] at he'
  unfold mob
  rw [norm_div, he']
  exact div_self (norm_ne_zero_iff.mpr (mob_den_ne ha hu.le))

theorem mob_analytic {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) (m : ℕ) :
    AnalyticOnNhd ℂ (fun z => mob a (v*z)^m) (Metric.closedBall 0 1) := by
  intro z hz
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
  have hvz : ‖v*z‖ ≤ 1 := by rwa [norm_mul, hv, one_mul]
  unfold mob
  have hu : AnalyticAt ℂ (fun z : ℂ => v*z) z := analyticAt_const.mul analyticAt_id
  exact ((analyticAt_const.add hu).div (analyticAt_const.add (analyticAt_const.mul hu))
    (mob_den_ne ha hvz)).pow m

theorem mean_mob_pow {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) (m : ℕ) :
    (∫ x : Torus, mob a (v * phase x)^m ∂σ) = a^m := by
  simpa [mob] using mean_phase (mob_analytic ha hv m)

noncomputable def reflect (p : Polynomial ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ p.support, conj (p.coeff i) * z^(N-i)

theorem reflect_analytic (p : Polynomial ℂ) (N : ℕ) (z : ℂ) : AnalyticAt ℂ (reflect p N) z := by
  unfold reflect
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_id.pow _)

theorem reflect_sphere (p : Polynomial ℂ) {N : ℕ} (hN : p.natDegree ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    reflect p N z = z^N * conj (p.eval z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  have hc : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  rw [reflect, p.eval_eq_sum, Polynomial.sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : i ≤ N := (Polynomial.le_natDegree_of_mem_supp i hi).trans hN
  rw [map_mul, map_pow]
  calc
    _ = (z^(N-i) * conj (p.coeff i)) * 1 := by ring
    _ = (z^(N-i) * conj (p.coeff i)) * (conj z ^ i * z ^ i) := by
      rw [← mul_pow, hc, one_pow]
    _ = _ := by rw [← (show z^(N-i) * z^i = z^N by rw [← pow_add, Nat.sub_add_cancel hp])]; ring

noncomputable def analyticUpdate (p : Polynomial ℂ) (N j : ℕ) (z : ℂ) : ℂ :=
  (p.eval z + z^(N+j))/(1 + reflect p N z * z^j)

theorem analyticUpdate_phase (p : Polynomial ℂ) {N : ℕ} (hN : p.natDegree ≤ N) (j : ℕ) (x : Torus) :
    analyticUpdate p N j (phase x) = mob (p.eval (phase x)) (phase x ^ N * phase (j • x)) := by
  rw [analyticUpdate, reflect_sphere p hN (phase_norm x), mob, phase_nsmul, pow_add]
  congr 1
  ring


theorem analyticUpdate_analytic (p : Polynomial ℂ) {N j : ℕ}
    (hN : p.natDegree ≤ N) (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1) :
    AnalyticOnNhd ℂ (analyticUpdate p N j) (Metric.closedBall 0 1) := by
  have hR : AnalyticOnNhd ℂ (reflect p N) (Metric.closedBall 0 1) :=
    fun z _ => reflect_analytic p N z
  have hQc : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖reflect p N z‖ < 1 := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    rw [reflect_sphere p hN hn, norm_mul, norm_pow, Complex.norm_conj, hn, one_pow, one_mul]
    exact hp z hz
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
    ⟨0, Metric.mem_ball_self (by norm_num)⟩ (analyticOnNhd_diffCont hR)
  rw [frontier_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hz
  rw [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hmax
  intro w hw
  have hNw : ‖reflect p N w‖ < 1 := (hmax hw).trans_lt (hQc z hz)
  have hn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  have hden : 1 + reflect p N w * w^j ≠ 0 := by
    intro h
    have H : reflect p N w * w^j = -1 := by linear_combination h
    have hh := congrArg norm H
    simp only [norm_mul, norm_pow, norm_neg, norm_one] at hh
    have hl := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := j) (norm_nonneg w) hn) (norm_nonneg (reflect p N w))
    linarith
  unfold analyticUpdate
  have hpa : AnalyticAt ℂ p.eval w := AnalyticOnNhd.eval_polynomial p w (mem_univ w)
  exact (hpa.add (analyticAt_id.pow _)).div
    (analyticAt_const.add ((hR w hw).mul (analyticAt_id.pow _))) hden

theorem analyticUpdate_inner (p : Polynomial ℂ) {N j : ℕ}
    (hN : p.natDegree ≤ N) (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1) :
    ∀ x : Torus, ‖analyticUpdate p N j (phase x)‖ = 1 := by
  intro x
  rw [analyticUpdate_phase p hN]
  refine mob_norm (hp _ (phase_sphere x)) ?_
  rw [norm_mul, norm_pow, phase_norm, phase_norm, one_pow, one_mul]

noncomputable def complexMoment (f g : ℂ → ℂ) (m n : ℕ) : ℂ :=
  ∫ x : Torus, f (phase x)^m * conj (g (phase x)^n) ∂σ

theorem integral_fin3_split (f : C(UnitAddTorus (Fin 3), ℂ)) :
    (∫ x, f x ∂σPi (Fin 3)) =
      ∫ a, ∫ b, ∫ c, f (Fin.cons a (Fin.cons b (fun _ : Fin 1 => c))) ∂σ ∂σ ∂σ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Torus) (0 : Fin 3)
  have hE : MeasurePreserving e (σPi (Fin 3)) (σ.prod (σPi (Fin 2))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => σ) 0
  have es (x : Torus × UnitAddTorus (Fin 2)) : e.symm x = Fin.cons x.1 x.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← hE.symm.integral_comp' f]
  have hcont : Continuous (fun x : Torus × UnitAddTorus (Fin 2) => f (e.symm x)) := by
    apply f.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [es]
    all_goals fun_prop
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with a
  let e₂ : UnitAddTorus (Fin 2) ≃ᵐ Torus × Torus := MeasurableEquiv.finTwoArrow
  have es₂ (x : Torus × Torus) : e₂.symm x = Fin.cons x.1 (fun _ : Fin 1 => x.2) := by
    funext i
    fin_cases i <;> rfl
  have hE₂ : MeasurePreserving e₂ (σPi (Fin 2)) (σ.prod σ) := measurePreserving_finTwoArrow σ
  rw [← hE₂.symm.integral_comp' (fun x => f (e.symm (a,x)))]
  have hcont₂ : Continuous (fun x : Torus × Torus => f (e.symm (a,e₂.symm x))) := by
    apply f.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [es, es₂]
    all_goals fun_prop
  rw [integral_prod _ (hcont₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae <| Eventually.of_forall fun b => ?_
  refine integral_congr_ae <| Eventually.of_forall fun c => ?_
  change f (e.symm (a,e₂.symm (b,c))) = _
  rw [es, es₂]

theorem rational_updates_weighted (p q : Polynomial ℂ) (w : C(Torus,ℂ)) {N P : ℕ}
    (hN : p.natDegree ≤ N) (hP : q.natDegree ≤ P)
    (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖q.eval z‖ < 1) (m n : ℕ) :
    Tendsto (fun j : ℕ => ∫ x : Torus,
      analyticUpdate p N j (phase x)^m * (w x * conj (analyticUpdate q P (j^2) (phase x)^n)) ∂σ)
      atTop (𝓝 (∫ x : Torus, p.eval (phase x)^m * (w x * conj (q.eval (phase x)^n)) ∂σ)) := by
  let A : Torus → Torus → ℂ := fun a b => mob (p.eval (phase a)) (phase a ^ N * phase b)^m
  let B : Torus → Torus → ℂ := fun a c => w a * conj (mob (q.eval (phase a)) (phase a ^ P * phase c)^n)
  have hphase : Continuous phase := phase_continuous
  have hA : Continuous (fun z : UnitAddTorus (Fin 3) => A (z 0) (z 1)) := by
    unfold A mob
    apply Continuous.pow
    have hc := phase_continuous
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    apply mob_den_ne (hp _ (phase_sphere _))
    simp [norm_pow]
  have hB : Continuous (fun z : UnitAddTorus (Fin 3) => B (z 0) (z 2)) := by
    unfold B mob
    apply (w.continuous.comp (continuous_apply 0)).mul
    apply Complex.continuous_conj.comp
    apply Continuous.pow
    have hc := phase_continuous
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    apply mob_den_ne (hq _ (phase_sphere _))
    simp [norm_pow]
  let F : C(UnitAddTorus (Fin 3), ℂ) := ⟨fun x => A (x 0) (x 1) * B (x 0) (x 2), hA.mul hB⟩
  have hLim : (∫ x, F x ∂σPi (Fin 3)) =
      ∫ x : Torus, p.eval (phase x)^m * (w x * conj (q.eval (phase x)^n)) ∂σ := by
    rw [integral_fin3_split]
    apply integral_congr_ae
    filter_upwards [] with a
    change (∫ b, ∫ c, A a b * B a c ∂σ ∂σ) = _
    have hmeanA : (∫ b, A a b ∂σ) = p.eval (phase a)^m :=
      mean_mob_pow (hp _ (phase_sphere a)) (by simp [norm_pow]) m
    have hmeanB : (∫ c, B a c ∂σ) = w a * conj (q.eval (phase a)^n) := by
      simp only [B, integral_const_mul, integral_conj]
      rw [mean_mob_pow (hq _ (phase_sphere a)) (by simp [norm_pow] : ‖phase a ^ P‖ = 1)]
    simp_rw [integral_const_mul, hmeanB, integral_mul_const, hmeanA]
  rw [← hLim]
  refine (winding_equidistributes F).congr fun j => ?_
  apply integral_congr_ae
  filter_upwards [] with x
  rw [analyticUpdate_phase p hN, analyticUpdate_phase q hP]
  have h0 : winding j x 0 = x := by simp [winding]
  have h1 : winding j x 1 = j • x := by simp [winding]
  have h2 : winding j x 2 = j^2 • x := rfl
  change A (winding j x 0) (winding j x 1) * B (winding j x 0) (winding j x 2) = _
  rw [h0, h1, h2]


theorem rational_updates_approximate (p q : Polynomial ℂ) {N P : ℕ}
    (hN : p.natDegree ≤ N) (hP : q.natDegree ≤ P)
    (hp : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ < 1)
    (hq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖q.eval z‖ < 1) (m n : ℕ) :
    Tendsto (fun j : ℕ => complexMoment (analyticUpdate p N j) (analyticUpdate q P (j^2)) m n)
      atTop (𝓝 (complexMoment p.eval q.eval m n)) := by
  simpa only [ContinuousMap.one_apply, one_mul, complexMoment] using
    rational_updates_weighted p q 1 hN hP hp hq m n

noncomputable abbrev L2 := MeasureTheory.Lp ℂ 2 σ

noncomputable def toL2 (f : C(Torus,ℂ)) : L2 := ContinuousMap.toLp 2 σ ℂ f

noncomputable def onCircle (f : ℂ → ℂ) (hf : ContinuousOn f (Metric.sphere 0 1)) : C(Torus,ℂ) :=
  ⟨fun x => f (phase x), hf.comp_continuous phase_continuous phase_sphere⟩

theorem onCircle_eq {f : ℂ → ℂ} {hf} (x : Torus) : onCircle f hf x = f (phase x) := rfl

theorem toL2_inner (f g : C(Torus,ℂ)) :
    inner ℂ (toL2 f) (toL2 g) = ∫ x : Torus, conj (f x) * g x ∂σ := by
  unfold toL2
  simpa only [mul_comm] using ContinuousMap.inner_toLp σ f g

theorem toL2_norm_sq (f : C(Torus,ℂ)) :
    ‖toL2 f‖^2 = ∫ x : Torus, ‖f x‖^2 ∂σ := by
  have h := congrArg Complex.re (toL2_inner f f)
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  have hInt : Integrable (fun x : Torus => conj (f x) * f x) σ :=
    ((Complex.continuous_conj.comp f.continuous).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = RCLike.re (∫ x : Torus, conj (f x) * f x ∂σ) at h
  rw [← integral_re hInt] at h
  simp_rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact h

theorem toL2_norm_le (f : C(Torus,ℂ)) : ‖toL2 f‖ ≤ ‖f‖ := by
  have h : ‖toL2 f‖^2 ≤ ‖f‖^2 := by
    rw [toL2_norm_sq]
    simpa only [integral_const, probReal_univ, one_smul] using (integral_mono_of_nonneg (μ := σ)
      (Eventually.of_forall fun x => sq_nonneg ‖f x‖)
      (integrable_const (‖f‖^2 : ℝ))
      (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2))
  nlinarith [norm_nonneg (toL2 f), norm_nonneg f]

theorem boundary_is_cont {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) :
    ContinuousOn f (Metric.sphere 0 1) := h.continuousOn.mono Metric.sphere_subset_closedBall

theorem analyticPoly (p : Polynomial ℂ) : AnalyticOnNhd ℂ p.eval (Metric.closedBall 0 1) :=
  (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ _)

theorem polynomial_approximation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, (∀ z ∈ Metric.closedBall 0 1, ‖p.eval z - f z‖ < ε) ∧
      p.eval 0 = f 0 := by
  obtain ⟨δ,hδ,hth⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [thickening_closedBall hδ zero_le_one (0:ℂ)] at hth
  let R : ℝ≥0 := ⟨1+δ/2, by positivity⟩
  let r : ℝ≥0 := ⟨1+δ/4, by positivity⟩
  have hR : 0 < R := by change 0 < 1+δ/2; positivity
  have hrR : (r : ℝ≥0∞) < (R : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe]
    change 1+δ/4 < 1+δ/2
    linarith
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
    intro z hz
    have hza : AnalyticAt ℂ f z := hth (by
      have hh : dist z 0 ≤ 1+δ/2 := hz
      have hl : dist z 0 < δ+1 := by linarith
      exact hl)
    exact hza.differentiableAt.differentiableWithinAt
  let S := cauchyPowerSeries f 0 R
  have hS : HasFPowerSeriesOnBall f S 0 R := hd.hasFPowerSeriesOnBall hR
  have H := (Metric.tendstoUniformlyOn_iff.mp (hS.tendstoUniformlyOn hrR)) ε hε
  obtain ⟨n, hn, htail⟩ := (H.and (eventually_ge_atTop (1:ℕ))).exists
  let p : Polynomial ℂ := ∑ i ∈ Finset.range n, Polynomial.monomial i (S i fun _ => 1)
  have hp (z : ℂ) : p.eval z = S.partialSum n z := by
    unfold p FormalMultilinearSeries.partialSum
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial]
    have h := (S i).map_smul_univ (fun _ : Fin i => z) (fun _ : Fin i => (1:ℂ))
    have h' : (S i) (fun _ : Fin i => z) = z^i * (S i (fun _ => 1)) := by simp at h ⊢
    rw [h', mul_comm]
  refine ⟨p, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Metric.ball 0 (r:ℝ) := by
      have hdz : dist z 0 ≤ 1 := hz
      change dist z 0 < 1+δ/4
      linarith
    simpa only [hp, zero_add, dist_eq_norm, norm_sub_rev] using hn z hz'
  · rw [hp, FormalMultilinearSeries.partialSum]
    rw [Finset.sum_eq_single 0]
    · exact hS.coeff_zero _
    · intro i _ hi
      let : Nonempty (Fin i) := ⟨⟨0, Nat.pos_of_ne_zero hi⟩⟩
      exact (S i).map_zero
    · exact fun he => (he (Finset.mem_range.mpr htail)).elim

theorem fourier_nat (n : ℕ) (x : Torus) : fourier (n : ℤ) x = phase x^n := by
  rw [fourier_apply, natCast_zsmul]
  exact phase_nsmul n x

theorem span_trig_form {f : C(Torus,ℂ)}
    (hf : f ∈ Submodule.span ℂ (range (fourier (T := 1)))) :
    ∃ p q : Polynomial ℂ, q.eval 0 = 0 ∧
      ∀ x : Torus, f x = p.eval (phase x) + conj (q.eval (phase x)) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    cases i with
    | ofNat n =>
      refine ⟨Polynomial.X^n, 0, by simp, fun x => ?_⟩
      simpa using fourier_nat n x
    | negSucc n =>
      refine ⟨0, Polynomial.X^(n+1), by simp, fun x => ?_⟩
      have he : Int.negSucc n = -((n+1 : ℕ) : ℤ) := rfl
      rw [he, fourier_neg, fourier_nat]
      simp
  | zero => exact ⟨0,0,by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,q,hq,ha⟩ := ha
    obtain ⟨r,s,hs,hb⟩ := hb
    refine ⟨p+r,q+s,by simp [hq,hs],fun x => ?_⟩
    simp only [ContinuousMap.add_apply, Polynomial.eval_add, map_add, ha, hb]
    ring
  | smul c a _ ha =>
    obtain ⟨p,q,hq,ha⟩ := ha
    refine ⟨Polynomial.C c*p,Polynomial.C (conj c)*q,by simp [hq],fun x => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      map_mul, Complex.conj_conj, ha]
    ring

theorem trigonometric_approximation (f : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ, q.eval 0 = 0 ∧
      ∀ x : Torus, ‖f x - (p.eval (phase x) + conj (q.eval (phase x)))‖ < ε := by
  let S := Submodule.span ℂ (range (fourier (T := 1)))
  have hf : f ∈ closure (S : Set C(Torus,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨p,q,hq,hg'⟩ := span_trig_form hg
  refine ⟨p,q,hq,fun x => ?_⟩
  rw [← hg' x]
  exact ((f-g).norm_coe_le_norm x).trans_lt (by simpa only [dist_eq_norm] using hd)


theorem solve_gram {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ H] [FiniteDimensional ℂ E]
    [CompleteSpace H] (A B : E →L[ℂ] H) {C : ℝ} (hC : 0 < C)
    (hlower : ∀ c : E, ‖c‖ ≤ C * (‖A c‖ + ‖B c‖)) (y : E) :
    ∃ c : E, A.adjoint (A c) + B.adjoint (B c) = y ∧
      ‖A c‖ + ‖B c‖ ≤ 2 * C * ‖y‖ := by
  let := FiniteDimensional.complete ℂ E
  let G : E →L[ℂ] E := A.adjoint.comp A + B.adjoint.comp B
  have hG (c : E) : RCLike.re (inner ℂ c (G c)) = ‖A c‖^2 + ‖B c‖^2 := by
    simp only [G, add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      map_add, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have hj : Injective G := by
    apply G.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    change G c = 0 at hc
    have he := hG c
    rw [hc, inner_zero_right, map_zero] at he
    have ha : ‖A c‖ = 0 := by nlinarith [sq_nonneg ‖B c‖]
    have hb : ‖B c‖ = 0 := by nlinarith [sq_nonneg ‖A c‖]
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [ha,hb,add_zero,mul_zero] using hlower c
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective (f := G.toLinearMap) hj y
  change G c = y at hc
  refine ⟨c,hc,?_⟩
  have h₁ : ‖A c‖^2 + ‖B c‖^2 ≤ ‖c‖ * ‖y‖ := by
    rw [← hG, hc]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h₂ := mul_le_mul_of_nonneg_right (hlower c) (norm_nonneg y)
  have h₃ : (‖A c‖ + ‖B c‖)^2 ≤ 2 * C * ‖y‖ * (‖A c‖ + ‖B c‖) := by
    nlinarith [sq_nonneg (‖A c‖-‖B c‖)]
  by_contra! h
  have hpos : 0 < ‖A c‖ + ‖B c‖ := (by positivity : 0 ≤ 2*C*‖y‖).trans_lt h
  exact (not_lt_of_ge h₃) (by simpa [pow_two] using mul_lt_mul_of_pos_right h hpos)

theorem toL2_sub (f g : C(Torus, ℂ)) : toL2 (f-g) = toL2 f-toL2 g :=
  map_sub (ContinuousMap.toLp 2 σ ℂ) f g

theorem toL2_add (f g : C(Torus, ℂ)) : toL2 (f+g) = toL2 f+toL2 g :=
  map_add (ContinuousMap.toLp 2 σ ℂ) f g

theorem toL2_mul_unit (u f : C(Torus, ℂ)) (hu : ∀ x, ‖u x‖ = 1) :
    ‖toL2 (u*f)‖ = ‖toL2 f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [toL2_norm_sq, ContinuousMap.mul_apply, norm_mul, hu, one_mul]

theorem toL2_norm_le_of_bound (f : C(Torus, ℂ)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c) : ‖toL2 f‖ ≤ c :=
  (toL2_norm_le f).trans ((ContinuousMap.norm_le _ hc).mpr h)

noncomputable def polyBoundary (p : Polynomial ℂ) : C(Torus,ℂ) :=
  onCircle p.eval (boundary_is_cont (analyticPoly p))

noncomputable def pc (f : C(Torus,ℂ)) : C(Torus,ℂ) :=
  ⟨fun x => conj (f x), Complex.continuous_conj.comp f.continuous⟩

@[simp] theorem pc_apply (f : C(Torus,ℂ)) (x : Torus) : pc f x = conj (f x) := rfl

theorem polyBoundary_eval (p : Polynomial ℂ) (x : Torus) :
    polyBoundary p x = p.eval (phase x) := rfl

theorem analytic_boundary_conj_orthogonal {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1)) (hfg : f 0 * g 0 = 0) :
    inner ℂ (toL2 (pc (onCircle f (boundary_is_cont hf))))
      (toL2 (onCircle g (boundary_is_cont hg))) = 0 := by
  rw [toL2_inner]
  simp only [pc_apply, onCircle_eq, Complex.conj_conj]
  simpa only [Pi.mul_apply, hfg] using mean_phase (hf.mul hg)

theorem poly_positive_split (f : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ, p.eval 0 = 0 ∧
      ‖toL2 f - (toL2 (polyBoundary p) + toL2 (pc (polyBoundary q)))‖ ≤ ε := by
  obtain ⟨p,q,_,h⟩ := trigonometric_approximation f hε
  let pe := p - Polynomial.C (p.eval 0)
  let qe := q + Polynomial.C (conj (p.eval 0))
  refine ⟨pe,qe,by simp [pe],?_⟩
  rw [← toL2_add, ← toL2_sub]
  apply toL2_norm_le_of_bound _ hε.le
  intro x
  simpa only [ContinuousMap.sub_apply, ContinuousMap.add_apply, polyBoundary_eval, pc_apply,
    pe, qe, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, map_add,
    Complex.conj_conj, sub_add_eq_add_sub, add_sub_assoc, sub_self, add_zero] using (h x).le

theorem poly_negative_split (f : C(Torus,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Polynomial ℂ, q.eval 0 = 0 ∧
      ‖toL2 f - (toL2 (polyBoundary p) + toL2 (pc (polyBoundary q)))‖ ≤ ε := by
  obtain ⟨p,q,hq,h⟩ := trigonometric_approximation f hε
  refine ⟨p,q,hq,?_⟩
  rw [← toL2_add, ← toL2_sub]
  apply toL2_norm_le_of_bound _ hε.le
  exact fun x => (h x).le


theorem poly_real_majorant (p : Polynomial ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ H : Polynomial ℂ, (H.eval 0).im = 0 ∧
      (∀ x : Torus, ‖p.eval (phase x)‖ ≤ (H.eval (phase x)).re ∧
        (H.eval (phase x)).re ≤ ‖p.eval (phase x)‖ + 2*η) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ (H.eval z).re) := by
  let f : C(Torus, ℂ) :=
    ⟨fun x => (‖p.eval (phase x)‖ : ℂ),
      Complex.continuous_ofReal.comp (p.continuous.comp phase_continuous).norm⟩
  obtain ⟨q,r,_,hr⟩ := trigonometric_approximation f hη
  let S := q+r+Polynomial.C (η:ℂ)
  let H := S - Polynomial.C ((S.eval 0).im * Complex.I)
  have Him : (H.eval 0).im = 0 := by
    simp [H,Complex.mul_im]
  have Hre (z : ℂ) : (H.eval z).re = (q.eval z).re + (r.eval z).re + η := by
    simp [H,S, Complex.mul_re]
  have hb (x : Torus) : ‖p.eval (phase x)‖ ≤ (H.eval (phase x)).re ∧
        (H.eval (phase x)).re ≤ ‖p.eval (phase x)‖ + 2*η := by
    have he := (Complex.abs_re_le_norm (f x - (q.eval (phase x) + conj (r.eval (phase x))))).trans_lt (hr x)
    change |((‖p.eval (phase x)‖ : ℂ) - (q.eval (phase x) + conj (r.eval (phase x)))).re| < η at he
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re, abs_lt] at he
    rw [Hre]
    constructor <;> linarith [he.1,he.2]
  refine ⟨H,Him,hb,?_⟩
  let g : ℂ → ℂ := fun z => Complex.exp (-H.eval z)
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) :=
    analyticOnNhd_cexp.comp (analyticPoly H).neg (Set.mapsTo_univ _ _)
  have hgb (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖g z‖ ≤ 1 := by
    have hx := phase_surjective_on_sphere hz
    obtain ⟨x,rfl⟩ := hx
    rw [show ‖g (phase x)‖ = Real.exp (-(H.eval (phase x)).re) by
      simp [g,Complex.norm_exp]]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((norm_nonneg _).trans (hb x).1))
  intro z hz
  have h := disk_bound hg hgb z hz
  change ‖Complex.exp (-H.eval z)‖ ≤ 1 at h
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at h
  exact neg_nonpos.mp h

set_option maxHeartbeats 800000 in
theorem poly_majorant_L2 (p H : Polynomial ℂ) {η : ℝ} (_hη : 0 ≤ η)
    (Him : (H.eval 0).im = 0)
    (hb : ∀ x : Torus, 0 ≤ (H.eval (phase x)).re ∧
        (H.eval (phase x)).re ≤ ‖p.eval (phase x)‖ + 2*η) :
    ‖toL2 (polyBoundary H)‖^2 ≤ 4*‖toL2 (polyBoundary p)‖^2 + 16*η^2 := by
  have hi {a : ℂ → ℂ} (ha : Continuous a) : Integrable (fun x : Torus => a (phase x)) σ :=
    (ha.comp phase_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiR {a : ℂ → ℝ} (ha : Continuous a) : Integrable (fun x : Torus => a (phase x)) σ :=
    (ha.comp phase_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ x : Torus, ((H.eval (phase x))^2).re ∂σ) = ((H.eval 0)^2).re := by
    change (∫ x : Torus, RCLike.re ((H.eval (phase x))^2) ∂σ) = _
    have hm := mean_phase ((analyticPoly H).pow 2)
    simp only [Pi.pow_apply] at hm
    have hs : Continuous (fun x : ℂ => H.eval x ^ 2) := H.continuous.pow 2
    have hInt : Integrable (fun x : Torus => H.eval (phase x)^2) σ := hi (a := fun x => H.eval x ^ 2) hs
    rw [integral_re hInt, hm]
    rfl
  have hmean0 : 0 ≤ ((H.eval 0)^2).re := by
    rw [pow_two,Complex.mul_re,Him,mul_zero,sub_zero]
    exact mul_self_nonneg _
  have hid (z : ℂ) : ‖z‖^2 = 2*z.re^2 - (z^2).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two z, Complex.mul_re]
    ring
  have hI₁ := hiR (Complex.continuous_re.comp H.continuous |>.pow 2 |>.const_mul 2)
  have hI₂ := hiR (Complex.continuous_re.comp (H.continuous.pow 2))
  have hI₃ := hiR ((p.continuous.norm.pow 2 |>.const_mul 4).add (continuous_const (y := 16*η^2)))
  simp only [Function.comp_apply, Pi.pow_apply] at hI₁ hI₂
  have hle : (∫ x : Torus, 2*((H.eval (phase x)).re)^2 ∂σ) ≤
      ∫ x : Torus, (4*‖p.eval (phase x)‖^2 + 16*η^2) ∂σ := by
    refine integral_mono hI₁ hI₃ fun x => ?_
    have hs := pow_le_pow_left₀ (hb x).1 (hb x).2 2
    nlinarith [sq_nonneg (‖p.eval (phase x)‖ - 2*η)]
  rw [toL2_norm_sq, toL2_norm_sq]
  simp only [polyBoundary_eval]
  simp_rw [hid (H.eval (phase _))]
  rw [integral_sub hI₁ hI₂, hmean]
  have he : (∫ x : Torus, (4*‖p.eval (phase x)‖^2 + 16*η^2) ∂σ) =
      4 * (∫ x : Torus, ‖p.eval (phase x)‖^2 ∂σ) + 16*η^2 := by
    have hP : Integrable (fun x : Torus => 4*‖p.eval (phase x)‖^2) σ :=
      hiR (a := fun x => 4*‖p.eval x‖^2) (p.continuous.norm.pow 2 |>.const_mul 4)
    rw [integral_add hP (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  linarith


noncomputable def synthesize {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ι → H) : EuclideanSpace ℂ ι →L[ℂ] H :=
  ∑ i, (PiLp.proj 2 (fun _ : ι => ℂ) i).smulRight (a i)

theorem synthesize_apply {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ι → H) (c : EuclideanSpace ℂ ι) :
    synthesize a c = ∑ i, c i • a i := by
  simp [synthesize, ContinuousLinearMap.smulRight_apply]

theorem synthesize_norm_le {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ι → H) {K : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ K) (c : EuclideanSpace ℂ ι) :
    ‖synthesize a c‖ ≤ (Fintype.card ι : ℝ)*K*‖c‖ := by
  rw [synthesize_apply]
  calc
    _ ≤ ∑ i, ‖c i • a i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, K*‖c‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm K]
      exact mul_le_mul (PiLp.norm_apply_le c i) (ha i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem synthesize_inner {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ι → H) (c d : EuclideanSpace ℂ ι) :
    inner ℂ (synthesize a c) (synthesize b d) =
      ∑ i, ∑ j, conj (c i) * d j * inner ℂ (a i) (b j) := by
  simp only [synthesize_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change d j * (conj (c i) * inner ℂ (a i) (b j)) = _
  ring

theorem synthesize_cross_lower {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ι → H) (d : ι → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hd : ∀ i, 1 ≤ d i)
    (hdiag : ∀ i, inner ℂ (a i) (b i) = (d i : ℂ))
    (hoff : ∀ i j, i ≠ j → ‖inner ℂ (a i) (b j)‖ ≤ δ)
    (c : EuclideanSpace ℂ ι) :
    (1 - (Fintype.card ι : ℝ)^2 * δ)*‖c‖^2 ≤
      (inner ℂ (synthesize a c) (synthesize b c)).re := by
  classical
  let err (i j : ι) := conj (c i) * c j * inner ℂ (a i) (b j) -
    if i = j then ((‖c i‖^2*d i : ℝ) : ℂ) else (0:ℂ)
  have hei (i : ι) : err i i = 0 := by
    simp only [err, ↓reduceIte, hdiag, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [mul_comm (conj (c i)), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    ring
  have heb (i j : ι) : ‖err i j‖ ≤ δ*‖c‖^2 := by
    by_cases h : i = j
    · subst j
      rw [hei, norm_zero]
      positivity
    · simp only [err, if_neg h, sub_zero, norm_mul, Complex.norm_conj, pow_two]
      have hb := mul_le_mul (PiLp.norm_apply_le c i) (PiLp.norm_apply_le c j)
        (norm_nonneg _) (norm_nonneg _)
      calc
        _ ≤ (‖c‖ * ‖c‖) * δ :=
          mul_le_mul hb (hoff i j h) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have heB : ‖∑ i, ∑ j, err i j‖ ≤ (Fintype.card ι : ℝ)^2 * δ * ‖c‖^2 := calc
    _ ≤ ∑ i, ∑ j, ‖err i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ : ι, ∑ _ : ι, δ*‖c‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => heb i j
    _ = _ := by simp; ring
  have hformula : ∑ i, ∑ j, err i j = inner ℂ (synthesize a c) (synthesize b c) -
       (∑ i : ι, ‖c i‖^2*d i : ℝ) := by
    simp only [err, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      synthesize_inner, Complex.ofReal_sum]
  have hE : -( (Fintype.card ι : ℝ)^2 * δ * ‖c‖^2) ≤ (∑ i, ∑ j, err i j).re := by
    have hb := (Complex.abs_re_le_norm (∑ i, ∑ j, err i j)).trans heB
    exact (abs_le.mp hb).1
  rw [hformula, Complex.sub_re, Complex.ofReal_re] at hE
  have hD : ‖c‖^2 ≤ ∑ i, ‖c i‖^2*d i := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (sq_nonneg _) (hd i)
  linarith


structure SmoothInner where
  f : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)
  center : f 0 = 0
  boundary : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ = 1

noncomputable def SmoothInner.on (f : SmoothInner) : C(Torus,ℂ) :=
  onCircle f.f (boundary_is_cont f.analytic)

theorem SmoothInner.on_norm (f : SmoothInner) (x : Torus) : ‖f.on x‖ = 1 :=
  f.boundary (phase x) (phase_sphere x)

theorem SmoothInner.mean_powers (f g : SmoothInner) (m n : ℕ) (h : 0 < m+n) :
    (∫ x : Torus, f.on x^m * g.on x^n ∂σ) = 0 := by
  have H := mean_phase ((f.analytic.pow m).mul (g.analytic.pow n))
  rcases Nat.eq_zero_or_pos m with hm|hm
  · have hn : n ≠ 0 := by omega
    simpa only [Pi.mul_apply, Pi.pow_apply, f.center, g.center, hm, pow_zero, zero_pow hn,
      mul_zero, SmoothInner.on, onCircle_eq] using H
  · simpa only [Pi.mul_apply, Pi.pow_apply, f.center, g.center, zero_pow hm.ne', zero_mul,
      SmoothInner.on, onCircle_eq] using H

theorem unit_cancel_pow {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (h : b ≤ a) :
    z^a * conj (z^b) = z^(a-b) := by
  have hunit : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  conv_lhs => rw [show a = (a-b)+b by omega]
  rw [map_pow, pow_add, mul_assoc, ← mul_pow, hunit, one_pow, mul_one]

theorem unit_cancel_pow_conj {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (h : a ≤ b) :
    z^a * conj (z^b) = conj (z^(b-a)) := by
  rw [← (unit_cancel_pow hz h), map_mul, Complex.conj_conj, mul_comm]

theorem SmoothInner.cross_moments (f g : SmoothInner) {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ ε) {a b c d : ℕ} (ha : a ≤ M) (hb : b ≤ M)
    (hc : c ≤ M) (hd : d ≤ M) (hne : a ≠ b ∨ c ≠ d) :
    ‖∫ x : Torus, (f.on x^a * conj (f.on x^b)) * (g.on x^d * conj (g.on x^c)) ∂σ‖ ≤ ε := by
  have hf (x : Torus) := f.on_norm x
  have hg (x : Torus) := g.on_norm x
  have hfMean (m n : ℕ) (h : 0 < m+n) :
      (∫ x : Torus, f.on x ^ m * g.on x ^ n ∂σ) = 0 := f.mean_powers g m n h
  have hm (m n : ℕ) (h₁ : m ≤ M) (h₂ : n ≤ M) (hpos : 0 < m+n) :
      ‖∫ x : Torus, f.on x^m * conj (g.on x^n) ∂σ‖ ≤ ε := by
    rcases Nat.eq_zero_or_pos m with hm0|hm0
    · have h := congrArg (starRingEnd ℂ) (hfMean m n hpos)
      simp only [← integral_conj, map_zero, hm0, pow_zero, one_mul] at h
      simp only [hm0, pow_zero, one_mul]
      simpa only [h,norm_zero] using hε
    · rcases Nat.eq_zero_or_pos n with hn0|hn0
      · have h := hfMean m n hpos
        simp only [hn0,pow_zero,mul_one] at h
        simp only [hn0,pow_zero,map_one,mul_one,h,norm_zero]
        exact hε
      · exact hmom m n hm0 h₁ hn0 h₂
  rcases le_total b a with hab|hab <;> rcases le_total c d with hcd|hcd
  · simp_rw [fun x => unit_cancel_pow (hf x) hab, fun x => unit_cancel_pow (hg x) hcd]
    rw [hfMean _ _ (by omega), norm_zero]
    exact hε
  · simp_rw [fun x => unit_cancel_pow (hf x) hab, fun x => unit_cancel_pow_conj (hg x) hcd]
    exact hm _ _ (by omega) (by omega) (by omega)
  · simp_rw [fun x => unit_cancel_pow_conj (hf x) hab, fun x => unit_cancel_pow (hg x) hcd]
    have h (x : Torus) : conj (f.on x^(b-a)) * g.on x^(d-c) =
        conj (f.on x^(b-a) * conj (g.on x^(d-c))) := by
      rw [map_mul, Complex.conj_conj]
    simp_rw [h, integral_conj, Complex.norm_conj]
    exact hm _ _ (by omega) (by omega) (by omega)
  · simp_rw [fun x => unit_cancel_pow_conj (hf x) hab, fun x => unit_cancel_pow_conj (hg x) hcd]
    have h (x : Torus) : conj (f.on x^(b-a)) * conj (g.on x^(c-d)) =
        conj (f.on x^(b-a) * g.on x^(c-d)) := (map_mul _ _ _).symm
    simp_rw [h, integral_conj, Complex.norm_conj, hfMean (b-a) (c-d) (by omega), norm_zero]
    exact hε

abbrev Grid (M : ℕ) := Fin M × Fin M

noncomputable def frameA {M : ℕ} (f g : SmoothInner) (i : Grid M) : C(Torus, ℂ) :=
  ((i.1.val+1 : ℕ) : ℂ) • (pc (f.on^i.1.val) * g.on^(i.2.val+1))

noncomputable def frameB {M : ℕ} (f g : SmoothInner) (i : Grid M) : C(Torus, ℂ) :=
  ((i.2.val+1 : ℕ) : ℂ) • (pc (f.on^(i.1.val+1)) * g.on^i.2.val)

theorem frameA_norm {M : ℕ} (f g : SmoothInner) (i : Grid M) (x : Torus) :
    ‖frameA f g i x‖ = (i.1.val+1 : ℕ) := by
  simp only [frameA, ContinuousMap.smul_apply, ContinuousMap.mul_apply, pc_apply,
    ContinuousMap.pow_apply, norm_smul, norm_mul, Complex.norm_conj, norm_pow,
    f.on_norm, g.on_norm, one_pow, mul_one, Complex.norm_natCast]

theorem frameB_norm {M : ℕ} (f g : SmoothInner) (i : Grid M) (x : Torus) :
    ‖frameB f g i x‖ = (i.2.val+1 : ℕ) := by
  simp only [frameB, ContinuousMap.smul_apply, ContinuousMap.mul_apply, pc_apply,
    ContinuousMap.pow_apply, norm_smul, norm_mul, Complex.norm_conj, norm_pow,
    f.on_norm, g.on_norm, one_pow, mul_one, Complex.norm_natCast]

theorem frame_inner_formula {M : ℕ} (f g : SmoothInner) (i j : Grid M) :
    inner ℂ (toL2 (frameA f g i)) (toL2 (f.on * g.on * frameB f g j)) =
      (((i.1.val+1 : ℕ) : ℂ) * ((j.2.val+1 : ℕ) : ℂ)) *
      ∫ x : Torus, (f.on x^(i.1.val+1) * conj (f.on x^(j.1.val+1))) *
        (g.on x^(j.2.val+1) * conj (g.on x^(i.2.val+1))) ∂σ := by
  rw [toL2_inner, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [frameA,frameB, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.pow_apply, pc_apply, map_mul, map_natCast, Complex.conj_conj, pow_succ]
    ring

theorem frame_inner_diag {M : ℕ} (f g : SmoothInner) (i : Grid M) :
    inner ℂ (toL2 (frameA f g i)) (toL2 (f.on*g.on*frameB f g i)) =
      (((i.1.val+1 : ℕ) : ℝ) * ((i.2.val+1 : ℕ) : ℝ) : ℝ) := by
  rw [frame_inner_formula]
  simp_rw [fun x => unit_cancel_pow (f.on_norm x) (le_refl (i.1.val+1)),
    fun x => unit_cancel_pow (g.on_norm x) (le_refl (i.2.val+1))]
  simp

theorem frame_inner_off {M : ℕ} (f g : SmoothInner) {ε : ℝ} (hε : 0 ≤ ε)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ ε) (i j : Grid M) (hij : i ≠ j) :
    ‖inner ℂ (toL2 (frameA f g i)) (toL2 (f.on*g.on*frameB f g j))‖ ≤ (M:ℝ)^2*ε := by
  have hne : i.1.val+1 ≠ j.1.val+1 ∨ i.2.val+1 ≠ j.2.val+1 := by
    by_contra! hz
    exact hij (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have h := f.cross_moments g hε hmom i.1.isLt j.1.isLt i.2.isLt j.2.isLt hne
  rw [frame_inner_formula, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul _ h (norm_nonneg _) (by positivity)
  rw [pow_two]
  exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt i.1.isLt)
    (by exact_mod_cast Nat.succ_le_of_lt j.2.isLt) (by positivity) (by positivity)


theorem split_cross_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b a₀ a₁ b₀ b₁ : H} {t K ρ : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (_ha : ‖a‖ ≤ K*t) (hb : ‖b‖ ≤ K*t)
    (ha₀ : ‖a₀‖ ≤ K*t) (horth : inner ℂ a₀ b₀ = 0)
    (hae : ‖a-(a₀+a₁)‖ ≤ ρ*t) (hbe : ‖b-(b₀+b₁)‖ ≤ ρ*t)
    (hlower : t^2/2 ≤ (inner ℂ a b).re) (hsmall : 8*K*ρ ≤ 1) :
    t ≤ 4*K*(‖a₁‖+‖b₁‖) := by
  have h₁ : ‖a-a₀‖ ≤ ρ*t+‖a₁‖ := by
    rw [show a-a₀ = (a-(a₀+a₁))+a₁ by abel]
    exact (norm_add_le _ _).trans (add_le_add_left hae _)
  have h₂ : ‖b-b₀‖ ≤ ρ*t+‖b₁‖ := by
    rw [show b-b₀ = (b-(b₀+b₁))+b₁ by abel]
    exact (norm_add_le _ _).trans (add_le_add_left hbe _)
  have he : inner ℂ a b = inner ℂ (a-a₀) b + inner ℂ a₀ (b-b₀) := by
    rw [inner_sub_left, inner_sub_right, horth]
    abel
  have H : t^2/2 ≤ (ρ*t+‖a₁‖)*(K*t)+(K*t)*(ρ*t+‖b₁‖) := calc
    _ ≤ (inner ℂ a b).re := hlower
    _ ≤ ‖inner ℂ a b‖ := Complex.re_le_norm _
    _ ≤ ‖inner ℂ (a-a₀) b‖ + ‖inner ℂ a₀ (b-b₀)‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul h₁ hb (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul ha₀ h₂ (norm_nonneg _) (by positivity)))
  have hquad : t^2 ≤ (4*K*(‖a₁‖+‖b₁‖))*t := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)]
  by_contra! hh
  have ht' : 0 < t := (by positivity : 0 ≤ 4*K*(‖a₁‖+‖b₁‖)).trans_lt hh
  exact (not_lt_of_ge hquad) (by simpa [pow_two] using mul_lt_mul_of_pos_right hh ht')

theorem synthesize_sub {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a b : ι → H) (c : EuclideanSpace ℂ ι) :
    synthesize a c - synthesize b c = synthesize (fun i => a i-b i) c := by
  simp only [synthesize_apply, smul_sub, Finset.sum_sub_distrib]

theorem synthesize_add {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a b : ι → H) (c : EuclideanSpace ℂ ι) :
    synthesize a c + synthesize b c = synthesize (fun i => a i+b i) c := by
  simp only [synthesize_apply, smul_add, Finset.sum_add_distrib]

theorem synthesize_orthogonal {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ι → H) (h : ∀ i j, inner ℂ (a i) (b j) = 0)
    (c d : EuclideanSpace ℂ ι) : inner ℂ (synthesize a c) (synthesize b d) = 0 := by
  simp only [synthesize_inner,h,mul_zero,Finset.sum_const_zero]

theorem norm_right_of_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b : H} (h : inner ℂ a b = 0) : ‖b‖ ≤ ‖a+b‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b h
  nlinarith [norm_nonneg b,norm_nonneg (a+b),sq_nonneg ‖a‖]

theorem synthesize_poly {ι : Type*} [Fintype ι] (p : ι → Polynomial ℂ)
    (c : EuclideanSpace ℂ ι) :
    synthesize (fun i => toL2 (polyBoundary (p i))) c =
      toL2 (polyBoundary (∑ i, Polynomial.C (c i)*p i)) := by
  rw [synthesize_apply]
  change _ = (ContinuousMap.toLp 2 σ ℂ) _
  rw [show polyBoundary (∑ i, Polynomial.C (c i)*p i) =
      ∑ i, c i • polyBoundary (p i) by
      ext x
      simp [polyBoundary_eval, Polynomial.eval_finsetSum, smul_eq_mul]]
  simp only [map_sum, map_smul]
  rfl

theorem synthesize_poly_conj {ι : Type*} [Fintype ι] (p : ι → Polynomial ℂ)
    (c : EuclideanSpace ℂ ι) :
    synthesize (fun i => toL2 (pc (polyBoundary (p i)))) c =
      toL2 (pc (polyBoundary (∑ i, Polynomial.C (conj (c i))*p i))) := by
  rw [synthesize_apply]
  change _ = (ContinuousMap.toLp 2 σ ℂ) _
  rw [show pc (polyBoundary (∑ i, Polynomial.C (conj (c i))*p i)) =
      ∑ i, c i • pc (polyBoundary (p i)) by
      ext x
      simp [polyBoundary_eval, Polynomial.eval_finsetSum, smul_eq_mul]]
  simp only [map_sum, map_smul]
  rfl

theorem adjoint_synthesize_coordinate {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : ι → H) (v : H) (i : ι) :
    (synthesize a).adjoint v i = inner ℂ (a i) v := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (synthesize a) (EuclideanSpace.single i 1) v
  rw [EuclideanSpace.inner_single_left, synthesize_apply] at h
  simpa [EuclideanSpace.single, PiLp.single_apply] using h

theorem synthesize_mul_boundary {ι : Type*} [Fintype ι] (u : C(Torus,ℂ))
    (a : ι → C(Torus,ℂ)) (c : EuclideanSpace ℂ ι) :
    synthesize (fun i => toL2 (u*a i)) c =
      toL2 (u * ∑ i, c i • a i) := by
  rw [synthesize_apply]
  change _ = (ContinuousMap.toLp 2 σ ℂ) _
  rw [Finset.mul_sum]
  simp only [mul_smul_comm,map_sum,map_smul]
  rfl


theorem toL2_mul_unit_add_sub (u a p q : C(Torus,ℂ)) (hu : ∀ x, ‖u x‖ = 1) :
    ‖toL2 (u*a) - (toL2 (u*p) + toL2 (u*q))‖ =
      ‖toL2 a - (toL2 p + toL2 q)‖ := by
  rw [← toL2_add, ← toL2_add, ← toL2_sub, ← toL2_sub, ← mul_add, ← mul_sub]
  exact toL2_mul_unit _ _ hu

set_option maxHeartbeats 2000000 in
theorem correction_polynomials (f g : SmoothInner) {M : ℕ} {ε η : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hsmall : (M:ℝ)^6*ε ≤ 1/2)
    (hηsmall : 8*((M:ℝ)^3+1)*(M:ℝ)^2*η ≤ 1)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ ε) :
    ∃ p q : Polynomial ℂ, p.eval 0 = 0 ∧ q.eval 0 = 0 ∧
      ‖toL2 (polyBoundary p)‖ + ‖toL2 (polyBoundary q)‖ ≤ 8*((M:ℝ)^3+1)*(M:ℝ)*ε ∧
      ∀ i : Grid M,
        ‖complexMoment f.f g.f (i.1.val+1) (i.2.val+1) +
          inner ℂ (toL2 (frameA f g i)) (toL2 (polyBoundary p)) +
          inner ℂ (toL2 (frameB f g i)) (toL2 (pc (polyBoundary q)))‖ ≤
          η*(8*((M:ℝ)^3+1)*(M:ℝ)*ε) := by
  classical
  let T := Grid M
  let a := frameA (M := M) f g
  let b := frameB (M := M) f g
  let u := f.on*g.on
  have hu (x : Torus) : ‖u x‖ = 1 := by simp [u,f.on_norm,g.on_norm]
  let K : ℝ := (M:ℝ)^3+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := by dsimp [K]; linarith [show 0 ≤ (M:ℝ)^3 by positivity]
  have hcard : (Fintype.card T : ℝ) = (M:ℝ)^2 := by simp [T,Grid,pow_two]
  have hfM (i : Fin M) : ((i.val+1 : ℕ) : ℝ) ≤ M := by exact_mod_cast i.isLt
  choose pa qa hpa hAe using fun i : T => poly_positive_split (a i) hη
  choose pb qb hqb hBe using fun i : T => poly_negative_split (b i) hη
  let P (i : T) := toL2 (polyBoundary (pa i))
  let Q (i : T) := toL2 (pc (polyBoundary (qb i)))
  let X (i : T) := toL2 (pc (polyBoundary (qa i)))
  let Z (i : T) := toL2 (u * polyBoundary (pb i))
  let V (i : T) := toL2 (u * pc (polyBoundary (qb i)))
  have hQa (i : T) : inner ℂ (X i) (P i) = 0 :=
    analytic_boundary_conj_orthogonal (analyticPoly _) (analyticPoly _) (by rw [hpa,mul_zero])
  have hXZ (i j : T) : inner ℂ (X i) (Z j) = 0 := by
    have hAn := (f.analytic.mul g.analytic).mul (analyticPoly (pb j))
    have hzero : (qa i).eval 0 * (((f.f*g.f)*(pb j).eval) 0) = 0 := by
      simp [Pi.mul_apply, f.center]
    have he := analytic_boundary_conj_orthogonal (analyticPoly (qa i)) hAn hzero
    change inner ℂ (X i) (toL2 (onCircle _ (boundary_is_cont hAn))) = 0 at he
    exact he
  have hab (i : T) : ‖toL2 (a i)‖ ≤ (M:ℝ) :=
    toL2_norm_le_of_bound _ (by positivity) fun x => (frameA_norm f g i x).trans_le (hfM i.1)
  have hbb (i : T) : ‖toL2 (u*b i)‖ ≤ (M:ℝ) := by
    rw [toL2_mul_unit _ _ hu]
    exact toL2_norm_le_of_bound _ (by positivity) fun x =>
      (frameB_norm f g i x).trans_le (hfM i.2)
  have hxb (i : T) : ‖X i‖ ≤ (M:ℝ)+η := by
    have h₁ := norm_right_of_orthogonal (show inner ℂ (P i) (X i) = 0 by
      rw [← inner_conj_symm, hQa, map_zero])
    have h₂ : ‖P i+X i‖ ≤ ‖toL2 (a i)‖+η := by
      have hh := norm_add_le (toL2 (a i)) (- (toL2 (a i)-(P i+X i)))
      rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at hh
      exact hh.trans (add_le_add_right (hAe i) _)
    exact h₁.trans (h₂.trans (add_le_add_left (hab i) _))
  have hAe' (i : T) : ‖toL2 (a i)-(X i+P i)‖ ≤ η := by
    rw [add_comm]
    exact hAe i
  have hBe' (i : T) : ‖toL2 (u*b i)-(Z i+V i)‖ ≤ η :=
    (toL2_mul_unit_add_sub u _ _ _ hu).trans_le (hBe i)
  let LA := synthesize P
  let LB := synthesize Q
  have hL (c : EuclideanSpace ℂ T) : ‖c‖ ≤ (4*K)*(‖LA c‖+‖LB c‖) := by
    have hLo := synthesize_cross_lower (fun i => toL2 (a i))
      (fun i => toL2 (u*b i)) (fun i : T => ((i.1.val+1 : ℕ) : ℝ) * ((i.2.val+1 : ℕ) : ℝ))
      (δ := (M:ℝ)^2*ε) (by positivity)
      (fun i => one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast Nat.succ_pos i.1.val) (by exact_mod_cast Nat.succ_pos i.2.val))
      (frame_inner_diag f g) (frame_inner_off f g hε hmom) c
    rw [hcard] at hLo
    have hl : ‖c‖^2/2 ≤ (inner ℂ (synthesize (fun i => toL2 (a i)) c)
        (synthesize (fun i => toL2 (u*b i)) c)).re := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖c‖)]
    have ha₁ := synthesize_norm_le _ hab c
    have hb₁ := synthesize_norm_le _ hbb c
    have hx₁ := synthesize_norm_le _ hxb c
    rw [hcard] at ha₁ hb₁ hx₁
    have hB : ‖synthesize V c‖ = ‖LB c‖ := by
      unfold LB V Q
      rw [synthesize_mul_boundary]
      have hsum := synthesize_mul_boundary (1 : C(Torus,ℂ))
        (fun i : T => pc (polyBoundary (qb i))) c
      simp only [one_mul] at hsum
      rw [hsum]
      exact toL2_mul_unit _ _ hu
    -- Use the same uniform bound for all terms in the split.
    have hX' : ‖synthesize X c‖ ≤ ((M:ℝ)^3+(M:ℝ)^2*η)*‖c‖ := by
      convert hx₁ using 1
      ring
    have hη' : (M:ℝ)^2*η ≤ 1 := by
      have hkk : 1 ≤ 8*K := by linarith
      have hh := mul_le_mul_of_nonneg_right hkk (show 0 ≤ (M:ℝ)^2*η by positivity)
      dsimp only [K] at hh
      nlinarith
    have hX'' : ‖synthesize X c‖ ≤ K*‖c‖ :=
      hX'.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
    have hA'' : ‖synthesize (fun i => toL2 (a i)) c‖ ≤ K*‖c‖ := by
      dsimp [K]
      nlinarith [norm_nonneg c]
    have hB'' : ‖synthesize (fun i => toL2 (u*b i)) c‖ ≤ K*‖c‖ := by
      dsimp [K]
      nlinarith [norm_nonneg c]
    have hE₁ : ‖synthesize (fun i => toL2 (a i)) c -
        (synthesize X c+synthesize P c)‖ ≤ ((M:ℝ)^2*η)*‖c‖ := by
      rw [synthesize_add,synthesize_sub]
      simpa only [hcard] using synthesize_norm_le _ hAe' c
    have hE₂ : ‖synthesize (fun i => toL2 (u*b i)) c -
        (synthesize Z c+synthesize V c)‖ ≤ ((M:ℝ)^2*η)*‖c‖ := by
      rw [synthesize_add,synthesize_sub]
      simpa only [hcard] using synthesize_norm_le _ hBe' c
    have h := split_cross_norm (norm_nonneg c) hK.le (by positivity) hA'' hB'' hX''
      (synthesize_orthogonal X Z hXZ c c) hE₁ hE₂ hl (by
        dsimp [K]
        nlinarith [hηsmall])
    simpa only [hB,LA] using h
  let y : EuclideanSpace ℂ T := WithLp.toLp 2
    (fun i : T => -complexMoment f.f g.f (i.1.val+1) (i.2.val+1))
  have hy : ‖y‖ ≤ (M:ℝ)*ε := by
    have hb (i : T) : ‖y i‖ ≤ ε := by
      simpa [y] using hmom (i.1.val+1) (i.2.val+1) (by omega) i.1.isLt (by omega) i.2.isLt
    have h := calc
      ‖y‖^2 = ∑ i : T, ‖y i‖^2 := EuclideanSpace.norm_sq_eq y
      _ ≤ ∑ _ : T, ε^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
      _ = ((M:ℝ)*ε)^2 := by simp [hcard,mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h
  obtain ⟨c,hc,hcn⟩ := solve_gram LA LB (by positivity) hL y
  let p := ∑ i : T, Polynomial.C (c i)*pa i
  let q := ∑ i : T, Polynomial.C (conj (c i))*qb i
  have hp : LA c = toL2 (polyBoundary p) := synthesize_poly pa c
  have hq : LB c = toL2 (pc (polyBoundary q)) := synthesize_poly_conj qb c
  have hp0 : p.eval 0 = 0 := by simp [p,Polynomial.eval_finsetSum,hpa]
  have hq0 : q.eval 0 = 0 := by simp [q,Polynomial.eval_finsetSum,hqb]
  have hcn' : ‖LA c‖+‖LB c‖ ≤ 8*K*(M:ℝ)*ε := by
    nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(4*K) by positivity)]
  have hqnorm : ‖toL2 (pc (polyBoundary q))‖ = ‖toL2 (polyBoundary q)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [toL2_norm_sq, pc_apply, Complex.norm_conj]
  refine ⟨p,q,hp0,hq0,by simpa only [hp,hq,hqnorm,K] using hcn',?_⟩
  intro i
  have hc_i := congrArg (fun v : EuclideanSpace ℂ T => v i) hc
  change (LA.adjoint (LA c)) i + (LB.adjoint (LB c)) i = y i at hc_i
  simp only [LA,LB, adjoint_synthesize_coordinate] at hc_i
  change inner ℂ (P i) (LA c) + inner ℂ (Q i) (LB c) = _ at hc_i
  have hap : inner ℂ (X i) (LA c) = 0 := by
    rw [hp]
    exact analytic_boundary_conj_orthogonal (analyticPoly _) (analyticPoly _) (by rw [hp0,mul_zero])
  have hbq : inner ℂ (toL2 (polyBoundary (pb i))) (LB c) = 0 := by
    rw [hq, ← inner_conj_symm]
    have h : inner ℂ (toL2 (pc (polyBoundary q))) (toL2 (polyBoundary (pb i))) = 0 :=
      analytic_boundary_conj_orthogonal (analyticPoly _) (analyticPoly _) (by rw [hq0,zero_mul])
    rw [h,map_zero]
  have he : complexMoment f.f g.f (i.1.val+1) (i.2.val+1) +
          inner ℂ (toL2 (a i)) (toL2 (polyBoundary p)) +
          inner ℂ (toL2 (b i)) (toL2 (pc (polyBoundary q))) =
        inner ℂ (toL2 (a i)-(P i+X i)) (LA c) +
        inner ℂ (toL2 (b i)-(toL2 (polyBoundary (pb i))+Q i)) (LB c) := by
    rw [← hp, ← hq, inner_sub_left, inner_sub_left, inner_add_left, inner_add_left, hap, hbq]
    change _ = -complexMoment f.f g.f (i.1.val+1) (i.2.val+1) at hc_i
    linear_combination hc_i
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hAe i) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBe i) (norm_nonneg _)))).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcn' hη.le))


theorem truncate_polynomial (p : Polynomial ℂ) (hp : p.eval 0 = 0)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ h : ℂ → ℂ, ∃ ha : AnalyticOnNhd ℂ h (Metric.closedBall 0 1),
      h 0 = 0 ∧
      (∀ x : Torus, ‖h (phase x)‖ ≤ τ ∧ ‖h (phase x)‖ ≤ ‖p.eval (phase x)‖) ∧
      ‖toL2 (onCircle h (boundary_is_cont ha))‖ ≤ ‖toL2 (polyBoundary p)‖ ∧
      (∫ x : Torus, ‖h (phase x)-p.eval (phase x)‖ ∂σ) ≤
        (5*‖toL2 (polyBoundary p)‖^2+16*η^2)/(2*τ) := by
  obtain ⟨H, Him, hHb, hHc⟩ := poly_real_majorant p hη
  let d : ℂ → ℂ := fun z => 1 + (τ⁻¹ : ℝ) * H.eval z
  have hdA : AnalyticOnNhd ℂ d (Metric.closedBall 0 1) :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticPoly H))
  have hdre (z : ℂ) : (d z).re = 1 + τ⁻¹*(H.eval z).re := by
    simp [d,Complex.mul_re]
  have hd₁ (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : 1 ≤ ‖d z‖ :=
    (by rw [hdre]; linarith [mul_nonneg (inv_nonneg.mpr hτ.le) (hHc z hz)] : 1 ≤ (d z).re).trans
      (Complex.re_le_norm _)
  have hdn (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : d z ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (hd₁ z hz)))
  let h : ℂ → ℂ := fun z => p.eval z / d z
  have ha : AnalyticOnNhd ℂ h (Metric.closedBall 0 1) := (analyticPoly p).div hdA hdn
  have hb (x : Torus) : ‖h (phase x)‖ ≤ τ ∧ ‖h (phase x)‖ ≤ ‖p.eval (phase x)‖ := by
    have hz := Metric.sphere_subset_closedBall (phase_sphere x)
    have hdpos : 0 < ‖d (phase x)‖ := zero_lt_one.trans_le (hd₁ _ hz)
    have hh : ‖p.eval (phase x)‖ ≤ τ * ‖d (phase x)‖ := calc
      _ ≤ (H.eval (phase x)).re := (hHb x).1
      _ ≤ τ * (d (phase x)).re := by
        rw [hdre,mul_add,← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul,mul_one]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hτ.le
    change ‖p.eval (phase x) / d (phase x)‖ ≤ τ ∧
      ‖p.eval (phase x) / d (phase x)‖ ≤ ‖p.eval (phase x)‖
    rw [norm_div]
    exact ⟨(div_le_iff₀ hdpos).mpr hh, div_le_self (norm_nonneg _) (hd₁ _ hz)⟩
  refine ⟨h,ha,by simp [h,hp],hb,?_ ,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [toL2_norm_sq,toL2_norm_sq]
    apply integral_mono
    · exact ((onCircle h (boundary_is_cont ha)).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((polyBoundary p).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x).2 2
  have hdiff (x : Torus) : ‖h (phase x)-p.eval (phase x)‖ ≤
      (‖p.eval (phase x)‖^2+‖H.eval (phase x)‖^2)/(2*τ) := by
    have hz := Metric.sphere_subset_closedBall (phase_sphere x)
    have he : h (phase x)-p.eval (phase x) =
        -(p.eval (phase x)*((τ⁻¹ : ℝ):ℂ)*H.eval (phase x))/d (phase x) := by
      change p.eval (phase x)/d (phase x)-p.eval (phase x) = _
      field_simp [hdn _ hz]
      unfold d
      ring
    rw [he,norm_div,norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    calc
      _ ≤ ‖p.eval (phase x)‖*τ⁻¹*‖H.eval (phase x)‖ :=
        div_le_self (by positivity) (hd₁ _ hz)
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity : 0 < 2*τ)]
        rw [show ‖p.eval (phase x)‖*τ⁻¹*‖H.eval (phase x)‖*(2*τ) =
            (2*‖p.eval (phase x)‖*‖H.eval (phase x)‖)*(τ*τ⁻¹) by ring,
          mul_inv_cancel₀ hτ.ne',mul_one]
        nlinarith [sq_nonneg (‖p.eval (phase x)‖-‖H.eval (phase x)‖)]
  have hi {u : Torus → ℝ} (hu : Continuous u) : Integrable u σ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP : Continuous (fun x : Torus => ‖p.eval (phase x)‖^2) :=
    (p.continuous.comp phase_continuous).norm.pow 2
  have hiH : Continuous (fun x : Torus => ‖H.eval (phase x)‖^2) :=
    (H.continuous.comp phase_continuous).norm.pow 2
  have hI : Integrable (fun x : Torus => ‖h (phase x)-p.eval (phase x)‖) σ :=
    hi (((onCircle h (boundary_is_cont ha)).continuous.sub (polyBoundary p).continuous).norm)
  have hInt := integral_mono hI (hi ((hiP.add hiH).div_const (2*τ))) hdiff
  have hnorm := poly_majorant_L2 p H hη.le Him
    (fun x => ⟨(norm_nonneg _).trans (hHb x).1, (hHb x).2⟩)
  calc
    _ ≤ ∫ x : Torus, (‖p.eval (phase x)‖^2+‖H.eval (phase x)‖^2)/(2*τ) ∂σ := hInt
    _ = (‖toL2 (polyBoundary p)‖^2+‖toL2 (polyBoundary H)‖^2)/(2*τ) := by
      rw [toL2_norm_sq,toL2_norm_sq, integral_div, integral_add (hi hiP) (hi hiH)]
      rfl
    _ ≤ _ := (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith)

theorem pow_variation {a h : ℂ} {τ : ℝ} (ha : ‖a‖ ≤ 1) (hh : ‖h‖ ≤ τ) (m : ℕ) :
    ‖(a+h)^m-a^m‖ ≤ (m:ℝ)*(1+τ)^m*‖h‖ ∧
      ‖(a+h)^m-a^m-(m:ℂ)*a^(m-1)*h‖ ≤ (m:ℝ)^2*(1+τ)^m*‖h‖^2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hh
  have hT : 1 ≤ 1+τ := by linarith
  have hab : ‖a+h‖ ≤ 1+τ := (norm_add_le _ _).trans (add_le_add ha hh)
  have haN (n : ℕ) : ‖a^n‖ ≤ 1 := by
    rw [norm_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ha n
  induction m with
  | zero => simp
  | succ m ih =>
    have hTm : 1 ≤ (1+τ)^m := one_le_pow₀ hT
    have hD : (a+h)^(m+1)-a^(m+1) = (a+h)*((a+h)^m-a^m)+h*a^m := by
      rw [pow_succ,pow_succ]
      ring
    have hR : (a+h)^(m+1)-a^(m+1)-((m+1 : ℕ) : ℂ)*a^m*h =
        (a+h)*((a+h)^m-a^m-(m:ℂ)*a^(m-1)*h)+(m:ℂ)*a^(m-1)*h^2 := by
      by_cases hm : m = 0
      · subst m
        simp
      · rw [hD,Nat.cast_add,Nat.cast_one]
        rw [← show a^(m-1)*a = a^m by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]]
        ring
    constructor
    · rw [hD]
      have h₁ := mul_le_mul hab ih.1 (norm_nonneg _) (by linarith : 0 ≤ 1+τ)
      have h₂ : ‖h‖ * ‖a^m‖ ≤ (1+τ)^(m+1)*‖h‖ := by
        have := mul_le_mul (haN m) (le_refl ‖h‖) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hT (n := m+1)) (norm_nonneg h)
        linarith
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,Nat.cast_succ,pow_succ]
      rw [pow_succ] at h₂
      nlinarith
    · rw [Nat.succ_sub_one,hR]
      have h₁ := mul_le_mul hab ih.2 (norm_nonneg _) (by linarith : 0 ≤ 1+τ)
      have h₂ : (m:ℝ)*‖a^(m-1)‖*‖h‖^2 ≤
          (m:ℝ)*(1+τ)^(m+1)*‖h‖^2 := by
        gcongr
        exact (haN _).trans (one_le_pow₀ hT)
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,Complex.norm_natCast,Nat.cast_succ]
      rw [norm_pow h] 
      refine (add_le_add h₁ h₂).trans ?_
      have hnm : (m:ℝ)^2+(m:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith
      have hle := mul_le_mul_of_nonneg_right hnm (show 0 ≤ (1+τ)^(m+1)*‖h‖^2 by positivity)
      rw [pow_succ] at hle ⊢
      convert hle using 1 <;> ring


theorem pow_add_one_le_three {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : (N:ℝ)*τ ≤ 1) :
    (1+τ)^N ≤ 3 := calc
  _ ≤ (Real.exp τ)^N := pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp τ) _
  _ = Real.exp ((N:ℝ)*τ) := by rw [Real.exp_nat_mul]
  _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hN
  _ ≤ 3 := Real.exp_one_lt_three.le

theorem mixed_variation {a b h k : ℂ} {τ : ℝ} {M m n : ℕ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hh : ‖h‖ ≤ τ) (hk : ‖k‖ ≤ τ)
    (hm : m ≤ M) (hn : n ≤ M) (hτ : 2*(M:ℝ)*τ ≤ 1) :
    ‖(a+h)^m*(b+k)^n-a^m*b^n-(m:ℂ)*a^(m-1)*b^n*h-(n:ℂ)*a^m*b^(n-1)*k‖ ≤
      6*(M:ℝ)^2*(‖h‖^2+‖k‖^2) := by
  have hτ₀ := (norm_nonneg h).trans hh
  have hW : (1+τ)^(m+n) ≤ 3 := pow_add_one_le_three hτ₀ (by
    have hm' : (m:ℝ) ≤ M := by exact_mod_cast hm
    have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add hm' hn') hτ₀])
  have hWm : (1+τ)^m ≤ 3 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+τ) (by omega : m ≤ m+n)).trans hW
  have hWn : (1+τ)^n ≤ 3 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+τ) (by omega : n ≤ m+n)).trans hW
  have hA := pow_variation ha hh m
  have hB := pow_variation hb hk n
  let rA := (a+h)^m-a^m-(m:ℂ)*a^(m-1)*h
  let rB := (b+k)^n-b^n-(n:ℂ)*b^(n-1)*k
  let dA := (m:ℂ)*a^(m-1)*h
  have hA0 (j : ℕ) : ‖a^j‖ ≤ 1 := by
    rw [norm_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ha j
  have hB1 : ‖(b+k)^n‖ ≤ (1+τ)^n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hb hk)) _
  have hdA : ‖dA‖ ≤ (m:ℝ)*‖h‖ := by
    simp only [dA,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hA0 _)) (norm_nonneg _)
  have he : (a+h)^m*(b+k)^n-a^m*b^n-(m:ℂ)*a^(m-1)*b^n*h-(n:ℂ)*a^m*b^(n-1)*k =
      rA*(b+k)^n + a^m*rB + dA*((b+k)^n-b^n) := by dsimp [rA,rB,dA]; ring
  have hm' : (m:ℝ) ≤ M := by exact_mod_cast hm
  have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
  have G₁ : ‖rA*(b+k)^n‖ ≤ 3*(M:ℝ)^2*‖h‖^2 := by
    rw [norm_mul]
    refine (mul_le_mul hA.2 hB1 (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = ((m:ℝ)^2*‖h‖^2)*(1+τ)^(m+n) := by rw [pow_add]; ring
      _ ≤ ((M:ℝ)^2*‖h‖^2)*3 := by gcongr
      _ = _ := by ring
  have G₂ : ‖a^m*rB‖ ≤ 3*(M:ℝ)^2*‖k‖^2 := by
    rw [norm_mul]
    refine (mul_le_mul (hA0 m) hB.2 (norm_nonneg _) (by norm_num)).trans ?_
    simpa only [one_mul] using (show (n:ℝ)^2*(1+τ)^n*‖k‖^2 ≤ (M:ℝ)^2*3*‖k‖^2 by
      gcongr) |>.trans_eq (by ring)
  have G₃ : ‖dA*((b+k)^n-b^n)‖ ≤ 3*(M:ℝ)^2*(‖h‖*‖k‖) := by
    rw [norm_mul]
    refine (mul_le_mul hdA hB.1 (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ ((M:ℝ)*‖h‖)*((M:ℝ)*3*‖k‖) := by gcongr
      _ = _ := by ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add G₁ G₂)) G₃).trans ?_)
  nlinarith [mul_nonneg (show 0 ≤ (M:ℝ)^2 by positivity) (sq_nonneg (‖h‖-‖k‖))]


theorem continuous_integrable {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem variation_moment_integral (f g : SmoothInner) {h k : ℂ → ℂ}
    (hhA : AnalyticOnNhd ℂ h (Metric.closedBall 0 1))
    (hkA : AnalyticOnNhd ℂ k (Metric.closedBall 0 1)) {τ : ℝ} {M : ℕ}
    (hh : ∀ x : Torus, ‖h (phase x)‖ ≤ τ) (hk : ∀ x : Torus, ‖k (phase x)‖ ≤ τ)
    (hτ : 2*(M:ℝ)*τ ≤ 1) (i : Grid M) :
    ‖complexMoment (f.f+h) (g.f+k) (i.1.val+1) (i.2.val+1) -
      (complexMoment f.f g.f (i.1.val+1) (i.2.val+1) +
        inner ℂ (toL2 (frameA f g i)) (toL2 (onCircle h (boundary_is_cont hhA))) +
        inner ℂ (toL2 (frameB f g i)) (toL2 (pc (onCircle k (boundary_is_cont hkA)))))‖ ≤
    6*(M:ℝ)^2*(‖toL2 (onCircle h (boundary_is_cont hhA))‖^2 +
      ‖toL2 (onCircle k (boundary_is_cont hkA))‖^2) := by
  let F := f.on
  let G := g.on
  let H := onCircle h (boundary_is_cont hhA)
  let K := onCircle k (boundary_is_cont hkA)
  let m := i.1.val+1
  let n := i.2.val+1
  let R : C(Torus,ℂ) := (F+H)^m * pc ((G+K)^n) -
    (F^m * pc (G^n) + pc (frameA f g i)*H + pc (frameB f g i)*pc K)
  have he : complexMoment (f.f+h) (g.f+k) m n -
      (complexMoment f.f g.f m n +
        inner ℂ (toL2 (frameA f g i)) (toL2 H) +
        inner ℂ (toL2 (frameB f g i)) (toL2 (pc K))) =
      ∫ x : Torus, R x ∂σ := by
    rw [toL2_inner,toL2_inner]
    have h₁ := continuous_integrable (F^m * pc (G^n)).continuous
    have h₂ := continuous_integrable (pc (frameA f g i)*H).continuous
    have h₃ := continuous_integrable (pc (frameB f g i)*pc K).continuous
    have h₄ := continuous_integrable ((F+H)^m * pc ((G+K)^n)).continuous
    change (∫ x : Torus, ((F+H)^m * pc ((G+K)^n)) x ∂σ) -
        ((∫ x : Torus, (F^m * pc (G^n)) x ∂σ) +
        (∫ x : Torus, (pc (frameA f g i)*H) x ∂σ) +
        (∫ x : Torus, (pc (frameB f g i)*pc K) x ∂σ)) = _
    have H12 := integral_add h₁ h₂
    have H123 := integral_add (h₁.add h₂) h₃
    have H4 := integral_sub h₄ (h₁.add h₂ |>.add h₃)
    simp only [Pi.add_apply] at H12 H123 H4
    rw [← H12,← H123,← H4]
    rfl
  rw [he]
  change _ ≤ 6*(M:ℝ)^2*(‖toL2 H‖^2+‖toL2 K‖^2)
  have hiH : Integrable (fun x : Torus => ‖H x‖^2) σ := continuous_integrable (H.continuous.norm.pow 2)
  have hiK : Integrable (fun x : Torus => ‖K x‖^2) σ := continuous_integrable (K.continuous.norm.pow 2)
  rw [toL2_norm_sq,toL2_norm_sq,← integral_add hiH hiK, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (continuous_integrable
      (((H.continuous.norm.pow 2).add (K.continuous.norm.pow 2)).const_mul _))
  apply Eventually.of_forall
  intro x
  have hp := mixed_variation (b := conj (g.on x)) (f.on_norm x).le (by rw [Complex.norm_conj,g.on_norm])
    (hh x) (by rw [Complex.norm_conj]; exact hk x)
    (m := m) (n := n) (by exact i.1.isLt) (by exact i.2.isLt) hτ
  have hR : R x = (F x+H x)^m*(conj (G x)+conj (K x))^n -
      F x^m*(conj (G x))^n - (m:ℂ)*F x^(m-1)*(conj (G x))^n*H x -
      (n:ℂ)*F x^m*(conj (G x))^(n-1)*conj (K x) := by
    simp only [R,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      ContinuousMap.add_apply,pc_apply,frameA,frameB,ContinuousMap.smul_apply,smul_eq_mul,
      map_add,map_mul,map_pow,map_natCast,map_one,Complex.conj_conj,Nat.cast_add,Nat.cast_one,
      m,n,F,G,Nat.add_sub_cancel]
    ring
  rw [hR]
  simpa only [F,G,H,K,onCircle_eq,Complex.norm_conj,Pi.add_apply,Pi.pow_apply] using hp

theorem linear_truncation_error {a b h : C(Torus,ℂ)} {M e : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ M)
    (hb : (∫ x : Torus, ‖h x-b x‖ ∂σ) ≤ e) :
    ‖inner ℂ (toL2 a) (toL2 h)-inner ℂ (toL2 a) (toL2 b)‖ ≤ M*e := by
  have hM := (norm_nonneg _).trans (ha 0)
  rw [← inner_sub_right, ← toL2_sub, toL2_inner]
  refine (norm_integral_le_of_norm_le
      (continuous_integrable (((h-b).continuous.norm).const_mul M))
      (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hM

theorem analytic_correction (f g : SmoothInner) {M : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hM : 1 ≤ M) (hsmall : 65536*(M:ℝ)^10*τ ≤ 1)
    (hmom : ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
      ‖complexMoment f.f g.f m n‖ ≤ τ^2) :
    ∃ h k : ℂ → ℂ,
      AnalyticOnNhd ℂ h (Metric.closedBall 0 1) ∧ AnalyticOnNhd ℂ k (Metric.closedBall 0 1) ∧
      h 0 = 0 ∧ k 0 = 0 ∧
      (∀ x : Torus, ‖h (phase x)‖ ≤ τ ∧ ‖k (phase x)‖ ≤ τ) ∧
      ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
        ‖complexMoment (f.f+h) (g.f+k) m n‖ ≤ τ^2/16 := by
  let X : ℝ := M
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast hM
  have hXp {a b : ℕ} (hab : a ≤ b) : X^a ≤ X^b := pow_le_pow_right₀ hX hab
  have hτ₁ : τ ≤ 1 := by
    have h := hXp (a := 0) (b := 10) (by decide)
    rw [pow_zero] at h
    have hh := mul_le_mul_of_nonneg_right h hτ.le
    dsimp only [X] at hh
    linarith
  have hτ₂ : τ^2 ≤ τ := by nlinarith [mul_le_mul_of_nonneg_left hτ₁ hτ.le]
  have hC : 8*(X^3+1)*X ≤ 16*X^4 := by
    have h := hXp (a := 0) (b := 3) (by decide)
    rw [pow_zero] at h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ X by linarith)]
  have hsmall' (d : ℕ) (hd : d ≤ 10) : 65536*X^d*τ ≤ 1 := calc
    _ ≤ 65536*X^10*τ := by gcongr
    _ ≤ _ := hsmall
  have hlin : X^6*τ^2 ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hτ₂ (show 0 ≤ X^6 by positivity)
    linarith [hsmall' 6 (by decide)]
  have heta : 8*(X^3+1)*X^2*τ^2 ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right hC (show 0 ≤ X*τ^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hτ₂ (show 0 ≤ X^5 by positivity)
    linarith [hsmall' 5 (by decide)]
  have htw : 2*X*τ ≤ 1 := by simpa only [pow_one] using (show 2*X^1*τ ≤ 1 by linarith [hsmall' 1 (by decide)])
  obtain ⟨p,q,hp0,hq0,hL,hres⟩ := correction_polynomials f g hM (sq_nonneg τ) (sq_pos_of_pos hτ)
    hlin heta hmom
  obtain ⟨h,hhA,hh0,hhb,hhL,herr⟩ := truncate_polynomial p hp0 (sq_pos_of_pos hτ) hτ
  obtain ⟨k,hkA,hk0,hkb,hkL,kerr⟩ := truncate_polynomial q hq0 (sq_pos_of_pos hτ) hτ
  refine ⟨h,k,hhA,hkA,hh0,hk0,fun x => ⟨(hhb x).1,(hkb x).1⟩,?_⟩
  intro m n hm hm' hn hn'
  let i : Grid M := (⟨m-1,by omega⟩, ⟨n-1,by omega⟩)
  have hi₁ : i.1.val+1 = m := by dsimp [i]; omega
  have hi₂ : i.2.val+1 = n := by dsimp [i]; omega
  let U := toL2 (polyBoundary p)
  let V := toL2 (polyBoundary q)
  let H := onCircle h (boundary_is_cont hhA)
  let K := onCircle k (boundary_is_cont hkA)
  have hL' : ‖U‖+‖V‖ ≤ 16*X^4*τ^2 :=
    hL.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hSq : ‖U‖^2+‖V‖^2 ≤ 256*X^8*τ^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ ‖U‖+‖V‖ by positivity) hL' 2
    nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)]
  have hv := variation_moment_integral f g hhA hkA (fun x => (hhb x).1)
    (fun x => (hkb x).1) htw i
  rw [hi₁, hi₂] at hv
  have ha (x : Torus) : ‖frameA f g i x‖ ≤ X :=
    (frameA_norm f g i x).trans_le (by dsimp [X]; exact_mod_cast i.1.isLt)
  have hb (x : Torus) : ‖frameB f g i x‖ ≤ X :=
    (frameB_norm f g i x).trans_le (by dsimp [X]; exact_mod_cast i.2.isLt)
  have hd₁ := linear_truncation_error (a := frameA f g i)
    (b := polyBoundary p) (h := H) ha herr
  have hd₂ := linear_truncation_error (a := frameB f g i)
    (b := pc (polyBoundary q)) (h := pc K) hb (by
      simpa only [pc_apply, ← map_sub,Complex.norm_conj,polyBoundary_eval,onCircle_eq,H,K] using kerr)
  have hr := hres i
  rw [hi₁,hi₂] at hr
  let d₁ := inner ℂ (toL2 (frameA f g i)) (toL2 H) -
    inner ℂ (toL2 (frameA f g i)) U
  let d₂ := inner ℂ (toL2 (frameB f g i)) (toL2 (pc K)) -
    inner ℂ (toL2 (frameB f g i)) (toL2 (pc (polyBoundary q)))
  let y := complexMoment f.f g.f m n +
    inner ℂ (toL2 (frameA f g i)) U +
    inner ℂ (toL2 (frameB f g i)) (toL2 (pc (polyBoundary q)))
  let z := complexMoment (f.f+h) (g.f+k) m n
  let r := z-(complexMoment f.f g.f m n +
    inner ℂ (toL2 (frameA f g i)) (toL2 H) +
    inner ℂ (toL2 (frameB f g i)) (toL2 (pc K)))
  have hnorm : ‖z‖ ≤ ‖r‖+‖y‖+‖d₁‖+‖d₂‖ := by
    rw [show z = r+y+d₁+d₂ by dsimp [r,y,d₁,d₂]; ring]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
  have h₁ : ‖d₁‖+‖d₂‖ ≤ 656*X^9*τ^3 := by
    refine (add_le_add hd₁ hd₂).trans ?_
    have hX8 : 1 ≤ X^8 := one_le_pow₀ hX
    simp_rw [← mul_div_assoc]
    rw [← add_div,div_le_iff₀ (show 0 < 2*τ by positivity)]
    have hT := mul_le_mul_of_nonneg_right hX8 (show 0 ≤ τ^4 by positivity)
    have hS := mul_le_mul_of_nonneg_left hSq (show 0 ≤ X by positivity)
    have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ X by positivity)
    nlinarith [hS,hT']
  have h₂ : ‖r‖ ≤ 1536*X^10*τ^4 := by
    refine hv.trans ?_
    have h := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hhL 2)
      (pow_le_pow_left₀ (norm_nonneg _) hkL 2)
    have h' := mul_le_mul_of_nonneg_left (h.trans hSq) (show 0 ≤ 6*X^2 by positivity)
    linarith
  have h₃ : ‖y‖ ≤ 16*X^4*τ^4 := by
    have hh := mul_le_mul_of_nonneg_right hC (show 0 ≤ τ^4 by positivity)
    exact (hr.trans (by nlinarith [hh]))
  have hX₉ := mul_le_mul_of_nonneg_right (hXp (a := 9) (b := 10) (by decide))
    (show 0 ≤ τ^3 by positivity)
  have hX₄ := mul_le_mul_of_nonneg_right (hXp (a := 4) (b := 10) (by decide))
    (show 0 ≤ τ^4 by positivity)
  have ht₄ : X^10*τ^4 ≤ X^10*τ^3 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ.le hτ₁ (by decide : 3 ≤ 4)) (by positivity)
  have hgoal := mul_le_mul_of_nonneg_right hsmall (sq_nonneg τ)
  change ‖z‖ ≤ _
  dsimp only [X] at *
  nlinarith


theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a^m-b^m‖ ≤ (m:ℝ)*‖a-b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a^(m+1)-b^(m+1) = a*(a^m-b^m)+(a-b)*b^m by simp only [pow_succ]; ring]
    have hbp : ‖b^m‖ ≤ 1 := by
      rw [norm_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb m
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Nat.cast_succ]
    have h₁ := mul_le_mul ha ih (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hbp (norm_nonneg (a-b))
    linarith

theorem prob_norm_integral {F : Torus → ℂ} {c : ℝ} (h : ∀ x, ‖F x‖ ≤ c) :
    ‖∫ x, F x ∂σ‖ ≤ c := by
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := σ)
    (Eventually.of_forall h)

theorem complexMoment_close {f g p q : ℂ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hfa : ContinuousOn f (Metric.sphere 0 1)) (hga : ContinuousOn g (Metric.sphere 0 1))
    (hpa : ContinuousOn p (Metric.sphere 0 1)) (hqa : ContinuousOn q (Metric.sphere 0 1))
    (hf : ∀ x : Torus, ‖f (phase x)‖ ≤ 1) (hg : ∀ x : Torus, ‖g (phase x)‖ ≤ 1)
    (hp : ∀ x : Torus, ‖p (phase x)‖ ≤ 1) (hq : ∀ x : Torus, ‖q (phase x)‖ ≤ 1)
    (hfp : ∀ x : Torus, ‖f (phase x)-p (phase x)‖ ≤ ε)
    (hgq : ∀ x : Torus, ‖g (phase x)-q (phase x)‖ ≤ ε) (m n : ℕ) :
    ‖complexMoment f g m n - complexMoment p q m n‖ ≤ ((m:ℝ)+(n:ℝ))*ε := by
  let F := onCircle f hfa
  let G := onCircle g hga
  let P := onCircle p hpa
  let Q := onCircle q hqa
  have hInt₁ : Integrable (fun x : Torus => f (phase x)^m * conj (g (phase x)^n)) σ :=
    continuous_integrable ((F^m*pc (G^n)).continuous)
  have hInt₂ : Integrable (fun x : Torus => p (phase x)^m * conj (q (phase x)^n)) σ :=
    continuous_integrable ((P^m*pc (Q^n)).continuous)
  rw [complexMoment,complexMoment,← integral_sub hInt₁ hInt₂]
  apply prob_norm_integral
  intro x
  rw [show f (phase x)^m*conj (g (phase x)^n) - p (phase x)^m*conj (q (phase x)^n) =
      (f (phase x)^m-p (phase x)^m)*conj (g (phase x)^n) +
      p (phase x)^m*conj (g (phase x)^n-q (phase x)^n) by rw [map_sub]; ring]
  have hG : ‖g (phase x)^n‖ ≤ 1 := by
    simpa only [norm_pow,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg x) n
  have hP : ‖p (phase x)^m‖ ≤ 1 := by
    simpa only [norm_pow,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hp x) m
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  have h₁ := (norm_pow_sub_pow_le (hf x) (hp x) m).trans
    (mul_le_mul_of_nonneg_left (hfp x) (show 0 ≤ (m:ℝ) by positivity))
  have h₂ := (norm_pow_sub_pow_le (hg x) (hq x) n).trans
    (mul_le_mul_of_nonneg_left (hgq x) (show 0 ≤ (n:ℝ) by positivity))
  nlinarith [mul_le_mul h₁ hG (norm_nonneg _) (show 0 ≤ (m:ℝ)*ε by positivity),
    mul_le_mul hP h₂ (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)]

theorem inner_update_limit (F : C(Torus,ℂ)) (p : Polynomial ℂ)
    (hp : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖p.eval z‖ < 1) :
    Tendsto (fun j : ℕ => inner ℂ (toL2 F) (toL2 (onCircle
      (analyticUpdate p p.natDegree j)
      (boundary_is_cont (analyticUpdate_analytic p (le_refl _) hp)))))
    atTop (𝓝 (inner ℂ (toL2 F) (toL2 (polyBoundary p)))) := by
  have hz : ∀ z ∈ Metric.sphere (0:ℂ) 1, ‖(0:Polynomial ℂ).eval z‖ < 1 := by simp
  have he := rational_updates_weighted p 0 (pc F) (le_refl p.natDegree) (P := 0) (by simp) hp hz 1 0
  simpa only [pow_one,pow_zero,map_one,one_mul,mul_one,toL2_inner,pc_apply,onCircle_eq,
    polyBoundary_eval,mul_comm] using he

theorem inner_update_distance (F G P : C(Torus,ℂ)) {e : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ = 1)
    (hP : ∀ x, ‖P x-F x‖ ≤ e)
    (hclose : ‖inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 P)‖ ≤ e) :
    ‖toL2 G-toL2 F‖^2 ≤ 1-‖toL2 F‖^2+4*e := by
  have h₁ : ‖inner ℂ (toL2 F) (toL2 P)-inner ℂ (toL2 F) (toL2 F)‖ ≤ e := by
    rw [← inner_sub_right,← toL2_sub,toL2_inner]
    apply prob_norm_integral
    intro x
    simp only [ContinuousMap.sub_apply,norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _)).trans (by simpa only [one_mul] using hP x)
  have h₂ : ‖inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 F)‖ ≤ 2*e := by
    rw [show inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 F) =
        (inner ℂ (toL2 F) (toL2 G)-inner ℂ (toL2 F) (toL2 P)) +
        (inner ℂ (toL2 F) (toL2 P)-inner ℂ (toL2 F) (toL2 F)) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have h₃ := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₂)).1
  rw [Complex.sub_re] at h₃
  change - (2*e) ≤ RCLike.re (inner ℂ (toL2 F) (toL2 G)) -
      RCLike.re (inner ℂ (toL2 F) (toL2 F)) at h₃
  rw [inner_self_eq_norm_sq] at h₃
  have h₄ : ‖toL2 G‖^2 = 1 := by
    rw [toL2_norm_sq]
    simp only [hG,one_pow,integral_const,probReal_univ,one_smul]
  rw [norm_sub_sq (𝕜 := ℂ),h₄,inner_re_symm]
  linarith

theorem smooth_update (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {s e δ : ℝ}
    (hs : s < 1) (he : 0 < e) (hδ : 0 < δ)
    (hfb : ∀ z ∈ Metric.sphere 0 1, ‖f z‖ ≤ s) (hgb : ∀ z ∈ Metric.sphere 0 1, ‖g z‖ ≤ s)
    (M : ℕ) :
    ∃ a b : SmoothInner,
      ‖toL2 a.on-toL2 (onCircle f (boundary_is_cont hf))‖^2 ≤
        1-‖toL2 (onCircle f (boundary_is_cont hf))‖^2+δ ∧
      ‖toL2 b.on-toL2 (onCircle g (boundary_is_cont hg))‖^2 ≤
        1-‖toL2 (onCircle g (boundary_is_cont hg))‖^2+δ ∧
      ∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ M →
        ‖complexMoment a.f b.f m n-complexMoment f g m n‖ ≤ e := by
  let η := min ((1-s)/2) (min (δ/4) (e/(4*((M:ℝ)+1))))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : η ≤ (1-s)/2 := min_le_left _ _
  have hηδ : 4*η ≤ δ := by
    have h : η ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηe : (2*(M:ℝ))*η ≤ e/2 := by
    have hh : η ≤ e/(4*((M:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 4*((M:ℝ)+1) by positivity)).mp hh
    nlinarith
  obtain ⟨p,hp,hp0⟩ := polynomial_approximation hf hη
  obtain ⟨q,hq,hq0⟩ := polynomial_approximation hg hη
  have hp' (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖p.eval z‖ < 1 := by
    have h := norm_add_le (p.eval z-f z) (f z)
    rw [sub_add_cancel] at h
    linarith [hp z (Metric.sphere_subset_closedBall hz),hfb z hz]
  have hq' (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖q.eval z‖ < 1 := by
    have h := norm_add_le (q.eval z-g z) (g z)
    rw [sub_add_cancel] at h
    linarith [hq z (Metric.sphere_subset_closedBall hz),hgb z hz]
  let F := onCircle f (boundary_is_cont hf)
  let G := onCircle g (boundary_is_cont hg)
  let A (j : ℕ) := onCircle (analyticUpdate p p.natDegree j)
    (boundary_is_cont (analyticUpdate_analytic p (le_refl _) hp'))
  let B (j : ℕ) := onCircle (analyticUpdate q q.natDegree (j^2))
    (boundary_is_cont (analyticUpdate_analytic q (le_refl _) hq'))
  have hA := Metric.tendsto_nhds.mp (inner_update_limit F p hp') η hη
  have hpow : Tendsto (fun j : ℕ => j^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hB := Metric.tendsto_nhds.mp ((inner_update_limit G q hq').comp hpow) η hη
  have hC : ∀ᶠ j : ℕ in atTop, ∀ i : Grid M,
      dist (complexMoment (analyticUpdate p p.natDegree j) (analyticUpdate q q.natDegree (j^2))
          (i.1.val+1) (i.2.val+1)) (complexMoment p.eval q.eval (i.1.val+1) (i.2.val+1)) < e/2 := by
    apply eventually_all.mpr
    intro i
    exact Metric.tendsto_nhds.mp (rational_updates_approximate p q (le_refl _) (le_refl _) hp' hq'
      (i.1.val+1) (i.2.val+1)) (e/2) (by positivity)
  obtain ⟨j,hjA,hjB,hjC,hj1⟩ := (hA.and (hB.and (hC.and (eventually_ge_atTop (1:ℕ))))).exists
  let a : SmoothInner :=
    ⟨analyticUpdate p p.natDegree j,analyticUpdate_analytic p (le_refl _) hp',by
      simp [analyticUpdate,hp0,hf0,zero_pow (by omega : p.natDegree+j ≠ 0)],
      fun z hz => by
        obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
        exact analyticUpdate_inner p (le_refl _) hp' x⟩
  let b : SmoothInner :=
    ⟨analyticUpdate q q.natDegree (j^2),analyticUpdate_analytic q (le_refl _) hq',by
      simp [analyticUpdate,hq0,hg0,zero_pow (show q.natDegree+j^2 ≠ 0 by positivity)],
      fun z hz => by
        obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
        exact analyticUpdate_inner q (le_refl _) hq' x⟩
  have hda : ‖toL2 a.on-toL2 F‖^2 ≤ 1-‖toL2 F‖^2+4*η :=
    inner_update_distance F (A j) (polyBoundary p)
      (fun x => (hfb _ (phase_sphere x)).trans hs.le) a.on_norm
      (fun x => (hp _ (Metric.sphere_subset_closedBall (phase_sphere x))).le)
      (by simpa only [A,dist_eq_norm] using hjA.le)
  have hdb : ‖toL2 b.on-toL2 G‖^2 ≤ 1-‖toL2 G‖^2+4*η :=
    inner_update_distance G (B j) (polyBoundary q)
      (fun x => (hgb _ (phase_sphere x)).trans hs.le) b.on_norm
      (fun x => (hq _ (Metric.sphere_subset_closedBall (phase_sphere x))).le)
      (by simpa only [Function.comp_apply,B,dist_eq_norm] using hjB.le)
  refine ⟨a,b,hda.trans (by linarith),hdb.trans (by linarith),?_⟩
  intro m n hm hm' hn hn'
  let i : Grid M := (⟨m-1,by omega⟩,⟨n-1,by omega⟩)
  have hi₁ : i.1.val+1 = m := by dsimp [i]; omega
  have hi₂ : i.2.val+1 = n := by dsimp [i]; omega
  have h₁ := hjC i
  rw [hi₁,hi₂,dist_eq_norm] at h₁
  have h₂ := complexMoment_close hη.le (boundary_is_cont (analyticPoly p))
    (boundary_is_cont (analyticPoly q)) (boundary_is_cont hf) (boundary_is_cont hg)
    (fun x => (hp' _ (phase_sphere x)).le) (fun x => (hq' _ (phase_sphere x)).le)
    (fun x => (hfb _ (phase_sphere x)).trans hs.le) (fun x => (hgb _ (phase_sphere x)).trans hs.le)
    (fun x => (hp _ (Metric.sphere_subset_closedBall (phase_sphere x))).le)
    (fun x => (hq _ (Metric.sphere_subset_closedBall (phase_sphere x))).le) m n
  have h₃ : ((m:ℝ)+(n:ℝ))*η ≤ e/2 := by
    apply le_trans _ hηe
    have hmR : (m:ℝ) ≤ M := by exact_mod_cast hm'
    have hnR : (n:ℝ) ≤ M := by exact_mod_cast hn'
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le
  rw [show complexMoment a.f b.f m n-complexMoment f g m n =
      (complexMoment a.f b.f m n-complexMoment p.eval q.eval m n) +
      (complexMoment p.eval q.eval m n-complexMoment f g m n) by ring]
  exact (norm_add_le _ _).trans (by dsimp [a,b] at *; linarith)


noncomputable def decay (n : ℕ) : ℝ := (1/2)^n

def cutoff (n : ℕ) : ℕ := 4*n^5

def Good (n : ℕ) (f g : SmoothInner) : Prop :=
  ∀ m l : ℕ, 1 ≤ m → m ≤ cutoff n → 1 ≤ l → l ≤ cutoff n →
    ‖complexMoment f.f g.f m l‖ ≤ decay n^2

theorem cutoff_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cutoff n :=
  Nat.succ_le_of_lt (by unfold cutoff; positivity)

theorem Good.exists_initial (n : ℕ) : ∃ f g : SmoothInner, Good n f g := by
  let M := cutoff n+1
  let powInner (k : ℕ) (hk : k ≠ 0) : SmoothInner :=
    ⟨(fun z => z^k), (analyticOnNhd_id.pow k), (zero_pow hk), fun z hz => by
      rw [norm_pow,mem_sphere_zero_iff_norm.mp hz,one_pow]⟩
  let f := powInner 1 one_ne_zero
  let g := powInner M (by dsimp [M]; omega)
  refine ⟨f,g,fun m l hm hM hl _ => ?_⟩
  have hml : m < M*l :=
    hM.trans_lt ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hl))
  have he : complexMoment f.f g.f m l = 0 := by
    have hb (x : Torus) : phase x ^ m * conj ((phase x ^ M)^l) =
        fourier (-((M*l-m : ℕ):ℤ)) x := by
      rw [← pow_mul, unit_cancel_pow_conj (phase_norm x) hml.le, fourier_neg, fourier_nat]
    simp only [complexMoment,f,g,powInner,pow_one]
    simp_rw [hb]
    have H : ((M*l-m : ℕ):ℤ) ≠ 0 := by
      exact_mod_cast (show M*l-m ≠ 0 by omega)
    rw [mean_fourier,if_neg (neg_ne_zero.mpr H)]
  rw [he,norm_zero]
  positivity

theorem complexMoment_scale {f g : ℂ → ℂ} (a : ℝ) (m n : ℕ) :
    complexMoment (fun z => (a:ℂ)*f z) (fun z => (a:ℂ)*g z) m n =
      ((a^(m+n) : ℝ) : ℂ)*complexMoment f g m n := by
  rw [complexMoment,complexMoment,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [mul_pow,map_mul,map_pow,Complex.conj_ofReal,pow_add,Complex.ofReal_mul,Complex.ofReal_pow]
    ring

theorem complexMoment_uniform_bound {f g : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ x : Torus, ‖f (phase x)‖ ≤ t) (hg : ∀ x : Torus, ‖g (phase x)‖ ≤ t) (m n : ℕ) :
    ‖complexMoment f g m n‖ ≤ t^(m+n) := by
  rw [complexMoment,pow_add]
  apply prob_norm_integral
  intro x
  simp only [norm_mul,Complex.norm_conj,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hf x) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hg x) _) (by positivity) (by positivity)

theorem decay_cutoff_large : ∀ᶠ n : ℕ in atTop,
    65536*(cutoff n : ℝ)^10*decay n ≤ 1 ∧ decay n ≤ 1/(n:ℝ)^4 := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 50
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  have h₂ := h₁.const_mul (65536*4^10)
  rw [mul_zero] at h₂
  have h₃ := h₂.eventually_le_const (by norm_num : (0:ℝ) < 1)
  have h₄ := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)).eventually_le_const
      (by norm_num : (0:ℝ) < 1)
  filter_upwards [h₃,h₄,eventually_ge_atTop (1:ℕ)] with n h₃n h₄n hn
  constructor
  · change 65536*((4*n^5:ℕ):ℝ)^10*(1/2)^n ≤ 1
    push_cast
    rw [mul_pow,← pow_mul]
    exact (by simpa only [mul_assoc] using h₃n)
  · have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [decay,mul_comm] using h₄n)

theorem stabilize_step {f g : SmoothInner} {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 65536*(cutoff n : ℝ)^10*decay n ≤ 1) (hd : decay n ≤ 1/(n:ℝ)^4)
    (hfg : Good n f g) :
    ∃ a b : SmoothInner, Good (n+1) a b ∧
      ‖toL2 a.on-toL2 f.on‖ ≤ 6/(n:ℝ)^2 ∧
      ‖toL2 b.on-toL2 g.on‖ ≤ 6/(n:ℝ)^2 := by
  let τ := decay n
  let δ := 1/(n:ℝ)^4
  let t := (1+δ)⁻¹
  let s := t/(1+τ)
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hnR
  have hτ : 0 < τ := by dsimp [τ,decay]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by dsimp [t]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s < 1 := (div_le_self ht.le (by linarith : 1 ≤ 1+τ)).trans_lt ht₁
  have hcut := cutoff_one (show 1 ≤ n by omega)
  obtain ⟨h,k,ha,hb,h0,k0,hbnd,hm⟩ := analytic_correction f g hτ hcut hsmall hfg
  let F : ℂ → ℂ := fun z => (s:ℂ)*(f.f z+h z)
  let G : ℂ → ℂ := fun z => (s:ℂ)*(g.f z+k z)
  have hFa : AnalyticOnNhd ℂ F (Metric.closedBall 0 1) := analyticOnNhd_const.mul (f.analytic.add ha)
  have hGa : AnalyticOnNhd ℂ G (Metric.closedBall 0 1) := analyticOnNhd_const.mul (g.analytic.add hb)
  have hF0 : F 0 = 0 := by simp [F,f.center,h0]
  have hG0 : G 0 = 0 := by simp [G,g.center,k0]
  have hsc : s*(1+τ) = t := div_mul_cancel₀ _ (by positivity)
  have hScaled (a : SmoothInner) (u : ℂ → ℂ) (hu : ∀ x : Torus, ‖u (phase x)‖ ≤ τ)
      (x : Torus) : ‖(s:ℂ)*(a.f (phase x)+u (phase x))‖ ≤ t := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,← hsc]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact (norm_add_le _ _).trans (add_le_add (a.on_norm x).le (hu x))
  have hFb (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖F z‖ ≤ t := by
    obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
    exact hScaled f h (fun x => (hbnd x).1) x
  have hGb (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖G z‖ ≤ t := by
    obtain ⟨x,rfl⟩ := phase_surjective_on_sphere hz
    exact hScaled g k (fun x => (hbnd x).2) x
  obtain ⟨a,b,hA,hB,hAB⟩ := smooth_update F G hFa hGa hF0 hG0 ht₁
    (e := τ^2/8) (δ := δ) (by positivity) hδ hFb hGb (cutoff (n+1))
  have hδ' : 0 < (1:ℝ)+δ := by positivity
  have hdiff_t : 1-t ≤ δ := by
    dsimp only [t]
    rw [show 1-(1+δ)⁻¹ = δ/(1+δ) by field_simp [hδ'.ne']; ring,
      div_le_iff₀ hδ']
    nlinarith [sq_nonneg δ]
  have hdiff_s : 1-s ≤ δ+τ := by
    have htτ : t*τ ≤ τ := mul_le_of_le_one_left hτ.le ht₁.le
    dsimp only [s]
    rw [show 1-t/(1+τ) = (1+τ-t)/(1+τ) by field_simp,
      div_le_iff₀ (show 0 < 1+τ by positivity)]
    nlinarith [mul_nonneg hδ.le hτ.le,sq_nonneg τ]
  have hMoved (a : SmoothInner) (u : ℂ → ℂ) (hu : ∀ x : Torus, ‖u (phase x)‖ ≤ τ)
      (x : Torus) : ‖(s:ℂ)*(a.f (phase x)+u (phase x))-a.f (phase x)‖ ≤ 3*δ := by
    rw [show (s:ℂ)*(a.f (phase x)+u (phase x))-a.f (phase x) =
        ((s-1:ℝ):ℂ)*a.f (phase x)+(s:ℂ)*u (phase x) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr hs₁.le),
      Real.norm_of_nonneg hs.le, show ‖a.f (phase x)‖ = 1 from a.on_norm x,mul_one]
    linarith [mul_le_mul hs₁.le (hu x) (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)]
  have hStable (a b : SmoothInner) (P : C(Torus,ℂ))
      (hPb : ∀ x, ‖P x‖ ≤ 1) (hMove : ∀ x, ‖P x-a.on x‖ ≤ 3*δ)
      (hD : ‖toL2 b.on-toL2 P‖^2 ≤ 1-‖toL2 P‖^2+δ) :
      ‖toL2 b.on-toL2 a.on‖ ≤ 6/(n:ℝ)^2 := by
    have hPa : ‖toL2 P-toL2 a.on‖ ≤ 3*δ := by
      rw [← toL2_sub]
      exact toL2_norm_le_of_bound _ (by positivity) hMove
    have ha : ‖toL2 a.on‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [toL2_norm_sq]
      simp only [a.on_norm,one_pow,integral_const,probReal_univ,one_smul]
    have hP₁ := toL2_norm_le_of_bound P zero_le_one hPb
    have hP₂ : 1-‖toL2 P‖ ≤ 3*δ := by
      have hh := norm_sub_norm_le (toL2 a.on) (toL2 P)
      rw [ha,norm_sub_rev] at hh
      linarith
    have hP₃ : 1-‖toL2 P‖^2 ≤ 6*δ := by
      nlinarith [sq_nonneg (1-‖toL2 P‖)]
    have hx : ‖toL2 b.on-toL2 P‖ ≤ 3/(n:ℝ)^2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have h : (3/(n:ℝ)^2)^2 = 9*δ := by
        dsimp [δ]
        field_simp [hn₀.ne']
        ring
      rw [h]
      linarith
    rw [show toL2 b.on-toL2 a.on = (toL2 b.on-toL2 P)+(toL2 P-toL2 a.on) by abel]
    have hδ₂ : δ ≤ 1/(n:ℝ)^2 := by
      dsimp [δ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hnR (by decide))
    calc
      _ ≤ ‖toL2 b.on-toL2 P‖+‖toL2 P-toL2 a.on‖ := norm_add_le _ _
      _ ≤ 3/(n:ℝ)^2 + 3*δ := add_le_add hx hPa
      _ ≤ _ := by
        rw [← add_halves (6/(n:ℝ)^2)]
        have he : 6/(n:ℝ)^2 / 2 = 3/(n:ℝ)^2 := by ring
        rw [he,div_eq_mul_inv 3,show δ = ((n:ℝ)^4)⁻¹ by simp [δ]]
        have h := mul_le_mul_of_nonneg_left hδ₂ (by norm_num : (0:ℝ) ≤ 3)
        simpa only [δ,one_div] using add_le_add_right h (3*((n:ℝ)^2)⁻¹)
  refine ⟨a,b,?_,hStable f a _ (fun x => (hFb _ (phase_sphere x)).trans ht₁.le)
      (hMoved f h (fun x => (hbnd x).1)) hA,
    hStable g b _ (fun x => (hGb _ (phase_sphere x)).trans ht₁.le)
      (hMoved g k (fun x => (hbnd x).2)) hB⟩
  intro m l hm₀ hm₁ hl₀ hl₁
  have hAB' := hAB m l hm₀ hm₁ hl₀ hl₁
  have hFG : ‖complexMoment F G m l‖ ≤ τ^2/16 := by
    by_cases hc : m ≤ cutoff n ∧ l ≤ cutoff n
    · rw [show complexMoment F G m l = _ from complexMoment_scale s m l,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs₁.le) (norm_nonneg _)).trans
        (by
          rw [one_mul]
          change ‖complexMoment (f.f+h) (g.f+k) m l‖ ≤ _
          exact hm m l hm₀ hc.1 hl₀ hc.2)
    · have hml : cutoff n ≤ m+l := by omega
      have hPow : t^(n^4) ≤ 1/2 := by
        have hl := one_add_mul_le_pow (a := δ) (by linarith) (n^4)
        have he : ((n^4:ℕ):ℝ)*δ = 1 := by
          push_cast
          dsimp [δ]
          field_simp [hn₀.ne']
        rw [he] at hl
        norm_num only [one_add_one_eq_two] at hl
        unfold t
        rw [inv_pow,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hl
      have hscale : t^(cutoff n) ≤ τ^4 := calc
        _ = (t^(n^4))^(4*n) := by rw [← pow_mul,cutoff]; congr 1; ring
        _ ≤ (1/2:ℝ)^(4*n) := pow_le_pow_left₀ (by positivity) hPow _
        _ = _ := by dsimp [τ,decay]; rw [← pow_mul,mul_comm n 4]
      have hτq : τ ≤ 1/4 := by
        have hh := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) hn
        norm_num at hh
        exact hh
      have hτq' : τ^4 ≤ τ^2/16 := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτq 2) (sq_nonneg τ)
        nlinarith
      exact (complexMoment_uniform_bound ht.le (fun x => hFb _ (phase_sphere x))
        (fun x => hGb _ (phase_sphere x)) m l).trans
        ((pow_le_pow_of_le_one ht.le ht₁.le hml).trans (hscale.trans hτq'))
  have he := norm_add_le (complexMoment a.f b.f m l-complexMoment F G m l) (complexMoment F G m l)
  rw [sub_add_cancel] at he
  have hnxt : decay (n+1)^2 = τ^2/4 := by dsimp [decay,τ]; rw [pow_succ]; ring
  rw [hnxt]
  exact he.trans ((add_le_add hAB' hFG).trans (by nlinarith [sq_nonneg τ]))


theorem stable_sequences :
    ∃ f g : ℕ → SmoothInner,
      Summable (fun j => ‖toL2 (f (j+1)).on - toL2 (f j).on‖) ∧
      Summable (fun j => ‖toL2 (g (j+1)).on - toL2 (g j).on‖) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        Tendsto (fun j => complexMoment (f j).f (g j).f m n) atTop (𝓝 0) := by
  classical
  have he := decay_cutoff_large.and (eventually_ge_atTop (2:ℕ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hstep (j : ℕ) (f g : SmoothInner) (h : Good (N+j) f g) :=
    stabilize_step (hN _ (by omega)).2 (hN _ (by omega)).1.1 (hN _ (by omega)).1.2 h
  obtain ⟨f0,g0,h0⟩ := Good.exists_initial N
  let P (j : ℕ) := {p : SmoothInner × SmoothInner // Good (N+j) p.1 p.2}
  have hChoice (j : ℕ) (p : P j) : ∃ q : P (j+1),
      ‖toL2 q.val.1.on - toL2 p.val.1.on‖ ≤ 6/((N+j:ℕ):ℝ)^2 ∧
      ‖toL2 q.val.2.on - toL2 p.val.2.on‖ ≤ 6/((N+j:ℕ):ℝ)^2 := by
    obtain ⟨a,b,h,ha,hb⟩ := hstep j p.val.1 p.val.2 p.property
    exact ⟨⟨(a,b),h⟩,ha,hb⟩
  let seq : (j : ℕ) → P j :=
    Nat.rec ⟨(f0,g0), by change Good (N+0) f0 g0; rwa [add_zero]⟩
      (fun j p => (hChoice j p).choose)
  have hs (j : ℕ) : ‖toL2 (seq (j+1)).val.1.on - toL2 (seq j).val.1.on‖ ≤
      6/((N+j:ℕ):ℝ)^2 ∧
      ‖toL2 (seq (j+1)).val.2.on - toL2 (seq j).val.2.on‖ ≤ 6/((N+j:ℕ):ℝ)^2 :=
    (hChoice j (seq j)).choose_spec
  have h2 : Summable (fun j : ℕ => 6/(j:ℝ)^2) := by
    simpa only [div_eq_mul_inv,one_mul] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left (6:ℝ))
  have hSum : Summable (fun j : ℕ => 6/((N+j:ℕ):ℝ)^2) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr h2
  let f (j : ℕ) := (seq j).val.1
  let g (j : ℕ) := (seq j).val.2
  refine ⟨f,g,hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hs j).1),
    hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hs j).2),?_⟩
  intro m n hm hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hτ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : (1/2:ℝ) < 1)
  have hτ₂ : Tendsto (fun j : ℕ => decay (N+j)^2) atTop (𝓝 0) := by
    simpa only [decay,Function.comp_apply,zero_pow (by decide : 2 ≠ 0)] using
      (hτ.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N)).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hτ₂
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (max m n)] with j hj
  have hc : N+j ≤ cutoff (N+j) := by
    unfold cutoff
    have h : (N+j)^1 ≤ (N+j)^5 := Nat.pow_le_pow_right (by have := (hN N le_rfl).2; omega) (by decide)
    simpa only [pow_one] using h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  exact (seq j).property m n hm (by omega) hn (by omega)

theorem L2_ae_limit (f : ℕ → SmoothInner)
    (hf : Summable (fun j => ‖toL2 (f (j+1)).on-toL2 (f j).on‖)) :
    ∃ b : L2, ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x)) := by
  let V (j : ℕ) : L2 := toL2 (f (j+1)).on-toL2 (f j).on
  let B := ∑' j, V j
  have hV : ∑' j, ‖V j‖ₑ ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hf
  have h₁ := Lp.hasSum_coeFn_tsum hV
  have h₂ : ∀ᵐ x ∂σ, ∀ j, V j x = (f (j+1)).on x-(f j).on x := by
    rw [ae_all_iff]
    intro j
    have he : V j = toL2 ((f (j+1)).on-(f j).on) := (toL2_sub _ _).symm
    rw [he]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ _
  let b := B + toL2 (f 0).on
  have h₃ : ∀ᵐ x ∂σ, b x = B x+(f 0).on x := by
    filter_upwards [Lp.coeFn_add B (toL2 (f 0).on), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ (f 0).on]
      with x h₁ h₂
    change b x = B x + (toL2 (f 0).on) x at h₁
    change (toL2 (f 0).on) x = (f 0).on x at h₂
    rw [h₁,h₂]
  refine ⟨b,?_⟩
  filter_upwards [h₁,h₂,h₃] with x hx hxx hb
  have hsum := hx.tendsto_sum_nat
  have htel (j : ℕ) : (∑ i ∈ Finset.range j, V i x) = (f j).on x-(f 0).on x := by
    simp_rw [hxx]
    exact Finset.sum_range_sub (fun j => (f j).on x) j
  simp_rw [htel] at hsum
  have hlim : Tendsto (fun j => (f j).on x) atTop (𝓝 (b x)) := by
    simpa only [sub_add_cancel,hb] using hsum.add_const ((f 0).on x)
  refine ⟨?_,hlim⟩
  have ht := hlim.norm
  simp only [SmoothInner.on_norm] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

noncomputable def poissonExtension (b : L2) (z : ℂ) : ℂ :=
  ∫ x : Torus, poissonKernel 0 z (phase x) • b x ∂σ

theorem poisson_phase_bounds {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r)
    (x : Torus) : 0 ≤ poissonKernel 0 z (phase x) ∧
      poissonKernel 0 z (phase x) ≤ (1+r)/(1-r) := by
  have hz₁ : ‖z‖ < 1 := hz.trans_lt hr
  have hw : z ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr hz₁
  constructor
  · simp only [poissonKernel,sub_zero,phase_norm,one_pow]
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [norm_nonneg z]
  · have h := re_herglotzRieszKernel_le (phase_sphere x) hw
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    refine h.trans ?_
    simp only [sub_zero]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem smooth_poisson (f : SmoothInner) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    f.f z = ∫ x : Torus, poissonKernel 0 z (phase x) • f.on x ∂σ := by
  have he := (analyticOnNhd_diffCont f.analytic).circleAverage_poissonKernel_smul hz
  rw [← mean_phase_eq_avg] at he
  exact he.symm

theorem poisson_boundary_limit (f : ℕ → SmoothInner) (b : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x))) :
    TendstoLocallyUniformlyOn (fun j => (f j).f) (poissonExtension b) atTop (Metric.ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
  intro K hK hKc
  obtain hempty|hne := K.eq_empty_or_nonempty
  · simp [hempty,tendstoUniformlyOn_empty]
  obtain ⟨z,hz,hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
  let r := ‖z‖
  have hr : r < 1 := mem_ball_zero_iff.mp (hK hz)
  have h₁ : Tendsto (fun j => ∫ x : Torus, ‖(f j).on x-b x‖ ∂σ) atTop (𝓝 0) := by
    have he := tendsto_integral_filter_of_dominated_convergence (μ := σ)
      (F := fun j x => ‖(f j).on x-b x‖) (f := fun _ => (0:ℝ)) (fun _ => (2:ℝ))
      (Eventually.of_forall fun j => (((f j).on.continuous.aestronglyMeasurable).sub
        (Lp.aestronglyMeasurable b)).norm)
      (Eventually.of_forall fun j => hb.mono fun x hx => by
        simpa only [norm_norm,SmoothInner.on_norm,hx.1,one_add_one_eq_two] using norm_sub_le ((f j).on x) (b x))
      (integrable_const _)
      (hb.mono fun x hx => by simpa only [sub_self,norm_zero] using (hx.2.sub_const (b x)).norm)
    simpa only [integral_zero] using he
  let C := (1+r)/(1-r)
  have hC : 0 < C := by dsimp [C,r]; positivity
  have h₂ := h₁.const_mul C
  rw [mul_zero] at h₂
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h₂ ε hε] with j hj x hx
  rw [dist_comm,dist_eq_norm, smooth_poisson (f j) (hK hx),poissonExtension]
  have hk : Continuous (fun y : Torus => poissonKernel 0 x (phase y)) := by
    unfold poissonKernel
    have hc := phase_continuous
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y
    apply pow_ne_zero
    simp only [sub_zero,norm_ne_zero_iff,sub_ne_zero]
    intro e
    have h := mem_ball_zero_iff.mp (hK hx)
    rw [← e,phase_norm] at h
    exact (lt_irrefl _ h)
  have hbf : Integrable (fun y : Torus => poissonKernel 0 x (phase y) • b y) σ :=
    Integrable.bdd_smul (by
      apply Integrable.of_bound (Lp.aestronglyMeasurable b) 1
      exact hb.mono fun _ h => h.1.le) C hk.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h := poisson_phase_bounds hr (hmax hx) y
        simpa only [Real.norm_of_nonneg h.1] using h.2)
  have hfi : Integrable (fun y : Torus => poissonKernel 0 x (phase y) • (f j).on y) σ :=
    continuous_integrable (hk.smul (f j).on.continuous)
  rw [← integral_sub hfi hbf]
  have hbound : ‖∫ y : Torus,
      poissonKernel 0 x (phase y) • (f j).on y -
        poissonKernel 0 x (phase y) • b y ∂σ‖ ≤
      C*(∫ y : Torus, ‖(f j).on y-b y‖ ∂σ) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (Integrable.const_mul
      (((f j).on.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
        (Integrable.of_bound (Lp.aestronglyMeasurable b) 1 (hb.mono fun _ h => h.1.le))).norm C)
      (Eventually.of_forall fun y => ?_)
    rw [← smul_sub,norm_smul]
    have h := poisson_phase_bounds hr (hmax hx) y
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_of_nonneg h.1] using h.2) (norm_nonneg _)
  refine hbound.trans_lt ?_
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hC.le (integral_nonneg fun _ => norm_nonneg _))] using hj


noncomputable def angle (θ : ℝ) : Torus := ((θ/(2*Real.pi) : ℝ) : Torus)

theorem phase_angle (θ : ℝ) : phase (angle θ) = Complex.exp ((θ:ℂ)*Complex.I) := by
  have h : 2*Real.pi*(θ/(2*Real.pi)) = θ := by field_simp [Real.pi_ne_zero]
  unfold angle
  have he : phase (((θ/(2*Real.pi) : ℝ)) : Torus) =
      circleMap 0 1 (2*Real.pi * (θ/(2*Real.pi))) := by
    simp [phase,AddCircle.toCircle,circleMap]
  rw [he,h]
  simp [circleMap]

theorem angle_quasiMeasurePreserving : Measure.QuasiMeasurePreserving angle volume σ := by
  have hσ : σ = (volume : Measure Torus) := by
    change AddCircle.haarAddCircle (T := 1) = _
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  have hcoe : Measure.QuasiMeasurePreserving ((↑) : ℝ → Torus) volume σ := by
    refine ⟨AddCircle.measurable_mk', Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hs hnull
    rw [Measure.map_apply AddCircle.measurable_mk' hs]
    have hp : ∀ᵐ x ∂σ, x ∉ s := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
    have h (n : ℤ) : ∀ᵐ x ∂volume.restrict (Ioc (n:ℝ) ((n:ℝ)+1)),
        ((x:ℝ):Torus) ∉ s := by
      rw [hσ] at hp
      exact (UnitAddCircle.measurePreserving_mk (n:ℝ)).quasiMeasurePreserving.tendsto_ae hp
    have he := (ae_restrict_iUnion_iff (fun n : ℤ => Ioc (n:ℝ) ((n:ℝ)+1))
      (fun x => (x:Torus) ∉ s)).mpr h
    rw [iUnion_Ioc_intCast,Measure.restrict_univ] at he
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq,Set.preimage] using he
  have hmul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (r := (2*Real.pi)⁻¹) (by positivity : (2*Real.pi)⁻¹ ≠ 0)
  convert hcoe.comp hmul using 1
  funext θ
  simp [angle,div_eq_mul_inv,mul_comm]

theorem angle_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus → E) (a : ℝ) :
    (∫ x : Torus, f x ∂σ) = (2*Real.pi)⁻¹ • (∫ θ in a..a+2*Real.pi, f (angle θ)) := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 (a/(2*Real.pi))]
  simp only [inv_one,one_smul]
  have hleft : (2*Real.pi)*(a/(2*Real.pi)) = a := by field_simp [hp.ne']
  have hright : (2*Real.pi)*(a/(2*Real.pi)+1) = a+2*Real.pi := by
    rw [mul_add,hleft,mul_one]
  have h := intervalIntegral.integral_comp_mul_left
    (a := a/(2*Real.pi)) (b := a/(2*Real.pi)+1) (fun x => f (angle x)) hp.ne'
  rw [hleft,hright] at h
  have he (t : ℝ) : angle ((2*Real.pi)*t) = (t:Torus) := by
    unfold angle
    congr 1
    field_simp [hp.ne']
  simpa only [he] using h

noncomputable def radialKernel (r t : ℝ) : ℝ :=
  (1-r^2)/((1-r)^2+2*r*(1-Real.cos t))

theorem radial_den_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    0 < (1-r)^2+2*r*(1-Real.cos t) := by
  have h := mul_nonneg (by positivity : 0 ≤ 2*r) (sub_nonneg.mpr (Real.cos_le_one t))
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr₁)]

theorem radialKernel_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    0 ≤ radialKernel r t := div_nonneg (by nlinarith) (radial_den_pos hr₀ hr₁ t).le

theorem radialKernel_even (r t : ℝ) : radialKernel r (-t) = radialKernel r t := by
  simp [radialKernel,Real.cos_neg]

theorem radialKernel_contDiff {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ContDiff ℝ 1 (radialKernel r) := by
  unfold radialKernel
  exact contDiff_const.div (by fun_prop) (fun t => (radial_den_pos hr₀ hr₁ t).ne')

theorem radialKernel_deriv_nonpos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi) : deriv (radialKernel r) t ≤ 0 := by
  have hv : HasDerivAt (fun t => (1-r)^2+2*r*(1-Real.cos t)) (2*r*Real.sin t) t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).const_mul (2*r)
    change HasDerivAt ((fun x : ℝ => (1-r)^2) + fun y => 2*r*(1-Real.cos y)) _ _
    simpa only [zero_sub,neg_neg,zero_add,Pi.sub_apply] using ((hasDerivAt_const t ((1-r)^2)).add h)
  rw [show deriv (radialKernel r) t =
        -(1-r^2)*(2*r*Real.sin t)/((1-r)^2+2*r*(1-Real.cos t))^2 by
    have h := ((hasDerivAt_const t (1-r^2)).div hv (radial_den_pos hr₀ hr₁ t).ne').deriv
    change deriv ((fun x : ℝ => 1-r^2) / fun t => (1-r)^2+2*r*(1-Real.cos t)) t = _
    simpa only [zero_mul,zero_sub,neg_mul] using h]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
    (mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi ht₀ htπ))) (sq_nonneg _)

theorem poisson_angle {r : ℝ} (hr₀ : 0 ≤ r) (θ t : ℝ) :
    poissonKernel 0 ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (phase (angle (θ+t))) =
      radialKernel r t := by
  let u := Complex.exp ((θ:ℂ)*Complex.I)
  let v := Complex.exp ((t:ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := by simp [u,Complex.norm_exp,Complex.mul_re]
  have hv : ‖v‖ = 1 := by simp [v,Complex.norm_exp,Complex.mul_re]
  have he : phase (angle (θ+t)) = u*v := by
    rw [phase_angle,Complex.ofReal_add,add_mul,Complex.exp_add]
  have hd : ‖u*v-(r:ℂ)*u‖ = ‖v-(r:ℂ)‖ := by
    rw [show u*v-(r:ℂ)*u = u*(v-(r:ℂ)) by ring,norm_mul,hu,one_mul]
  simp only [poissonKernel,sub_zero]
  change (‖phase (angle (θ+t))‖^2-‖(r:ℂ)*u‖^2)/‖phase (angle (θ+t))-(r:ℂ)*u‖^2 = _
  unfold radialKernel
  rw [phase_norm,he,hd,norm_mul,hu,mul_one,one_pow,Complex.norm_real,Real.norm_of_nonneg hr₀]
  congr 1
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hv,one_pow,Complex.norm_real,Real.norm_of_nonneg hr₀,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have h : v.re = Real.cos t := by simp [v,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  rw [h]
  ring

theorem radial_mass {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∫ t in (0:ℝ)..Real.pi, radialKernel r t) = Real.pi := by
  have hr : (r:ℂ) ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr₀]
    exact hr₁
  have he := (analyticOnNhd_diffCont (f := fun _ => (1:ℂ)) analyticOnNhd_const).circleAverage_poissonKernel_smul hr
  rw [← mean_phase_eq_avg, angle_integral (a := -Real.pi)] at he
  have hd (t : ℝ) : poissonKernel 0 (r:ℂ) (phase (angle t)) = radialKernel r t := by
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,zero_add] using poisson_angle hr₀ 0 t
  have hsplit : (∫ t in -Real.pi..Real.pi, radialKernel r t) =
      2*(∫ t in 0..Real.pi, radialKernel r t) := by
    have hc := (radialKernel_contDiff hr₀ hr₁).continuous
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (0:ℝ)) (hc.intervalIntegrable 0 Real.pi)]
    have hneg := intervalIntegral.integral_comp_neg (radialKernel r) (a := 0) (b := Real.pi)
    simp only [radialKernel_even,neg_zero] at hneg
    rw [← hneg]
    ring
  rw [show -Real.pi+2*Real.pi = Real.pi by ring] at he
  change (2*Real.pi)⁻¹ • (∫ t in -Real.pi..Real.pi,
    poissonKernel 0 (r:ℂ) (phase (angle t)) • (1:ℂ)) = (1:ℂ) at he
  simp only [Complex.real_smul, mul_one,hd, intervalIntegral.integral_ofReal,
    ← Complex.ofReal_mul] at he
  have he' := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.one_re] at he'
  rw [hsplit] at he'
  have hp : (2*Real.pi) ≠ 0 := by positivity
  field_simp [hp] at he'
  linarith


theorem locallyIntegrable_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hb : ∀ᵐ x, ‖f x‖ ≤ C) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  let := Fact.mk (hs.measure_lt_top (μ := volume))
  exact Integrable.of_bound hf.restrict C (ae_restrict_of_ae hb)

theorem weighted_primitive_bound {w g : ℝ → ℝ} {d e : ℝ} (hd : 0 ≤ d)
    (hw : ContDiff ℝ 1 w) (hwd : 0 ≤ w d)
    (hwn : ∀ t ∈ Icc 0 d, deriv w t ≤ 0) (hg : LocallyIntegrable g volume)
    (hG : ∀ t ∈ Icc 0 d, (∫ u in (0:ℝ)..t, g u) ≤ e*t) :
    (∫ t in (0:ℝ)..d, w t*g t) ≤ e*(∫ t in (0:ℝ)..d, w t) := by
  let G (t : ℝ) := ∫ u in (0:ℝ)..t, g u
  have hgI : IntervalIntegrable g volume 0 d :=
    intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hGa : AbsolutelyContinuousOnInterval G 0 d :=
    hgI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hwa : AbsolutelyContinuousOnInterval w 0 d :=
    hw.contDiffOn.absolutelyContinuousOnInterval
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 d :=
    (contDiff_id (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hE : (∫ t in (0:ℝ)..d, w t*g t) =
      w d*G d - ∫ t in (0:ℝ)..d, deriv w t*G t := by
    calc
      _ = ∫ t in (0:ℝ)..d, w t*deriv G t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with t ht _
        rw [(ht 0).deriv]
      _ = _ := by
        rw [hwa.integral_mul_deriv_eq_deriv_mul hGa]
        simp [G]
  have hF : (∫ t in (0:ℝ)..d, w t) = w d*d - ∫ t in (0:ℝ)..d, deriv w t*t := by
    simpa only [deriv_id'',mul_one,mul_zero,sub_zero] using hwa.integral_mul_deriv_eq_deriv_mul hid
  have hI : (∫ t in (0:ℝ)..d, deriv w t*(e*t)) ≤
      ∫ t in (0:ℝ)..d, deriv w t*G t := by
    apply intervalIntegral.integral_mono_on hd
    · exact hwa.intervalIntegrable_deriv.mul_continuousOn
        (continuous_const.mul continuous_id).continuousOn
    · exact hwa.intervalIntegrable_deriv.mul_continuousOn hGa.continuousOn
    · intro t ht
      exact mul_le_mul_of_nonpos_left (hG t ht) (hwn t ht)
  have hI' : e*(∫ t in (0:ℝ)..d, deriv w t*t) ≤ ∫ t in (0:ℝ)..d, deriv w t*G t := by
    rw [← intervalIntegral.integral_const_mul]
    simpa only [mul_comm e, mul_assoc] using hI
  rw [hE,hF,mul_sub]
  have h_boundary := mul_le_mul_of_nonneg_left (hG d ⟨hd,le_rfl⟩) hwd
  nlinarith

theorem radial_kernel_tail_bound {r d t : ℝ} (hr₀ : 1/2 ≤ r) (hr₁ : r < 1)
    (hd : 0 < d) (hdt : d ≤ t) (ht : t ≤ Real.pi) :
    radialKernel r t ≤ (1-r^2)/(1-Real.cos d) := by
  have hcos : Real.cos t ≤ Real.cos d :=
    Real.strictAntiOn_cos.antitoneOn ⟨hd.le,hdt.trans ht⟩ ⟨hd.le.trans hdt,ht⟩ hdt
  have hcd : 0 < 1-Real.cos d := by
    have h := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      ⟨hd.le,hdt.trans ht⟩ hd
    rw [Real.cos_zero] at h
    linarith
  unfold radialKernel
  exact div_le_div_of_nonneg_left (by nlinarith) hcd (by
    nlinarith [mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sub_nonneg.mpr (Real.cos_le_one t)),
      sq_nonneg (1-r)])

theorem radial_norm_average {b : ℝ → ℂ} (hb : LocallyIntegrable b volume) :
    ∀ᵐ θ, Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in θ-d..θ+d, ‖b t-b θ‖)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hb 1] with θ hθ
  have hh := hθ (fun _ : ℝ => θ) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact Metric.mem_closedBall_self (by simpa using hd.le))
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with d hd
  have hd' : 0 ≤ d := hd.le
  simp only [id_eq]
  rw [setAverage_eq,Measure.real,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity),
    Real.closedBall_eq_Icc,intervalIntegral.integral_of_le (by linarith : θ-d ≤ θ+d),
    integral_Icc_eq_integral_Ioc,smul_eq_mul]

theorem radial_weighted_vanish {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (hg₀ : ∀ t, 0 ≤ g t) (hg₄ : ∀ᵐ t, g t ≤ 4)
    (havg : Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in (0:ℝ)..d, g t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ∫ t in (0:ℝ)..Real.pi, radialKernel r t*g t) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(4*Real.pi)
  have he : 0 < e := by dsimp [e]; positivity
  have hdN := havg.eventually_lt_const (show (0:ℝ) < e/2 by positivity)
  obtain ⟨d₀,hd₀,hdP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hdN
  change 0 < d₀ at hd₀
  let d := min (d₀/2) Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  have hdπ : d ≤ Real.pi := min_le_right _ _
  have hd₁ : d < d₀ := (min_le_left _ _).trans_lt (by linarith)
  have hPrim (t : ℝ) (ht : t ∈ Icc 0 d) : (∫ u in (0:ℝ)..t, g u) ≤ e*t := by
    rcases ht.1.eq_or_lt with ht0|ht0
    · rw [← ht0]
      simp
    · have h := hdP (show t ∈ Ioo 0 d₀ from ⟨ht0,ht.2.trans_lt hd₁⟩)
      change (2*t)⁻¹ * (∫ u in (0:ℝ)..t, g u) < e/2 at h
      rw [← div_eq_inv_mul,div_lt_iff₀ (show 0 < 2*t by positivity)] at h
      nlinarith
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have htail : Tendsto (fun r : ℝ => (4*((1-r^2)/(1-Real.cos d)))*(Real.pi-d))
      (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => (4*((1-r^2)/(1-Real.cos d)))*(Real.pi-d)) := by fun_prop
    have ht := h.continuousAt (x := (1:ℝ))
    simpa only [ContinuousAt,one_pow,sub_self,zero_div,mul_zero,zero_mul] using ht.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Iio (1:ℝ)),
    (Ioi_mem_nhds (show (1/2:ℝ) < 1 by norm_num) : Ioi (1/2:ℝ) ∈ 𝓝 1) |> mem_nhdsWithin_of_mem_nhds,
    htail.eventually_lt_const (show (0:ℝ) < ε/2 by positivity)] with r hr₁ hr₀ htail'
  have hr₀' : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans hr₀.le
  have hC := (radialKernel_contDiff hr₀' hr₁).continuous
  have hF₁ : (∫ t in (0:ℝ)..d, radialKernel r t*g t) ≤ e*Real.pi := by
    refine (weighted_primitive_bound hd.le (radialKernel_contDiff hr₀' hr₁)
      (radialKernel_nonneg hr₀' hr₁ d)
      (fun t ht => radialKernel_deriv_nonpos hr₀' hr₁ ht.1 (ht.2.trans hdπ)) hg hPrim).trans ?_
    rw [← radial_mass hr₀' hr₁]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hd.le hdπ
        (Eventually.of_forall (radialKernel_nonneg hr₀' hr₁)) (hC.intervalIntegrable _ _)) he.le
  have hF₂ : (∫ t in d..Real.pi, radialKernel r t*g t) ≤ (4*((1-r^2)/(1-Real.cos d)))*(Real.pi-d) := by
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_ae_restrict hdπ
      ((hi d Real.pi).continuousOn_mul hC.continuousOn) (intervalIntegrable_const)
    filter_upwards [ae_restrict_of_ae (s := Icc d Real.pi) hg₄, ae_restrict_mem measurableSet_Icc]
      with t ht ht'
    have h := radial_kernel_tail_bound hr₀.le hr₁ hd ht'.1 ht'.2
    have h' := mul_le_mul h ht (hg₀ _) ((radialKernel_nonneg hr₀' hr₁ _).trans h)
    simpa only [mul_comm] using h'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (intervalIntegral.integral_nonneg Real.pi_pos.le
      (fun t _ => mul_nonneg (radialKernel_nonneg hr₀' hr₁ t) (hg₀ t)))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hi 0 d).continuousOn_mul hC.continuousOn) ((hi d Real.pi).continuousOn_mul hC.continuousOn)]
  have he' : e*Real.pi = ε/4 := by dsimp [e]; field_simp [Real.pi_ne_zero]
  linarith


theorem LocallyIntegrable_interval {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x y : ℝ) :
    IntervalIntegrable f volume x y :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem poisson_angular_error (b : L2) (θ r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hp : LocallyIntegrable (fun t : ℝ => ‖b (angle (θ+t))-b (angle θ)‖) volume)
    (hn : LocallyIntegrable (fun t : ℝ => ‖b (angle (θ-t))-b (angle θ)‖) volume) :
    (∫ x : Torus, poissonKernel 0 ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (phase x) *
      ‖b x-b (angle θ)‖ ∂σ) =
      (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..Real.pi, radialKernel r t *
        (‖b (angle (θ+t))-b (angle θ)‖+‖b (angle (θ-t))-b (angle θ)‖) := by
  let A (s : ℝ) := ‖b (angle s)-b (angle θ)‖
  let W (x : Torus) := poissonKernel 0 ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (phase x)
  let U (t : ℝ) := radialKernel r t*A (θ+t)
  let V (t : ℝ) := radialKernel r t*A (θ-t)
  change (∫ x : Torus, W x * ‖b x-b (angle θ)‖ ∂σ) = _
  rw [angle_integral (a := θ-Real.pi),
    show θ-Real.pi+2*Real.pi = θ+Real.pi by ring, smul_eq_mul]
  congr 1
  have hrot : (∫ s in θ-Real.pi..θ+Real.pi, W (angle s)*A s) =
      ∫ t in -Real.pi..Real.pi, U t := by
    rw [show θ-Real.pi = -Real.pi+θ by ring,add_comm θ Real.pi,
      ← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro t _
    have hw : W (angle (t+θ)) = radialKernel r t := by
      simpa only [W,add_comm θ t] using poisson_angle hr₀ θ t
    change W (angle (t+θ))*A (t+θ) = U t
    rw [hw]
    simp only [U,add_comm θ t]
  change (∫ s in θ-Real.pi..θ+Real.pi, W (angle s)*A s) = _
  rw [hrot]
  have hUC : LocallyIntegrable U volume := by
    apply locallyIntegrable_iff.mpr
    intro s hs
    exact (hp.integrableOn_isCompact hs).continuousOn_mul
      (radialKernel_contDiff hr₀ hr₁).continuous.continuousOn hs
  have hVC : LocallyIntegrable V volume := by
    apply locallyIntegrable_iff.mpr
    intro s hs
    exact (hn.integrableOn_isCompact hs).continuousOn_mul
      (radialKernel_contDiff hr₀ hr₁).continuous.continuousOn hs
  have hV : (∫ t in (0:ℝ)..Real.pi, V t) = ∫ t in -Real.pi..0, U t := by
    rw [← show (∫ t in (0:ℝ)..Real.pi, U (-t)) = ∫ t in -Real.pi..0, U t by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg U (a := 0) (b := Real.pi)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [U,V,radialKernel_even,sub_eq_add_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (LocallyIntegrable_interval hUC _ (0:ℝ)) (LocallyIntegrable_interval hUC _ _), ← hV, add_comm]
  have ha := intervalIntegral.integral_add
    (LocallyIntegrable_interval hUC 0 Real.pi) (LocallyIntegrable_interval hVC 0 Real.pi)
  rw [← ha]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [U,V,A,mul_add]

theorem weighted_integral_distance (w : Torus → ℝ) (f : Torus → ℂ) (u : ℂ)
    (hw : ∀ x, 0 ≤ w x) (hf : Integrable (fun x => w x • f x) σ)
    (hu : Integrable (fun x => w x • u) σ) :
    dist (∫ x, w x • f x ∂σ) (∫ x, w x • u ∂σ) ≤ ∫ x, w x*‖f x-u‖ ∂σ := by
  rw [dist_eq_norm,← integral_sub hf hu]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ‖w x • f x - w x • u‖ = w x*‖f x-u‖
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw x)]

theorem poisson_phase_continuous {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun x : Torus => poissonKernel 0 z (phase x)) := by
  unfold poissonKernel
  have hc := phase_continuous
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  apply pow_ne_zero
  simp only [sub_zero,norm_ne_zero_iff,sub_ne_zero]
  intro he
  have he' := congrArg norm he
  rw [phase_norm] at he'
  linarith

theorem poisson_constant (u z : ℂ) (hz : ‖z‖ < 1) :
    (∫ x : Torus, poissonKernel 0 z (phase x) • u ∂σ) = u := by
  have he := (analyticOnNhd_diffCont (f := fun _ => u) analyticOnNhd_const).circleAverage_poissonKernel_smul
    (mem_ball_zero_iff.mpr hz)
  rw [← mean_phase_eq_avg] at he
  exact he

theorem poisson_phase_integrable (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun x : Torus => poissonKernel 0 z (phase x) • b x) σ := by
  refine Integrable.bdd_smul ?_ ((1+‖z‖)/(1-‖z‖)) (poisson_phase_continuous hz).aestronglyMeasurable ?_
  · apply Integrable.of_bound (Lp.aestronglyMeasurable b) 1
    exact hb.mono fun _ h => h.le
  · refine Eventually.of_forall fun x => ?_
    have h := poisson_phase_bounds hz le_rfl x
    simpa only [Real.norm_of_nonneg h.1] using h.2

theorem poisson_weighted_distance (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1) (u z : ℂ) (hz : ‖z‖ < 1) :
    dist (poissonExtension b z) u ≤
      ∫ x : Torus, poissonKernel 0 z (phase x)*‖b x-u‖ ∂σ := by
  let W (x : Torus) := poissonKernel 0 z (phase x)
  have hpos (x : Torus) : 0 ≤ W x := (poisson_phase_bounds hz le_rfl x).1
  have hWu : Integrable (fun x : Torus => W x • u) σ :=
    continuous_integrable ((poisson_phase_continuous hz).smul continuous_const)
  change dist (∫ x : Torus, W x • b x ∂σ) u ≤ _
  calc
    _ = dist (∫ x : Torus, W x • b x ∂σ) (∫ x : Torus, W x • u ∂σ) :=
      congrArg (dist (∫ x : Torus, W x • b x ∂σ)) (poisson_constant u z hz).symm
    _ ≤ _ := weighted_integral_distance W (⇑b : Torus → ℂ) u hpos
      (poisson_phase_integrable b hb hz) hWu

theorem symmetric_local_average (A : ℝ → ℝ) (hA : LocallyIntegrable A volume)
    (θ : ℝ) (hp : LocallyIntegrable (fun t : ℝ => A (θ+t)) volume)
    (hn : LocallyIntegrable (fun t : ℝ => A (θ-t)) volume) (d : ℝ) :
    (∫ t in (0:ℝ)..d, A (θ+t)+A (θ-t)) = ∫ s in θ-d..θ+d, A s := by
  have hadd := intervalIntegral.integral_add (LocallyIntegrable_interval hp 0 d)
    (LocallyIntegrable_interval hn 0 d)
  rw [hadd, intervalIntegral.integral_comp_add_left]
  have hneg : (∫ t in (0:ℝ)..d, A (θ-t)) = ∫ s in θ-d..θ, A s := by
    simp only [sub_eq_add_neg,add_comm θ]
    rw [intervalIntegral.integral_comp_neg (fun t => A (t+θ)),intervalIntegral.integral_comp_add_right]
    simp
  rw [hneg, add_zero, add_comm,intervalIntegral.integral_add_adjacent_intervals
    (LocallyIntegrable_interval hA _ _) (LocallyIntegrable_interval hA _ _)]

theorem radial_point_from_average (b : L2) (θ : ℝ) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1)
    (hθ : ‖b (angle θ)‖ = 1)
    (havg : Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in θ-d..θ+d,
      ‖b (angle t)-b (angle θ)‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => poissonExtension b ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)))
      (𝓝[<] 1) (𝓝 (b (angle θ))) := by
  let B (θ : ℝ) := b (angle θ)
  have hB : ∀ᵐ θ : ℝ, ‖B θ‖ = 1 := angle_quasiMeasurePreserving.tendsto_ae hb
  have hBm : AEStronglyMeasurable B volume :=
    (Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving angle_quasiMeasurePreserving
  let A (s : ℝ) := ‖B s-B θ‖
  let G (t : ℝ) := A (θ+t)+A (θ-t)
  have hAm : AEStronglyMeasurable A volume := (hBm.sub aestronglyMeasurable_const).norm
  have hAb : ∀ᵐ s : ℝ, ‖A s‖ ≤ 2 := hB.mono fun s hs => by
    have h := norm_sub_le (B s) (B θ)
    change ‖B θ‖ = 1 at hθ
    simpa only [A,norm_norm,hs,hθ,one_add_one_eq_two] using h
  have hAi := locallyIntegrable_of_ae_bound hAm hAb
  have hp : Measure.QuasiMeasurePreserving (fun t : ℝ => θ+t) volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) θ).quasiMeasurePreserving
  have hn : Measure.QuasiMeasurePreserving (fun t : ℝ => θ-t) volume volume := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      hp.comp (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hAp : LocallyIntegrable (fun t => A (θ+t)) volume :=
    locallyIntegrable_of_ae_bound (hAm.comp_quasiMeasurePreserving hp) (hp.tendsto_ae hAb)
  have hAn : LocallyIntegrable (fun t => A (θ-t)) volume :=
    locallyIntegrable_of_ae_bound (hAm.comp_quasiMeasurePreserving hn) (hn.tendsto_ae hAb)
  have hGi : LocallyIntegrable G volume := hAp.add hAn
  have hGn (t : ℝ) : 0 ≤ G t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGb : ∀ᵐ t : ℝ, G t ≤ 4 := by
    filter_upwards [hp.tendsto_ae hAb, hn.tendsto_ae hAb] with t hp hn
    have hp' : A (θ+t) ≤ 2 := (le_abs_self _).trans hp
    have hn' : A (θ-t) ≤ 2 := (le_abs_self _).trans hn
    dsimp only [G]
    linarith
  have hGavg : Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in (0:ℝ)..d, G t) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun d : ℝ => (2*d)⁻¹ * ∫ t in (0:ℝ)..d, A (θ+t)+A (θ-t)) _ _
    simp_rw [symmetric_local_average A hAi θ hAp hAn]
    exact havg
  have hrad := (radial_weighted_vanish hGi hGn hGb hGavg).const_mul ((2*Real.pi)⁻¹)
  rw [mul_zero] at hrad
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrad
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin (s := Iio (1:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr₁ hr₀
  let z := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
  have hzN : ‖z‖ = r := by
    simp [z,Complex.norm_real,Real.norm_of_nonneg hr₀.le,Complex.norm_exp,Complex.mul_re]
  have hz : ‖z‖ < 1 := hzN.trans_lt hr₁
  exact (poisson_weighted_distance b hb (b (angle θ)) z hz).trans_eq
    (poisson_angular_error b θ r hr₀.le hr₁ hAp hAn)

theorem radial_limit_ae (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1) :
    ∀ᵐ θ : ℝ, ‖b (angle θ)‖ = 1 ∧
      Tendsto (fun r : ℝ => poissonExtension b ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)))
        (𝓝[<] 1) (𝓝 (b (angle θ))) := by
  let B (θ : ℝ) := b (angle θ)
  have hB : ∀ᵐ θ : ℝ, ‖B θ‖ = 1 := angle_quasiMeasurePreserving.tendsto_ae hb
  have hBm : AEStronglyMeasurable B volume :=
    (Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving angle_quasiMeasurePreserving
  have hBi := locallyIntegrable_of_ae_bound hBm (hB.mono fun _ hx => hx.le)
  filter_upwards [hB,radial_norm_average hBi] with θ hθ hθ'
  exact ⟨hθ,radial_point_from_average b θ hb hθ hθ'⟩


theorem extension_inner (f : ℕ → SmoothInner) (b : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x))) :
    OMA.S_mo_364960.IsInner (poissonExtension b) ∧ poissonExtension b 0 = 0 := by
  have hlim := poisson_boundary_limit f b hb
  have hd : DifferentiableOn ℂ (poissonExtension b) (Metric.ball 0 1) :=
    hlim.differentiableOn (Eventually.of_forall fun j =>
      (f j).analytic.differentiableOn.mono Metric.ball_subset_closedBall) Metric.isOpen_ball
  have hzero : poissonExtension b 0 = 0 := by
    have ht := hlim.tendsto_at (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))
    simp only [SmoothInner.center] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have hbnd : MapsTo (poissonExtension b) (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    have ht := (hlim.tendsto_at hz).norm
    apply mem_closedBall_zero_iff.mpr
    exact le_of_tendsto ht (Eventually.of_forall fun j =>
      disk_bound (f j).analytic (fun z hz => ((f j).boundary z hz).le) z
        (Metric.ball_subset_closedBall hz))
  refine ⟨⟨hd, ?_, ?_⟩, hzero⟩
  · intro z hz
    have h := mem_ball_zero_iff.mp hz
    exact mem_ball_zero_iff.mpr ((Complex.norm_le_norm_of_mapsTo_ball hd hbnd hzero h).trans_lt h)
  · filter_upwards [radial_limit_ae b (hb.mono fun _ h => h.1)] with θ hθ
    exact ⟨b (angle θ), hθ.1, hθ.2⟩

theorem extension_moment (f g : ℕ → SmoothInner) (b c : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1 ∧ Tendsto (fun j => (f j).on x) atTop (𝓝 (b x)))
    (hc : ∀ᵐ x ∂σ, ‖c x‖ = 1 ∧ Tendsto (fun j => (g j).on x) atTop (𝓝 (c x)))
    (m n : ℕ)
    (hm : Tendsto (fun j => complexMoment (f j).f (g j).f m n) atTop (𝓝 0)) :
    (∫ x : Torus, b x^m * conj (c x^n) ∂σ) = 0 := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := σ)
    (F := fun j x => (f j).on x^m * conj ((g j).on x^n)) (f := fun x => b x^m*conj (c x^n))
    (fun _ => 1)
    (Eventually.of_forall fun j => ((f j).on^m*pc ((g j).on^n)).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun x => by
      simp only [norm_mul,Complex.norm_conj,norm_pow,SmoothInner.on_norm,one_pow,mul_one,le_refl])
    (integrable_const _)
    (by
      filter_upwards [hb,hc] with x hbx hcx
      exact (hbx.2.pow m).mul (Complex.continuous_conj.continuousAt.tendsto.comp (hcx.2.pow n)))
  exact tendsto_nhds_unique h hm

theorem extension_orthogonal (b c : L2)
    (hb : ∀ᵐ x ∂σ, ‖b x‖ = 1) (hc : ∀ᵐ x ∂σ, ‖c x‖ = 1)
    (hφ : OMA.S_mo_364960.IsInner (poissonExtension b))
    (hψ : OMA.S_mo_364960.IsInner (poissonExtension c))
    (m n : ℕ) (hM : (∫ x : Torus, b x^m*conj (c x^n) ∂σ) = 0) :
    OMA.S_mo_364960.HardyOrthogonal (fun z => poissonExtension b z^m)
      (fun z => poissonExtension c z^n) := by
  let e (r θ : ℝ) : ℂ := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
  let F (r θ : ℝ) := poissonExtension b (e r θ)^m * conj (poissonExtension c (e r θ)^n)
  let G (θ : ℝ) := b (angle θ)^m*conj (c (angle θ)^n)
  have hG : (∫ θ in (0:ℝ)..2*Real.pi, G θ) = 0 := by
    rw [angle_integral (a := 0),zero_add] at hM
    exact (smul_eq_zero.mp hM).resolve_left (by positivity)
  have he (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (θ : ℝ) : e r θ ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff]
    simpa [e,Complex.norm_real,Real.norm_of_nonneg hr₀.le,Complex.norm_exp,Complex.mul_re] using hr₁
  have hev : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Iio (1:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with r h₁ h₀
    exact ⟨h₀,h₁⟩
  have hφa := (radial_limit_ae b hb)
  have hψa := (radial_limit_ae c hc)
  have hrad : ∀ᵐ θ : ℝ, Tendsto (fun r => F r θ) (𝓝[<] 1) (𝓝 (G θ)) := by
    filter_upwards [hφa,hψa] with θ hf hg
    exact (hf.2.pow m).mul (Complex.continuous_conj.continuousAt.tendsto.comp (hg.2.pow n))
  have hπ : (0:ℝ) ≤ 2*Real.pi := by positivity
  have hM' := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0:ℝ) (2*Real.pi))) (F := F) (f := G) (fun _ => 1)
    (hev.mono fun r hr => by
      have hcon : Continuous (e r) := by unfold e; fun_prop
      have hcon₁ := hφ.1.continuousOn.comp_continuous hcon (he r hr.1 hr.2)
      have hcon₂ := hψ.1.continuousOn.comp_continuous hcon (he r hr.1 hr.2)
      exact (((hcon₁.pow m).mul (Complex.continuous_conj.comp (hcon₂.pow n))).aestronglyMeasurable).restrict)
    (hev.mono fun r hr => Eventually.of_forall fun θ => by
      have h₁ := mem_ball_zero_iff.mp (hφ.2.1 (he r hr.1 hr.2 θ))
      have h₂ := mem_ball_zero_iff.mp (hψ.2.1 (he r hr.1 hr.2 θ))
      simp only [F,norm_mul,Complex.norm_conj,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h₁.le) (by positivity)
        (pow_le_one₀ (norm_nonneg _) h₂.le))
    (integrable_const _) (ae_restrict_of_ae hrad)
  change Tendsto (fun r => ∫ θ in (0:ℝ)..2*Real.pi, F r θ) (𝓝[<] 1) (𝓝 0)
  rw [← hG]
  simpa only [intervalIntegral.integral_of_le hπ] using hM'

end OMA.X_mo_364960

namespace Hist06.Hardy
open MeasureTheory Complex Real Set Filter OMA.X_mo_364960
open scoped Topology

private theorem phase_sub' (x y : Torus) : phase (x-y) = phase x * phase (-y) := by
  simp only [sub_eq_add_neg,phase,AddCircle.toCircle_add,Circle.coe_mul]

private theorem rotated_poisson_kernel (r : ℝ) (x y : Torus) :
    poissonKernel 0 ((r:ℂ)*phase x) (phase (x-y)) =
      poissonKernel 0 (r:ℂ) (phase (-y)) := by
  have hnorm : ‖phase (x-y) - (r:ℂ)*phase x‖ = ‖phase (-y)-(r:ℂ)‖ := by
    rw [phase_sub',show phase x*phase (-y)-(r:ℂ)*phase x =
      phase x*(phase (-y)-(r:ℂ)) by ring,norm_mul,phase_norm,one_mul]
  simp only [poissonKernel,sub_zero,phase_norm,norm_mul,mul_one,hnorm]

private theorem poisson_negative_phase_mass (r : ℝ) (hr : ‖(r:ℂ)‖ < 1) :
    (∫ x : Torus, poissonKernel 0 (r:ℂ) (phase (-x)) ∂σ)=1 := by
  have h := poisson_constant 1 (r:ℂ) hr
  have hu : (∫ x : Torus, poissonKernel 0 (r:ℂ) (phase x) ∂σ)=1 := by
    have hI : Integrable (fun x : Torus => poissonKernel 0 (r:ℂ) (phase x)) σ :=
      (poisson_phase_continuous hr).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one] at he
    have he' : (∫ x : Torus, (poissonKernel 0 (r:ℂ) (phase x):ℂ) ∂σ).re=1 := he
    rw [integral_complex_ofReal] at he'
    simpa using he'
  have e := (Measure.measurePreserving_neg σ).integral_comp (MeasurableEquiv.neg Torus).measurableEmbedding
    (fun x : Torus => poissonKernel 0 (r:ℂ) (phase x))
  simpa [Function.comp_def,hu] using e

/-- The Poisson formula, paired with the normalized-kernel contraction,
bounds the Hardy integral of an analytic function on each smaller circle
by its boundary integral. -/
theorem analytic_poisson_power_contraction {f : ℂ → ℂ} {p r : ℝ} (hp : 1 ≤ p)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) :
    (∫ x : Torus, ‖f ((r:ℂ)*phase x)‖^p ∂σ) ≤ ∫ x : Torus, ‖f (phase x)‖^p ∂σ := by
  have hr : ‖(r:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_of_nonneg hr0] using hr1
  have he (x : Torus) : ‖(r:ℂ)*phase x‖ < 1 := by simpa [norm_mul] using hr
  have e₁ (x : Torus) : phase x∈Metric.closedBall (0:ℂ) 1 :=
    Metric.sphere_subset_closedBall (phase_sphere x)
  have e₂ (x : Torus) : (r:ℂ)*phase x∈Metric.closedBall (0:ℂ) 1 :=
    Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (he x))
  have hf₀ := hf.continuousOn
  have hf₁ : Continuous (fun x => f (phase x)) :=
    hf₀.comp_continuous phase_continuous e₁
  have hf₂ : Continuous (fun x => f ((r:ℂ)*phase x)) :=
    hf₀.comp_continuous (continuous_const.mul phase_continuous) e₂
  let K (y : Torus) := poissonKernel 0 (r:ℂ) (phase (-y))
  have hK : Continuous K := (poisson_phase_continuous hr).comp continuous_neg
  have hK0 (y : Torus) : 0 ≤ K y := (poisson_phase_bounds hr le_rfl (-y)).1
  have hmass : (∫ y, K y ∂σ)=1 := poisson_negative_phase_mass r hr
  refine circle_kernel_contraction hp K hK hK0 hmass _ _ hf₁ hf₂ ?_
  intro x
  have hp := (analyticOnNhd_diffCont hf).circleAverage_poissonKernel_smul
    (mem_ball_zero_iff.mpr (he x))
  rw [←mean_phase_eq_avg] at hp
  rw [←hp]
  let S := MeasurableEquiv.subLeft x
  have hS : MeasurePreserving S σ σ := by
    change MeasurePreserving (fun y : Torus => x-y) σ σ
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left σ x).comp (Measure.measurePreserving_neg σ)
  change (∫ y : Torus, poissonKernel 0 ((r:ℂ)*phase x) (phase y) • f (phase y) ∂σ) = _
  rw [←hS.integral_comp S.measurableEmbedding
    (fun y : Torus => poissonKernel 0 ((r:ℂ)*phase x) (phase y) • f (phase y))]
  apply integral_congr_ae
  filter_upwards [] with y
  change poissonKernel 0 ((r:ℂ)*phase x) (phase (x-y)) • f (phase (x-y)) = _
  rw [rotated_poisson_kernel]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Set Complex OMA.X_mo_364960
open scoped Topology

noncomputable def radialOnCircle (f : ℂ → ℂ) (r : ℝ) (x : Torus) : ℂ :=
  f ((r:ℂ)*phase x)

private theorem analytic_dilation {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    AnalyticOnNhd ℂ (fun z => f ((r:ℂ)*z)) (Metric.closedBall 0 1) := by
  intro z hz
  have hzn := mem_closedBall_zero_iff.mp hz
  have hb : (r:ℂ)*z ∈ Metric.ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 hzn).trans_lt h1
  exact (hf.analyticAt (Metric.isOpen_ball.mem_nhds hb)).comp (analyticAt_const.mul analyticAt_id)

private theorem continuous_radial {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Continuous (radialOnCircle f r) :=
  (analytic_dilation hf h0 h1).continuousOn.comp_continuous phase_continuous
    (fun x => Metric.sphere_subset_closedBall (phase_sphere x))

/-- The Poisson contraction and compact-region convergence force a
bounded analytic radial family to approach a boundary value in Lp. -/
theorem cauchy_radialOnCircle {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {p M : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hM : 0 ≤ M) (r : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1))
    (hMbound : ∀ n, (∫ x : Torus, ‖radialOnCircle f (r n) x‖^p ∂σ) ≤ M)
    (hMapprox : ∀ η>0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      M-η < ∫ x : Torus, ‖radialOnCircle f ρ x‖^p ∂σ) :
    ∃ g : Lp ℂ (ENNReal.ofReal p) σ, ∃ hm : ∀ n, MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 g) := by
  have hm (n : ℕ) : MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ :=
    (continuous_radial hf (h0 n) (h1 n)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpow : Continuous (fun x : ℝ => x^p) := Real.continuous_rpow_const (by linarith : 0 ≤ p)
  have hmid : ∀ η>0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      M-η ≤ ∫ x : Torus, ‖(1/2:ℝ) •
        (radialOnCircle f (r m) x+radialOnCircle f (r n) x)‖^p ∂σ := by
    intro η hη
    obtain ⟨ρ,hρ0,hρ1,hρM⟩ := hMapprox (η/2) (by positivity)
    by_contra! hbad
    choose m n hmle hnle hnM using hbad
    let g (i : ℕ) (z : ℂ) := (1/2:ℂ) * (f ((r (m i):ℂ)*z)+f ((r (n i):ℂ)*z))
    have hag (i : ℕ) : AnalyticOnNhd ℂ (g i) (Metric.closedBall 0 1) :=
      analyticOnNhd_const.mul ((analytic_dilation hf (h0 _) (h1 _)).add
        (analytic_dilation hf (h0 _) (h1 _)))
    have hGI (i : ℕ) : (∫ x : Torus, ‖g i ((ρ:ℂ)*phase x)‖^p ∂σ) ≤ M-η := by
      have h := analytic_poisson_power_contraction hp.le hρ0 hρ1 (hag i)
      exact h.trans (by simpa only [g,radialOnCircle,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using (hnM i).le)
    let disk := Metric.closedBall (0:ℂ) ρ
    have hd : disk ⊆ Metric.ball 0 1 := by
      intro z hz
      exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hρ1)
    obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) ρ).image_of_continuousOn
      (hf.continuousOn.mono hd)).isBounded.exists_norm_le
    let F (i : ℕ) (x : Torus) := ‖g i ((ρ:ℂ)*phase x)‖^p
    have hbound (i : ℕ) (x : Torus) : ‖F i x‖ ≤ (max C 0)^p := by
      have haux (j : ℕ) : ‖f ((r j:ℂ)*((ρ:ℂ)*phase x))‖ ≤ C := by
        apply hC
        refine ⟨_,?_ ,rfl⟩
        apply mem_closedBall_zero_iff.mpr
        rw [norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg (h0 j),Real.norm_of_nonneg hρ0,mul_comm]
        exact mul_le_of_le_one_right hρ0 (h1 j).le
      have hnorm : ‖g i ((ρ:ℂ)*phase x)‖ ≤ max C 0 := by
        unfold g
        rw [norm_mul]
        have hc : ‖(1/2:ℂ)‖=(1/2:ℝ) := by norm_num
        rw [hc]
        nlinarith only [norm_add_le (f ((r (m i):ℂ)*((ρ:ℂ)*phase x)))
          (f ((r (n i):ℂ)*((ρ:ℂ)*phase x))),haux (m i),haux (n i),le_max_left C 0]
      change |‖g i ((ρ:ℂ)*phase x)‖^p| ≤ (max C 0)^p
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
    have hfm (i : ℕ) : AEStronglyMeasurable (F i) σ := by
      have hs : Continuous (fun x : Torus => g i ((ρ:ℂ)*phase x)) :=
        (hag i).continuousOn.comp_continuous (continuous_const.mul phase_continuous) (fun x => by
          apply mem_closedBall_zero_iff.mpr
          simpa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ0] using hρ1.le)
      exact (hpow.comp hs.norm).aestronglyMeasurable
    have hconv (x : Torus) : Tendsto (fun i => F i x) atTop
        (𝓝 (‖radialOnCircle f ρ x‖^p)) := by
      let z := (ρ:ℂ)*phase x
      have hz : z∈Metric.ball 0 1 := by
        apply mem_ball_zero_iff.mpr
        simpa [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ0] using hρ1
      have hfz : ContinuousAt f z := hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have vv (k : ℕ → ℕ) (hk : ∀ i, i ≤ k i) :
          Tendsto (fun i => f ((r (k i):ℂ)*z)) atTop (𝓝 (f z)) := by
        have hk' : Tendsto k atTop atTop := tendsto_atTop.mpr (fun N =>
          eventually_atTop.mpr ⟨N,fun i hi => hi.trans (hk i)⟩)
        have hh : Tendsto (fun i => (r (k i):ℂ)) atTop (𝓝 (1:ℂ)) := by
          simpa only [Complex.ofReal_one,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hr.comp hk')
        exact hfz.tendsto.comp (by simpa only [one_mul] using (hh.mul tendsto_const_nhds))
      have hG : Tendsto (fun i => g i z) atTop (𝓝 (f z)) := by
        have h : Tendsto (fun _ : ℕ => (1/2:ℂ)) atTop (𝓝 (1/2:ℂ)) := tendsto_const_nhds
        have h' := h.mul ((vv m hmle).add (vv n hnle))
        rw [show (1/2:ℂ)*(f z+f z)=f z by ring] at h'
        exact h'
      exact hpow.continuousAt.tendsto.comp hG.norm
    have hlim := tendsto_integral_filter_of_dominated_convergence (μ:=σ) (F:=F)
      (f:=fun x => ‖radialOnCircle f ρ x‖^p) (fun _ => (max C 0)^p)
      (Eventually.of_forall hfm) (Eventually.of_forall fun i => Eventually.of_forall (hbound i))
      (integrable_const _) (Eventually.of_forall hconv)
    have hle := le_of_tendsto hlim (Eventually.of_forall hGI)
    linarith
  have hcy := cauchy_of_midpoint_integrals hp hM (fun n => radialOnCircle f (r n)) hm hMbound hmid
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hcy
  exact ⟨g,hm,hg⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

noncomputable def radialPower (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ x : Torus, ‖radialOnCircle f r x‖ ^ p ∂σ

/-- This is the exact registered angle integral expressed using the
normalized Haar measure. -/
theorem radialPower_angle (p r : ℝ) (f : ℂ → ℂ) :
    radialPower p f r =
      (2*Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2*Real.pi, ‖f (circleMap 0 r θ)‖ ^ p := by
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [radialPower, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [inv_one, one_smul, zero_add]
  have h (x : ℝ) : (r:ℂ)*phase (x : Torus) = circleMap 0 r ((2*Real.pi)*x) := by
    simp [phase, AddCircle.toCircle, circleMap]
  simp only [radialOnCircle]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => ‖f (circleMap 0 r θ)‖^p) hπ.ne']
  simp [smul_eq_mul]

theorem radialPower_nonneg (p r : ℝ) (f : ℂ → ℂ) : 0 ≤ radialPower p f r :=
  integral_nonneg (fun _ => by positivity)

/-- Angular integrals of the real norm power increase with the radius. -/
theorem radialPower_mono {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    MonotoneOn (radialPower p f) (Ico 0 1) := by
  intro r hr s hs hrs
  rcases eq_or_lt_of_le hrs with he | hlt
  · rw [he]
  have hsp : 0 < s := hr.1.trans_lt hlt
  have hfac : 0 ≤ r/s := div_nonneg hr.1 hsp.le
  have hfac1 : r/s < 1 := (div_lt_one hsp).2 hlt
  let F (z : ℂ) := f ((s:ℂ)*z)
  have hFa : AnalyticOnNhd ℂ F (Metric.closedBall 0 1) := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hm : (s:ℂ)*z ∈ Metric.ball (0:ℂ) 1 := by
      apply mem_ball_zero_iff.mpr
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hsp.le]
      exact (mul_le_of_le_one_right hsp.le hn).trans_lt hs.2
    exact (hf.analyticAt (Metric.isOpen_ball.mem_nhds hm)).comp (analyticAt_const.mul analyticAt_id)
  have h := analytic_poisson_power_contraction hp hfac hfac1 hFa
  have hmul : (s:ℂ) * ((r:ℂ)/(s:ℂ))=(r:ℂ) := by field_simp [Complex.ofReal_ne_zero.mpr hsp.ne']
  simpa only [radialPower,radialOnCircle,F,Complex.ofReal_div,←mul_assoc,hmul] using h


/-- Boundedness of the registered norm gives a sharp finite supremum
for the (unrooted) real Hardy integrals. -/
theorem radialPower_sup_bound {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} {a : ENNReal}
    (ha : a = ⨆ r ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower p f r)^(1/p)))
    (hfin : a < ⊤) :
    (∀ r∈Ico (0:ℝ) 1, radialPower p f r ≤ a.toReal^p) ∧
    ∀ η>0, ∃ r∈Ico (0:ℝ) 1, a.toReal ^ p - η < radialPower p f r := by
  have hp' : 0 < 1/p := one_div_pos.mpr hp
  constructor
  · intro r hr
    have h : ENNReal.ofReal ((radialPower p f r)^(1/p)) ≤ a := by
      rw [ha]
      exact le_iSup_of_le r (le_iSup (fun _ : r∈Ico (0:ℝ) 1 => ENNReal.ofReal ((radialPower p f r)^(1/p))) hr)
    rw [← ENNReal.ofReal_toReal hfin.ne,ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (radialPower_nonneg p r f) _) h hp.le
    rwa [←Real.rpow_mul (radialPower_nonneg p r f),one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one] at hh
  · intro η hη
    by_contra! h
    have hm : 0 ≤ a.toReal^p-η := (radialPower_nonneg p 0 f).trans (h 0 ⟨le_rfl,zero_lt_one⟩)
    have hupper : a ≤ ENNReal.ofReal ((a.toReal^p-η)^(1/p)) := by
      refine ha.trans_le (iSup_le fun r => iSup_le fun hr => ENNReal.ofReal_le_ofReal ?_)
      exact Real.rpow_le_rpow (radialPower_nonneg p r f) (h r hr) hp'.le
    have hup := (ENNReal.le_ofReal_iff_toReal_le hfin.ne (Real.rpow_nonneg hm _)).mp hupper
    have hh := Real.rpow_lt_rpow hm (sub_lt_self _ hη) hp'
    rw [←Real.rpow_mul ENNReal.toReal_nonneg,one_div,mul_inv_cancel₀ hp.ne',Real.rpow_one] at hh
    exact (not_lt_of_ge hup) (by simpa only [one_div] using hh)

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- The rooted power integral equals the norm of the exact \(L^p\)
element given by the measured function. -/
theorem norm_toLp_power {p : ℝ} (hp : 0 < p) (f : Torus → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) σ) :
    ‖hf.toLp f‖ ^ p = ∫ x : Torus, ‖f x‖^p ∂σ := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hi := hf.integrable_norm_rpow hp' ENNReal.ofReal_ne_top
  have hx := ENNReal.toReal_ofReal hp.le
  have hlin :
      (∫⁻ x : Torus, ‖f x‖ₑ ^ p ∂σ).toReal = ∫ x : Torus, ‖f x‖^p ∂σ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => by positivity))]
    · congr 1
      exact lintegral_congr fun x => by rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm]
    · simpa [hx] using hi.aestronglyMeasurable
  rw [Lp.norm_def,eLpNorm_congr_ae (MemLp.coeFn_toLp hf),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top,
    hx,ENNReal.toReal_rpow,←ENNReal.rpow_mul,one_div,
    inv_mul_cancel₀ hp.ne',ENNReal.rpow_one]
  exact hlin

theorem radial_boundary_exact_norm {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) [Fact (1 ≤ ENNReal.ofReal p)]
    {a : ENNReal} (ha : a = ⨆ r ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower p f r)^(1/p)))
    (hfin : a < ⊤) (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) :
    ∃ g : Lp ℂ (ENNReal.ofReal p) σ, ∃ hm : ∀ n, MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 g) ∧
      a=ENNReal.ofReal ‖g‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hupper,happrox⟩ := radialPower_sup_bound hp0 ha hfin
  obtain ⟨g,hm,hg⟩ := cauchy_radialOnCircle hf hp (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    r h0 h1 hr (fun n => hupper (r n) ⟨h0 n,h1 n⟩)
    (fun η hη => by
      obtain ⟨ρ,hρ,hval⟩ := happrox η hη
      exact ⟨ρ,hρ.1,hρ.2,hval⟩)
  refine ⟨g,hm,hg,?_⟩
  have hpnorm : Tendsto (fun n => radialPower p f (r n)) atTop (𝓝 (‖g‖^p)) := by
    have hfun (n : ℕ) : ‖(hm n).toLp (radialOnCircle f (r n))‖ ^ p = radialPower p f (r n) :=
      norm_toLp_power hp0 _ (hm n)
    simpa only [Function.comp_def,hfun] using (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hg.norm
  have hle : ‖g‖^p ≤ a.toReal^p :=
    le_of_tendsto hpnorm (Eventually.of_forall fun n => hupper (r n) ⟨h0 n,h1 n⟩)
  have hge : a.toReal^p ≤ ‖g‖^p := by
    by_contra! h
    obtain ⟨ρ,hρ,hval⟩ := happrox (a.toReal^p-‖g‖^p) (sub_pos.mpr h)
    have hev := (tendsto_order.mp hr).1 ρ hρ.2
    have habove : ∀ᶠ n in atTop, radialPower p f ρ ≤ radialPower p f (r n) :=
      hev.mono fun n hn => radialPower_mono hp.le hf hρ ⟨h0 n,h1 n⟩ hn.le
    linarith [ge_of_tendsto hpnorm habove]
  have hn : a.toReal = ‖g‖ := by
    apply le_antisymm
    · exact (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (norm_nonneg _) hp0).mp hge
    · exact (Real.rpow_le_rpow_iff (norm_nonneg _) ENNReal.toReal_nonneg hp0).mp hle
  rw [←ENNReal.ofReal_toReal hfin.ne, hn]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Existence of a radial boundary suffices for exact equality of the Hardy
norm at every exponent at least one, including the non-uniformly convex
endpoint. The stronger p>1 hypothesis is used for existence elsewhere. -/
theorem hardy_norm_of_boundary {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1))
    {b : Lp ℂ (ENNReal.ofReal p) σ} (hm : ∀ n, MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ)
    (ht : Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 b)) :
    (⨆ s ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower p f s)^(1/p)))=ENNReal.ofReal ‖b‖ := by
  let a : ENNReal := ⨆ s ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower p f s)^(1/p))
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < 1/p := one_div_pos.mpr hp0
  have hpnorm (n : ℕ) : ‖(hm n).toLp (radialOnCircle f (r n))‖^p =
      radialPower p f (r n) := norm_toLp_power hp0 _ (hm n)
  have hlim : Tendsto (fun n => radialPower p f (r n)) atTop (𝓝 (‖b‖^p)) :=
    by simpa only [Function.comp_def,hpnorm] using
      (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp ht.norm
  have hbound (s : ℝ) (hs : s∈Ico (0:ℝ) 1) : radialPower p f s ≤ ‖b‖^p := by
    apply ge_of_tendsto hlim
    exact ((tendsto_order.mp hr).1 s hs.2).mono fun n hn =>
      radialPower_mono hp hf hs ⟨h0 n,h1 n⟩ hn.le
  have upper : a ≤ ENNReal.ofReal ‖b‖ := by
    refine iSup_le (fun s => iSup_le (fun hs => ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ (‖b‖^p)^(1/p) :=
        Real.rpow_le_rpow (radialPower_nonneg _ _ _) (hbound s hs) hp1.le
      _ = ‖b‖ := by rw [←Real.rpow_mul (norm_nonneg _),one_div,mul_inv_cancel₀ hp0.ne',Real.rpow_one]
  have hfin := lt_of_le_of_lt upper ENNReal.ofReal_lt_top
  change a=ENNReal.ofReal ‖b‖
  refine le_antisymm upper ?_
  rw [←ENNReal.ofReal_toReal hfin.ne]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_tendsto ht.norm (Eventually.of_forall fun n => ?_)
  have e : ENNReal.ofReal ((radialPower p f (r n))^(1/p)) ≤ a :=
    le_iSup_of_le (r n) (le_iSup (fun _ : r n∈Ico 0 1 => _) ⟨h0 n,h1 n⟩)
  rw [←hpnorm,←Real.rpow_mul (norm_nonneg _),one_div,mul_inv_cancel₀ hp0.ne',Real.rpow_one] at e
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp e

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

noncomputable def circleLpInclusion {u v : ENNReal} (huv : u ≤ v) :
    Lp ℂ v σ →+ Lp ℂ u σ := AddSubgroup.inclusion (Lp.antitone huv)

theorem circleLpInclusion_continuous {u v : ENNReal} [Fact (1 ≤ u)] [Fact (1 ≤ v)]
    (huv : u ≤ v) : Continuous (circleLpInclusion huv) := by
  refine AddMonoidHomClass.continuous_of_bound _ (1:ℝ) (fun b => ?_)
  rw [one_mul,Lp.norm_def,Lp.norm_def]
  change (eLpNorm (⇑b) u σ).toReal ≤ (eLpNorm (⇑b) v σ).toReal
  exact ENNReal.toReal_mono (Lp.memLp b).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le huv (Lp.aestronglyMeasurable b))

theorem circleLpInclusion_toLp {u v : ENNReal} (huv : u ≤ v)
    {F : Torus → ℂ} (hm : MemLp F v σ) :
    circleLpInclusion huv (hm.toLp F)=(hm.mono_exponent huv).toLp F := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp hm).trans (MemLp.coeFn_toLp (hm.mono_exponent huv)).symm

theorem hardy_lower_exponent_boundary {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1))
    {b : Lp ℂ (ENNReal.ofReal p) σ} (hm : ∀ n, MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ)
    (ht : Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 b)) :
    (⨆ s ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower q f s)^(1/q)))=
      ENNReal.ofReal ‖circleLpInclusion (ENNReal.ofReal_le_ofReal hqp) b‖ := by
  let e := ENNReal.ofReal_le_ofReal hqp
  have h := (circleLpInclusion_continuous e).continuousAt.tendsto.comp ht
  apply hardy_norm_of_boundary hq hf r h0 h1 hr (fun n => (hm n).mono_exponent e)
  simpa only [Function.comp_def,circleLpInclusion_toLp] using h

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Complex Real

/-- Once the Poisson calculation gives the characteristic function, the
power of the Hardy norm in its exponent is precisely real rescaling in law. -/
theorem stable_charFun_rescale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p c A : ℝ} (hA : 0 ≤ A)
    (hμ : ∀ z : E, charFun μ z = Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ)*(A^p:ℝ)))
    (hν : ∀ z : E, charFun ν z = Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ))) :
    μ = ν.map ((A:ℝ) • ·) := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_map_smul,hν,hμ,norm_smul,Real.norm_of_nonneg hA,
    Real.mul_rpow hA (norm_nonneg _)]
  push_cast
  congr 1
  ring

/-- Moment scaling works on nonnegative extended-real integrals and so also
records finiteness when the reference moment is finite. -/
theorem rescaled_lintegral_norm_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
    {A q : ℝ} (hA : 0 ≤ A) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^q) ∂ν.map ((A:ℝ) • ·)) =
      ENNReal.ofReal (A^q) * ∫⁻ z, ENNReal.ofReal (‖z‖^q) ∂ν := by
  have hm : Measurable (fun z : E => ENNReal.ofReal (‖z‖^q)) := by fun_prop
  have hs : Measurable (fun z : E => A • z) := by fun_prop
  rw [lintegral_map hm hs, ← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro z
  rw [norm_smul,Real.norm_of_nonneg hA,Real.mul_rpow hA (norm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Complex Real Filter OMA.X_mo_364960

private theorem norm_lintegral_eq_Lp_power {q : ℝ} (hq : 0 < q)
    (b : Lp ℂ (ENNReal.ofReal q) σ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^q) ∂σ.map (⇑b))=ENNReal.ofReal (‖b‖^q) := by
  have hM : Measurable (fun z : ℂ => ENNReal.ofReal (‖z‖^q)) :=
    (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hq.le).comp continuous_norm)).measurable
  rw [lintegral_map hM (Lp.stronglyMeasurable b).measurable]
  have hb := Lp.memLp b
  have hi : Integrable (fun x : Torus => ‖b x‖^q) σ := by
    simpa only [ENNReal.toReal_ofReal hq.le] using
      hb.integrable_norm_rpow (by simp [hq]) ENNReal.ofReal_ne_top
  rw [←ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [←norm_toLp_power hq _ hb,Lp.toLp_coeFn]

theorem stable_boundary_norm_rescale {p q c A : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A)
    [Fact (1 ≤ ENNReal.ofReal q)] (b b₁ : Lp ℂ (ENNReal.ofReal q) σ)
    (hb : ∀ z : ℂ, charFun (σ.map (⇑b)) z = Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ)*(A^p:ℝ)))
    (hb₁ : ∀ z : ℂ, charFun (σ.map (⇑b₁)) z = Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ))) :
    ‖b‖=A*‖b₁‖ := by
  have hq0 := zero_lt_one.trans_le hq
  have h := stable_charFun_rescale hA hb hb₁
  have e := norm_lintegral_eq_Lp_power hq0 b
  rw [h,rescaled_lintegral_norm_power hA,norm_lintegral_eq_Lp_power hq0 b₁,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hA _),←Real.mul_rpow hA (norm_nonneg _)] at e
  have hp := (ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (mul_nonneg hA (norm_nonneg _)) _)).mp e.symm
  exact (Real.rpow_left_injOn hq0.ne' (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))) hp

theorem stable_boundary_norm_positive {p q c : ℝ} (hc : 0 < c)
    [Fact (1 ≤ ENNReal.ofReal q)] (b₁ : Lp ℂ (ENNReal.ofReal q) σ)
    (hb₁ : ∀ z : ℂ, charFun (σ.map (⇑b₁)) z = Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ))) :
    0<‖b₁‖ := by
  by_contra! hl
  have hb : b₁=0 := norm_eq_zero.mp (le_antisymm hl (norm_nonneg _))
  have hmap : σ.map (⇑b₁) = Measure.dirac (0:ℂ) := by
    rw [hb,Measure.map_congr (Lp.coeFn_zero ℂ (ENNReal.ofReal q) σ)]
    change σ.map (fun _ : Torus => (0:ℂ))=Measure.dirac 0
    rw [Measure.map_const,measure_univ,one_smul]
  have e := hb₁ 1
  rw [hmap] at e
  have e' : (1:ℂ)=Complex.exp (-(c:ℂ)) := by simpa only [charFun_dirac,inner_zero_left,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,norm_one,Real.one_rpow,Complex.ofReal_one,mul_one] using e
  have h := congrArg Complex.re e'
  rw [←Complex.ofReal_neg,←Complex.ofReal_exp,Complex.ofReal_re,Complex.one_re] at h
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Poisson evaluation for any integrable datum, set equal to zero outside the
open unit disk for the ambient-function conventions of the actual statement. -/
noncomputable def diskPoisson (g : Torus → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then ∫ x : Torus, poissonKernel 0 z (phase x) • g x ∂σ else 0

private theorem poisson_smul_integrable {g : Torus → ℂ} (hg : Integrable g σ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun x => poissonKernel 0 z (phase x) • g x) σ := by
  change Integrable ((fun x : Torus => poissonKernel 0 z (phase x)) • g) σ
  refine hg.bdd_smul ((1+norm z)/(1-norm z))
    (poisson_phase_continuous hz).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    have h := poisson_phase_bounds hz le_rfl x
    simpa only [Real.norm_of_nonneg h.1] using h.2

theorem diskPoisson_sub {g h : Torus → ℂ} (hg : Integrable g σ) (hh : Integrable h σ)
    (z : ℂ) : diskPoisson (g-h) z = diskPoisson g z-diskPoisson h z := by
  by_cases hz : ‖z‖ < 1
  · simp only [diskPoisson,if_pos hz,Pi.sub_apply,smul_sub]
    exact integral_sub (poisson_smul_integrable hg hz) (poisson_smul_integrable hh hz)
  · simp [diskPoisson,hz]

theorem diskPoisson_eq_of_ae {g h : Torus → ℂ} (he : g=ᵐ[σ]h) (z : ℂ) :
    diskPoisson g z=diskPoisson h z := by
  unfold diskPoisson
  split_ifs
  · exact integral_congr_ae (he.mono fun x e => congrArg (poissonKernel 0 z (phase x) • ·) e)
  · rfl

theorem diskPoisson_bound {g : Torus → ℂ} (hg : Integrable g σ)
    {R : ℝ} (hR : R < 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖diskPoisson g z‖ ≤ ((1+R)/(1-R))*(∫ x, ‖g x‖ ∂σ) := by
  have hz1 := hz.trans_lt hR
  simp only [diskPoisson,if_pos hz1]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  refine integral_mono_ae (poisson_smul_integrable hg hz1).norm
    (hg.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  have hb := poisson_phase_bounds hR hz x
  change ‖poissonKernel 0 z (phase x) • g x‖ ≤ ((1+R)/(1-R))*‖g x‖
  rw [norm_smul,Real.norm_of_nonneg hb.1]
  exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)

theorem diskPoisson_of_analytic {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    diskPoisson (fun x => F (phase x)) z=F z := by
  rw [diskPoisson,if_pos hz]
  have e := (analyticOnNhd_diffCont hF).circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hz)
  rwa [←mean_phase_eq_avg] at e

theorem integral_norm_le_Lp_norm {p : ENNReal} (hp : 1 ≤ p) (b : Lp ℂ p σ) :
    (∫ x, ‖b x‖ ∂σ) ≤ ‖b‖ := by
  have hm := Lp.memLp b
  have he := eLpNorm_le_eLpNorm_of_exponent_le hp hm.aestronglyMeasurable
  rw [Lp.norm_def,integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable,
    ←eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono hm.2.ne he

/-- On each compact subdisk the Poisson extension is Lipschitz as a function
of its circle Lp datum. This is also the bound for holomorphic completion. -/
theorem diskPoisson_Lp_bound {p : ENNReal} (hp : 1 ≤ p) (b c : Lp ℂ p σ)
    {R : ℝ} (hR : R < 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖diskPoisson (⇑b) z-diskPoisson (⇑c) z‖ ≤ ((1+R)/(1-R))*‖b-c‖ := by
  have hb : Integrable (⇑b) σ := memLp_one_iff_integrable.mp ((Lp.memLp b).mono_exponent hp)
  have hc : Integrable (⇑c) σ := memLp_one_iff_integrable.mp ((Lp.memLp c).mono_exponent hp)
  have hbc : Integrable (⇑(b-c)) σ :=
    memLp_one_iff_integrable.mp ((Lp.memLp (b-c)).mono_exponent hp)
  rw [←diskPoisson_sub hb hc,←diskPoisson_eq_of_ae (Lp.coeFn_sub b c)]
  exact (diskPoisson_bound hbc hR hz).trans
    (mul_le_mul_of_nonneg_left (integral_norm_le_Lp_norm hp (b-c))
      (div_nonneg (by have e := (norm_nonneg z).trans hz; linarith) (by linarith)))

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Construct the analytic extension of an Lp limit of functions analytic on
a neighborhood of the closed disk. Uniform convergence on compact subdisks
is supplied by the exact bound for Poisson evaluation. -/
theorem holomorphic_diskPoisson_limit {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 ≤ p)
    {F : ℕ → ℂ → ℂ} {b : Lp ℂ p σ}
    (ha : ∀ n, AnalyticOnNhd ℂ (F n) (Metric.closedBall 0 1))
    (hm : ∀ n, MemLp (fun x : Torus => F n (phase x)) p σ)
    (ht : Tendsto (fun n => (hm n).toLp (fun x => F n (phase x))) atTop (𝓝 b)) :
    TendstoLocallyUniformlyOn F (diskPoisson (⇑b)) atTop (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (diskPoisson (⇑b)) (Metric.ball 0 1) := by
  have hd : TendstoLocallyUniformlyOn F (diskPoisson (⇑b)) atTop (Metric.ball 0 1) := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
    intro K hKU hK
    by_cases he : K.Nonempty
    · obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn he continuous_norm.continuousOn
      let R := ‖w‖
      have hR : R < 1 := mem_ball_zero_iff.mp (hKU hw)
      let D : ℝ := (1+R)/(1-R)
      have hD : 0 < D := div_pos (by dsimp [R]; positivity) (by linarith)
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      have hsmall := (Metric.tendsto_atTop.mp ht) (ε/D) (div_pos hε hD)
      obtain ⟨n,hn⟩ := hsmall
      filter_upwards [eventually_ge_atTop n] with k hk z hz
      let bₖ := (hm k).toLp (fun x => F k (phase x))
      have hnorm : ‖bₖ-b‖ < ε/D := by
        simpa only [dist_eq_norm] using hn k hk
      have hzR : ‖z‖ ≤ R := hmax hz
      have hz1 := hzR.trans_lt hR
      have hb : diskPoisson (⇑bₖ) z=F k z :=
        (diskPoisson_eq_of_ae (MemLp.coeFn_toLp (hm k)) z).trans (diskPoisson_of_analytic (ha k) hz1)
      rw [dist_comm,dist_eq_norm,←hb]
      refine (diskPoisson_Lp_bound hp bₖ b hR hzR).trans_lt ?_
      exact (mul_comm D ‖bₖ-b‖).trans_lt ((lt_div_iff₀ hD).mp hnorm)
    · apply Metric.tendstoUniformlyOn_iff.mpr
      exact fun _ _ => Eventually.of_forall fun _ z hz => (he ⟨z,hz⟩).elim
  have hF : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n) (Metric.ball 0 1) :=
    Eventually.of_forall fun n => (ha n).differentiableOn.mono Metric.ball_subset_closedBall
  exact ⟨hd,hd.differentiableOn hF Metric.isOpen_ball⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960 Finset
open scoped Topology

/-- Taylor polynomials of a radial dilation converge uniformly on the
closed unit disk. This also gives uniform circle approximation. -/
theorem approximate_analytic_dilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ P : ℕ → Polynomial ℂ, TendstoUniformlyOn (fun n z => (P n).eval z)
      (fun z => f ((r:ℂ)*z)) atTop (Metric.closedBall 0 1) := by
  obtain ⟨s,hrs,hs1⟩ := exists_between hr1
  obtain ⟨R,hsR,hR1⟩ := exists_between hs1
  let ss : NNReal := ⟨s,hr0.trans hrs.le⟩
  let RR : NNReal := ⟨R,hr0.trans (hrs.trans hsR).le⟩
  let p := cauchyPowerSeries f 0 RR
  have hR : 0 < RR := show 0 < R from hr0.trans_lt (hrs.trans hsR)
  have hsubset : Metric.closedBall (0:ℂ) (RR:ℝ) ⊆ Metric.ball 0 1 := by
    intro z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)
  have hfp : HasFPowerSeriesOnBall f p 0 (RR:ENNReal) :=
    (hf.mono hsubset).hasFPowerSeriesOnBall hR
  have hss : (ss:ENNReal)<(RR:ENNReal) := ENNReal.coe_lt_coe.mpr hsR
  obtain ⟨a,ha,C,hC,he⟩ := hfp.uniform_geometric_approx hss
  let P (n : ℕ) : Polynomial ℂ :=
    ∑ i ∈ range n, Polynomial.C (p.coeff i * (r:ℂ)^i) * Polynomial.X^i
  have hP (n : ℕ) (z : ℂ) : (P n).eval z = p.partialSum n ((r:ℂ)*z) := by
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_pow]
    ring
  refine ⟨P,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hpower : Tendsto (fun n : ℕ => C*a^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2).const_mul C
  filter_upwards [(tendsto_order.mp hpower).2 ε hε] with n hn z hz
  have hnz := mem_closedBall_zero_iff.mp hz
  have hd : (r:ℂ)*z ∈ Metric.ball 0 ss := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 hnz).trans_lt hrs
  rw [dist_eq_norm,hP]
  have hs := he _ hd n
  rw [zero_add] at hs
  exact hs.trans_lt hn

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

private theorem norm_toLp_sub_le_uniform
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {p : ENNReal} [Fact (1 ≤ p)] {f g : α → ℂ} (hf : MemLp f p μ) (hg : MemLp g p μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ x, ‖f x-g x‖ ≤ ε) :
    ‖hf.toLp f-hg.toLp g‖ ≤ ε := by
  rw [←MemLp.toLp_sub, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hf.sub hg))]
  have he := eLpNorm_le_of_ae_bound (p:=p) (μ:=μ) (f:=f-g)
    (Eventually.of_forall hb)
  rw [measure_univ,ENNReal.one_rpow,one_mul] at he
  exact (ENNReal.le_ofReal_iff_toReal_le (lt_of_le_of_lt he ENNReal.ofReal_lt_top).ne hε).1 he

theorem memLp_circle_continuous {p : ENNReal} {f : Torus → ℂ} (hf : Continuous f) :
    MemLp f p σ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Analytic polynomial boundary functions approximate the radial boundary in
the actual Hilbert/Banach-space metric, including nonintegral real exponents. -/
theorem polynomial_approximates_radial_boundary
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1)
    (b : Lp ℂ (ENNReal.ofReal p) σ)
    (hm : ∀ n, MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ)
    (ht : Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∃ hP : MemLp (fun x : Torus => P.eval (phase x)) (ENNReal.ofReal p) σ,
      ‖hP.toLp (fun x => P.eval (phase x))-b‖ < ε := by
  obtain ⟨n,hn⟩ := (Metric.tendsto_atTop.mp ht) (ε/2) (half_pos hε)
  obtain ⟨A,hA⟩ := approximate_analytic_dilation hf (h0 n) (h1 n)
  obtain ⟨j,hj⟩ := ((Metric.tendstoUniformlyOn_iff.mp hA) (ε/2) (half_pos hε)).exists
  let P := A j
  have hP : MemLp (fun x : Torus => P.eval (phase x)) (ENNReal.ofReal p) σ :=
    memLp_circle_continuous (P.continuous.comp phase_continuous)
  refine ⟨P,hP,?_⟩
  have hle := norm_toLp_sub_le_uniform hP (hm n) (half_pos hε).le (fun x => by
    have hx : phase x ∈ Metric.closedBall (0:ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (phase_norm x).le
    have he := hj (phase x) hx
    rw [dist_comm,dist_eq_norm] at he
    exact he.le)
  calc
    _ ≤ ‖hP.toLp (fun x => P.eval (phase x))-(hm n).toLp (radialOnCircle f (r n))‖ +
      ‖(hm n).toLp (radialOnCircle f (r n))-b‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ < ε := by
      have hn' := hn n le_rfl
      rw [dist_eq_norm] at hn'
      linarith

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Uniform convergence of raw functions on the circle implies convergence in
the probability-space Lp norm for any common finite norm exponent at least one. -/
theorem lp_tendsto_of_uniform_circle {p : ENNReal} [Fact (1 ≤ p)]
    {f : ℕ → Torus → ℂ} {g : Torus → ℂ}
    (hf : ∀ n, MemLp (f n) p σ) (hg : MemLp g p σ)
    (ht : TendstoUniformly f g atTop) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he := (Metric.tendstoUniformly_iff.mp ht) (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm,←MemLp.toLp_sub,Lp.norm_def,
    eLpNorm_congr_ae (MemLp.coeFn_toLp ((hf n).sub hg))]
  have hb := eLpNorm_le_of_ae_bound (p:=p) (μ:=σ) (f:=f n-g)
    (C:=ε/2) (Eventually.of_forall (fun x => by
      change ‖f n x-g x‖ ≤ ε/2
      simpa only [dist_eq_norm,norm_sub_rev] using (hN n hn x).le))
  rw [measure_univ,ENNReal.one_rpow,one_mul] at hb
  exact (ENNReal.le_ofReal_iff_toReal_le (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne (half_pos hε).le).1 hb
    |>.trans_lt (half_lt_self hε)

/-- The bound for polynomial or smooth analytic approximants passes to the
Poisson reconstruction of their Lp boundary. In particular every radial
Lp norm is at most the boundary norm. -/
theorem diskPoisson_closure_radial_bound {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {F : ℕ → ℂ → ℂ} {b : Lp ℂ (ENNReal.ofReal p) σ}
    (ha : ∀ n, AnalyticOnNhd ℂ (F n) (Metric.closedBall 0 1))
    (hm : ∀ n, MemLp (fun x : Torus => F n (phase x)) (ENNReal.ofReal p) σ)
    (ht : Tendsto (fun n => (hm n).toLp (fun x => F n (phase x))) atTop (𝓝 b))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∃ hg : MemLp (radialOnCircle (diskPoisson (⇑b)) r) (ENNReal.ofReal p) σ,
      ‖hg.toLp (radialOnCircle (diskPoisson (⇑b)) r)‖ ≤ ‖b‖ := by
  have hp' : 1 ≤ ENNReal.ofReal p := Fact.out
  obtain ⟨hUniform,hAnalytic⟩ := holomorphic_diskPoisson_limit hp' ha hm ht
  let z (x : Torus) := (r:ℂ)*phase x
  have hz : Continuous z := continuous_const.mul phase_continuous
  have hzK (x : Torus) : z x ∈ Metric.closedBall (0:ℂ) r := by
    apply mem_closedBall_zero_iff.mpr
    simp only [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg h0,phase_norm,mul_one,le_rfl]
  have hKU : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 1 := fun w hw =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt h1)
  have hRad (n : ℕ) : Continuous (radialOnCircle (F n) r) :=
    (ha n).continuousOn.comp_continuous hz (fun x => Metric.ball_subset_closedBall (hKU (hzK x)))
  have hRg : Continuous (radialOnCircle (diskPoisson (⇑b)) r) :=
    hAnalytic.continuousOn.comp_continuous hz (fun x => hKU (hzK x))
  let mh (n : ℕ) := memLp_circle_continuous (p:=ENNReal.ofReal p) (hRad n)
  let mg := memLp_circle_continuous (p:=ENNReal.ofReal p) hRg
  have hu : TendstoUniformly (fun n => radialOnCircle (F n) r)
      (radialOnCircle (diskPoisson (⇑b)) r) atTop := by
    have e := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hUniform
      _ hKU (isCompact_closedBall _ _)
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact ((Metric.tendstoUniformlyOn_iff.mp e) ε hε).mono (fun n hn x => hn (z x) (hzK x))
  have hs := lp_tendsto_of_uniform_circle mh mg hu
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨mg,le_of_tendsto_of_tendsto' hs.norm ht.norm (fun n => ?_)⟩
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp
  rw [norm_toLp_power hp0 _ (mh n),norm_toLp_power hp0 _ (hm n)]
  exact analytic_poisson_power_contraction hp h0 h1 (ha n)

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

private theorem analytic_radial_dilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    AnalyticOnNhd ℂ (fun z => f ((r:ℂ)*z)) (Metric.closedBall 0 1) := by
  intro z hz
  have hc : (r:ℂ)*z ∈ Metric.ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 (mem_closedBall_zero_iff.mp hz)).trans_lt h1
  exact (hf.analyticAt (Metric.isOpen_ball.mem_nhds hc)).comp (analyticAt_const.mul analyticAt_id)

/-- A radial Lp boundary recovers the original holomorphic function on the
disk by exact Poisson evaluation. This gives injectivity up to agreement
inside the disk, which is the appropriate notion for the registered norm. -/
theorem hardy_boundary_reconstruct {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1))
    {b : Lp ℂ p σ} (hm : ∀ n, MemLp (radialOnCircle f (r n)) p σ)
    (ht : Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 b))
    {z : ℂ} (hz : ‖z‖ < 1) : diskPoisson (⇑b) z=f z := by
  let T (n : ℕ) := (hm n).toLp (radialOnCircle f (r n))
  have hEval (n : ℕ) : diskPoisson (⇑(T n)) z=f ((r n:ℂ)*z) :=
    (diskPoisson_eq_of_ae (MemLp.coeFn_toLp (hm n)) z).trans
      (diskPoisson_of_analytic (analytic_radial_dilation hf (h0 n) (h1 n)) hz)
  have hlim : Tendsto (fun n => diskPoisson (⇑(T n)) z) atTop (𝓝 (diskPoisson (⇑b) z)) := by
    let D : ℝ := (1+‖z‖)/(1-‖z‖)
    have hD : 0 < D := div_pos (by positivity) (by linarith)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/D) (div_pos hε hD)
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (diskPoisson_Lp_bound hp (T n) b hz le_rfl).trans_lt ?_
    have e : ‖T n-b‖ < ε/D := by simpa only [dist_eq_norm] using hN n hn
    rw [mul_comm D]
    exact (lt_div_iff₀ hD).mp e
  have hF : ContinuousAt f z := hf.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  have hrz : Tendsto (fun n => (r n:ℂ)*z) atTop (𝓝 z) := by
    have e : Tendsto (fun n => (r n:ℂ)) atTop (𝓝 (1:ℂ)) := by
      simpa only [Complex.ofReal_one,Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x:=1)).tendsto.comp hr
    simpa only [one_mul] using e.mul tendsto_const_nhds
  have hlim' : Tendsto (fun n => f ((r n:ℂ)*z)) atTop (𝓝 (f z)) := hF.tendsto.comp hrz
  simp_rw [hEval] at hlim
  exact tendsto_nhds_unique hlim hlim'

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Analytic functions on a neighborhood of the closed disk converge to their
own boundary data along every allowed radial sequence in every Lp norm. -/
theorem smooth_analytic_boundary {p : ENNReal} [Fact (1 ≤ p)] {F : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    ∃ hb : MemLp (fun x : Torus => F (phase x)) p σ, ∃ hm : ∀ n, MemLp (radialOnCircle F (r n)) p σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle F (r n))) atTop
        (𝓝 (hb.toLp (fun x => F (phase x)))) := by
  have hU := (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hf.continuousOn
  have hB (x : Torus) : phase x ∈ Metric.closedBall (0:ℂ) 1 :=
    Metric.sphere_subset_closedBall (phase_sphere x)
  have hR (n : ℕ) (x : Torus) : (r n:ℂ)*phase x ∈ Metric.closedBall (0:ℂ) 1 := by
    apply mem_closedBall_zero_iff.mpr
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h0 n),phase_norm,mul_one] using (h1 n).le
  let hb := memLp_circle_continuous (p:=p) (hf.continuousOn.comp_continuous phase_continuous hB)
  let hm (n : ℕ) := memLp_circle_continuous (p:=p)
    (hf.continuousOn.comp_continuous (continuous_const.mul phase_continuous) (hR n))
  refine ⟨hb,hm,lp_tendsto_of_uniform_circle hm hb ?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  filter_upwards [(tendsto_order.mp hr).1 (1-δ) (by linarith)] with n hn x
  have he : dist (phase x) ((r n:ℂ)*phase x) < δ := by
    rw [dist_eq_norm,show phase x - (r n:ℂ)*phase x = (1-(r n:ℂ))*phase x by ring,
      norm_mul,phase_norm,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (h1 n).le)]
    linarith
  exact h (phase x) (hB x) ((r n:ℂ)*phase x) (hR n x) he

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- The Poisson extension of an Lp limit of smooth holomorphic boundary
functions recovers the prescribed boundary in Lp. This supplies the
closedness used for series, composition and completion. -/
theorem diskPoisson_closure_boundary {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {F : ℕ → ℂ → ℂ} {b : Lp ℂ (ENNReal.ofReal p) σ}
    (ha : ∀ n, AnalyticOnNhd ℂ (F n) (Metric.closedBall 0 1))
    (hm : ∀ n, MemLp (fun x : Torus => F n (phase x)) (ENNReal.ofReal p) σ)
    (ht : Tendsto (fun n => (hm n).toLp (fun x => F n (phase x))) atTop (𝓝 b))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    ∃ hg : ∀ n, MemLp (radialOnCircle (diskPoisson (⇑b)) (r n)) (ENNReal.ofReal p) σ,
      Tendsto (fun n => (hg n).toLp (radialOnCircle (diskPoisson (⇑b)) (r n))) atTop (𝓝 b) := by
  let P := ENNReal.ofReal p
  let G := diskPoisson (⇑b)
  let B (m : ℕ) := (hm m).toLp (fun x : Torus => F m (phase x))
  have hp' : 1 ≤ P := Fact.out
  have hu (n : ℕ) (x : Torus) : ‖(r n:ℂ)*phase x‖ < 1 := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h0 n),phase_norm,mul_one] using h1 n
  choose mg hmg using fun n => diskPoisson_closure_radial_bound hp ha hm ht (h0 n) (h1 n)
  choose mB mgF hB using fun m => smooth_analytic_boundary (p:=P) (ha m) r h0 h1 hr
  let S (n : ℕ) : Lp ℂ P σ := (mg n).toLp (radialOnCircle G (r n))
  let A (m n : ℕ) : Lp ℂ P σ := (mgF m n).toLp (radialOnCircle (F m) (r n))
  have hBt (m : ℕ) : Tendsto (A m) atTop (𝓝 (B m)) := hB m
  have hdiff (m n : ℕ) : dist (S n) (A m n) ≤ dist b (B m) := by
    let H (i : ℕ) := F i-F m
    have hH (i : ℕ) : AnalyticOnNhd ℂ (H i) (Metric.closedBall 0 1) := (ha i).sub (ha m)
    have hM (i : ℕ) : MemLp (fun x : Torus => H i (phase x)) P σ := (hm i).sub (hm m)
    have he (i : ℕ) : (hM i).toLp (fun x : Torus => H i (phase x)) = B i-B m :=
      MemLp.toLp_sub (hm i) (hm m)
    have hb : Tendsto (fun i => (hM i).toLp (fun x => H i (phase x))) atTop (𝓝 (b-B m)) := by
      simpa only [he] using (show Tendsto B atTop (𝓝 b) from ht).sub_const (B m)
    obtain ⟨hc,hcNorm⟩ := diskPoisson_closure_radial_bound hp hH hM hb (h0 n) (h1 n)
    have hbI : Integrable (⇑b) σ := memLp_one_iff_integrable.mp ((Lp.memLp b).mono_exponent hp')
    have hbM : Integrable (⇑(B m)) σ :=
      memLp_one_iff_integrable.mp ((Lp.memLp (B m)).mono_exponent hp')
    have e (x : Torus) :
        radialOnCircle (diskPoisson (⇑(b-B m))) (r n) x =
          radialOnCircle G (r n) x-radialOnCircle (F m) (r n) x := by
      let z := (r n:ℂ)*phase x
      change diskPoisson (⇑(b-B m)) z= diskPoisson (⇑b) z-F m z
      rw [diskPoisson_eq_of_ae (Lp.coeFn_sub b (B m)),diskPoisson_sub hbI hbM,
        diskPoisson_eq_of_ae (MemLp.coeFn_toLp (hm m)),diskPoisson_of_analytic (ha m) (hu n x)]
    have hsame : hc.toLp _ = S n-A m n := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp hc,Lp.coeFn_sub (S n) (A m n),
        MemLp.coeFn_toLp (mg n),MemLp.coeFn_toLp (mgF m n)] with x hx hsub hS hA
      calc
        _ = radialOnCircle (diskPoisson (⇑(b-B m))) (r n) x := hx
        _ = radialOnCircle G (r n) x-radialOnCircle (F m) (r n) x := e x
        _ = (S n-A m n) x := (congrArg₂ (· - ·) hS hA).symm.trans hsub.symm
    rw [hsame] at hcNorm
    calc
      dist (S n) (A m n) = ‖S n-A m n‖ := dist_eq_norm _ _
      _ ≤ ‖b-B m‖ := hcNorm
      _ = dist b (B m) := (dist_eq_norm _ _).symm
  refine ⟨mg,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have eε : 0 < ε/3 := by positivity
  obtain ⟨m,hsmall⟩ := Metric.tendsto_atTop.mp ht (ε/3) eε
  have hsmall' : dist (B m) b < ε/3 := hsmall m le_rfl
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hBt m) (ε/3) eε
  refine ⟨N,fun n hn => ?_⟩
  change dist (S n) b < ε
  calc
    _ ≤ dist (S n) (A m n)+dist (A m n) b := dist_triangle _ _ _
    _ ≤ dist b (B m)+(dist (A m n) (B m)+dist (B m) b) :=
      add_le_add (hdiff m n) (dist_triangle _ _ _)
    _ < ε := by rw [dist_comm b (B m)]; linarith [hN n hn]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

noncomputable def polynomialBoundary (p : ENNReal) (P : Polynomial ℂ) : Lp ℂ p σ :=
  (memLp_circle_continuous (P.continuous.comp phase_continuous)).toLp (fun x : Torus => P.eval (phase x))

theorem polynomialBoundary_coeFn (p : ENNReal) (P : Polynomial ℂ) :
    ⇑(polynomialBoundary p P) =ᵐ[σ] fun x : Torus => P.eval (phase x) :=
  MemLp.coeFn_toLp _

theorem radial_boundary_mem_closed_polynomials {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1)
    (b : Lp ℂ (ENNReal.ofReal p) σ)
    (hm : ∀ n, MemLp (radialOnCircle f (r n)) (ENNReal.ofReal p) σ)
    (ht : Tendsto (fun n => (hm n).toLp (radialOnCircle f (r n))) atTop (𝓝 b)) :
    b∈closure (range (polynomialBoundary (ENNReal.ofReal p))) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨P,hP,hclose⟩ := polynomial_approximates_radial_boundary hf r h0 h1 b hm ht ε hε
  refine ⟨polynomialBoundary _ P,mem_range_self P,?_⟩
  rwa [dist_comm,dist_eq_norm]

theorem closed_polynomials_have_radial_boundary {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {b : Lp ℂ (ENNReal.ofReal p) σ}
    (hb : b∈closure (range (polynomialBoundary (ENNReal.ofReal p))))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    DifferentiableOn ℂ (diskPoisson (⇑b)) (Metric.ball 0 1) ∧
      ∃ hm : ∀ n, MemLp (radialOnCircle (diskPoisson (⇑b)) (r n)) (ENNReal.ofReal p) σ,
        Tendsto (fun n => (hm n).toLp (radialOnCircle (diskPoisson (⇑b)) (r n))) atTop (𝓝 b) := by
  obtain ⟨B,hB,ht⟩ := mem_closure_iff_seq_limit.mp hb
  choose P hP using hB
  let F (n : ℕ) (z : ℂ) := (P n).eval z
  have ha (n : ℕ) : AnalyticOnNhd ℂ (F n) (Metric.closedBall 0 1) :=
    analyticPoly (P n)
  let hm (n : ℕ) := memLp_circle_continuous (p:=ENNReal.ofReal p)
    ((P n).continuous.comp phase_continuous)
  have ht' : Tendsto (fun n => (hm n).toLp (fun x => F n (phase x))) atTop (𝓝 b) := by
    change Tendsto (fun n => polynomialBoundary _ (P n)) atTop (𝓝 b)
    simpa only [hP] using ht
  exact ⟨(holomorphic_diskPoisson_limit Fact.out ha hm ht').2,
    diskPoisson_closure_boundary hp ha hm ht' r h0 h1 hr⟩

noncomputable def standardRadius (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)

theorem standardRadius_nonneg (n : ℕ) : 0 ≤ standardRadius n := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold standardRadius
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))

theorem standardRadius_lt_one (n : ℕ) : standardRadius n < 1 := by
  unfold standardRadius
  exact sub_lt_self 1 (by positivity)

theorem standardRadius_tendsto : Tendsto standardRadius atTop (𝓝 1) := by
  unfold standardRadius
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

noncomputable def polynomialBoundaryLinear (p : ENNReal) : Polynomial ℂ →ₗ[ℂ] Lp ℂ p σ where
  toFun := polynomialBoundary p
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [polynomialBoundary_coeFn p (P+Q),polynomialBoundary_coeFn p P,
      polynomialBoundary_coeFn p Q,Lp.coeFn_add (polynomialBoundary p P) (polynomialBoundary p Q)]
      with x hPQ hP hQ hadd
    rw [hPQ,hadd,Pi.add_apply,hP,hQ,Polynomial.eval_add]
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [polynomialBoundary_coeFn p (c • P),polynomialBoundary_coeFn p P,
      Lp.coeFn_smul c (polynomialBoundary p P)] with x hc hP hsmul
    simp only [RingHom.id_apply]
    rw [hc,hsmul,Pi.smul_apply,hP,Polynomial.eval_smul]

noncomputable def HardyBoundaryModule (p : ENNReal) [Fact (1 ≤ p)] : Submodule ℂ (Lp ℂ p σ) :=
  (polynomialBoundaryLinear p).range.topologicalClosure

theorem mem_HardyBoundaryModule {p : ENNReal} [Fact (1 ≤ p)] {b : Lp ℂ p σ} :
    b∈HardyBoundaryModule p ↔ b∈closure (range (polynomialBoundary p)) := Iff.rfl

noncomputable def hardyPolynomialInclusion (p : ENNReal) [Fact (1 ≤ p)] :
    Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule p :=
  (polynomialBoundaryLinear p).codRestrict (HardyBoundaryModule p) (fun P =>
    subset_closure (mem_range_self P))

theorem denseRange_hardyPolynomialInclusion (p : ENNReal) [Fact (1 ≤ p)] :
    DenseRange (hardyPolynomialInclusion p) := by
  intro b
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,⟨P,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (mem_HardyBoundaryModule.mp b.property) ε hε
  exact ⟨hardyPolynomialInclusion p P,mem_range_self P,hy⟩

/-- A norm-preserving polynomial map into a checked closed boundary space
extends to a linear isometry of the completed Hardy boundary module. -/
theorem extend_polynomial_hardy_isometry {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule q)
    (hT : ∀ P, ‖T P‖=‖hardyPolynomialInclusion p P‖) :
    ∃ S : HardyBoundaryModule p →ₗᵢ[ℂ] HardyBoundaryModule q,
      ∀ P, S (hardyPolynomialInclusion p P)=T P := by
  let : CompleteSpace (HardyBoundaryModule q) :=
    (Submodule.isClosed_topologicalClosure (polynomialBoundaryLinear q).range).completeSpace_coe
  let e := hardyPolynomialInclusion p
  have hd := denseRange_hardyPolynomialInclusion p
  have hnorm : ∃ C : ℝ, ∀ P, ‖T P‖ ≤ C*‖e P‖ := ⟨1,by simp [e,hT]⟩
  let S := T.extendOfNorm e
  have he (P : Polynomial ℂ) : S (e P)=T P := LinearMap.extendOfNorm_eq hd hnorm P
  have hEq : ∀ b : HardyBoundaryModule p, ‖S b‖=‖b‖ := by
    intro b
    refine hd.induction ?_ (isClosed_eq S.continuous.norm continuous_norm) b
    rintro x ⟨P,rfl⟩
    exact (congrArg norm (he P)).trans (hT P)
  exact ⟨{ __ := S.toLinearMap, norm_map' := hEq },he⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- The raw registered Hardy norm of an ambient complex-valued function. -/
noncomputable def registeredHardyNorm (p : ℝ) (f : ℂ → ℂ) : ENNReal :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1,
    ENNReal.ofReal (((2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 r θ)‖ ^ p) ^ (1 / p))

def RegisteredHardy (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ registeredHardyNorm p f < ⊤

theorem registeredHardyNorm_eq_radial (p : ℝ) (f : ℂ → ℂ) :
    registeredHardyNorm p f =
      ⨆ r ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower p f r)^(1/p)) := by
  simp only [registeredHardyNorm,radialPower_angle]

def HasHardyRadialBoundary (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : ℂ → ℂ) (b : Lp ℂ (ENNReal.ofReal p) σ) : Prop :=
  ∃ hm : ∀ n, MemLp (radialOnCircle f (standardRadius n)) (ENNReal.ofReal p) σ,
    Tendsto (fun n => (hm n).toLp (radialOnCircle f (standardRadius n))) atTop (𝓝 b)

theorem registeredHardy_of_boundary {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    {f : ℂ → ℂ} {b : Lp ℂ (ENNReal.ofReal p) σ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hb : HasHardyRadialBoundary p f b) :
    RegisteredHardy p f ∧ registeredHardyNorm p f=ENNReal.ofReal ‖b‖ := by
  obtain ⟨hm,ht⟩ := hb
  have he := (registeredHardyNorm_eq_radial p f).trans
    (hardy_norm_of_boundary hp hf standardRadius standardRadius_nonneg
      standardRadius_lt_one standardRadius_tendsto hm ht)
  exact ⟨⟨hf,he.symm ▸ ENNReal.ofReal_lt_top⟩,he⟩

theorem boundary_of_registeredHardy {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : ℂ → ℂ} (hf : RegisteredHardy p f) :
    ∃ b : HardyBoundaryModule (ENNReal.ofReal p),
      HasHardyRadialBoundary p f b ∧ registeredHardyNorm p f=ENNReal.ofReal ‖b‖ := by
  obtain ⟨b,hm,ht,hn⟩ := radial_boundary_exact_norm hp hf.1
    (registeredHardyNorm_eq_radial p f) hf.2 standardRadius standardRadius_nonneg
    standardRadius_lt_one standardRadius_tendsto
  have hb := radial_boundary_mem_closed_polynomials hf.1 standardRadius standardRadius_nonneg
    standardRadius_lt_one b hm ht
  exact ⟨⟨b,mem_HardyBoundaryModule.mpr hb⟩,⟨hm,ht⟩,hn⟩

theorem hasHardyRadialBoundary_unique {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : ℂ → ℂ} {b c : Lp ℂ (ENNReal.ofReal p) σ}
    (hb : HasHardyRadialBoundary p f b) (hc : HasHardyRadialBoundary p f c) :
    b=c := by
  obtain ⟨hb,hlimb⟩ := hb
  obtain ⟨hc,hlimc⟩ := hc
  exact tendsto_nhds_unique hlimb hlimc

theorem HasHardyRadialBoundary.add {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f g : ℂ → ℂ} {b c : Lp ℂ (ENNReal.ofReal p) σ}
    (hb : HasHardyRadialBoundary p f b) (hc : HasHardyRadialBoundary p g c) :
    HasHardyRadialBoundary p (f+g) (b+c) := by
  obtain ⟨hb,hlimb⟩ := hb
  obtain ⟨hc,hlimc⟩ := hc
  let h (n : ℕ) : MemLp (radialOnCircle (f+g) (standardRadius n)) (ENNReal.ofReal p) σ :=
    (hb n).add (hc n)
  refine ⟨h,?_⟩
  have he (n : ℕ) : (h n).toLp (radialOnCircle (f+g) (standardRadius n)) =
      (hb n).toLp (radialOnCircle f (standardRadius n))+
      (hc n).toLp (radialOnCircle g (standardRadius n)) := MemLp.toLp_add (hb n) (hc n)
  simpa only [he] using hlimb.add hlimc

theorem HasHardyRadialBoundary.smul {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : ℂ → ℂ} {b : Lp ℂ (ENNReal.ofReal p) σ}
    (hb : HasHardyRadialBoundary p f b) (c : ℂ) :
    HasHardyRadialBoundary p (c • f) (c • b) := by
  obtain ⟨hb,hlimb⟩ := hb
  let h (n : ℕ) : MemLp (radialOnCircle (c • f) (standardRadius n)) (ENNReal.ofReal p) σ :=
    (hb n).const_smul c
  refine ⟨h,?_⟩
  have he (n : ℕ) : (h n).toLp (radialOnCircle (c • f) (standardRadius n)) =
      c • (hb n).toLp (radialOnCircle f (standardRadius n)) := MemLp.toLp_const_smul c (hb n)
  simpa only [he] using hlimb.const_smul c

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960

private theorem poisson_integrable_lp {p : ENNReal} (hp : 1 ≤ p)
    (b : Lp ℂ p σ) {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun x : Torus => poissonKernel 0 z (phase x) • b x) σ := by
  have hb : Integrable (⇑b) σ := memLp_one_iff_integrable.mp ((Lp.memLp b).mono_exponent hp)
  change Integrable ((fun x : Torus => poissonKernel 0 z (phase x)) • (⇑b : Torus → ℂ)) σ
  refine hb.bdd_smul ((1+‖z‖)/(1-‖z‖)) (poisson_phase_continuous hz).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    have h := poisson_phase_bounds hz le_rfl x
    simpa only [Real.norm_of_nonneg h.1] using h.2

/-- The disk Poisson extension is a complex-linear map on any circle Lp
space with p at least one, using zero values outside the disk. -/
noncomputable def diskPoissonLinear {p : ENNReal} (hp : 1 ≤ p) :
    Lp ℂ p σ →ₗ[ℂ] (ℂ → ℂ) where
  toFun b := diskPoisson (⇑b)
  map_add' b c := by
    funext z
    change diskPoisson (⇑(b+c)) z=diskPoisson (⇑b) z+diskPoisson (⇑c) z
    rw [diskPoisson_eq_of_ae (Lp.coeFn_add b c)]
    by_cases hz : ‖z‖ < 1
    · simp only [diskPoisson,if_pos hz,Pi.add_apply,smul_add]
      exact integral_add (poisson_integrable_lp hp b hz) (poisson_integrable_lp hp c hz)
    · simp [diskPoisson,hz]
  map_smul' c b := by
    funext z
    change diskPoisson (⇑(c • b)) z=c • diskPoisson (⇑b) z
    rw [diskPoisson_eq_of_ae (Lp.coeFn_smul c b)]
    by_cases hz : ‖z‖ < 1
    · simp only [diskPoisson,if_pos hz,Pi.smul_apply]
      rw [←integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [Complex.real_smul,smul_eq_mul]
        ring
    · simp [diskPoisson,hz]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- A linear isometry of the closed boundary spaces gives the exact ambient
function statement, including its global additivity and scalar identities. -/
theorem registered_hardy_of_boundary_isometry {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (S : HardyBoundaryModule (ENNReal.ofReal p) →ₗᵢ[ℂ] HardyBoundaryModule (ENNReal.ofReal q)) :
    ∃ T : (ℂ → ℂ) → (ℂ → ℂ),
      (∀ f, RegisteredHardy p f → RegisteredHardy q (T f)) ∧
      (∀ f g, RegisteredHardy p f → RegisteredHardy p g → T (f+g)=T f+T g) ∧
      (∀ (c : ℂ) f, RegisteredHardy p f → T (c • f)=c • T f) ∧
      (∀ f, RegisteredHardy p f → registeredHardyNorm q (T f)=registeredHardyNorm p f) := by
  classical
  let B (f : ℂ → ℂ) (h : RegisteredHardy p f) := (boundary_of_registeredHardy hp h).choose
  have hB (f : ℂ → ℂ) (h : RegisteredHardy p f) :
      HasHardyRadialBoundary p f (B f h) ∧ registeredHardyNorm p f=ENNReal.ofReal ‖B f h‖ :=
    (boundary_of_registeredHardy hp h).choose_spec
  let L : HardyBoundaryModule (ENNReal.ofReal p) →ₗ[ℂ] (ℂ → ℂ) :=
    (diskPoissonLinear (p:=ENNReal.ofReal q) Fact.out).comp
      ((HardyBoundaryModule (ENNReal.ofReal q)).subtype.comp S.toLinearMap)
  let T (f : ℂ → ℂ) := if h : RegisteredHardy p f then L (B f h) else 0
  have hqBoundary (b : HardyBoundaryModule (ENNReal.ofReal p)) :
      RegisteredHardy q (L b) ∧ registeredHardyNorm q (L b)=ENNReal.ofReal ‖S b‖ := by
    obtain ⟨hD,hm⟩ := closed_polynomials_have_radial_boundary hq
      (mem_HardyBoundaryModule.mp (S b).property) standardRadius standardRadius_nonneg
      standardRadius_lt_one standardRadius_tendsto
    exact registeredHardy_of_boundary hq hD hm
  refine ⟨T,?_,?_,?_,?_⟩
  · intro f hf
    simpa only [T,dif_pos hf] using (hqBoundary (B f hf)).1
  · intro f g hf hg
    have hb := (hB f hf).1.add (hB g hg).1
    have hfg := (registeredHardy_of_boundary hp.le (hf.1.add hg.1) hb).1
    have e : B (f+g) hfg=B f hf+B g hg :=
      Subtype.ext (hasHardyRadialBoundary_unique (hB _ hfg).1 hb)
    simp only [T,dif_pos hfg,dif_pos hf,dif_pos hg,e,map_add]
  · intro c f hf
    have hb := (hB f hf).1.smul c
    have hcf := (registeredHardy_of_boundary hp.le (hf.1.const_smul c) hb).1
    have e : B (c • f) hcf=c • B f hf :=
      Subtype.ext (hasHardyRadialBoundary_unique (hB _ hcf).1 hb)
    simp only [T,dif_pos hcf,dif_pos hf,e,map_smul]
  · intro f hf
    simp only [T,dif_pos hf,(hqBoundary (B f hf)).2,LinearIsometry.norm_map]
    exact (hB f hf).2.symm

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960

private theorem boundary_lower_exponent_mem {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (b : HardyBoundaryModule (ENNReal.ofReal p)) :
    circleLpInclusion (ENNReal.ofReal_le_ofReal hqp) b.val ∈
      HardyBoundaryModule (ENNReal.ofReal q) := by
  let e := ENNReal.ofReal_le_ofReal hqp
  have hp : 1 ≤ p := hq.trans hqp
  obtain ⟨hF,hm,ht⟩ := closed_polynomials_have_radial_boundary hp
    (mem_HardyBoundaryModule.mp b.property) standardRadius standardRadius_nonneg
    standardRadius_lt_one standardRadius_tendsto
  have he := (circleLpInclusion_continuous e).continuousAt.tendsto.comp ht
  exact mem_HardyBoundaryModule.mpr (radial_boundary_mem_closed_polynomials hF
    standardRadius standardRadius_nonneg standardRadius_lt_one _ (fun n => (hm n).mono_exponent e)
    (by simpa only [Function.comp_def,circleLpInclusion_toLp] using he))

private noncomputable def hardyBoundaryLower {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    HardyBoundaryModule (ENNReal.ofReal p) →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q) :=
  let e := ENNReal.ofReal_le_ofReal hqp
  { toFun := fun b => ⟨circleLpInclusion e b.val,boundary_lower_exponent_mem hq hqp b⟩
    map_add' := fun a b => Subtype.ext (map_add (circleLpInclusion e) a.val b.val)
    map_smul' := fun c b => by apply Subtype.ext; rfl }

/-- Once the polynomial series is in the larger Hardy class, its exact
circular stable law suffices to obtain a registered isometry at q. -/
theorem registered_hardy_of_stable_polynomials {p q s c : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (hqs : q ≤ s) (hc : 0 < c)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (A : Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal s))
    (hA : ∀ P (z : ℂ), charFun (σ.map (⇑(A P).val)) z =
      Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ)*(‖hardyPolynomialInclusion (ENNReal.ofReal p) P‖^p:ℝ))) :
    ∃ T : (ℂ → ℂ) → (ℂ → ℂ),
      (∀ f, RegisteredHardy p f → RegisteredHardy q (T f)) ∧
      (∀ f g, RegisteredHardy p f → RegisteredHardy p g → T (f+g)=T f+T g) ∧
      (∀ (b : ℂ) f, RegisteredHardy p f → T (b • f)=b • T f) ∧
      (∀ f, RegisteredHardy p f → registeredHardyNorm q (T f)=registeredHardyNorm p f) := by
  let L := (hardyBoundaryLower hq hqs).comp A
  have hL (P : Polynomial ℂ) (z : ℂ) : charFun (σ.map (⇑(L P).val)) z =
      Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ)*(‖hardyPolynomialInclusion (ENNReal.ofReal p) P‖^p:ℝ)) :=
    hA P z
  have hOne : ‖hardyPolynomialInclusion (ENNReal.ofReal p) (1:Polynomial ℂ)‖=1 := by
    change ‖polynomialBoundary (ENNReal.ofReal p) (1:Polynomial ℂ)‖=1
    have hnorm : (‖polynomialBoundary (ENNReal.ofReal p) (1:Polynomial ℂ)‖)^p=1 := by
      change ‖(memLp_circle_continuous ((Polynomial.continuous (1:Polynomial ℂ)).comp phase_continuous)).toLp (fun x : Torus => (1:Polynomial ℂ).eval (phase x))‖^p=1
      rw [norm_toLp_power (zero_lt_one.trans hp)]
      simp
    apply Real.rpow_left_injOn (zero_lt_one.trans hp).ne' (norm_nonneg _) (show 0 ≤ (1:ℝ) from zero_le_one)
    simpa only [Real.one_rpow] using hnorm
  have hL₁ (z : ℂ) : charFun (σ.map (⇑(L 1).val)) z =
      Complex.exp (-(c:ℂ)*(‖z‖^p:ℝ)) := by
    simpa only [hOne,Real.one_rpow,Complex.ofReal_one,mul_one] using hL 1 z
  have hpos : 0<‖L 1‖ := stable_boundary_norm_positive hc (L 1).val hL₁
  let N : Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q) :=
    (↑(‖L 1‖⁻¹) : ℂ) • L
  have hN (P : Polynomial ℂ) : ‖N P‖=‖hardyPolynomialInclusion (ENNReal.ofReal p) P‖ := by
    have h := stable_boundary_norm_rescale hq
      (norm_nonneg (hardyPolynomialInclusion (ENNReal.ofReal p) P)) (L P).val (L 1).val (hL P) hL₁
    change ‖L P‖ = _ * ‖L 1‖ at h
    change ‖(↑(‖L 1‖⁻¹) : ℂ) • L P‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),h,
      mul_left_comm,inv_mul_cancel₀ hpos.ne',mul_one]
  obtain ⟨S,-⟩ := extend_polynomial_hardy_isometry N hN
  exact registered_hardy_of_boundary_isometry hp hq S

end Hist06.Hardy

namespace Hist06.Hardy
open Set Filter MeasureTheory AddCircle UnitAddTorus OMA.X_mo_364960
open scoped Topology ComplexConjugate ENNReal

/-- Retain the boundary representatives and both kinds of moments from the
accepted independent-inner-functions proof (mjkang-estrella, PR #217899,
formalizing the theorem of Fu, Guo, Li and Qiu). -/
theorem inner_pair_positive_moments :
    ∃ b c : L2,
      (∀ᵐ x ∂σ, ‖b x‖=1 ∧ ‖c x‖=1) ∧
      (OMA.S_mo_364960.IsInner (poissonExtension b) ∧ poissonExtension b 0=0) ∧
      (OMA.S_mo_364960.IsInner (poissonExtension c) ∧ poissonExtension c 0=0) ∧
      (∀ m n : ℕ, 0 < m+n → (∫ x, b x^m*c x^n ∂σ)=0) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (∫ x, b x^m*conj (c x^n) ∂σ)=0) := by
  obtain ⟨f,g,hf,hg,hm⟩ := stable_sequences
  obtain ⟨b,hb⟩ := L2_ae_limit f hf
  obtain ⟨c,hc⟩ := L2_ae_limit g hg
  refine ⟨b,c,?_,extension_inner f b hb,extension_inner g c hc,?_,?_⟩
  · filter_upwards [hb,hc] with x hbx hcx
    exact ⟨hbx.1,hcx.1⟩
  · intro m n hmn
    have h := tendsto_integral_filter_of_dominated_convergence (μ := σ)
      (F := fun j x => (f j).on x^m * (g j).on x^n) (f := fun x => b x^m*c x^n)
      (fun _ => 1)
      (Eventually.of_forall fun j => ((f j).on^m*(g j).on^n).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun j => Eventually.of_forall fun x => by
        simp only [norm_mul,norm_pow,SmoothInner.on_norm,one_pow,mul_one,le_refl])
      (integrable_const _)
      (by
        filter_upwards [hb,hc] with x hbx hcx
        exact (hbx.2.pow m).mul (hcx.2.pow n))
    have hz : Tendsto (fun j => ∫ x : Torus, (f j).on x ^ m * (g j).on x ^ n ∂σ)
        atTop (𝓝 0) := by
      simpa only [SmoothInner.mean_powers _ _ _ _ hmn] using tendsto_const_nhds
    exact (tendsto_nhds_unique h hz)
  · intro m n hm' hn'
    exact extension_moment f g b c hb hc m n (hm m n hm' hn')

/-- Transfer equality of trigonometric moments to equality of probability
measures on a finite torus. -/
theorem torus_probability_eq_of_fourier {d : Type} [Fintype d]
    (μ ν : Measure (UnitAddTorus d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : d → ℤ, (∫ x, mFourier n x ∂μ) = ∫ x, mFourier n x ∂ν) :
    μ=ν := by
  let X := UnitAddTorus d
  let S := Submodule.span ℂ (range (mFourier (d:=d)))
  have hi {τ : Measure X} [IsFiniteMeasure τ] (f : C(X,ℂ)) : Integrable f τ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan (f : C(X,ℂ)) (hf : f∈S) : (∫ x, f x ∂μ)=∫ x, f x ∂ν := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n,rfl⟩ := hf
      exact h n
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hi f) (hi g),integral_add (hi f) (hi g),hf,hg]
    | smul a f _ hf =>
      simp only [ContinuousMap.smul_apply,integral_smul,hf]
  have hdense (f : C(X,ℂ)) : f ∈ closure (S : Set C(X,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure=⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  have closeInt (τ : Measure X) [IsProbabilityMeasure τ] (f g : C(X,ℂ)) :
      ‖(∫ x, f x ∂τ)-(∫ x, g x ∂τ)‖ ≤ ‖f-g‖ := by
    rw [←integral_sub (hi f) (hi g)]
    change ‖∫ x, (f-g) x ∂τ‖ ≤ ‖f-g‖
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=τ) (Eventually.of_forall (f-g).norm_coe_le_norm))
  have same (f : C(X,ℂ)) : (∫ x, f x ∂μ)=∫ x, f x ∂ν := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g,hg,ht⟩ := Metric.mem_closure_iff.mp (hdense f) (ε/2) (by positivity)
    rw [dist_eq_norm] at ht
    let a := ∫ x, f x ∂μ
    let b := ∫ x, f x ∂ν
    let c := ∫ x, g x ∂μ
    have e : c=∫ x, g x ∂ν := hspan g hg
    have u : ‖a-c‖ ≤ ‖f-g‖ := closeInt μ f g
    have v : ‖b-c‖ ≤ ‖f-g‖ := by rw [e]; exact closeInt ν f g
    change ‖a-b‖ ≤ 0+ε
    calc
       _ = ‖(a-c) - (b-c)‖ := by congr 1; abel
       _ ≤ ‖a-c‖+‖b-c‖ := norm_sub_le _ _
       _ ≤ _ := by linarith
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(X,ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have he := congrArg Complex.re (same g)
  change Complex.reCLM (∫ x, g x ∂μ) = Complex.reCLM (∫ x, g x ∂ν) at he
  rw [←Complex.reCLM.integral_comp_comm (hi g), ←Complex.reCLM.integral_comp_comm (hi g)] at he
  simpa [g] using he

end Hist06.Hardy

namespace Hist06.Hardy
open Set Filter MeasureTheory AddCircle UnitAddTorus OMA.X_mo_364960
open scoped Topology ComplexConjugate

noncomputable def pointCoordinate (z : ℂ) : Torus := by
  classical
  exact if h : z ∈ Submonoid.unitSphere ℂ then
    (AddCircle.homeomorphCircle one_ne_zero).symm ⟨z,h⟩ else 0

open Classical in
private theorem phase_coord_piecewise (z : ℂ) :
    phase (pointCoordinate z) = (Metric.sphere (0:ℂ) 1).piecewise id (fun _ => 1) z := by
  classical
  change phase (pointCoordinate z) = if z ∈ Metric.sphere (0:ℂ) 1 then z else 1
  unfold pointCoordinate
  by_cases h : z ∈ Submonoid.unitSphere ℂ
  · have h' : z∈Metric.sphere (0:ℂ) 1 := h
    rw [dif_pos h,if_pos h']
    unfold phase
    rw [←AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg (fun w : Circle => (w:ℂ))
      ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply (⟨z,h⟩ : Circle))
  · have h' : z∉Metric.sphere (0:ℂ) 1 := h
    rw [dif_neg h,if_neg h']
    simp [phase]

theorem measurable_pointCoordinate : Measurable pointCoordinate := by
  have hi : Function.Injective phase := fun _ _ h =>
    AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)
  apply (phase_continuous.isClosedEmbedding hi).measurableEmbedding.measurable_comp_iff.mp
  classical
  have eq : phase ∘ pointCoordinate = (Metric.sphere (0:ℂ) 1).piecewise id (fun _ => 1) := by
    funext z
    exact phase_coord_piecewise z
  rw [eq]
  exact measurable_id.piecewise Metric.isClosed_sphere.measurableSet measurable_const

theorem phase_pointCoordinate {z : ℂ} (hz : ‖z‖=1) :
    phase (pointCoordinate z)=z := by
  classical
  rw [phase_coord_piecewise,Set.piecewise_eq_of_mem _ _ _ (mem_sphere_zero_iff_norm.mpr hz)]
  rfl

private theorem fourier_eq_phase_zpow (a : ℤ) (x : Torus) :
    fourier a x=(phase x)^a := by
  rw [fourier_apply,AddCircle.toCircle_zsmul]
  rfl

private theorem neg_exp_eq_conj {z : ℂ} (hz : ‖z‖=1) (n : ℕ) :
    z^(-(n:ℤ))=conj (z^n) := by
  rw [zpow_neg,zpow_natCast]
  have he : z*conj z=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have hp : z^n*conj (z^n)=1 := by rw [map_pow,←mul_pow,he,one_pow]
  exact (eq_inv_of_mul_eq_one_right hp).symm

private theorem signed_moments (b c : L2)
    (hunit : ∀ᵐ x ∂σ, ‖b x‖=1 ∧ ‖c x‖=1)
    (hm : ∀ m n : ℕ, 0 < m+n → (∫ x, b x^m*c x^n ∂σ)=0)
    (hc : ∀ m n : ℕ, 0 < m → 0 < n → (∫ x, b x^m*conj (c x^n) ∂σ)=0)
    (m n : ℤ) (hne : m≠0 ∨ n≠0) :
    (∫ x, b x^m*c x^n ∂σ)=0 := by
  obtain ⟨a,rfl|rfl⟩ := Int.eq_nat_or_neg m
  all_goals obtain ⟨d,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · simp only [zpow_natCast]
    exact hm a d (by omega)
  · have ef : (∫ x, b x ^ (a:ℤ)*c x ^ (-(d:ℤ)) ∂σ) =
        ∫ x, b x^a*conj (c x^d) ∂σ :=
      integral_congr_ae (by filter_upwards [hunit] with x hx; rw [zpow_natCast,neg_exp_eq_conj hx.2])
    rw [ef]
    by_cases ha : a=0
    · subst a
      simp only [pow_zero,one_mul,integral_conj]
      have dd : 0 < d := by omega
      have hz := hm 0 d (by omega)
      simpa [hz] using congrArg (starRingEnd ℂ) hz
    · by_cases hd : d=0
      · subst d
        simpa using hm a 0 (by omega)
      · exact hc a d (by omega) (by omega)
  · have ef : (∫ x, b x ^ (-(a:ℤ))*c x ^ (d:ℤ) ∂σ) =
        ∫ x, conj (b x^a*conj (c x^d)) ∂σ :=
      integral_congr_ae (by
        filter_upwards [hunit] with x hx
        rw [neg_exp_eq_conj hx.1,zpow_natCast,map_mul,starRingEnd_self_apply])
    rw [ef,integral_conj]
    have hmix : (∫ x, b x^a*conj (c x^d) ∂σ)=0 := by
      by_cases ha : a=0
      · subst a
        have he : (∫ x, c x^d ∂σ)=0 := by simpa using hm 0 d (by omega)
        simp only [pow_zero,one_mul,integral_conj,he,map_zero]
      · by_cases hd : d=0
        · subst d
          simpa using hm a 0 (by omega)
        · exact hc a d (by omega) (by omega)
    rw [hmix,map_zero]
  · have ef : (∫ x, b x ^ (-(a:ℤ))*c x ^ (-(d:ℤ)) ∂σ) =
        ∫ x, conj (b x^a*c x^d) ∂σ :=
      integral_congr_ae (by
        filter_upwards [hunit] with x hx
        rw [neg_exp_eq_conj hx.1,neg_exp_eq_conj hx.2,map_mul])
    rw [ef,integral_conj,hm a d (by omega),map_zero]

noncomputable def boundaryPair (b c : L2) (x : Torus) : UnitAddTorus (Fin 2) :=
  ![pointCoordinate (b x),pointCoordinate (c x)]

/-- Two boundary coordinates with the product Haar law. -/
theorem inner_pair_with_haar_boundary :
    ∃ b c : L2, (∀ᵐ x ∂σ, ‖b x‖=1 ∧ ‖c x‖=1) ∧
      (OMA.S_mo_364960.IsInner (poissonExtension b) ∧ poissonExtension b 0=0) ∧
      (OMA.S_mo_364960.IsInner (poissonExtension c) ∧ poissonExtension c 0=0) ∧
      MeasurePreserving (boundaryPair b c) σ (σPi (Fin 2)) := by
  obtain ⟨b,c,hu,hb,hc,hm,hj⟩ := inner_pair_positive_moments
  refine ⟨b,c,hu,hb,hc,?_⟩
  let D := boundaryPair b c
  have md : Measurable D := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_pointCoordinate.comp (Lp.stronglyMeasurable b).measurable
    · exact measurable_pointCoordinate.comp (Lp.stronglyMeasurable c).measurable
  refine ⟨md,?_⟩
  change Measure.map D σ=σPi (Fin 2)
  let : IsProbabilityMeasure (Measure.map D σ) := Measure.isProbabilityMeasure_map md.aemeasurable
  apply torus_probability_eq_of_fourier
  intro n
  have hmean : (∫ x : UnitAddTorus (Fin 2), mFourier n x ∂σPi (Fin 2)) =
      if n=0 then 1 else 0 := by
    rw [mFourier,ContinuousMap.coe_mk,integral_fintype_prod_eq_prod]
    simp_rw [mean_fourier]
    split_ifs with he
    · simp [he]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [hmean,integral_map md.aemeasurable (mFourier n).continuous.aestronglyMeasurable]
  have e : (∫ x : Torus, mFourier n (D x) ∂σ) =
      ∫ x : Torus, b x^(n 0)*c x^(n 1) ∂σ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two]
    change fourier (n 0) (pointCoordinate (b x))*fourier (n 1) (pointCoordinate (c x)) = _
    rw [fourier_eq_phase_zpow,fourier_eq_phase_zpow,phase_pointCoordinate hx.1,phase_pointCoordinate hx.2]
  rw [e]
  split_ifs with he
  · simp [he]
  · have hn : n 0≠0 ∨ n 1≠0 := by
      by_contra! h
      apply he
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    exact signed_moments b c hu hm hj _ _ hn

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Complex Real Finset OMA.X_mo_364960
open scoped ComplexConjugate

/-- A measurable shift of each independent Haar phase by an arbitrary
function of the other variables preserves their joint product law. -/
theorem finite_phase_recenter {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] {ι : Type*} [Fintype ι] (s : Ω → ι → Torus) (hs : Measurable s) :
    MeasurePreserving (fun (q : Ω × (ι → Torus)) => (q.1,s q.1+q.2))
      (ν.prod (Measure.pi fun _ : ι => σ)) (ν.prod (Measure.pi fun _ : ι => σ)) := by
  refine (MeasurePreserving.id ν).skew_product (g:=fun a b => s a+b) ?_ ?_
  · exact (hs.comp measurable_fst).add measurable_snd
  · exact Filter.Eventually.of_forall (fun x =>
      (measurePreserving_add_left (Measure.pi fun _ : ι => σ) (s x)).map_eq)

private theorem phase_mean_zero :
    (∫ x : Torus, phase x ∂σ)=0 := mean_phase (f:=fun z : ℂ => z) analyticOnNhd_id

theorem finite_phase_second_moment {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    (∫ x : ι → Torus, ‖∑ i, c i*phase (x i)‖^2 ∂(Measure.pi fun _ : ι => σ)) =
      ∑ i, ‖c i‖^2 := by
  classical
  let μ := Measure.pi (fun _ : ι => σ)
  let v (i : ι) (x : ι → Torus) := phase (x i)
  let F (x : ι → Torus) := ∑ i, c i * v i x
  have hv (i : ι) : Measurable (v i) := phase_continuous.measurable.comp (measurable_pi_apply i)
  have hF : Continuous F := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (phase_continuous.comp (continuous_apply i)))
  have hcp : Integrable (fun x => F x * conj (F x)) μ :=
    (hF.mul (Complex.continuous_conj.comp hF)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC (i j : ι) : Integrable (fun x => c i*conj (c j)*(v i x*conj (v j x))) μ := by
    refine Integrable.of_bound (by fun_prop) (‖c i‖*‖c j‖) (Filter.Eventually.of_forall ?_)
    intro x
    simp [v]
  have hm (i : ι) : (∫ x, v i x ∂μ)=0 := by
    have h := measurePreserving_eval (fun _ : ι => σ) i
    rw [←phase_mean_zero, ←h.map_eq,integral_map h.measurable.aemeasurable
      phase_continuous.aestronglyMeasurable]
  have hd (i j : ι) :
      (∫ x, c i*conj (c j)*(v i x*conj (v j x)) ∂μ) =
        if i=j then ((‖c i‖^2:ℝ):ℂ) else 0 := by
    rw [integral_const_mul]
    by_cases he : i=j
    · subst j
      simp [v,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    · rw [if_neg he]
      have indep : iIndepFun v μ := (iIndepFun_pi (fun _ : ι => phase_continuous.measurable.aemeasurable))
      have hij := (indep.indepFun he).comp measurable_id Complex.continuous_conj.measurable
      have hh := hij.integral_fun_mul_eq_mul_integral (hv i).aestronglyMeasurable
        (Complex.continuous_conj.measurable.comp (hv j)).aestronglyMeasurable
      simpa only [Function.comp_def, id_eq, hm i, zero_mul, mul_zero] using
        congrArg (fun z => c i*conj (c j)*z) hh
  calc
    _ = (∫ x, F x*conj (F x) ∂μ).re := by
      change (∫ x, ‖F x‖^2 ∂μ)=Complex.reCLM (∫ x, F x*conj (F x) ∂μ)
      rw [←Complex.reCLM.integral_comp_comm hcp]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change ‖F x‖^2=(F x*conj (F x)).re
        rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    _ = (∑ i, ∑ j, ∫ x, c j*conj (c i)*(v j x*conj (v i x)) ∂μ).re := by
      congr 1
      simp only [← integral_finsetSum _ (fun j _ => hC j _),
        ← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hC j i))]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [F,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp [hd]; simp only [← Complex.ofReal_pow,Complex.ofReal_re]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Complex Real Finset Set OMA.X_mo_364960

/-- The q-power bound for a finite independent-phase sum with arbitrary
fixed coefficients, valid at q=1 as well as above it. -/
theorem finite_phase_power_le {ι : Type*} [Fintype ι] (c : ι → ℂ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    (∫ x : ι → Torus, ‖∑ i, c i*phase (x i)‖^q ∂(Measure.pi fun _ : ι => σ)) ≤
      (∑ i, ‖c i‖^2)^(q/2) := by
  let μ := Measure.pi (fun _ : ι => σ)
  let F (x : ι → Torus) := ∑ i, c i * phase (x i)
  have hF : Continuous F := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (phase_continuous.comp (continuous_apply i)))
  let G (x : ι → Torus) : ℝ := ‖F x‖^2
  have hG : Continuous G := hF.norm.pow 2
  have hpow : Continuous fun a : ℝ => a^(q/2) := Real.continuous_rpow_const (by linarith)
  have hI : Integrable G μ :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hII : Integrable (fun x => G x^(q/2)) μ :=
    (hpow.comp hG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := (Real.concaveOn_rpow (p:=q/2) (by linarith) (by linarith)).le_map_integral
    hpow.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun x : ι → Torus => show 0 ≤ G x by dsimp [G]; positivity))
    hI hII
  have hleft : (fun x => G x^(q/2)) = fun x => ‖F x‖^q := by
    funext x
    change ((‖F x‖^2 : ℝ)^(q/2))=‖F x‖^q
    rw [←Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    norm_num
    ring
  rw [hleft] at e
  have hright : (∫ x, G x ∂μ) = ∑ i, ‖c i‖^2 := finite_phase_second_moment c
  rw [hright] at e
  exact e

/-- Independent phases turn any integrable pointwise envelope for the
quadratic coefficient mass into an unconditional q-moment bound. -/
theorem mixed_phase_power_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} [SFinite ν] (c : Ω → ι → ℂ) (B : Ω → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hi : Integrable (fun y : Ω × (ι → Torus) => ‖∑ i, c y.1 i*phase (y.2 i)‖^q)
      (ν.prod (Measure.pi fun _ : ι => σ)))
    (hB : Integrable (fun w => (B w)^(q/2)) ν)
    (he : ∀ᵐ w ∂ν, ∑ i, ‖c w i‖^2 ≤ B w) :
    (∫ y : Ω × (ι → Torus), ‖∑ i, c y.1 i*phase (y.2 i)‖^q
      ∂ν.prod (Measure.pi fun _ : ι => σ)) ≤ ∫ w, B w^(q/2) ∂ν := by
  rw [integral_prod _ hi]
  refine integral_mono_ae hi.integral_prod_left hB ?_
  exact he.mono fun w hw =>
    (finite_phase_power_le (c w) hq0 hq2).trans
      (Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hw (by linarith))

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped ENNReal

noncomputable def phaseFinite {Ω ι : Type*} [Fintype ι] (c : Ω → ι → ℂ)
    (w : Ω × (ι → Torus)) : ℂ := ∑ i, c w.1 i*phase (w.2 i)

set_option maxHeartbeats 1500000 in
/-- A finite combination of independent uniform phases is integrable at the
exponent q and its moment is controlled by the integral of its quadratic
envelope. The coefficient and cutoff can depend on the whole base variable. -/
theorem finite_phase_power_transport {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} [SFinite ν] (Z : Torus → Ω × (ι → Torus))
    (hZ : MeasurePreserving Z σ (ν.prod (Measure.pi fun _ : ι => σ)))
    (c : Ω → ι → ℂ) (hc : ∀ i, Measurable (fun w => c w i))
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)]
    (B : Ω → ℝ) (hB : Integrable B ν)
    (he : ∀ᵐ w ∂ν, (∑ i, ‖c w i‖^2)^(q/2) ≤ B w) :
    ∃ hF : MemLp (phaseFinite c ∘ Z) (ENNReal.ofReal q) σ,
      ‖hF.toLp (phaseFinite c ∘ Z)‖^q ≤ ∫ w, B w ∂ν := by
  classical
  let μ := Measure.pi (fun _ : ι => σ)
  let H := phaseFinite c
  let G (w : Ω × (ι → Torus)) := ‖H w‖^q
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hH : Measurable H := Finset.measurable_sum _ fun i _ =>
    ((hc i).comp measurable_fst).mul (phase_continuous.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd))
  have hG : Measurable G := (Real.continuous_rpow_const hq0.le).measurable.comp hH.norm
  have hG0 (w : Ω × (ι → Torus)) : 0 ≤ G w := Real.rpow_nonneg (norm_nonneg _) _
  have hCe (w : Ω) : (∫ z, G (w,z) ∂μ) ≤ (∑ i, ‖c w i‖^2)^(q/2) :=
    finite_phase_power_le (c w) hq0.le hq2
  have hGe : ∀ᵐ w ∂ν, (∫ z, ‖G (w,z)‖ ∂μ) ≤ B w := by
    filter_upwards [he] with w hw
    simpa only [Real.norm_of_nonneg (hG0 _)] using (hCe w).trans hw
  have hI : Integrable G (ν.prod μ) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun w => ?_,?_⟩
    · have hC : Continuous (fun z : ι → Torus => H (w,z)) :=
        continuous_finsetSum _ fun i _ => by
          change Continuous (fun z : ι → Torus => c w i * phase (z i))
          exact continuous_const.mul (phase_continuous.comp (continuous_apply i))
      exact ((Real.continuous_rpow_const hq0.le).comp hC.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · refine hB.mono' hG.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hGe] with w hw
      simpa only [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg (G (w,z))))] using hw
  have hFi : Integrable (fun x => G (Z x)) σ := hZ.integrable_comp_of_integrable hI
  have hF : MemLp (H ∘ Z) (ENNReal.ofReal q) σ := by
    apply (integrable_norm_rpow_iff (hH.comp hZ.measurable).aestronglyMeasurable
      (by simp [hq0]) ENNReal.ofReal_ne_top).mp
    simpa only [Function.comp_def,ENNReal.toReal_ofReal hq0.le] using hFi
  refine ⟨hF,?_⟩
  rw [norm_toLp_power hq0]
  change (∫ x, G (Z x) ∂σ) ≤ _
  have hm : (∫ x, G (Z x) ∂σ)=(∫ v, G v ∂ν.prod μ) :=
    by
      rw [←hZ.map_eq]
      exact (integral_map (μ:=σ) hZ.measurable.aemeasurable (f:=G) hG.aestronglyMeasurable).symm
  rw [hm,integral_prod _ hI]
  refine integral_mono_ae hI.integral_prod_left hB ?_
  filter_upwards [he] with w hw
  exact (hCe w).trans hw

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960

/-- An almost-sure finite random cutoff can be clipped at deterministic
levels, and uniform moment estimates pass to the exact cutoff by Fatou. -/
theorem moment_bound_of_eventually_exact {q C : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] {F : ℕ → Torus → ℂ}
    {g : Torus → ℂ} (hg : AEStronglyMeasurable g σ)
    (hm : ∀ n, MemLp (F n) (ENNReal.ofReal q) σ)
    (h : ∀ᵐ x ∂σ, ∀ᶠ n in atTop, F n x=g x)
    (hB : ∀ n, ‖(hm n).toLp (F n)‖^q ≤ C) :
    ∃ hgm : MemLp g (ENNReal.ofReal q) σ, ‖hgm.toLp g‖^q ≤ C := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hC : 0 ≤ C := (Real.rpow_nonneg (norm_nonneg _) _).trans (hB 0)
  let K (z : ℂ) := ENNReal.ofReal (‖z‖^q)
  have hK : Continuous K := ENNReal.continuous_ofReal.comp
    ((Real.continuous_rpow_const hq0.le).comp continuous_norm)
  have hB' (n : ℕ) : (∫⁻ x, K (F n x) ∂σ) ≤ ENNReal.ofReal C := by
    have e : Integrable (fun x => ‖F n x‖^q) σ := by
      simpa only [ENNReal.toReal_ofReal hq0.le] using (hm n).integrable_norm_rpow'
    exact (ofReal_integral_eq_lintegral_ofReal e
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal ((norm_toLp_power hq0 _ (hm n)).symm ▸ hB n))
  have hL : (∫⁻ x, K (g x) ∂σ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun n => K (F n x)) atTop ∂σ := by
        apply lintegral_congr_ae
        filter_upwards [h] with x hx
        have he : (fun n => K (F n x)) =ᶠ[atTop] (fun _ => K (g x)) :=
          hx.mono fun n hn => congrArg K hn
        rw [Filter.liminf_congr he,liminf_const]
      _ ≤ liminf (fun n => ∫⁻ x, K (F n x) ∂σ) atTop :=
        lintegral_liminf_le' fun n => hK.measurable.comp_aemeasurable (hm n).aestronglyMeasurable.aemeasurable
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall hB')
  have hi : Integrable (fun x => ‖g x‖^q) σ := by
    refine ⟨(Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hg.norm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he (x : Torus) : ‖‖g x‖^q‖=‖g x‖^q :=
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    simp_rw [he]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  have hgm : MemLp g (ENNReal.ofReal q) σ := by
    apply (integrable_norm_rpow_iff hg (by simp [hq0]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq0.le] using hi
  refine ⟨hgm,?_⟩
  rw [norm_toLp_power hq0]
  refine (ENNReal.ofReal_le_ofReal_iff hC).mp ?_
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).le.trans hL

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset
open scoped ProbabilityTheory

/-- The complex Poisson generating function obtained from the pinned
probability mass and the exponential series. -/
theorem poisson_complex_power_mean (r : NNReal) (a : ℂ) :
    (∫ n : ℕ, a^n ∂poissonMeasure r) = Complex.exp ((r:ℂ)*(a-1)) := by
  rw [integral_poissonMeasure]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_natCast]
  calc
    _ = ∑' n : ℕ, Complex.exp (-(r:ℂ)) * (((r:ℂ)*a)^n / (n.factorial:ℂ)) := by
      congr with n
      rw [mul_pow]
      ring
    _ = Complex.exp (-(r:ℂ)) * Complex.exp ((r:ℂ)*a) := by
      rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*a)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by rw [←Complex.exp_add]; congr 1; ring

/-- A product of an independent Poisson number of iid complex weights in the
closed unit disk has expectation exp(rate * (mean weight - 1)). This gives
the finite-window characteristic function for exponential weights. -/
theorem poisson_piece_characteristic {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (r : NNReal)
    (w : X → ℂ) (hw : Measurable w) (hb : ∀ x, ‖w x‖ ≤ 1) :
    (∫ z : ℕ × (ℕ → X), ∏ i ∈ range z.1, w (z.2 i)
      ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => μ)) =
    Complex.exp ((r:ℂ)*((∫ x, w x ∂μ)-1)) := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let f (z : ℕ × (ℕ → X)) := ∏ i ∈ range z.1, w (z.2 i)
  have hfm : Measurable f :=
    measurable_from_prod_countable_right (fun n =>
      Finset.measurable_prod (range n) fun i _ => hw.comp (measurable_pi_apply i))
  have hfb (z : ℕ × (ℕ → X)) : ‖f z‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hb _)
  have hfI : Integrable f ((poissonMeasure r).prod ν) :=
    (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall hfb)
  change (∫ z, f z ∂(poissonMeasure r).prod ν)=_
  rw [integral_prod f hfI]
  have hprod (n : ℕ) : (∫ y : ℕ → X, f (n,y) ∂ν) = (∫ x, w x ∂μ)^n := by
    have independent : iIndepFun (fun i (y : ℕ → X) => w (y i)) ν :=
      iIndepFun_infinitePi (fun _ : ℕ => hw)
    have hh (i : Fin n) : (∫ y : ℕ → X, w (y i.val) ∂ν) = ∫ x, w x ∂μ := by
      have h := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i.val
      rw [←integral_map h.measurable.aemeasurable hw.aestronglyMeasurable,h.map_eq]
    have hi : iIndepFun (fun (i : Fin n) (y : ℕ → X) => w (y i.val)) ν :=
      independent.precomp Fin.val_injective
    have he := hi.integral_fun_prod_eq_prod_integral (fun i =>
      (hw.comp (measurable_pi_apply i.val)).aestronglyMeasurable)
    simp only [hh,prod_const,card_univ,Fintype.card_fin] at he
    rw [←he]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y =>
      (Fin.prod_univ_eq_prod_range (fun i => w (y i)) n).symm
  simp_rw [hprod]
  exact poisson_complex_power_mean r _

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped ENNReal

noncomputable def phasePrefix {Ω : Type*} (c : Ω → ℕ → ℂ)
    (k : Ω → ℕ) (z : Ω × (ℕ → Torus)) : ℂ :=
  ∑ i ∈ range (k z.1), c z.1 i*phase (z.2 i)

theorem phasePrefix_measurable {Ω : Type*} [MeasurableSpace Ω] {c : Ω → ℕ → ℂ}
    (hc : ∀ i, Measurable (fun w => c w i)) {k : Ω → ℕ} (hk : Measurable k) :
    Measurable (phasePrefix c k) := by
  have e : Measurable (fun v : ℕ × (Ω × (ℕ → Torus)) =>
    ∑ i ∈ range v.1, c v.2.1 i*phase (v.2.2 i)) :=
    measurable_from_prod_countable_right (fun n =>
      Finset.measurable_sum (range n) (fun i _ => ((hc i).comp measurable_fst).mul
        (phase_continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd))))
  exact e.comp ((hk.comp measurable_fst).prodMk measurable_id)

private theorem range_mask_eq_sum (g : ℕ → ℂ) (K M : ℕ) :
    (∑ i ∈ range M, if i < K then g i else 0) = ∑ i ∈ range (min K M), g i := by
  classical
  rw [←Finset.sum_filter]
  congr 1
  ext i
  simp only [mem_filter,Finset.mem_range,lt_min_iff,and_comm]

set_option maxHeartbeats 900000 in
/-- The difference of two arbitrary finite prefixes is controlled by
the conditional square mass where their selected slots differ. An
unbounded random cutoff is first clipped and then untruncated. -/
theorem phasePrefix_difference_bound {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν]
    (Z : Torus → Ω × (ℕ → Torus))
    (hZ : MeasurePreserving Z σ (ν.prod (Measure.infinitePi fun _ : ℕ => σ)))
    (c : Ω → ℕ → ℂ) (hc : ∀ i, Measurable (fun w => c w i))
    (n m : Ω → ℕ) (hn : Measurable n) (hm : Measurable m)
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)]
    (B : Ω → ℝ) (hB : Integrable B ν)
    (he : ∀ᵐ w ∂ν, ∀ M : ℕ,
      (∑ i ∈ range M, ‖(if i < n w then c w i else 0)-(if i < m w then c w i else 0)‖^2)^(q/2) ≤ B w) :
    let F (x : Torus) := phasePrefix c n (Z x)-phasePrefix c m (Z x)
    ∃ hF : MemLp F (ENNReal.ofReal q) σ, ‖hF.toLp F‖^q ≤ ∫ w, B w ∂ν := by
  classical
  intro F
  let e (M : ℕ) (z : Ω × (ℕ → Torus)) :=
    (z.1,(range M).restrict z.2)
  have hR (M : ℕ) : MeasurePreserving ((range M).restrict : (ℕ → Torus) → (range M → Torus))
      (Measure.infinitePi fun _ : ℕ => σ) (Measure.pi fun _ : range M => σ) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have p (M : ℕ) := ((MeasurePreserving.id ν).prod (hR M)).comp hZ
  let c' (M : ℕ) (w : Ω) (i : range M) :=
    (if (i:ℕ) < n w then c w i else 0)-(if (i:ℕ) < m w then c w i else 0)
  have hc' (M : ℕ) (i : range M) : Measurable (fun w => c' M w i) := by
    exact ((hc i).ite (measurableSet_lt measurable_const hn) measurable_const).sub
      ((hc i).ite (measurableSet_lt measurable_const hm) measurable_const)
  let G (M : ℕ) := phaseFinite (c' M) ∘ e M ∘ Z
  have he' (M : ℕ) : ∀ᵐ w ∂ν, (∑ i : range M, ‖c' M w i‖^2)^(q/2) ≤ B w := by
    filter_upwards [he] with w hw
    change (∑ i ∈ (range M).attach, ‖(if (i:ℕ) < n w then c w i else 0)-
      (if (i:ℕ) < m w then c w i else 0)‖^2)^(q/2) ≤ B w
    rw [Finset.sum_attach _ (fun i : ℕ => ‖(if i < n w then c w i else 0)-(if i < m w then c w i else 0)‖^2)]
    exact hw M
  have hG (M : ℕ) : ∃ hG : MemLp (G M) (ENNReal.ofReal q) σ,
    ‖hG.toLp (G M)‖^q ≤ ∫ w, B w ∂ν :=
    finite_phase_power_transport (e M ∘ Z) (p M) (c' M) (hc' M) hq hq2 B hB (he' M)
  choose hMem hPow using hG
  refine moment_bound_of_eventually_exact hq
    (((phasePrefix_measurable hc hn).sub (phasePrefix_measurable hc hm)).comp hZ.measurable).aestronglyMeasurable
    hMem ?_ hPow
  refine Eventually.of_forall fun x => eventually_atTop.mpr ⟨max (n (Z x).1) (m (Z x).1),?_⟩
  intro M hM
  have hnm : n (Z x).1 ≤ M := (le_max_left _ _).trans hM
  have hmm : m (Z x).1 ≤ M := (le_max_right _ _).trans hM
  let z := Z x
  change G M x = phasePrefix c n z-phasePrefix c m z
  have hpiece (K : ℕ) (hKM : K ≤ M) :
      (∑ i : range M, (if (i:ℕ) < K then c z.1 i else 0)*phase (z.2 i)) =
        ∑ i ∈ range K, c z.1 i*phase (z.2 i) := by
    simp_rw [ite_mul,zero_mul]
    change (∑ i ∈ (range M).attach, if (i:ℕ) < K then c z.1 i*phase (z.2 i) else 0) = _
    rw [Finset.sum_attach _ (fun i : ℕ => if i < K then c z.1 i*phase (z.2 i) else 0),
      range_mask_eq_sum,min_eq_left hKM]
  change (∑ i : range M,
    ((if (i:ℕ) < n z.1 then c z.1 i else 0)-(if (i:ℕ) < m z.1 then c z.1 i else 0))*phase (z.2 i)) = _
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [hpiece _ hnm,hpiece _ hmm]
  rfl

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Finset
open scoped ENNReal

/-- Finite expected nonnegative intensity gives almost-sure summability of
the real weights and integrability of their full real sum. -/
theorem integrable_tsum_of_finite_intensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : ℕ → Ω → ℝ) (hg : ∀ j, Measurable (g j)) (h0 : ∀ j x, 0 ≤ g j x)
    (hfin : (∫⁻ x, ∑' j, ENNReal.ofReal (g j x) ∂μ)<∞) :
    (∀ᵐ x ∂μ, Summable (fun j => g j x)) ∧ Integrable (fun x => ∑' j, g j x) μ := by
  let W (x : Ω) := ∑' j, ENNReal.ofReal (g j x)
  have hm : Measurable W := Measurable.tsum (fun j => (hg j).ennreal_ofReal)
  have hfinite : ∀ᵐ x ∂μ, W x<∞ := ae_lt_top hm hfin.ne
  have hs : ∀ᵐ x ∂μ, Summable (fun j => g j x) := hfinite.mono fun x hx =>
    summable_of_sum_range_le (fun j => h0 j x) fun n => by
      apply (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => h0 j x)]
      exact ENNReal.sum_le_tsum (Finset.range n)
  refine ⟨hs,⟨(Measurable.tsum hg).aestronglyMeasurable,?_⟩⟩
  rw [hasFiniteIntegral_iff_norm]
  have hsame : (fun x => ENNReal.ofReal ‖∑' j, g j x‖) =ᵐ[μ] W :=
    hs.mono fun x hx => by
      change ENNReal.ofReal ‖∑' j, g j x‖ = ∑' j, ENNReal.ofReal (g j x)
      rw [Real.norm_of_nonneg (tsum_nonneg fun j => h0 j x),ENNReal.ofReal_tsum_of_nonneg (fun j => h0 j x) hx]
  rwa [lintegral_congr_ae hsame]

end Hist06.Hardy

namespace Hist06.Hardy
open Real Finset Filter
open scoped Topology

private theorem finset_rpow_subadditive {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r≠0) :
    (∑ i ∈ s, a i)^r ≤ ∑ i ∈ s, (a i)^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (ha i) (sum_nonneg fun k _ => ha k) hr0 hr1).trans
      (add_le_add le_rfl ih)

/-- Summability of the low powers controls the near-origin quadratic
terms. Linear summability controls the remaining terms at large times. -/
theorem summable_quadratic_with_power_bound (u v : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hs : Summable (fun n => (u n)^r)) (ht : Summable v) :
    Summable (u+v) ∧ (∑' n, (u n+v n))^r ≤ (∑' n, (u n)^r)+1+(∑' n, v n) := by
  let C := ∑' n, (u n)^r
  let D := ∑' n, v n
  have hC : 0 ≤ C := tsum_nonneg fun _ => Real.rpow_nonneg (hu _) _
  have hD : 0 ≤ D := tsum_nonneg hv
  have hbound (n : ℕ) : (∑ i ∈ range n, u i)^r ≤ C :=
    (finset_rpow_subadditive _ u hu hr0.le hr1 hr0.ne').trans
      (hs.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (hu i) _))
  have huS : Summable u := summable_of_sum_range_le hu fun n => by
    have e := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ => hu i) _)
      (hbound n) (one_div_nonneg.mpr hr0.le)
    rwa [←Real.rpow_mul (sum_nonneg fun i _ => hu i),one_div,mul_inv_cancel₀ hr0.ne',Real.rpow_one] at e
  have hh : (∑' n, u n)^r ≤ C := by
    have hl := ((Real.continuous_rpow_const hr0.le).continuousAt.tendsto.comp
      (huS.hasSum.tendsto_sum_nat))
    exact le_of_tendsto hl (Eventually.of_forall hbound)
  have hDpow : D^r ≤ 1+D := by
    rcases le_or_gt D 1 with h|h
    · have e := Real.rpow_le_one hD h hr0.le
      linarith
    · have e := Real.rpow_le_self_of_one_le h.le hr1
      linarith
  refine ⟨huS.add ht,?_⟩
  rw [show (∑' n, (u n+v n)) = (∑' n, u n)+D from huS.tsum_add ht]
  have huN : 0 ≤ (∑' n, u n) := tsum_nonneg hu
  have hsum := Real.rpow_add_le_add_rpow huN hD hr0.le hr1
  exact hsum.trans (by linarith)

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Set Real
open scoped ENNReal

private theorem integrable_intensity_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : ℕ → Ω → ℝ) (hT : ∀ j, Measurable (T j))
    (hSum : ∀ W : ℝ → ENNReal, Measurable W →
      (∫⁻ x, ∑' j, W (T j x) ∂μ) = ∫⁻ t in Ioi (0:ℝ), W t)
    {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ t, 0 ≤ g t)
    (hI : IntegrableOn g (Ioi (0:ℝ))) :
    (∀ᵐ x ∂μ, Summable (fun j => g (T j x))) ∧
      Integrable (fun x => ∑' j, g (T j x)) μ := by
  refine integrable_tsum_of_finite_intensity (fun j x => g (T j x))
    (fun j => hg.comp (hT j)) (fun _ x => h0 _) ?_
  rw [hSum _ hg.ennreal_ofReal,
    ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall h0)]
  exact ENNReal.ofReal_lt_top

/-- The square mass of the Poisson amplitudes is summable almost surely.
The q/2 power has an integrable majorant for q < p < 2. -/
theorem quadratic_mass_of_intensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (T : ℕ → Ω → ℝ) (hT : ∀ j, Measurable (T j)) (hP : ∀ j x, 0 < T j x)
    (hSum : ∀ W : ℝ → ENNReal, Measurable W →
      (∫⁻ x, ∑' j, W (T j x) ∂μ) = ∫⁻ t in Ioi (0:ℝ), W t)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp2 : p < 2) :
    ∃ D : Ω → ℝ, Integrable D μ ∧
      ∀ᵐ x ∂μ, Summable (fun j => (T j x)^(-(2/p))) ∧
        (∑' j, (T j x)^(-(2/p)))^(q/2) ≤ D x := by
  have hp0 : 0 < p := hq0.trans hqp
  let a (t : ℝ) := (Ioc (0:ℝ) 1).indicator (fun t => t^(-(2/p))) t
  let b (t : ℝ) := (Ioi (1:ℝ)).indicator (fun t => t^(-(2/p))) t
  let a' (t : ℝ) := (Ioc (0:ℝ) 1).indicator (fun t => t^(-(q/p))) t
  have ha : ∀ t, 0 ≤ a t := indicator_nonneg (s:=Ioc (0:ℝ) 1)
    (fun _ ht => Real.rpow_nonneg ht.1.le _)
  have hb : ∀ t, 0 ≤ b t := indicator_nonneg (s:=Ioi (1:ℝ))
    (fun _ ht => Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  have ha' : ∀ t, 0 ≤ a' t := indicator_nonneg (s:=Ioc (0:ℝ) 1)
    (fun _ ht => Real.rpow_nonneg ht.1.le _)
  have hap (t : ℝ) : a t^(q/2)=a' t := by
    by_cases ht : t∈Ioc (0:ℝ) 1
    · simp only [a,a',indicator_of_mem ht]
      rw [←Real.rpow_mul ht.1.le]
      congr 1
      ring
    · simp only [a,a',indicator_of_notMem ht,Real.zero_rpow (half_pos hq0).ne']
  have hab (t : ℝ) (ht : 0 < t) : a t+b t=t^(-(2/p)) := by
    rcases le_or_gt t 1 with he|he
    · have ha0 : t∈Ioc (0:ℝ) 1 := ⟨ht,he⟩
      have hb0 : t∉Ioi (1:ℝ) := not_lt_of_ge he
      simp only [a,b,indicator_of_mem ha0,indicator_of_notMem hb0,add_zero]
    · have ha0 : t∉Ioc (0:ℝ) 1 := fun h => (not_le_of_gt he) h.2
      have hb0 : t∈Ioi (1:ℝ) := he
      simp only [a,b,indicator_of_notMem ha0,indicator_of_mem hb0,zero_add]
  have hma' : Measurable a' := (show Measurable (fun t : ℝ => t^(-(q/p))) by fun_prop).indicator measurableSet_Ioc
  have hmb : Measurable b := (show Measurable (fun t : ℝ => t^(-(2/p))) by fun_prop).indicator measurableSet_Ioi
  have hIa : Integrable a' (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [(div_lt_one hp0).mpr hqp])))
  have hIb : Integrable b (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by linarith [(one_lt_div hp0).mpr hp2]) zero_lt_one)
  obtain ⟨hSa,hA⟩ := integrable_intensity_weight T hT hSum hma' ha' (hIa.mono_measure Measure.restrict_le_self)
  obtain ⟨hSb,hB⟩ := integrable_intensity_weight T hT hSum hmb hb (hIb.mono_measure Measure.restrict_le_self)
  let D (x : Ω) := (∑' j, a' (T j x))+1+∑' j, b (T j x)
  refine ⟨D,(hA.add (integrable_const 1)).add hB,?_⟩
  filter_upwards [hSa,hSb] with x hSa hSb
  have hSa' : Summable (fun j => (a (T j x))^(q/2)) := by simpa only [hap] using hSa
  have h := summable_quadratic_with_power_bound (fun j => a (T j x)) (fun j => b (T j x))
    (fun _ => ha _) (fun _ => hb _) (half_pos hq0) (by linarith) hSa' hSb
  have he : (fun j => a (T j x))+(fun j => b (T j x)) =
      (fun j => (T j x)^(-(2/p))) := funext fun j => hab _ (hP j x)
  refine ⟨he ▸ h.1,?_⟩
  simpa only [hab _ (hP _ x),hap,D] using h.2

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Finset Set Real
open scoped Topology

/-- Exact tail powers work for deterministic prefix cutoffs and for the
random number of points in the first K windows. -/
theorem dominated_power_tails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ℕ → Ω → ℝ) (ha : ∀ i, Measurable (a i)) (ha0 : ∀ i x, 0 ≤ a i x)
    (k : ℕ → Ω → ℕ) (hk : ∀ n, Measurable (k n)) {r : ℝ} (hr : 0 < r)
    (D : Ω → ℝ)
    (haD : ∀ᵐ x ∂μ, Summable (fun i => a i x) ∧ (∑' i, a i x)^r ≤ D x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => k n x) atTop atTop) :
    let B (n : ℕ) (x : Ω) := (∑' i : ℕ, a (i+k n x) x)^r
    (∀ n, Measurable (B n)) ∧ (∀ n, ∀ᵐ x ∂μ, 0 ≤ B n x ∧ B n x ≤ D x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 0)) := by
  intro B
  refine ⟨?_,?_,?_⟩
  · intro n
    have h (i : ℕ) : Measurable (fun x => a (i+k n x) x) := by
      have hm : Measurable (fun y : ℕ × Ω => a (i+y.1) y.2) :=
        measurable_from_prod_countable_right (fun j => ha (i+j))
      exact hm.comp ((hk n).prodMk measurable_id)
    exact (Real.continuous_rpow_const hr.le).measurable.comp (Measurable.tsum h)
  · intro n
    filter_upwards [haD] with x hx
    have hs : (∑ i ∈ range (k n x), a i x)+(∑' i, a (i+k n x) x) = ∑' i, a i x :=
      hx.1.sum_add_tsum_nat_add (k n x)
    have he : (∑' i, a (i+k n x) x) ≤ ∑' i, a i x := by
      rw [←hs]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => ha0 i x)
    exact ⟨Real.rpow_nonneg (tsum_nonneg fun _ => ha0 _ x) _,
      (Real.rpow_le_rpow (tsum_nonneg fun _ => ha0 _ x) he hr.le).trans hx.2⟩
  · filter_upwards [haD,ht] with x hs hkx
    have hpart := hs.1.hasSum.tendsto_sum_nat
    have he (N : ℕ) : (∑' i, a (i+N) x)=(∑' i, a i x)-(∑ i ∈ range N, a i x) := by
      have h := hs.1.sum_add_tsum_nat_add N
      linarith only [h]
    have htail : Tendsto (fun N => ∑' i, a (i+N) x) atTop (𝓝 0) := by
      simp_rw [he]
      have hconst : Tendsto (fun _ : ℕ => ∑' i, a i x) atTop (𝓝 (∑' i, a i x)) :=
        tendsto_const_nhds
      simpa only [sub_self] using hconst.sub hpart
    simpa only [Function.comp_def,B,Real.zero_rpow hr.ne'] using
      (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp (htail.comp hkx)

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960

private theorem square_mask_le {Ω : Type*} (c : Ω → ℕ → ℂ)
    (a : Ω → ℕ → ℝ) (w : Ω) (hca : ∀ i, ‖c w i‖^2 ≤ a w i) {n m M N : ℕ}
    (hN : N ≤ n ∧ N ≤ m) (ha : ∀ i, 0 ≤ a w i) (hS : Summable (a w)) :
    (∑ i ∈ range M, ‖(if i < n then c w i else 0)-(if i < m then c w i else 0)‖^2)
      ≤ ∑' i, a w (i+N) := by
  classical
  let f (i : ℕ) := ‖(if i < n then c w i else 0)-(if i < m then c w i else 0)‖^2
  have hzero (i : ℕ) (hi : i < N) : f i=0 := by
    simp [f,if_pos (hi.trans_le hN.1),if_pos (hi.trans_le hN.2)]
  have hle (i : ℕ) : f i ≤ a w i := by
    by_cases hn : i < n <;> by_cases hm : i < m <;>
      simp only [f,hn,hm,if_true,if_false,sub_self,sub_zero,zero_sub,norm_zero,norm_neg,zero_pow (by decide : (2:ℕ)≠0)]
    all_goals first | exact ha i | exact hca i
  let s := range (M-N)
  have hSe : range M = range (min N M) ∪ s.image (fun i => i+N) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_image,lt_min_iff,s]
    constructor
    · intro hi
      by_cases hiN : i < N
      · exact Or.inl ⟨hiN,hi⟩
      · exact Or.inr ⟨i-N,by omega,by omega⟩
    · rintro (⟨-,hi⟩|⟨j,hj,rfl⟩) <;> omega
  have hDisj : Disjoint (range (min N M)) (s.image fun i => i+N) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi h'
    simp only [Finset.mem_range,lt_min_iff] at hi
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp h'
    omega
  calc
    _ = ∑ i ∈ s, f (i+N) := by
      change (∑ i ∈ range M, f i) = _
      rw [hSe,sum_union hDisj,sum_image (fun x _ y _ h => Nat.add_right_cancel h)]
      have h := sum_eq_zero (s:=range (min N M)) (f:=f)
        (fun i hi => hzero i ((Finset.mem_range.mp hi).trans_le (min_le_left _ _)))
      rw [h,zero_add]
    _ ≤ ∑ i ∈ s, a w (i+N) := sum_le_sum fun i _ => hle (i+N)
    _ ≤ ∑' i, a w (i+N) := ((summable_nat_add_iff N).mpr hS).sum_le_tsum _ (fun i _ => ha _)

set_option maxHeartbeats 700000 in
/-- A shared quadratic mass estimate controls differences of deterministic
prefixes and random-window prefixes after raising to the moment power. -/
theorem phasePrefix_tail_control {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν]
    (Z : Torus → Ω × (ℕ → Torus))
    (hZ : MeasurePreserving Z σ (ν.prod (Measure.infinitePi fun _ : ℕ => σ)))
    (c : Ω → ℕ → ℂ) (hc : ∀ i, Measurable (fun w => c w i))
    (a : Ω → ℕ → ℝ) (hca : ∀ᵐ w ∂ν, ∀ i, ‖c w i‖^2 ≤ a w i)
    (ha : ∀ w i, 0 ≤ a w i)
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)]
    (N : ℕ) (n m : Ω → ℕ) (hn : Measurable n) (hm : Measurable m)
    (hnm : ∀ w, N ≤ n w ∧ N ≤ m w)
    (hS : ∀ᵐ w ∂ν, Summable (a w))
    (hI : Integrable (fun w => (∑' i, a w (i+N))^(q/2)) ν) :
    let F (x : Torus) := phasePrefix c n (Z x)-phasePrefix c m (Z x)
    ∃ hF : MemLp F (ENNReal.ofReal q) σ,
      ‖hF.toLp F‖^q ≤ ∫ w, (∑' i, a w (i+N))^(q/2) ∂ν := by
  refine phasePrefix_difference_bound Z hZ c hc n m hn hm hq hq2 _ hI ?_
  filter_upwards [hS,hca] with w hw hcaw
  intro M
  apply Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) ?_ (by linarith)
  exact square_mask_le c a w hcaw (hnm w) (ha w) hw

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Complex Real Filter Set OMA.X_mo_364960
open scoped Topology

/-- A dominated family of pointwise quadratic-tail bounds is sufficient for
strong convergence of the phase-randomized sums. The bound is stated after
conditional integration and works for any base measure. -/
theorem lp_cauchy_of_dominated_power_tail {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] (F : ℕ → Lp ℂ (ENNReal.ofReal q) σ)
    (B : ℕ → Ω → ℝ) (D : Ω → ℝ) (hD : Integrable D ν)
    (hB : ∀ n, AEStronglyMeasurable (B n) ν)
    (hbound : ∀ n, ∀ᵐ x ∂ν, 0 ≤ B n x ∧ B n x ≤ D x)
    (hzero : ∀ᵐ x ∂ν, Tendsto (fun n => B n x) atTop (𝓝 0))
    (hpow : ∀ n m N : ℕ, N ≤ n → N ≤ m → ‖F n-F m‖^q ≤ ∫ x, B N x ∂ν) :
    CauchySeq F := by
  have hq0 := zero_lt_one.trans_le hq
  have hreal : Tendsto (fun n => ∫ x, B n x ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ:=ν) (F:=B) (f:=fun _ => (0:ℝ)) D (Eventually.of_forall hB)
      (Eventually.of_forall fun n => (hbound n).mono fun x hx => by
        rw [Real.norm_of_nonneg hx.1]; exact hx.2) hD hzero
  let b (n : ℕ) := (∫ x, B n x ∂ν)^(1/q)
  have hNonneg (n : ℕ) : 0 ≤ ∫ x, B n x ∂ν := integral_nonneg_of_ae ((hbound n).mono fun _ h => h.1)
  refine cauchySeq_iff_le_tendsto_0.mpr ⟨b,fun n => Real.rpow_nonneg (hNonneg n) _,?_,?_⟩
  · intro n m N hn hm
    rw [dist_eq_norm]
    have he := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hpow n m N hn hm)
      (one_div_nonneg.mpr hq0.le)
    rw [←Real.rpow_mul (norm_nonneg _),one_div,mul_inv_cancel₀ hq0.ne',Real.rpow_one] at he
    simpa only [b,one_div] using he
  · simpa only [Function.comp_def,b,Real.zero_rpow (one_div_pos.mpr hq0).ne'] using
      (Real.continuous_rpow_const (one_div_pos.mpr hq0).le).continuousAt.tendsto.comp hreal

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Set OMA.X_mo_364960

private abbrev I0 := Set.Icc (0:ℝ) 1

/-- Circle Haar realizes any probability measure on a nonempty
standard Borel space, without a separate digit-splitting lemma. -/
theorem circle_realizes_probability {Y : Type*} [Nonempty Y] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∃ f : Torus → Y, MeasurePreserving f σ μ := by
  let rep := AddCircle.measurableEquivIoc (1:ℝ) (0:ℝ)
  let unit (x : Torus) : I0 := ⟨(rep x).val,(rep x).property.1.le,by
    simpa only [zero_add] using (rep x).property.2⟩
  have hm : Measurable unit := rep.measurable.subtype_coe.subtype_mk
  have hrep : MeasurePreserving rep σ
      ((volume : Measure ℝ).comap Subtype.val) := by
    refine ⟨rep.measurable,?_⟩
    have hnorm : (volume : Measure Torus) = σ := by
      simpa only [ENNReal.ofReal_one,one_smul] using
        (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
    change Measure.map (AddCircle.equivIoc (1:ℝ) 0) σ = _
    rw [←hnorm]
    exact (AddCircle.measurePreserving_equivIoc (1:ℝ) (a:=0)).map_eq
  have hu : MeasurePreserving unit σ (volume : Measure I0) := by
    refine ⟨hm,unitInterval.measurableEmbedding_coe.map_injective ?_⟩
    rw [unitInterval.measurePreserving_coe.map_eq, Measure.map_map measurable_subtype_coe hm]
    change σ.map ((fun x : Ioc (0:ℝ) (0+1) => x.val) ∘ rep) = volume.restrict (Icc 0 1)
    rw [← Measure.map_map measurable_subtype_coe rep.measurable,hrep.map_eq,
      map_comap_subtype_coe measurableSet_Ioc]
    exact Measure.restrict_congr_set (by simpa only [zero_add] using
      (Ioc_ae_eq_Icc (μ:=(volume : Measure ℝ)) (a:=0) (b:=1)))
  obtain ⟨F,hF,hFM⟩ := μ.exists_measurable_map_eq
  exact ⟨F ∘ unit, (show MeasurePreserving F volume μ from ⟨hF,hFM⟩).comp hu⟩

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Finset Set

def prefixCount (N : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, N i

private theorem prefixCount_succ (N : ℕ → ℕ) (k : ℕ) :
    prefixCount N (k+1) = prefixCount N k + N k := sum_range_succ N k

private theorem prefixCount_mono (N : ℕ → ℕ) : Monotone (prefixCount N) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [prefixCount_succ]
  exact Nat.le_add_right _ _

noncomputable def occupiedWindow (N : ℕ → ℕ) (j : ℕ)
    (h : ∃ k, j < prefixCount N (k+1)) : ℕ := Nat.find h

theorem occupiedWindow_bounds (N : ℕ → ℕ) (j : ℕ)
    (h : ∃ k, j < prefixCount N (k+1)) :
    prefixCount N (occupiedWindow N j h) ≤ j ∧
      j < prefixCount N (occupiedWindow N j h+1) := by
  refine ⟨?_, Nat.find_spec h⟩
  have e : occupiedWindow N j h = Nat.find h := rfl
  rw [e]
  generalize hk : Nat.find h = k
  cases k with
  | zero => simp [prefixCount]
  | succ k =>
    apply Nat.le_of_not_gt
    exact Nat.find_min h (show k < Nat.find h by rw [hk]; omega)

theorem occupiedWindow_slot (N : ℕ → ℕ) {k i : ℕ} (hi : i < N k)
    (h : ∃ k', prefixCount N k+i < prefixCount N (k'+1)) :
    occupiedWindow N (prefixCount N k+i) h = k := by
  apply (Nat.find_eq_iff h).2
  refine ⟨?_,?_⟩
  · rw [prefixCount_succ]
    omega
  · intro l hl
    have le := prefixCount_mono N (show l+1 ≤ k by omega)
    omega

theorem occupiedWindow_enumerates {N : ℕ → ℕ}
    (h : ∀ j, ∃ k, j < prefixCount N (k+1)) :
    ∃ e : ℕ ≃ (Σ k : ℕ, Fin (N k)), ∀ j,
      (e j).1 = occupiedWindow N j (h j) := by
  let k (j : ℕ) := occupiedWindow N j (h j)
  have hlt (j : ℕ) : j-prefixCount N (k j) < N (k j) := by
    have e := (occupiedWindow_bounds N j (h j)).2
    change j < prefixCount N (k j+1) at e
    rw [prefixCount_succ] at e
    have lower := (occupiedWindow_bounds N j (h j)).1
    change prefixCount N (k j) ≤ j at lower
    omega
  refine ⟨{
    toFun := fun j => ⟨k j, ⟨j-prefixCount N (k j),hlt j⟩⟩
    invFun := fun ki => prefixCount N ki.1 + ki.2.val
    left_inv := ?_
    right_inv := ?_
  }, fun _ => rfl⟩
  · intro j
    have e := (occupiedWindow_bounds N j (h j)).1
    change prefixCount N (k j) ≤ j at e
    change prefixCount N (k j) + (j-prefixCount N (k j))=j
    omega
  · rintro ⟨w,s⟩
    change (⟨k (prefixCount N w+s.val),_⟩ : Σ j : ℕ, Fin (N j))=⟨w,s⟩
    have eq := occupiedWindow_slot N s.isLt (h (prefixCount N w+s.val))
    change k (prefixCount N w+s.val)=w at eq
    refine Sigma.ext eq ?_
    apply (Fin.heq_ext_iff (congrArg N eq)).mpr
    change prefixCount N w+s.val-prefixCount N (k (prefixCount N w+s.val))=s.val
    rw [eq,Nat.add_sub_cancel_left]

theorem measurable_occupiedWindow {Ω : Type*} [MeasurableSpace Ω]
    (N : Ω → ℕ → ℕ) (mN : ∀ k, Measurable (fun w => N w k))
    (j : ℕ) (h : ∀ w, ∃ k, j < prefixCount (N w) (k+1)) :
    Measurable (fun w => occupiedWindow (N w) j (h w)) := by
  apply measurable_find h
  intro k
  have hm : Measurable (fun w => prefixCount (N w) (k+1)) :=
    Finset.measurable_sum _ (fun l _ => mN l)
  exact measurableSet_lt measurable_const hm

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Real Finset Filter Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The positive intensity point assigned to an index by the counts, with
each window's independent order retained. -/
noncomputable def enumerationTime (N : Ω → ℕ → ℕ) (U : ℕ → ℕ → Ω → unitInterval)
    (hN : ∀ w j, ∃ k, j < prefixCount (N w) (k+1)) (j : ℕ) (w : Ω) : ℝ :=
  let k := occupiedWindow (N w) j (hN w j)
  let t : ℝ := U k (j-prefixCount (N w) k) w
  (k:ℝ)+(if t=0 then (1/2:ℝ) else t)

theorem enumerationTime_measurable (N : Ω → ℕ → ℕ) (U : ℕ → ℕ → Ω → unitInterval)
    (mN : ∀ k, Measurable (fun w => N w k)) (mU : ∀ k i, Measurable (U k i))
    (hN : ∀ w j, ∃ k, j < prefixCount (N w) (k+1)) (j : ℕ) :
    Measurable (enumerationTime N U hN j) := by
  let K (w : Ω) := occupiedWindow (N w) j (hN w j)
  have hK : Measurable K := measurable_occupiedWindow N mN j (fun w => hN w j)
  have hC (k : ℕ) : Measurable (fun w => prefixCount (N w) k) :=
    Finset.measurable_sum _ fun i _ => mN i
  have hck : Measurable (fun w => prefixCount (N w) (K w)) := by
    have hprod : Measurable (fun x : ℕ × Ω => prefixCount (N x.2) x.1) :=
      measurable_from_prod_countable_right hC
    exact hprod.comp (hK.prodMk measurable_id)
  have hslot : Measurable (fun w => j-prefixCount (N w) (K w)) := measurable_const.sub hck
  have ht : Measurable (fun w => (U (K w) (j-prefixCount (N w) (K w)) w : ℝ)) := by
    have hf : Measurable (fun y : (ℕ × ℕ) × Ω => (U y.1.1 y.1.2 y.2 : ℝ)) :=
      measurable_from_prod_countable_right (fun ki => measurable_subtype_coe.comp (mU ki.1 ki.2))
    exact hf.comp ((hK.prodMk hslot).prodMk measurable_id)
  have hKreal : Measurable (fun w => (K w:ℝ)) :=
    (Measurable.of_discrete (f:=fun k : ℕ => (k:ℝ))).comp hK
  exact hKreal.add (measurable_const.ite (measurableSet_eq_fun ht measurable_const) ht)

omit [MeasurableSpace Ω] in
theorem enumerationTime_pos (N : Ω → ℕ → ℕ) (U : ℕ → ℕ → Ω → unitInterval)
    (hN : ∀ w j, ∃ k, j < prefixCount (N w) (k+1)) (j : ℕ) (w : Ω) :
    0 < enumerationTime N U hN j w := by
  dsimp [enumerationTime]
  split_ifs with h
  · positivity
  · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
      (lt_of_le_of_ne (U _ _ w).property.1 (Ne.symm h))

omit [MeasurableSpace Ω] in
theorem enumerationTime_slot (N : Ω → ℕ → ℕ) (U : ℕ → ℕ → Ω → unitInterval)
    (hN : ∀ w j, ∃ k, j < prefixCount (N w) (k+1)) (w : Ω) {k i : ℕ} (hi : i < N w k)
    (hU : (U k i w : ℝ)≠0) :
    enumerationTime N U hN (prefixCount (N w) k+i) w=(k:ℝ)+(U k i w : ℝ) := by
  unfold enumerationTime
  have e := occupiedWindow_slot (N w) hi (hN w (prefixCount (N w) k+i))
  simp only [e,Nat.add_sub_cancel_left,if_neg hU]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset
open scoped ProbabilityTheory

/-- The real Poisson generating function obtained from the pinned
probability mass and the exponential series. -/
theorem poisson_power_mean (r : NNReal) (a : ℝ) :
    (∫ n : ℕ, a^n ∂poissonMeasure r) = Real.exp (r*(a-1)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    _ = ∑' n : ℕ, Real.exp (-(r:ℝ)) * (((r:ℝ)*a)^n / (n.factorial:ℝ)) := by
      congr with n
      rw [mul_pow]
      ring
    _ = Real.exp (-(r:ℝ)) * Real.exp ((r:ℝ)*a) := by
      rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*a)).tsum_eq,
        Real.exp_eq_exp_ℝ]
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

/-- A product of an independent Poisson number of iid bounded weights has
expectation exp(rate * (mean weight - 1)). In particular this is the finite
window Laplace identity when the weights are exponentials. -/
theorem poisson_piece_laplace {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (r : NNReal)
    (w : X → ℝ) (hw : Measurable w) (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (∫ z : ℕ × (ℕ → X), ∏ i ∈ range z.1, w (z.2 i)
      ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => μ)) =
    Real.exp (r*((∫ x, w x ∂μ)-1)) := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let f (z : ℕ × (ℕ → X)) := ∏ i ∈ range z.1, w (z.2 i)
  have hfm : Measurable f :=
    measurable_from_prod_countable_right (fun n =>
      Finset.measurable_prod (range n) fun i _ => hw.comp (measurable_pi_apply i))
  have hfb (z : ℕ × (ℕ → X)) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hb (z.2 i)).1)]
    exact prod_le_one (fun _ _ => (hb _).1) (fun _ _ => (hb _).2)
  have hfI : Integrable f ((poissonMeasure r).prod ν) :=
    (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall hfb)
  change (∫ z, f z ∂(poissonMeasure r).prod ν)=_
  rw [integral_prod f hfI]
  have hprod (n : ℕ) : (∫ y : ℕ → X, f (n,y) ∂ν) = (∫ x, w x ∂μ)^n := by
    have independent : iIndepFun (fun i (y : ℕ → X) => w (y i)) ν :=
      iIndepFun_infinitePi (fun _ : ℕ => hw)
    have hh (i : Fin n) : (∫ y : ℕ → X, w (y i.val) ∂ν) = ∫ x, w x ∂μ := by
      have h := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i.val
      rw [←integral_map h.measurable.aemeasurable hw.aestronglyMeasurable,h.map_eq]
    have hi : iIndepFun (fun (i : Fin n) (y : ℕ → X) => w (y i.val)) ν :=
      independent.precomp Fin.val_injective
    have he := hi.integral_fun_prod_eq_prod_integral (fun i =>
      (hw.comp (measurable_pi_apply i.val)).aestronglyMeasurable)
    simp only [hh,prod_const,card_univ,Fintype.card_fin] at he
    rw [←he]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y =>
      (Fin.prod_univ_eq_prod_range (fun i => w (y i)) n).symm
  simp_rw [hprod]
  exact poisson_power_mean r _

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset Filter Set
open scoped Topology

private theorem measurable_prefixCount {Ω : Type*} [MeasurableSpace Ω] {N : ℕ → Ω → ℕ}
    (hN : ∀ i, Measurable (N i)) (k : ℕ) :
    Measurable (fun w => prefixCount (fun i => N i w) k) :=
  Finset.measurable_sum _ (fun i _ => hN i)

theorem poisson_prefix_half_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ → Ω → ℕ} (hN : ∀ i, Measurable (N i)) (hi : iIndepFun N μ)
    (h : ∀ i, HasLaw (N i) (poissonMeasure 1) μ) (k : ℕ) :
    (∫ w, (1/2:ℝ)^(prefixCount (fun i => N i w) k) ∂μ) = (Real.exp (-(1/2)))^k := by
  let f (n : ℕ) : ℝ := (1/2)^n
  have hfm : Measurable f := Measurable.of_discrete
  have hmeans (i : Fin k) : (∫ w, f (N i w) ∂μ) = Real.exp (-(1/2)) := by
    change (∫ w, (f ∘ N i) w ∂μ) = _
    rw [(h i).integral_comp hfm.aestronglyMeasurable]
    have he := poisson_power_mean 1 (1/2)
    norm_num at he ⊢
    exact he
  have hi0 : iIndepFun (fun i w => f (N i w)) μ := hi.comp (fun _ => f) (fun _ => hfm)
  have hi' : iIndepFun (fun (i : Fin k) w => f (N i w)) μ :=
    hi0.precomp (g:=fun i : Fin k => i.val) (f:=fun i : ℕ => fun w => f (N i w)) Fin.val_injective
  have he := hi'.integral_fun_prod_eq_prod_integral (fun i : Fin k =>
    (hfm.comp (hN i)).aestronglyMeasurable)
  simp only [hmeans,prod_const,card_univ,Fintype.card_fin] at he
  rw [←he]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => f (N i w)) k]
  exact (Finset.prod_pow_eq_pow_sum (range k) (fun i => N i w) (1/2:ℝ)).symm

/-- A one-line exponential moment yields a uniform lower-tail bound for
the accumulated counts, without requiring an exact prefix distribution. -/
theorem poisson_prefix_lower_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℕ} (hN : ∀ i, Measurable (N i)) (hi : iIndepFun N μ)
    (h : ∀ i, HasLaw (N i) (poissonMeasure 1) μ) (k j : ℕ) :
    μ.real {w | prefixCount (fun i => N i w) k ≤ j} ≤
      (2:ℝ)^j * (Real.exp (-(1/2)))^k := by
  let S := {w | prefixCount (fun i => N i w) k ≤ j}
  let g (w : Ω) : ℝ := (1/2)^prefixCount (fun i => N i w) k
  have hS : MeasurableSet S := measurableSet_le (measurable_prefixCount hN k) measurable_const
  have hg : Measurable g := Measurable.of_discrete.comp (measurable_prefixCount hN k)
  have hI : Integrable g μ := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num))
  have hL : (1/2:ℝ)^j * μ.real S ≤ ∫ w, g w ∂μ := by
    calc
      _ = ∫ w in S, (1/2:ℝ)^j ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ ∫ w in S, g w ∂μ := by
        apply setIntegral_mono_on (integrable_const _) hI.integrableOn hS
        intro w hw
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ ≤ _ := setIntegral_le_integral hI (Eventually.of_forall fun _ => by
        dsimp [g]; positivity)
  rw [poisson_prefix_half_mean hN hi h] at hL
  have hpos : 0<(2:ℝ)^j := by positivity
  have hprod : (2:ℝ)^j*(1/2:ℝ)^j=1 := by rw [←mul_pow]; norm_num
  have e := mul_le_mul_of_nonneg_left hL hpos.le
  rw [←mul_assoc,hprod,one_mul] at e
  exact e

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset Filter Set
open scoped Topology

theorem poisson_prefix_ae_unbounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℕ} (hN : ∀ i, Measurable (N i))
    (hi : iIndepFun N μ) (hl : ∀ i, HasLaw (N i) (poissonMeasure 1) μ) :
    ∀ᵐ w ∂μ, ∀ j, ∃ k, j < prefixCount (fun i => N i w) (k+1) := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  let s := {w | ¬∃ k, j < prefixCount (fun i => N i w) (k+1)}
  change μ s = 0
  have hbound (k : ℕ) : μ.real s ≤ (2:ℝ)^j * (Real.exp (-(1/2)))^(k+1) := by
    apply (measureReal_mono ?_).trans (poisson_prefix_lower_tail hN hi hl (k+1) j)
    intro w hw
    exact le_of_not_gt (fun e => hw ⟨k,e⟩)
  have ht : Tendsto (fun k : ℕ => (2:ℝ)^j * (Real.exp (-(1/2)))^(k+1)) atTop (𝓝 0) := by
    have e : Real.exp (-(1/2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-(1/2))) e
    simpa only [pow_succ,mul_zero,zero_mul] using (h.mul_const (Real.exp (-(1/2)))).const_mul ((2:ℝ)^j)
  exact (measureReal_eq_zero_iff (measure_ne_top μ s)).mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hbound) measureReal_nonneg)

/-- Measurable redefinition on the null set makes every index have an occupied
window for every input, while preserving all finite distributions. -/
theorem poisson_counts_total {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℕ} (hN : ∀ i, Measurable (N i))
    (hi : iIndepFun N μ) (hl : ∀ i, HasLaw (N i) (poissonMeasure 1) μ) :
    ∃ M : ℕ → Ω → ℕ, (∀ i, Measurable (M i)) ∧ (∀ᵐ w ∂μ, ∀ i, M i w=N i w) ∧
      ∀ w j, ∃ k, j < prefixCount (fun i => M i w) (k+1) := by
  classical
  let s := {w | ∀ j, ∃ k, j < prefixCount (fun i => N i w) (k+1)}
  have hs : MeasurableSet s := by
    rw [show s = ⋂ j : ℕ, ⋃ k : ℕ, {w | j < prefixCount (fun i => N i w) (k+1)} by
      ext w; simp [s]]
    exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const (Finset.measurable_sum _ (fun i _ => hN i))
  let M (i : ℕ) (w : Ω) := if w∈s then N i w else 1
  refine ⟨M,fun i => (hN i).ite hs measurable_const,?_,?_⟩
  · filter_upwards [poisson_prefix_ae_unbounded hN hi hl] with w hw i
    exact if_pos hw
  · intro w j
    by_cases hw : w∈s
    · obtain ⟨k,hk⟩ := hw j
      exact ⟨k,by simpa only [M,if_pos hw] using hk⟩
    · refine ⟨j,?_⟩
      simp [M,hw,prefixCount]
end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Filter Set OMA.X_mo_364960

abbrev IntensitySpace := ℕ → ℕ × (ℕ → unitInterval)

noncomputable def intensityLaw : Measure IntensitySpace :=
  Measure.infinitePi fun _ : ℕ => (poissonMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))

instance intensityLaw_probability : IsProbabilityMeasure intensityLaw := by
  unfold intensityLaw
  infer_instance

theorem circle_realizes_intensity :
    ∃ R : Torus → IntensitySpace, MeasurePreserving R σ intensityLaw :=
  circle_realizes_probability intensityLaw

theorem intensity_count_measurable (k : ℕ) :
    Measurable (fun w : IntensitySpace => (w k).1) :=
  measurable_fst.comp (measurable_pi_apply k)

theorem intensity_mark_measurable (k i : ℕ) :
    Measurable (fun w : IntensitySpace => (w k).2 i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply k))

theorem intensity_count_law (k : ℕ) :
    HasLaw (fun w : IntensitySpace => (w k).1) (poissonMeasure 1) intensityLaw := by
  have e := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => (poissonMeasure 1).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))) k)
  exact (measurePreserving_fst.comp e).hasLaw

theorem intensity_independent_counts :
    iIndepFun (fun k (w : IntensitySpace) => (w k).1) intensityLaw :=
  iIndepFun_infinitePi (fun _ : ℕ => measurable_fst)

theorem intensity_total_sequence :
    ∃ N : ℕ → IntensitySpace → ℕ,
      (∀ k, Measurable (N k)) ∧
      (∀ᵐ w ∂intensityLaw, ∀ k, N k w=(w k).1) ∧
      (∀ w j, ∃ k, j < prefixCount (fun i => N i w) (k+1)) :=
  poisson_counts_total intensity_count_measurable intensity_independent_counts intensity_count_law

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set

/-- The first 2K windows contain at least K points eventually almost
surely. This deterministic comparator avoids a random-index limit
argument for the analytic partial sums. -/
theorem intensity_even_prefix_ae :
    ∀ᵐ w ∂intensityLaw, ∀ᶠ K : ℕ in atTop, K ≤ prefixCount (fun j => (w j).1) (2*K) := by
  let A (K : ℕ) := {w : IntensitySpace | prefixCount (fun j => (w j).1) (2*K) < K}
  let r : ℝ := 2*Real.exp (-1)
  have hr0 : 0 ≤ r := by positivity
  have hr : r < 1 := by
    have he : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    change (2:ℝ)*Real.exp (-1) < 1
    rw [←Real.exp_log (show (0:ℝ) < 2 by norm_num),←Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hb (K : ℕ) : intensityLaw (A K) ≤ ENNReal.ofReal (r^K) := by
    rw [←ofReal_measureReal (measure_ne_top intensityLaw (A K))]
    apply ENNReal.ofReal_le_ofReal
    have hsubset : A K ⊆ {w : IntensitySpace | prefixCount (fun j => (w j).1) (2*K) ≤ K} :=
      by
        intro w hw
        change prefixCount (fun j => (w j).1) (2*K) ≤ K
        exact le_of_lt (show prefixCount (fun j => (w j).1) (2*K) < K from hw)
    have h := (measureReal_mono (μ:=intensityLaw) hsubset).trans
      (poisson_prefix_lower_tail intensity_count_measurable intensity_independent_counts
        intensity_count_law (2*K) K)
    have he : (2:ℝ)^K*(Real.exp (-(1/2)))^(2*K)=r^K := by
      rw [pow_mul,←mul_pow]
      have e : (Real.exp (-(1/2)))^2=Real.exp (-1) := by
        rw [pow_two,←Real.exp_add]
        congr 1
        norm_num
      rw [e]
    exact h.trans_eq he
  have hS : ∑' K, intensityLaw (A K) ≠ ⊤ := by
    have hh : (∑' K, ENNReal.ofReal (r^K)) =
        ENNReal.ofReal (∑' K, r^K) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg hr0 _)
        (summable_geometric_of_lt_one hr0 hr)).symm
    exact ((ENNReal.tsum_le_tsum hb).trans_lt (hh ▸ ENNReal.ofReal_lt_top)).ne
  exact (ae_eventually_notMem hS).mono fun w hw => hw.mono fun K hK => le_of_not_gt hK

theorem tendstoInMeasure_of_ae_eventually_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F G : ℕ → Ω → E} {g : Ω → E} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hG : TendstoInMeasure μ G atTop g)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n x=G n x) : TendstoInMeasure μ F atTop g := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hF).mpr
  intro ns hns
  obtain ⟨ks,hks,hlim⟩ := (hG.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ks,hks,?_⟩
  filter_upwards [h,hlim] with x hx hxlim
  have hh : (fun n => F (ns (ks n)) x) =ᶠ[atTop] (fun n => G (ns (ks n)) x) :=
    (hns.tendsto_atTop.comp hks.tendsto_atTop).eventually hx
  exact hxlim.congr' hh.symm

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped Topology

private theorem tendsto_of_power_close {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq0 : 0 < q) (Q H : ℕ → E) {b : E} (hb : Tendsto H atTop (𝓝 b))
    {r : ℕ → ℝ} (hpow : ∀ n, ‖Q n-H n‖^q ≤ r n)
    (h0 : Tendsto r atTop (𝓝 0)) : Tendsto Q atTop (𝓝 b) := by
  have hnormpow := squeeze_zero (fun n => Real.rpow_nonneg (norm_nonneg (Q n-H n)) q) hpow h0
  have hnorm : Tendsto (fun n => ‖Q n-H n‖) atTop (𝓝 0) := by
    have e (n : ℕ) : (‖Q n-H n‖^q)^(1/q)=‖Q n-H n‖ := by
      rw [←Real.rpow_mul (norm_nonneg _),one_div,mul_inv_cancel₀ hq0.ne',Real.rpow_one]
    simpa only [Function.comp_def,e,Real.zero_rpow (one_div_pos.mpr hq0).ne'] using
      (Real.continuous_rpow_const (one_div_pos.mpr hq0).le).continuousAt.tendsto.comp hnormpow
  have hdiff : Tendsto (fun n => Q n-H n) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hnorm)
  simpa only [sub_add_cancel,zero_add] using hdiff.add hb

private theorem integrals_of_dominated_tails {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (B : ℕ → Ω → ℝ) (D : Ω → ℝ) (hD : Integrable D ν)
    (hBm : ∀ n, AEStronglyMeasurable (B n) ν)
    (hBb : ∀ n, ∀ᵐ w ∂ν, 0 ≤ B n w ∧ B n w ≤ D w)
    (hBt : ∀ᵐ w ∂ν, Tendsto (fun n => B n w) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, B n w ∂ν) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ:=ν) (F:=B) (f:=fun _ => (0:ℝ)) D
    (Eventually.of_forall hBm)
    (Eventually.of_forall fun n => (hBb n).mono fun _ hw => by
      rw [Real.norm_of_nonneg hw.1]; exact hw.2) hD hBt

set_option maxHeartbeats 600000 in
private theorem phase_series_of_approximants {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    (Q H : ℕ → Lp ℂ (ENNReal.ofReal q) σ) {b : Lp ℂ (ENNReal.ofReal q) σ}
    (hb : Tendsto H atTop (𝓝 b)) (B : ℕ → Ω → ℝ) (D : Ω → ℝ)
    (hD : Integrable D ν) (hBm : ∀ n, AEStronglyMeasurable (B n) ν)
    (hBb : ∀ n, ∀ᵐ w ∂ν, 0 ≤ B n w ∧ B n w ≤ D w)
    (hBt : ∀ᵐ w ∂ν, Tendsto (fun n => B n w) atTop (𝓝 0))
    (hJpow : ∀ n, ‖Q n-H n‖^q ≤ ∫ w,B n w ∂ν)
    {J G : ℕ → Torus → ℂ} (hJ : ∀ n, (⇑(Q n) : Torus → ℂ) =ᵐ[σ] J n)
    (hG : ∀ n, AEStronglyMeasurable (G n) σ)
    (hJG : ∀ᵐ x ∂σ, ∀ᶠ n in atTop, G n x=J n x) :
    TendstoInMeasure σ G atTop (⇑b) := by
  have hDlim := integrals_of_dominated_tails B D hD hBm hBb hBt
  have hQt := tendsto_of_power_close (zero_lt_one.trans_le hq) Q H hb hJpow hDlim
  have hQ : TendstoInMeasure σ (fun n => ⇑(Q n)) atTop (⇑b) := tendstoInMeasure_of_tendsto_Lp hQt
  have htJ : TendstoInMeasure σ J atTop (⇑b) := TendstoInMeasure.congr hJ EventuallyEq.rfl hQ
  exact tendstoInMeasure_of_ae_eventually_eq hG htJ hJG

set_option maxHeartbeats 1150000 in
/-- A dominated conditional square tail gives a common strong limit
for deterministic prefixes and a limit in probability for the
Poisson even-window subsequence. -/
theorem phase_prefix_series {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν]
    (Z : Torus → Ω × (ℕ → Torus))
    (hZ : MeasurePreserving Z σ (ν.prod (Measure.infinitePi fun _ : ℕ => σ)))
    (c : Ω → ℕ → ℂ) (hc : ∀ i, Measurable (fun w => c w i))
    (a : Ω → ℕ → ℝ) (ha : ∀ i, Measurable (fun w => a w i)) (ha0 : ∀ w i, 0 ≤ a w i)
    (hca : ∀ᵐ w ∂ν, ∀ i, ‖c w i‖^2 ≤ a w i)
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)]
    (D : Ω → ℝ) (hD : Integrable D ν)
    (haD : ∀ᵐ w ∂ν, Summable (a w) ∧ (∑' i, a w i)^(q/2) ≤ D w)
    (k : ℕ → Ω → ℕ) (hk : ∀ n, Measurable (k n))
    (hK : ∀ᵐ w ∂ν, ∀ᶠ n in atTop, n ≤ k n w) :
    let F (n : ℕ) (x : Torus) := phasePrefix c (fun _ => n) (Z x)
    let G (n : ℕ) (x : Torus) := phasePrefix c (k n) (Z x)
    ∃ hF : ∀ n, MemLp (F n) (ENNReal.ofReal q) σ,
      ∃ b : Lp ℂ (ENNReal.ofReal q) σ,
        Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 b) ∧ TendstoInMeasure σ G atTop (⇑b) := by
  intro F G
  have hq0 := zero_lt_one.trans_le hq
  let B (N : ℕ) (w : Ω) := (∑' i, a w (i+N))^(q/2)
  obtain ⟨hBm,hBb,hBt⟩ := dominated_power_tails (fun i w => a w i) ha
    (fun i w => ha0 w i) (fun N _ => N) (fun _ => measurable_const)
    (half_pos hq0) D haD (Eventually.of_forall fun _ => tendsto_id)
  have hI (N : ℕ) : Integrable (B N) ν := hD.mono' (hBm N).aestronglyMeasurable
    ((hBb N).mono fun w hw => by rw [Real.norm_of_nonneg hw.1]; exact hw.2)
  have haS : ∀ᵐ w ∂ν, Summable (a w) := haD.mono fun w hw => hw.1
  have hE (N : ℕ) {n m : Ω → ℕ} (hn : Measurable n) (hm : Measurable m)
      (hnm : ∀ w, N ≤ n w ∧ N ≤ m w) :
      let W (x : Torus) := phasePrefix c n (Z x)-phasePrefix c m (Z x)
      ∃ hW : MemLp W (ENNReal.ofReal q) σ, ‖hW.toLp W‖^q ≤ ∫ w,B N w ∂ν :=
    phasePrefix_tail_control Z hZ c hc a hca ha0 hq hq2 N n m hn hm hnm haS (hI N)
  have hF (n : ℕ) : MemLp (F n) (ENNReal.ofReal q) σ := by
    obtain ⟨hm,-⟩ := hE 0 (n:=fun _ => n) (m:=fun _ => 0) measurable_const measurable_const
      (fun _ => ⟨Nat.zero_le _,le_rfl⟩)
    simpa only [phasePrefix,range_zero,sum_empty,sub_zero,F] using hm
  let H (n : ℕ) := (hF n).toLp (F n)
  have hHp (n m N : ℕ) (hn : N ≤ n) (hm : N ≤ m) : ‖H n-H m‖^q ≤ ∫ w, B N w ∂ν := by
    obtain ⟨he,hes⟩ := hE N (n:=fun _ => n) (m:=fun _ => m) measurable_const measurable_const
      (fun _ => ⟨hn,hm⟩)
    have hh : he.toLp (F n-F m)=H n-H m := MemLp.toLp_sub (hF n) (hF m)
    change ‖he.toLp (F n-F m)‖^q ≤ ∫ w, B N w ∂ν at hes
    rwa [hh] at hes
  have hC := lp_cauchy_of_dominated_power_tail hq H B D hD
    (fun n => (hBm n).aestronglyMeasurable) hBb hBt hHp
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨hF,b,hb,?_⟩
  let J (n : ℕ) (x : Torus) := phasePrefix c (fun w => max n (k n w)) (Z x)
  have hJe (n : ℕ) := hE n (n:=fun w => max n (k n w)) (m:=fun _ => n)
    (measurable_const.max (hk n)) measurable_const (fun w => ⟨le_max_left _ _,le_rfl⟩)
  choose hJdiff hJp using hJe
  have hJ (n : ℕ) : MemLp (J n) (ENNReal.ofReal q) σ := by
    have e : (J n-F n)+F n=J n := sub_add_cancel _ _
    rw [←e]
    exact (hJdiff n).add (hF n)
  let Q (n : ℕ) := (hJ n).toLp (J n)
  have hJpow (n : ℕ) : ‖Q n-H n‖^q ≤ ∫ w,B n w ∂ν := by
    have hh : (hJdiff n).toLp (J n-F n)=Q n-H n := MemLp.toLp_sub (hJ n) (hF n)
    have he := hJp n
    change ‖(hJdiff n).toLp (J n-F n)‖^q ≤ ∫ w, B n w ∂ν at he
    rwa [hh] at he
  exact phase_series_of_approximants hq Q H hb B D hD
    (fun n => (hBm n).aestronglyMeasurable) hBb hBt hJpow
    (fun n => MemLp.coeFn_toLp (hJ n))
    (fun n => ((phasePrefix_measurable hc (hk n)).comp hZ.measurable).aestronglyMeasurable)
    (by
      have hProj : MeasurePreserving (Prod.fst ∘ Z) σ ν := measurePreserving_fst.comp hZ
      filter_upwards [hProj.quasiMeasurePreserving.tendsto_ae hK] with x hx
      exact hx.mono fun n hn => by
        change n ≤ k n (Z x).1 at hn
        change (∑ j ∈ range (k n (Z x).1), c (Z x).1 j*phase ((Z x).2 j)) =
          ∑ j ∈ range (max n (k n (Z x).1)), c (Z x).1 j*phase ((Z x).2 j)
        rw [max_eq_right hn])

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Bounded almost-everywhere convergence of circle data gives strong Lp
convergence at all positive real exponents at least one. -/
theorem lp_tendsto_of_bounded_ae {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {F : ℕ → Torus → ℂ} {g : Torus → ℂ}
    (hF : ∀ n, MemLp (F n) (ENNReal.ofReal p) σ)
    (hg : MemLp g (ENNReal.ofReal p) σ) {M : ℝ}
    (hB : ∀ᵐ x ∂σ, ∀ n, ‖F n x‖ ≤ M)
    (ht : ∀ᵐ x ∂σ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hg.toLp g)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let G (n : ℕ) (x : Torus) := ‖F n x-g x‖^p
  let D := (2*M)^p
  have hpow : Continuous (fun t : ℝ => t^p) := Real.continuous_rpow_const hp0.le
  have hgB : ∀ᵐ x ∂σ, ‖g x‖ ≤ M := by
    filter_upwards [hB,ht] with x hb hx
    exact le_of_tendsto hx.norm (Eventually.of_forall hb)
  have hm (n : ℕ) : AEStronglyMeasurable (G n) σ :=
    hpow.comp_aestronglyMeasurable (((hF n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm)
  have hbound (n : ℕ) : ∀ᵐ x ∂σ, ‖G n x‖ ≤ D := by
    filter_upwards [hB,hgB] with x h₁ h₂
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith [h₁ n,h₂])) hp0.le
  have hpoint : ∀ᵐ x ∂σ, Tendsto (fun n => G n x) atTop (𝓝 0) := by
    filter_upwards [ht] with x hx
    have e := (hx.sub_const (g x)).norm
    rw [sub_self,norm_zero] at e
    simpa only [Function.comp_def,Real.zero_rpow hp0.ne'] using hpow.continuousAt.tendsto.comp e
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=σ)
    (F:=G) (f:=fun _ => (0:ℝ)) (fun _ => D)
    (Eventually.of_forall hm) (Eventually.of_forall hbound) (integrable_const _) hpoint
  rw [integral_zero] at h
  have he (n : ℕ) : dist ((hF n).toLp (F n)) (hg.toLp g)^p = ∫ x, G n x ∂σ := by
    rw [dist_eq_norm,←MemLp.toLp_sub,norm_toLp_power hp0]
    rfl
  have hfinal := (Real.continuous_rpow_const (one_div_pos.mpr hp0).le).continuousAt.tendsto.comp h
  simp only [Function.comp_def,Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hfinal
  have e (n : ℕ) : (∫ x, G n x ∂σ)^(1/p) = dist ((hF n).toLp (F n)) (hg.toLp g) := by
    rw [←he,←Real.rpow_mul dist_nonneg,one_div,mul_inv_cancel₀ hp0.ne',Real.rpow_one]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [e] using hfinal

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- An almost-everywhere assertion in the angle parametrization transfers to
the normalized Haar probability if the failure set is measurable. -/
theorem ae_circle_of_ae_angle {P : Torus → Prop}
    (hP : MeasurableSet {x | ¬P x}) (h : ∀ᵐ t : ℝ, P (angle t)) :
    ∀ᵐ x : Torus ∂σ, P x := by
  let s : Set Torus := {x | ¬P x}
  let g := s.indicator (fun _ => (1:ℝ))
  rw [ae_iff]
  change σ s=0
  have hzero : ∀ᵐ t : ℝ, g (angle t)=0 := h.mono fun t ht => by
    have hn : angle t ∉ s := fun e => (show ¬P (angle t) from e) ht
    exact indicator_of_notMem hn _
  have hI : (∫ x, g x ∂σ)=0 := by
    rw [angle_integral g 0]
    have e : (∫ t in (0:ℝ)..0+2*Real.pi, g (angle t))=0 := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      refine (integral_congr_ae (ae_mono Measure.restrict_le_self hzero)).trans ?_
      exact integral_zero _ _
    rw [e,smul_zero]
  change (∫ x, s.indicator (1 : Torus → ℝ) x ∂σ)=0 at hI
  rw [integral_indicator_one (s:=s) hP] at hI
  exact (measureReal_eq_zero_iff (measure_ne_top σ s)).mp hI

theorem poisson_inner_circle_radial_ae (b : L2) (hb : ∀ᵐ x ∂σ, ‖b x‖=1)
    (hd : DifferentiableOn ℂ (poissonExtension b) (Metric.ball 0 1))
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    ∀ᵐ x : Torus ∂σ, Tendsto (fun n => radialOnCircle (poissonExtension b) (r n) x)
      atTop (𝓝 (b x)) := by
  have hm (n : ℕ) : Measurable (radialOnCircle (poissonExtension b) (r n)) := by
    have hz : Continuous (fun x : Torus => (r n:ℂ)*phase x) := continuous_const.mul phase_continuous
    exact (hd.continuousOn.comp_continuous hz (fun x => mem_ball_zero_iff.mpr (by
      simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h0 n),phase_norm,mul_one] using h1 n))).measurable
  have he : Tendsto r atTop (𝓝[<] (1:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall h1⟩
  apply ae_circle_of_ae_angle
    (measurableSet_tendsto_fun hm (Lp.stronglyMeasurable b).measurable).compl
  filter_upwards [radial_limit_ae b hb] with t ht
  simpa only [Function.comp_def,radialOnCircle,phase_angle] using ht.2.comp he

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- A polynomial of a holomorphic disk map has the expected boundary under
its known almost-everywhere radial map to the circle. -/
theorem polynomial_of_inner_boundary {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (P : Polynomial ℂ) {u : ℂ → ℂ} {m : Torus → Torus}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hU : MapsTo u (Metric.ball 0 1) (Metric.ball 0 1))
    (hMP : MeasurePreserving m σ σ)
    (hR : ∀ᵐ x : Torus ∂σ, Tendsto (fun n => radialOnCircle u (standardRadius n) x)
      atTop (𝓝 (phase (m x)))) :
    Lp.compMeasurePreserving m hMP (polynomialBoundary (ENNReal.ofReal p) P) ∈
      closure (range (polynomialBoundary (ENNReal.ofReal p))) ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        diskPoisson (⇑(Lp.compMeasurePreserving m hMP (polynomialBoundary (ENNReal.ofReal p) P))) z =
          P.eval (u z) := by
  let F (z : ℂ) := P.eval (u z)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    P.differentiable.comp_differentiableOn hu
  let B (x : Torus) := P.eval (phase (m x))
  have hB : MemLp B (ENNReal.ofReal p) σ :=
    (memLp_circle_continuous (P.continuous.comp phase_continuous)).comp_measurePreserving hMP
  have hZ (n : ℕ) (x : Torus) : (standardRadius n:ℂ)*phase x ∈ Metric.ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (standardRadius_nonneg n),phase_norm,mul_one]
    exact standardRadius_lt_one n
  have hm (n : ℕ) : MemLp (radialOnCircle F (standardRadius n)) (ENNReal.ofReal p) σ :=
    memLp_circle_continuous (hF.continuousOn.comp_continuous
      (continuous_const.mul phase_continuous) (hZ n))
  have hcomp (x : Torus) : ContinuousAt (fun z => P.eval z) (phase (m x)) :=
    P.continuous.continuousAt
  have hlim : ∀ᵐ x : Torus ∂σ, Tendsto (fun n => radialOnCircle F (standardRadius n) x)
      atTop (𝓝 (B x)) := hR.mono fun x hx => (hcomp x).tendsto.comp hx
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) 1).image P.continuous).isBounded.exists_norm_le
  have hbound : ∀ᵐ x : Torus ∂σ, ∀ n, ‖radialOnCircle F (standardRadius n) x‖ ≤ M :=
    Eventually.of_forall fun x n => hM _ ⟨_,Metric.ball_subset_closedBall (hU (hZ n x)),rfl⟩
  have hconv := lp_tendsto_of_bounded_ae hp hm hB hbound hlim
  have hboundary :
      Lp.compMeasurePreserving m hMP (polynomialBoundary (ENNReal.ofReal p) P)=hB.toLp B := by
    rw [polynomialBoundary,Lp.toLp_compMeasurePreserving]
    rfl
  rw [hboundary]
  refine ⟨radial_boundary_mem_closed_polynomials hF standardRadius standardRadius_nonneg
    standardRadius_lt_one _ hm hconv,?_⟩
  intro z hz
  exact hardy_boundary_reconstruct Fact.out hF standardRadius standardRadius_nonneg
    standardRadius_lt_one standardRadius_tendsto hm hconv hz

/-- A measure-preserving inner boundary pulls back the closed polynomial
subspace to itself. This is the composition closure needed for all the
unnormalized analytic amplitudes. -/
theorem inner_preserves_closed_boundary {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u : ℂ → ℂ} {m : Torus → Torus}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hU : MapsTo u (Metric.ball 0 1) (Metric.ball 0 1))
    (hMP : MeasurePreserving m σ σ)
    (hR : ∀ᵐ x : Torus ∂σ, Tendsto (fun n => radialOnCircle u (standardRadius n) x)
      atTop (𝓝 (phase (m x))))
    {b : Lp ℂ (ENNReal.ofReal p) σ} (hb : b∈closure (range (polynomialBoundary (ENNReal.ofReal p)))) :
    Lp.compMeasurePreserving m hMP b∈closure (range (polynomialBoundary (ENNReal.ofReal p))) := by
  have hC := (Lp.isometry_compMeasurePreserving (E:=ℂ) (p:=ENNReal.ofReal p) hMP).continuous
  have h : Lp.compMeasurePreserving m hMP b ∈
      closure (Lp.compMeasurePreserving m hMP '' range (polynomialBoundary (ENNReal.ofReal p))) :=
    image_closure_subset_closure_image hC ⟨b,hb,rfl⟩
  refine closure_minimal ?_ isClosed_closure h
  rintro _ ⟨v,⟨P,rfl⟩,rfl⟩
  exact (polynomial_of_inner_boundary hp P hu hU hMP hR).1

private theorem diskPoisson_eval_continuous {p : ENNReal} [Fact (1 ≤ p)] {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun b : Lp ℂ p σ => diskPoisson (⇑b) z) := by
  let D : NNReal := ⟨(1+‖z‖)/(1-‖z‖), div_nonneg (by positivity) (sub_nonneg.mpr hz.le)⟩
  apply (LipschitzWith.of_dist_le_mul (K:=D) (f:=fun b : Lp ℂ p σ => diskPoisson (⇑b) z) ?_).continuous
  intro b c
  rw [dist_eq_norm,dist_eq_norm]
  exact diskPoisson_Lp_bound Fact.out b c hz le_rfl

/-- Poisson recovery commutes with the analytic inner map on the closed
Hardy boundary space. -/
theorem diskPoisson_inner_comp {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u : ℂ → ℂ} {m : Torus → Torus}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hU : MapsTo u (Metric.ball 0 1) (Metric.ball 0 1))
    (hMP : MeasurePreserving m σ σ)
    (hR : ∀ᵐ x : Torus ∂σ, Tendsto (fun n => radialOnCircle u (standardRadius n) x)
      atTop (𝓝 (phase (m x))))
    {b : Lp ℂ (ENNReal.ofReal p) σ} (hb : b∈closure (range (polynomialBoundary (ENNReal.ofReal p))))
    {z : ℂ} (hz : ‖z‖ < 1) :
    diskPoisson (⇑(Lp.compMeasurePreserving m hMP b)) z = diskPoisson (⇑b) (u z) := by
  let C (d : Lp ℂ (ENNReal.ofReal p) σ) := Lp.compMeasurePreserving m hMP d
  have hC : Continuous C :=
    (Lp.isometry_compMeasurePreserving (E:=ℂ) (p:=ENNReal.ofReal p) hMP).continuous
  have hz' : ‖u z‖ < 1 := mem_ball_zero_iff.mp (hU (mem_ball_zero_iff.mpr hz))
  let S := {d : Lp ℂ (ENNReal.ofReal p) σ | diskPoisson (⇑(C d)) z=diskPoisson (⇑d) (u z)}
  have hclosed : IsClosed S :=
    isClosed_eq ((diskPoisson_eval_continuous hz).comp hC) (diskPoisson_eval_continuous hz')
  apply closure_minimal ?_ hclosed hb
  rintro _ ⟨P,rfl⟩
  change diskPoisson (⇑(C (polynomialBoundary _ P))) z = _
  rw [(polynomial_of_inner_boundary hp P hu hU hMP hR).2 z hz]
  exact ((diskPoisson_eq_of_ae (polynomialBoundary_coeFn _ P) (u z)).trans
    (diskPoisson_of_analytic (analyticPoly P) hz')).symm

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

def iterCoordinate {X : Type*} (a b : X → X) : ℕ → X → X
  | 0, x => a x
  | n+1, x => iterCoordinate a b n (b x)

theorem measurable_iterCoordinate {X : Type*} [MeasurableSpace X] {a b : X → X}
    (ha : Measurable a) (hb : Measurable b) (n : ℕ) :
    Measurable (iterCoordinate a b n) := by
  induction n with
  | zero => exact ha
  | succ n IH => exact IH.comp hb

/-- Finite prefixes obtained by iterating the second component of a
measure-preserving pair have the product law. -/
theorem iterCoordinate_prefix {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : X → X}
    (h : MeasurePreserving (fun x => (a x,b x)) μ (μ.prod μ)) (n : ℕ) :
    MeasurePreserving (fun x (i : Fin n) => iterCoordinate a b i.val x) μ (Measure.pi fun _ => μ) := by
  induction n with
  | zero =>
      have hm : Measurable (fun x (i : Fin 0) => iterCoordinate a b i.val x) :=
        measurable_pi_lambda _ fun i => i.elim0
      refine ⟨hm,(Measure.pi_eq (fun s hs => ?_)).symm⟩
      have hu : Set.pi univ s = univ := by ext x; simp
      rw [hu,Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]
      simp
  | succ n ih =>
      let tail (x : X) (i : Fin n) := iterCoordinate a b i.val x
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
      have ht : MeasurePreserving (Prod.map id tail) (μ.prod μ) (μ.prod (Measure.pi (fun _ => μ))) :=
        (MeasurePreserving.id μ).prod ih
      have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm E
      have hr := he.comp (ht.comp h)
      convert hr using 1
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,iterCoordinate]
      · simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,tail,iterCoordinate]

/-- A measure-preserving pair from a probability space to its square
generates a measurable source of countably many independent coordinates
on that same probability space. -/
theorem iterCoordinate_countable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : X → X}
    (h : MeasurePreserving (fun x => (a x,b x)) μ (μ.prod μ)) :
    MeasurePreserving (fun x (i : ℕ) => iterCoordinate a b i x) μ (Measure.infinitePi fun _ => μ) := by
  have ha : Measurable a := measurable_fst.comp h.measurable
  have hb : Measurable b := measurable_snd.comp h.measurable
  have hm (n : ℕ) := measurable_iterCoordinate ha hb n
  have hmem (n : ℕ) : MeasurePreserving (iterCoordinate a b n) μ μ := by
    have hq := (measurePreserving_eval (fun _ : Fin (n+1) => μ) (Fin.last n)).comp
      (iterCoordinate_prefix h (n+1))
    exact hq
  have hf (n : ℕ) : iIndepFun (fun (i : Fin n) x => iterCoordinate a b i.val x) μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hm i.val).aemeasurable)).mpr (by
      rw [(iterCoordinate_prefix h n).map_eq]
      simp_rw [fun i : Fin n => (hmem i.val).map_eq])
  have hind : iIndepFun (iterCoordinate a b) μ := by
    apply iIndepFun_iff_finset.mpr
    intro s
    let f (i : ↥s) : Fin (s.sup id+1) := ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f:=id) i.property)⟩
    have hi : Function.Injective f := fun x y hxy => Subtype.ext (congrArg Fin.val hxy)
    exact (hf _).precomp (g:=f) hi
  have hr : Measurable (fun x (i : ℕ) => iterCoordinate a b i x) := measurable_pi_lambda _ hm
  refine ⟨hr,?_⟩
  have hl := hind.hasLaw_infinitePi (fun i => (hmem i).hasLaw) hr.aemeasurable
  exact hl.map_eq

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

local instance : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

private theorem lift_inner_to_closed_boundary {b : L2}
    (hu : OMA.S_mo_364960.IsInner (poissonExtension b)) (hb : ∀ᵐ x ∂σ, ‖b x‖=1) :
    ∃ hb₂ : MemLp (⇑b) (ENNReal.ofReal (2:ℝ)) σ,
      hb₂.toLp (⇑b) ∈ closure (range (polynomialBoundary (ENNReal.ofReal (2:ℝ)))) := by
  let F := poissonExtension b
  have hr := poisson_inner_circle_radial_ae b hb hu.1 standardRadius standardRadius_nonneg
    standardRadius_lt_one standardRadius_tendsto
  have hz (n : ℕ) (x : Torus) : (standardRadius n:ℂ)*phase x∈Metric.ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (standardRadius_nonneg n),phase_norm,mul_one]
    exact standardRadius_lt_one n
  let hm (n : ℕ) := memLp_circle_continuous (p:=ENNReal.ofReal (2:ℝ))
    (hu.1.continuousOn.comp_continuous (continuous_const.mul phase_continuous) (hz n))
  have he : ENNReal.ofReal (2:ℝ) = (2:ENNReal) := by norm_num
  have hmem : MemLp (⇑b) (ENNReal.ofReal (2:ℝ)) σ := by
    rw [he]
    exact Lp.memLp b
  have hB : ∀ᵐ x : Torus ∂σ, ∀ n, ‖radialOnCircle F (standardRadius n) x‖ ≤ 1 :=
    Eventually.of_forall fun x n => (mem_ball_zero_iff.mp (hu.2.1 (hz n x))).le
  have ht := lp_tendsto_of_bounded_ae (p:=2) (by norm_num) hm hmem hB hr
  exact ⟨hmem,radial_boundary_mem_closed_polynomials (p:=2) hu.1 standardRadius
    standardRadius_nonneg standardRadius_lt_one (hmem.toLp (⇑b)) hm ht⟩

private noncomputable def iterateInner {p : ENNReal} (b : Lp ℂ p σ)
    (m : Torus → Torus) (hm : MeasurePreserving m σ σ) : ℕ → Lp ℂ p σ
  | 0 => b
  | n+1 => Lp.compMeasurePreserving m hm (iterateInner b m hm n)

set_option maxHeartbeats 650000 in
private theorem iterateInner_boundary {p : ENNReal} {b : Lp ℂ p σ}
    {m0 m1 : Torus → Torus} (hm1 : MeasurePreserving m1 σ σ)
    (hb : (⇑b : Torus → ℂ) =ᵐ[σ] fun x => phase (m0 x)) (n : ℕ) :
    (⇑(iterateInner b m1 hm1 n) : Torus → ℂ) =ᵐ[σ] fun x => phase (iterCoordinate m0 m1 n x) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    let a := iterateInner b m1 hm1 n
    have e : (⇑(Lp.compMeasurePreserving m1 hm1 a) : Torus → ℂ) =ᵐ[σ] (⇑a) ∘ m1 :=
      Lp.coeFn_compMeasurePreserving a hm1
    let pred (x : Torus) : Prop := a x=phase (iterCoordinate m0 m1 n x)
    have hi : ∀ᵐ x ∂σ, pred x := ih
    have hfilter : Tendsto m1 (ae σ) (ae σ) := hm1.quasiMeasurePreserving.tendsto_ae
    have g : ∀ᵐ x ∂σ, pred (m1 x) := Filter.Tendsto.eventually hfilter (p:=pred) hi
    exact e.trans g

private theorem iterateInner_closed {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    {b : Lp ℂ (ENNReal.ofReal p) σ} {m : Torus → Torus}
    (hm : MeasurePreserving m σ σ) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hU : MapsTo u (Metric.ball 0 1) (Metric.ball 0 1))
    (hR : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle u (standardRadius n) x)
      atTop (𝓝 (phase (m x))))
    (h : b∈closure (range (polynomialBoundary (ENNReal.ofReal p)))) (n : ℕ) :
    iterateInner b m hm n∈closure (range (polynomialBoundary (ENNReal.ofReal p))) := by
  induction n with
  | zero => exact h
  | succ n ih => exact inner_preserves_closed_boundary hp hu hU hm hR ih

private theorem iterateInner_disk {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    {b : Lp ℂ (ENNReal.ofReal p) σ} {m : Torus → Torus}
    (hm : MeasurePreserving m σ σ) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hU : MapsTo u (Metric.ball 0 1) (Metric.ball 0 1))
    (hR : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle u (standardRadius n) x)
      atTop (𝓝 (phase (m x))))
    (h : b∈closure (range (polynomialBoundary (ENNReal.ofReal p))))
    (hb : MapsTo (diskPoisson (⇑b)) (Metric.ball 0 1) (Metric.ball 0 1)) (n : ℕ) :
    MapsTo (diskPoisson (⇑(iterateInner b m hm n))) (Metric.ball 0 1) (Metric.ball 0 1) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro z hz
    let a := iterateInner b m hm n
    change diskPoisson (⇑(Lp.compMeasurePreserving m hm a)) z ∈ Metric.ball 0 1
    rw [diskPoisson_inner_comp hp hu hU hm hR (iterateInner_closed hp hm hu hU hR h n)
      (mem_ball_zero_iff.mp hz)]
    exact ih (hU hz)

set_option maxHeartbeats 900000 in
/-- Countably many jointly Haar boundary coordinates are realized by
holomorphic self-maps of the disk. Only the fixed second inner map needs
pointwise radial convergence for the composition induction. -/
theorem countable_holomorphic_haar :
    ∃ m : ℕ → Torus → Torus, ∃ B : ℕ → Lp ℂ (ENNReal.ofReal (2:ℝ)) σ,
      MeasurePreserving (fun x n => m n x) σ (Measure.infinitePi fun _ : ℕ => σ) ∧
      (∀ n, B n ∈ closure (range (polynomialBoundary (ENNReal.ofReal (2:ℝ))))) ∧
      (∀ n, ∀ᵐ x ∂σ, B n x=phase (m n x)) ∧
      (∀ n, MapsTo (diskPoisson (⇑(B n))) (Metric.ball 0 1) (Metric.ball 0 1)) := by
  obtain ⟨b,c,hu,hb,hc,hpair⟩ := inner_pair_with_haar_boundary
  let m0 (x : Torus) := pointCoordinate (b x)
  let m1 (x : Torus) := pointCoordinate (c x)
  have hmp : MeasurePreserving (fun x => (m0 x,m1 x)) σ (σ.prod σ) :=
    (measurePreserving_finTwoArrow σ).comp hpair
  have hm1 : MeasurePreserving m1 σ σ := measurePreserving_snd.comp hmp
  have hRad1 : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle (poissonExtension c) (standardRadius n) x)
      atTop (𝓝 (phase (m1 x))) := by
    filter_upwards [poisson_inner_circle_radial_ae c (hu.mono fun _ h => h.2) hc.1.1
      standardRadius standardRadius_nonneg standardRadius_lt_one standardRadius_tendsto,hu] with x hx hunit
    simpa only [m1,phase_pointCoordinate hunit.2] using hx
  obtain ⟨hmem,hseed⟩ := lift_inner_to_closed_boundary hb.1 (hu.mono fun _ h => h.1)
  let seed := hmem.toLp (⇑b)
  have ht : (⇑seed : Torus → ℂ) =ᵐ[σ] fun x => phase (m0 x) :=
    (MemLp.coeFn_toLp hmem).trans (hu.mono fun x e => (phase_pointCoordinate e.1).symm)
  have hd : MapsTo (diskPoisson (⇑seed)) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    change diskPoisson (⇑(hmem.toLp (⇑b))) z∈Metric.ball 0 1
    rw [diskPoisson_eq_of_ae (MemLp.coeFn_toLp hmem),diskPoisson,if_pos (mem_ball_zero_iff.mp hz)]
    exact hb.1.2.1 hz
  exact ⟨iterCoordinate m0 m1,iterateInner seed m1 hm1,iterCoordinate_countable hmp,
    iterateInner_closed (p:=2) (by norm_num) hm1 hc.1.1 hc.1.2.1 hRad1 hseed,
    iterateInner_boundary hm1 ht,
    iterateInner_disk (p:=2) (by norm_num) hm1 hc.1.1 hc.1.2.1 hRad1 hseed hd⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

local instance : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

/-- The jointly independent analytic coordinates can be used on the
same radial sequence, with almost-everywhere convergence in each
coordinate and a bounded realization on the whole open disk. -/
theorem countable_disk_maps_with_boundary :
    ∃ m : ℕ → Torus → Torus, ∃ F : ℕ → ℂ → ℂ,
      MeasurePreserving (fun x n => m n x) σ (Measure.infinitePi fun _ : ℕ => σ) ∧
      (∀ n, DifferentiableOn ℂ (F n) (Metric.ball 0 1)) ∧
      (∀ n, MapsTo (F n) (Metric.ball 0 1) (Metric.ball 0 1)) ∧
      ∀ n, ∀ᵐ x ∂σ, Tendsto (fun j => radialOnCircle (F n) (standardRadius j) x)
        atTop (𝓝 (phase (m n x))) := by
  obtain ⟨m,B,hm,hB,hpoint,hmap⟩ := countable_holomorphic_haar
  let F (n : ℕ) := diskPoisson (⇑(B n))
  have hF (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball 0 1) :=
    (closed_polynomials_have_radial_boundary (p:=2) (by norm_num) (hB n)
      standardRadius standardRadius_nonneg standardRadius_lt_one standardRadius_tendsto).1
  refine ⟨m,F,hm,hF,hmap,fun n => ?_⟩
  have he : ENNReal.ofReal (2:ℝ) = (2:ENNReal) := by norm_num
  have hmem : MemLp (⇑(B n)) (2:ENNReal) σ := he ▸ Lp.memLp (B n)
  let b : L2 := hmem.toLp (⇑(B n))
  have hb : (⇑b : Torus → ℂ) =ᵐ[σ] ⇑(B n) := MemLp.coeFn_toLp hmem
  have hunit : ∀ᵐ x ∂σ, ‖b x‖=1 := by
    filter_upwards [hb,hpoint n] with x u v
    rw [u,v,phase_norm]
  have hE : EqOn (poissonExtension b) (F n) (Metric.ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    calc
      poissonExtension b z = diskPoisson (⇑b) z := by
        rw [diskPoisson,if_pos hz']
        rfl
      _ = F n z := diskPoisson_eq_of_ae hb z
  have hD : DifferentiableOn ℂ (poissonExtension b) (Metric.ball 0 1) :=
    (hF n).congr hE
  filter_upwards [poisson_inner_circle_radial_ae b hunit hD
    standardRadius standardRadius_nonneg standardRadius_lt_one standardRadius_tendsto,
    hb,hpoint n] with x hx hb₁ hb₂
  have hline (j : ℕ) : radialOnCircle (poissonExtension b) (standardRadius j) x =
      radialOnCircle (F n) (standardRadius j) x := by
    apply hE
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (standardRadius_nonneg j),phase_norm,mul_one]
    exact standardRadius_lt_one j
  rwa [hb₁,hb₂,show (fun j => radialOnCircle (poissonExtension b) (standardRadius j) x)=
    (fun j => radialOnCircle (F n) (standardRadius j) x) from funext hline] at hx

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter OMA.X_mo_364960
open scoped Topology ENNReal

private theorem zero_norm_of_zero_power {p : ℝ} (hp : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (F : ℕ → Lp ℂ (ENNReal.ofReal p) σ)
    (h : Tendsto (fun n => ‖F n‖^p) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) := by
  have he := (Real.continuous_rpow_const (one_div_pos.mpr hp).le).continuousAt.tendsto.comp h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot (n : ℕ) : (‖F n‖^p)^(1/p)=‖F n‖ := by
    rw [←Real.rpow_mul (norm_nonneg _),one_div,mul_inv_cancel₀ hp.ne',Real.rpow_one]
  simpa only [Function.comp_def,Real.zero_rpow (one_div_pos.mpr hp).ne',sub_zero,hroot] using he

/-- Bounded factors converging almost everywhere may multiply a strongly
convergent family of Lp data. This is the analytic-boundary product lemma. -/
theorem lp_tendsto_mul_bounded {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {a g : ℕ → Torus → ℂ} {b v : Torus → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (ha : ∀ n, MemLp (a n) (ENNReal.ofReal p) σ) (hb : MemLp b (ENNReal.ofReal p) σ)
    (hg : ∀ n, AEStronglyMeasurable (g n) σ) (hv : AEStronglyMeasurable v σ)
    (hgB : ∀ᵐ x ∂σ, ∀ n, ‖g n x‖ ≤ M)
    (hga : ∀ᵐ x ∂σ, Tendsto (fun n => g n x) atTop (𝓝 (v x)))
    (ht : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hb.toLp b))) :
    ∃ hf : ∀ n, MemLp (g n*a n) (ENNReal.ofReal p) σ,
      ∃ hd : MemLp (v*b) (ENNReal.ofReal p) σ,
        Tendsto (fun n => (hf n).toLp (g n*a n)) atTop (𝓝 (hd.toLp (v*b))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hvB : ∀ᵐ x ∂σ, ‖v x‖ ≤ M := by
    filter_upwards [hgB,hga] with x hB hx
    exact le_of_tendsto hx.norm (Eventually.of_forall hB)
  have hgTop (n : ℕ) : MemLp (g n) ∞ σ := memLp_top_of_bound (hg n) M (hgB.mono fun _ h => h n)
  have hvTop : MemLp v ∞ σ := memLp_top_of_bound hv M hvB
  let F (n : ℕ) : MemLp (g n*a n) (ENNReal.ofReal p) σ := (ha n).mul (hgTop n)
  let B : MemLp (v*b) (ENNReal.ofReal p) σ := hb.mul hvTop
  let δ (n : ℕ) := (ha n).sub hb
  let E (n : ℕ) : MemLp (g n*(a n-b)) (ENNReal.ofReal p) σ := (δ n).mul (hgTop n)
  let J (n : ℕ) : MemLp ((g n-v)*b) (ENNReal.ofReal p) σ := hb.mul ((hgTop n).sub hvTop)
  let Eterm (n : ℕ) := (E n).toLp (g n*(a n-b))
  let Jterm (n : ℕ) := (J n).toLp ((g n-v)*b)
  have hJF : ∀ n, (F n).toLp (g n*a n)-B.toLp (v*b)=Eterm n+Jterm n := by
    intro n
    rw [←MemLp.toLp_sub,←MemLp.toLp_add]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((F n).sub B),MemLp.coeFn_toLp ((E n).add (J n))]
      with x h1 h2
    rw [h1,h2]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  have hδ : Tendsto (fun n => (δ n).toLp (a n-b)) atTop (𝓝 0) := by
    have e (n : ℕ) : (δ n).toLp (a n-b)=(ha n).toLp (a n)-hb.toLp b :=
      MemLp.toLp_sub (ha n) hb
    simp_rw [e]
    simpa only [sub_self] using ht.sub_const (hb.toLp b)
  have hδp : Tendsto (fun n => ‖(δ n).toLp (a n-b)‖^p) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,Real.zero_rpow hp0.ne'] using
      (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hδ.norm
  have hE (n : ℕ) : ‖Eterm n‖^p ≤ M^p*‖(δ n).toLp (a n-b)‖^p := by
    change ‖(E n).toLp (g n*(a n-b))‖^p ≤ _
    rw [norm_toLp_power hp0,norm_toLp_power hp0,←integral_const_mul]
    have hEI : Integrable (fun x => ‖(g n*(a n-b)) x‖^p) σ := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using (E n).integrable_norm_rpow'
    have hDI : Integrable (fun x => ‖(a n-b) x‖^p) σ := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using (δ n).integrable_norm_rpow'
    refine integral_mono_ae hEI (hDI.const_mul _) ?_
    filter_upwards [hgB] with x hx
    simp only [Pi.mul_apply,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hx n) hp0.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hE0 : Tendsto Eterm atTop (𝓝 0) := zero_norm_of_zero_power hp0 Eterm
    (squeeze_zero (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hE
      (by simpa only [mul_zero] using hδp.const_mul (M^p)))
  have hIp : Integrable (fun x => ‖b x‖^p) σ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using hb.integrable_norm_rpow'
  let Jp (n : ℕ) (x : Torus) := ‖(g n x-v x)*b x‖^p
  have hJm (n : ℕ) : AEStronglyMeasurable (Jp n) σ :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      (((hg n).sub hv).mul hb.aestronglyMeasurable).norm
  have hJb (n : ℕ) : ∀ᵐ x ∂σ, ‖Jp n x‖ ≤ (2*M)^p*‖b x‖^p := by
    filter_upwards [hgB,hvB] with x hgx hvx
    have hD : ‖g n x-v x‖ ≤ 2*M := (norm_sub_le _ _).trans (by linarith [hgx n,hvx])
    change ‖‖(g n x-v x)*b x‖^p‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hD hp0.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hJpoint : ∀ᵐ x ∂σ, Tendsto (fun n => Jp n x) atTop (𝓝 0) := by
    filter_upwards [hga] with x h
    have hdiff := (h.sub_const (v x)).mul_const (b x)
    have hpower := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hdiff.norm
    simpa only [Function.comp_def,Jp,sub_self,zero_mul,norm_zero,Real.zero_rpow hp0.ne'] using hpower
  have hJp : Tendsto (fun n => ∫ x, Jp n x ∂σ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ:=σ) (F:=Jp) (f:=fun _ => (0:ℝ)) (fun x => (2*M)^p*‖b x‖^p)
      (Eventually.of_forall hJm) (Eventually.of_forall hJb)
      (hIp.const_mul _) hJpoint
  have hJ0 : Tendsto Jterm atTop (𝓝 0) :=
    zero_norm_of_zero_power hp0 Jterm (by simpa only [Jterm,norm_toLp_power hp0,Jp,Pi.mul_apply,Pi.sub_apply] using hJp)
  refine ⟨F,B,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [hJF,zero_add,norm_zero] using (hE0.add hJ0).norm

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Multiplication by a bounded holomorphic factor keeps an Lp radial
boundary in the closed Hardy subspace, and gives the expected product. -/
theorem analytic_radial_multiplier {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] {A g : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {b : Lp ℂ (ENNReal.ofReal q) σ} {v : Torus → ℂ}
    (hv : AEStronglyMeasurable v σ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ z ∈ Metric.ball (0:ℂ) 1, ‖g z‖ ≤ M)
    (hR : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle g (standardRadius n) x)
      atTop (𝓝 (v x)))
    (ht : ∃ hm : ∀ n, MemLp (radialOnCircle A (standardRadius n)) (ENNReal.ofReal q) σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle A (standardRadius n))) atTop (𝓝 b)) :
    ∃ c : HardyBoundaryModule (ENNReal.ofReal q),
      (⇑c.val : Torus → ℂ) =ᵐ[σ] v * (⇑b : Torus → ℂ) := by
  obtain ⟨hm,ht⟩ := ht
  let F (z : ℂ) := g z*A z
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := hg.mul hA
  have hz (n : ℕ) (x : Torus) : (standardRadius n:ℂ)*phase x∈Metric.ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (standardRadius_nonneg n),phase_norm,mul_one]
    exact standardRadius_lt_one n
  have hmg (n : ℕ) : AEStronglyMeasurable (radialOnCircle g (standardRadius n)) σ :=
    (hg.continuousOn.comp_continuous (continuous_const.mul phase_continuous) (hz n)).aestronglyMeasurable
  have hgB : ∀ᵐ x : Torus ∂σ, ∀ n, ‖radialOnCircle g (standardRadius n) x‖ ≤ M :=
    Eventually.of_forall fun x n => hB _ (hz n x)
  let hb := Lp.memLp b
  have hEq : hb.toLp (⇑b) = b := by
    apply Lp.ext
    exact MemLp.coeFn_toLp hb
  rw [←hEq] at ht
  obtain ⟨hFmem,hc,ht⟩ := lp_tendsto_mul_bounded hq hM hm hb hmg hv hgB hR ht
  have hclosed := radial_boundary_mem_closed_polynomials hF standardRadius standardRadius_nonneg
     standardRadius_lt_one _ hFmem ht
  exact ⟨⟨_,mem_HardyBoundaryModule.mpr hclosed⟩,MemLp.coeFn_toLp hc⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Filter
open scoped Topology

/-- The pointwise Banach-space limit of finite linear partial sums is again
linear. No continuity assumption on the domain is required. -/
theorem linear_pointwise_limit {K E F : Type*} [NontriviallyNormedField K]
    [AddCommMonoid E] [Module K E] [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
    (T : ℕ → E →ₗ[K] F) (h : ∀ x, CauchySeq (fun n => T n x)) :
    ∃ L : E →ₗ[K] F, ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (L x)) := by
  classical
  choose L hL using fun x => cauchySeq_tendsto_of_complete (h x)
  have ha (x y : E) : L (x+y)=L x+L y := by
    apply tendsto_nhds_unique (hL (x+y))
    simpa only [map_add] using (hL x).add (hL y)
  have hs (c : K) (x : E) : L (c • x)=c • L x := by
    apply tendsto_nhds_unique (hL (c • x))
    simpa only [map_smul] using (hL x).const_smul c
  exact ⟨⟨⟨L,ha⟩,hs⟩,hL⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- A holomorphic weighted evaluation defines the needed polynomial-linear
map in the boundary space. The measurable representative matches the
coefficient used in the product probability calculation. -/
theorem analytic_polynomial_weight {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] {A U V : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    (hU : DifferentiableOn ℂ U (Metric.ball 0 1))
    (hV : DifferentiableOn ℂ V (Metric.ball 0 1))
    (hUb : MapsTo U (Metric.ball 0 1) (Metric.ball 0 1))
    (hVb : MapsTo V (Metric.ball 0 1) (Metric.ball 0 1))
    {u v : Torus → Torus} (hu : Measurable u) (hv : Measurable v)
    (hUr : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle U (standardRadius n) x)
      atTop (𝓝 (phase (u x))))
    (hVr : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle V (standardRadius n) x)
      atTop (𝓝 (phase (v x))))
    {b : Lp ℂ (ENNReal.ofReal q) σ}
    (hb : ∃ hm : ∀ n, MemLp (radialOnCircle A (standardRadius n)) (ENNReal.ofReal q) σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle A (standardRadius n))) atTop (𝓝 b)) :
    ∃ S : Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q),
      ∀ P, (⇑(S P).val : Torus → ℂ) =ᵐ[σ] (fun x => phase (v x)*P.eval (phase (u x))*b x) := by
  classical
  have hP (P : Polynomial ℂ) :
      ∃ c : HardyBoundaryModule (ENNReal.ofReal q),
        (⇑c.val : Torus → ℂ) =ᵐ[σ] (fun x => phase (v x)*P.eval (phase (u x))*b x) := by
    let g (z : ℂ) := V z*P.eval (U z)
    let d (x : Torus) := phase (v x)*P.eval (phase (u x))
    have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      hV.mul (P.differentiable.comp_differentiableOn hU)
    have hd : AEStronglyMeasurable d σ :=
      ((phase_continuous.measurable.comp hv).mul
        (P.continuous.measurable.comp (phase_continuous.measurable.comp hu))).aestronglyMeasurable
    obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) 1).image P.continuous).isBounded.exists_norm_le
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨0,by simp,rfl⟩)
    have hGb (z : ℂ) (hz : z∈Metric.ball (0:ℂ) 1) : ‖g z‖ ≤ M := by
      change ‖V z*P.eval (U z)‖ ≤ M
      rw [norm_mul]
      have hbV : ‖V z‖ ≤ 1 := (mem_ball_zero_iff.mp (hVb hz)).le
      have hbP := hM _ ⟨U z,Metric.ball_subset_closedBall (hUb hz),rfl⟩
      exact (mul_le_mul_of_nonneg_right hbV (norm_nonneg _)).trans (by simpa only [one_mul] using hbP)
    have hGr : ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle g (standardRadius n) x) atTop (𝓝 (d x)) := by
      filter_upwards [hUr,hVr] with x hx hy
      have e := P.continuous.continuousAt.tendsto.comp hx
      exact hy.mul e
    exact analytic_radial_multiplier hq hA hg hd hM0 hGb hGr hb
  choose C hC using hP
  refine ⟨⟨⟨C,?_⟩,?_⟩,hC⟩
  · intro P Q
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hC (P+Q),hC P,hC Q,Lp.coeFn_add (C P).val (C Q).val] with x a b₁ c d
    change (C (P+Q)).val x = ((C P).val+(C Q).val) x
    rw [d,a,Pi.add_apply,b₁,c,Polynomial.eval_add]
    ring
  · intro c P
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hC (c • P),hC P,Lp.coeFn_smul c (C P).val] with x a b₁ d
    change (C (c • P)).val x = (c • (C P).val) x
    rw [d,a,Pi.smul_apply,b₁,Polynomial.eval_smul]
    simp only [smul_eq_mul]
    ring

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset

private noncomputable def mass (r : NNReal) (n : ℕ) : ℝ :=
  Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial

private theorem poisson_mass_step (r : NNReal) (n : ℕ) :
    mass r (n+1)*((n+1:ℕ):ℝ) = (r:ℝ)*mass r n := by
  dsimp [mass]
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hn,hf]


theorem poisson_count_integrable (r : NNReal) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simp only [Real.norm_natCast]
  change Summable (fun n => mass r n * (n:ℝ))
  apply (summable_nat_add_iff 1).mp
  have ha : Summable (fun n => (r:ℝ)*mass r n) := (hasSum_one_poissonMeasure r).summable.mul_left (r:ℝ)
  simpa only [poisson_mass_step] using ha

theorem poisson_count_mean (r : NNReal) :
    (∫ n : ℕ, (n:ℝ) ∂poissonMeasure r) = (r:ℝ) := by
  rw [integral_poissonMeasure r]
  simp only [smul_eq_mul]
  change (∑' n, mass r n * (n:ℝ)) = (r:ℝ)
  have hs : Summable (fun n => mass r n * (n:ℝ)) := by
    have h := integrable_poissonMeasure_iff.mp (poisson_count_integrable r)
    simpa only [mass,Real.norm_natCast] using h
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero,mul_zero,zero_add,poisson_mass_step,tsum_mul_left]
  simpa only [mass,mul_one] using congrArg ((r:ℝ)*·) (hasSum_one_poissonMeasure r).tsum_eq

theorem poisson_prefix_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : ℕ → Ω → ℕ) (hN : ∀ k, Measurable (N k))
    (hi : iIndepFun N μ) (h : ∀ k, HasLaw (N k) (poissonMeasure 1) μ) (n : ℕ) :
    HasLaw (fun x => prefixCount (fun k => N k x) n) (poissonMeasure (n:NNReal)) μ := by
  induction n with
  | zero =>
    have hz : poissonMeasure 0 = Measure.dirac 0 := by
      refine Measure.ext_of_singleton fun j => ?_
      cases j <;> simp [poissonMeasure_singleton]
    rw [Nat.cast_zero,hz]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun x => by simp [prefixCount])
  | succ k ih =>
    have hik := hi.indepFun_finsetSum_of_notMem hN
      (show k∉range k by simp)
    have ik : HasLaw (∑ j ∈ range k, N j) (poissonMeasure (k:NNReal)) μ := by
      convert ih using 1
      funext w
      simp only [Finset.sum_apply,prefixCount]
    have he := hik.hasLaw_add_poissonMeasure ik (h k)
    have hsum : (∑ j ∈ range k, N j)+N k = fun x => prefixCount (fun i => N i x) (k+1) := by
      funext x
      simp only [Pi.add_apply,Finset.sum_apply,prefixCount,Finset.sum_range_succ]
    rw [Nat.cast_succ,←hsum]
    exact he

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset Filter Set
open scoped ENNReal

/-- The exact first-moment formula for a nonnegative measurable weight on the
marks of one Poisson window. No integrability of the weight is assumed. -/
theorem poisson_piece_lintegral_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (a : X → ENNReal) (ha : Measurable a) :
    (∫⁻ z : ℕ × (ℕ → X), ∑ i ∈ range z.1, a (z.2 i)
      ∂(poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => μ)) = ∫⁻ x, a x ∂μ := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let W (z : ℕ × (ℕ → X)) := ∑ i ∈ range z.1, a (z.2 i)
  have hm : Measurable W := measurable_from_prod_countable_right (fun n =>
    by
      change Measurable (fun y : ℕ → X => ∑ i ∈ range n, a (y i))
      exact Finset.measurable_sum _ (fun i _ => ha.comp (measurable_pi_apply i)))
  change (∫⁻ z, W z ∂(poissonMeasure 1).prod ν) = _
  rw [lintegral_prod W hm.aemeasurable]
  have he (n : ℕ) : (∫⁻ y, W (n,y) ∂ν) = n * ∫⁻ x, a x ∂μ := by
    change (∫⁻ y : ℕ → X, ∑ i ∈ range n, a (y i) ∂ν) = _
    have hall (i : ℕ) : Measurable (fun y : ℕ → X => a (y i)) :=
      ha.comp (measurable_pi_apply i)
    rw [lintegral_finsetSum (f:=fun (i : ℕ) (y : ℕ → X) => a (y i)) (range n) (fun i _ => hall i)]
    have hEval (i : ℕ) : (∫⁻ y, a (y i) ∂ν) = ∫⁻ x, a x ∂μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).lintegral_comp ha
    simp [hEval,nsmul_eq_mul]
  simp_rw [he]
  rw [lintegral_mul_const _ Measurable.of_discrete]
  have h1 : (∫⁻ n : ℕ, (n:ENNReal) ∂poissonMeasure 1)=1 := by
    have h := ofReal_integral_eq_lintegral_ofReal (poisson_count_integrable 1)
      (Eventually.of_forall fun n => Nat.cast_nonneg n)
    rw [poisson_count_mean] at h
    simpa only [NNReal.coe_one,ENNReal.ofReal_one,ENNReal.ofReal_natCast] using h.symm
  rw [h1,one_mul]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Finset Set Filter Function
open scoped ENNReal

private def realWindow (k : ℕ) : Set ℝ := Ioc (k:ℝ) ((k:ℝ)+1)

private theorem realWindow_union : (⋃ k : ℕ, realWindow k) = Ioi (0:ℝ) := by
  have habove : ¬BddAbove (range (fun k : ℕ => (k:ℝ))) := by
    rintro ⟨x,hx⟩
    obtain ⟨k,hk⟩ := exists_nat_gt x
    exact (not_le_of_gt hk) (hx ⟨k,rfl⟩)
  have hsucc (k : ℕ) : Order.succ k=k+1 := rfl
  simpa only [realWindow,hsucc,Nat.cast_add,Nat.cast_one,Nat.bot_eq_zero,Nat.cast_zero] using
    iUnion_Ioc_map_succ_eq_Ioi (f:=fun k : ℕ => (k:ℝ)) (fun k => by
      simpa only [Nat.bot_eq_zero,Nat.cast_zero] using (Nat.cast_nonneg k : (0:ℝ) ≤ k)) habove

private theorem realWindow_disjoint : Pairwise (Disjoint on realWindow) := by
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · have he : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_le_of_gt hy.1) (hx.2.trans he)
  · have he : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_le_of_gt hx.1) (hy.2.trans he)

theorem unit_interval_shift_lintegral (F : ℝ → ENNReal) (hF : Measurable F) (k : ℕ) :
    (∫⁻ u : unitInterval, F ((k:ℝ)+u) ∂volume) =
      ∫⁻ t in realWindow k, F t ∂volume := by
  let G (u : ℝ) := F ((k:ℝ)+u)
  have hG : Measurable G := hF.comp (measurable_const.add measurable_id)
  change (∫⁻ u : unitInterval, G u ∂volume) = _
  rw [unitInterval.measurePreserving_coe.lintegral_comp hG,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=(volume : Measure ℝ)) (a:=0) (b:=1)).symm]
  have e : (fun t : ℝ => (k:ℝ)+t) ⁻¹' realWindow k = Ioc (0:ℝ) 1 := by
    ext t
    change (k:ℝ)<(k:ℝ)+t ∧ (k:ℝ)+t ≤ (k:ℝ)+1 ↔ 0 < t ∧ t ≤ 1
    simp
  have h := (measurePreserving_add_left (volume : Measure ℝ) (k:ℝ)).setLIntegral_comp_preimage
    (show MeasurableSet (realWindow k) from measurableSet_Ioc) hF
  rw [e] at h
  exact h

/-- The first moment of the weighted count over all countable windows is
exactly its Lebesgue intensity integral on the positive half-line. -/
theorem poisson_whole_intensity (F : ℝ → ENNReal) (hF : Measurable F) :
    (∫⁻ w : IntensitySpace, ∑' k : ℕ, ∑ i ∈ range (w k).1, F ((k:ℝ)+(w k).2 i)
      ∂intensityLaw) = ∫⁻ t in Ioi (0:ℝ), F t ∂volume := by
  let A (k : ℕ) (u : unitInterval) := F ((k:ℝ)+u)
  have hA (k : ℕ) : Measurable (A k) :=
    hF.comp (measurable_const.add measurable_subtype_coe)
  let B (k : ℕ) (v : ℕ × (ℕ → unitInterval)) := ∑ i ∈ range v.1, A k (v.2 i)
  have hB (k : ℕ) : Measurable (B k) := measurable_from_prod_countable_right (fun n => by
    change Measurable (fun y : ℕ → unitInterval => ∑ i ∈ range n, A k (y i))
    exact measurable_sum _ (fun i _ => (hA k).comp (measurable_pi_apply i)))
  change (∫⁻ w : IntensitySpace, ∑' k : ℕ, B k (w k) ∂intensityLaw)=_
  have hBm (k : ℕ) : Measurable (fun w : IntensitySpace => B k (w k)) :=
    (hB k).comp (measurable_pi_apply k)
  rw [lintegral_tsum (f:=fun k (w : IntensitySpace) => B k (w k)) (fun k => (hBm k).aemeasurable)]
  have he (k : ℕ) : (∫⁻ w : IntensitySpace, B k (w k) ∂intensityLaw) =
      ∫⁻ t in realWindow k, F t ∂volume := by
    have h := (measurePreserving_eval_infinitePi
      (fun _ : ℕ => (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))) k)
    calc
      _ = ∫⁻ v, B k v ∂(poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) :=
        h.lintegral_comp (hB k)
      _ = ∫⁻ u : unitInterval, A k u ∂volume :=
        poisson_piece_lintegral_sum _ _ (hA k)
      _ = _ := unit_interval_shift_lintegral F hF k
  simp_rw [he]
  have e := (lintegral_iUnion (μ:=(volume : Measure ℝ)) (s:=realWindow)
    (fun _ => measurableSet_Ioc) realWindow_disjoint F).symm
  rw [realWindow_union] at e
  exact e

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Set Finset Filter

/-- Occupied windows use the enumerated analytic phases. Vacant slots use a
disjoint independent reserve family. This is an injection on the entire
rectangular index set, including vacant slots. -/
def paddedMarkIndex (N : ℕ → ℕ) (ki : ℕ × ℕ) : ℕ :=
  if ki.2 < N ki.1 then 2*(prefixCount N ki.1+ki.2) else 2*Nat.pair ki.1 ki.2+1

theorem paddedMarkIndex_injective (N : ℕ → ℕ) : Function.Injective (paddedMarkIndex N) := by
  have hm : Monotone (prefixCount N) := by
    intro k l h
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) (fun _ _ _ => Nat.zero_le _)
  have hs (k : ℕ) : prefixCount N (k+1) = prefixCount N k+N k := sum_range_succ N k
  intro a b e
  by_cases ha : a.2 < N a.1 <;> by_cases hb : b.2 < N b.1
  · simp only [paddedMarkIndex,ha,hb,if_true] at e
    have hk : a.1=b.1 := by
      rcases lt_trichotomy a.1 b.1 with h|h|h
      · have hle := hm (show a.1+1 ≤ b.1 by omega)
        rw [hs] at hle
        omega
      · exact h
      · have hle := hm (show b.1+1 ≤ a.1 by omega)
        rw [hs] at hle
        omega
    refine Prod.ext hk ?_
    rw [hk] at e
    omega
  · simp only [paddedMarkIndex,ha,hb,if_true,if_false] at e
    omega
  · simp only [paddedMarkIndex,ha,hb,if_true,if_false] at e
    omega
  · simp only [paddedMarkIndex,ha,hb,if_false] at e
    obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp (show Nat.pair a.1 a.2=Nat.pair b.1 b.2 by omega)
    exact Prod.ext h₁ h₂

theorem measurable_paddedMarkIndex {Ω : Type*} [MeasurableSpace Ω] (N : Ω → ℕ → ℕ)
    (hN : ∀ k, Measurable (fun w => N w k)) (ki : ℕ × ℕ) :
    Measurable (fun w => paddedMarkIndex (N w) ki) := by
  have hcut : MeasurableSet {w | ki.2 < N w ki.1} := measurableSet_lt measurable_const (hN _)
  have hsum : Measurable (fun w => prefixCount (N w) ki.1) :=
    Finset.measurable_sum _ (fun k _ => hN k)
  exact (measurable_const.mul (hsum.add_const ki.2)).ite hcut measurable_const

/-- Reindexing via a count-dependent padded injection preserves the entire
independent mark law. The proof uses a single ordinary product space and
avoids conditional distributions indexed by changing finite types. -/
theorem measurePreserving_paddedMarks {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) [SFinite ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (N : Ω → ℕ → ℕ) (hN : ∀ k, Measurable (fun w => N w k)) :
    MeasurePreserving (fun z : Ω × ((ℕ) → X) =>
      (z.1,fun ki : ℕ × ℕ => z.2 (paddedMarkIndex (N z.1) ki)))
      (ν.prod (Measure.infinitePi fun _ : ℕ => μ))
      (ν.prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)) := by
  refine (MeasurePreserving.id ν).skew_product (g:=fun (w : Ω) (s : (ℕ) → X) (ki : ℕ × ℕ) => s (paddedMarkIndex (N w) ki)) ?_ ?_
  · apply measurable_pi_iff.mpr
    intro ki
    have hEval : Measurable (fun z : (ℕ) × ((ℕ) → X) => z.2 z.1) :=
      measurable_from_prod_countable_right measurable_pi_apply
    exact hEval.comp (((measurable_paddedMarkIndex N hN ki).comp measurable_fst).prodMk measurable_snd)
  · exact Eventually.of_forall fun w =>
      Measure.map_infinitePi_infinitePi_of_inj (paddedMarkIndex_injective (N w))

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Set Finset Filter
open scoped ENNReal

/-- A slot's enumerated index is its within-window slot plus the previous
count. With total counts, this map is an exact bijection onto all indices. -/
theorem prefixSlot_bijective (N : ℕ → ℕ)
    (h : ∀ j, ∃ k, j < prefixCount N (k+1)) :
    Function.Bijective (fun ki : Σ k : ℕ, Fin (N k) => prefixCount N ki.1+ki.2.val) := by
  constructor
  · intro a b e
    have he : paddedMarkIndex N (a.1,a.2.val)=paddedMarkIndex N (b.1,b.2.val) := by
      simp only [paddedMarkIndex,a.2.isLt,b.2.isLt,if_true,e]
    have hpair := paddedMarkIndex_injective N he
    rcases a with ⟨k,i⟩
    rcases b with ⟨l,j⟩
    have hk := congrArg Prod.fst hpair
    change k=l at hk
    subst l
    have hj := congrArg Prod.snd hpair
    change i.val=j.val at hj
    rw [Fin.ext hj]
  · intro j
    let k := occupiedWindow N j (h j)
    have ⟨ha,hb⟩ := occupiedWindow_bounds N j (h j)
    have hk : j-prefixCount N k < N k := by
      change prefixCount N k ≤ j at ha
      change j < prefixCount N (k+1) at hb
      have hsucc : prefixCount N (k+1)=prefixCount N k+N k := Finset.sum_range_succ N k
      rw [hsucc] at hb
      omega
    exact ⟨⟨k,⟨j-prefixCount N k,hk⟩⟩,Nat.add_sub_of_le ha⟩

theorem enumerationTime_tsum {Ω : Type*} (N : Ω → ℕ → ℕ)
    (U : ℕ → ℕ → Ω → unitInterval)
    (hN : ∀ w j, ∃ k, j < prefixCount (N w) (k+1))
    (w : Ω) (hU : ∀ k i, (U k i w:ℝ)≠0) (W : ℝ → ENNReal) :
    (∑' j, W (enumerationTime N U hN j w)) =
      ∑' k : ℕ, ∑ i ∈ range (N w k), W ((k:ℝ)+U k i w) := by
  let R := Equiv.ofBijective (fun ki : Σ k : ℕ, Fin (N w k) => prefixCount (N w) ki.1+ki.2.val)
    (prefixSlot_bijective (N w) (hN w))
  calc
    _ = ∑' ki : Σ k : ℕ, Fin (N w k), W (enumerationTime N U hN (R ki) w) :=
      (R.tsum_eq _).symm
    _ = ∑' ki : Σ k : ℕ, Fin (N w k), W ((ki.1:ℝ)+U ki.1 ki.2 w) := by
      apply tsum_congr
      intro ki
      exact congrArg W (enumerationTime_slot N U hN w ki.2.isLt (hU ki.1 ki.2))
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      congr 1
      funext k
      rw [tsum_fintype]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ => W ((k:ℝ)+U k i w)) (N w k)

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Set Finset Filter
open scoped ENNReal

/-- A geometric upper tail gives integrability of a natural-valued search
index. The proof integrates its exact layer decomposition. -/
theorem integrable_nat_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Ω → ℕ} (hK : Measurable K)
    {C a : ENNReal} (hC : C<∞) (ha : a < 1)
    (ht : ∀ k : ℕ, μ {w | k < K w} ≤ C*a^k) : Integrable (fun w => (K w:ℝ)) μ := by
  let f (k : ℕ) (w : Ω) := ({u | k < K u}:Set Ω).indicator (fun _ => (1:ENNReal)) w
  have hs (k : ℕ) : MeasurableSet {w | k < K w} := measurableSet_lt measurable_const hK
  have hm (k : ℕ) : Measurable (f k) := measurable_const.indicator (hs k)
  have e (w : Ω) : (K w:ENNReal)=∑' k, f k w := by
    rw [tsum_eq_sum (s:=range (K w))]
    · have eq (k : ℕ) (hk : k∈range (K w)) : f k w=1 :=
        indicator_of_mem (show w∈{u | k < K u} from mem_range.mp hk) _
      rw [sum_congr rfl eq]
      simp
    · intro k hk
      have hw : w ∉ {u | k < K u} := fun h => hk (mem_range.mpr h)
      exact indicator_of_notMem hw _
  have hl (k : ℕ) : (∫⁻ w, f k w ∂μ)=μ {w | k < K w} := by
    change (∫⁻ w, ({u | k < K u}:Set Ω).indicator (fun _ => (1:ENNReal)) w ∂μ) = _
    rw [lintegral_indicator_const (hs k),one_mul]
  have hbound : (∫⁻ w, (K w:ENNReal) ∂μ) < ∞ := by
    simp_rw [e]
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp_rw [hl]
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum ht)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC (tsum_geometric_lt_top.mpr ha)
  refine ⟨(Measurable.of_discrete.comp hK).aestronglyMeasurable,?_⟩
  simpa only [hasFiniteIntegral_iff_norm,Real.norm_natCast,ENNReal.ofReal_natCast] using hbound

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped ENNReal

/-- Each required enumeration window has a finite mean despite the unbounded
Poisson counts. The null-set change to total counts is allowed. -/
theorem occupiedWindow_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ → Ω → ℕ} (hN : ∀ i, Measurable (N i)) (hi : iIndepFun N μ)
    (hL : ∀ i, HasLaw (N i) (poissonMeasure 1) μ)
    (M : Ω → ℕ → ℕ) (hm : ∀ i, Measurable (fun w => M w i))
    (hEq : ∀ᵐ w ∂μ, ∀ i, M w i=N i w)
    (hM : ∀ w j, ∃ k, j < prefixCount (M w) (k+1)) (j : ℕ) :
    Integrable (fun w => (occupiedWindow (M w) j (hM w j):ℝ)) μ := by
  let K (w : Ω) := occupiedWindow (M w) j (hM w j)
  have hK : Measurable K := measurable_occupiedWindow M hm j (fun w => hM w j)
  let a : ℝ := Real.exp (-(1/2))
  have ha0 : 0 ≤ a := Real.exp_nonneg _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  apply integrable_nat_of_geometric_tail hK (C:=ENNReal.ofReal ((2:ℝ)^j)) (a:=ENNReal.ofReal a)
    ENNReal.ofReal_lt_top (show ENNReal.ofReal a < 1 by exact ENNReal.ofReal_lt_one.mpr ha1)
  intro k
  let T := {w | prefixCount (fun i => N i w) (k+1) ≤ j}
  have ht : μ {w | k < K w} ≤ μ T := by
    apply measure_mono_ae
    filter_upwards [hEq] with w hw hk
    have hF : M w = fun i => N i w := funext hw
    have hnot : ¬ j < prefixCount (M w) (k+1) := Nat.find_min (hM w j) hk
    exact le_of_not_gt (by rw [hF] at hnot; exact hnot)
  have hB := poisson_prefix_lower_tail hN hi hL (k+1) j
  change μ.real T ≤ (2:ℝ)^j*a^(k+1) at hB
  refine ht.trans ?_
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ T)]
  change ENNReal.ofReal (μ.real T) ≤ ENNReal.ofReal ((2:ℝ)^j)*(ENNReal.ofReal a)^k
  rw [←ENNReal.ofReal_pow ha0,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact hB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ha0 ha1.le (Nat.le_succ k)) (by positivity))

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

theorem intensity_uniform_law (k i : ℕ) :
    MeasurePreserving (fun w : IntensitySpace => (w k).2 i) intensityLaw
      (volume : Measure unitInterval) := by
  let V := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  let ν := (poissonMeasure 1).prod V
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
  have hS : MeasurePreserving Prod.snd ν V := measurePreserving_snd
  exact (measurePreserving_eval_infinitePi _ i).comp (hS.comp h)

theorem intensity_uniform_ae_positive :
    ∀ᵐ w ∂intensityLaw, ∀ k i, ((w k).2 i : ℝ)≠0 := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro i
  have he : ∀ᵐ u : unitInterval ∂volume, u ≠ (0:unitInterval) := by
    rw [ae_iff]
    have ee : {u : unitInterval | ¬u≠0}={0} := by ext u; simp
    rw [ee,measure_singleton]
  have hnot : ∀ᵐ u : unitInterval ∂volume, (u:ℝ)≠0 :=
    he.mono fun u hu e => hu (Subtype.ext e)
  exact (intensity_uniform_law k i).quasiMeasurePreserving.tendsto_ae hnot

/-- A single measurable positive enumeration realizes the full rate-one
intensity. Every enumerated time also has an integrable positive first moment. -/
theorem intensity_exists_times :
    ∃ T : ℕ → IntensitySpace → ℝ, (∀ j, Measurable (T j)) ∧
      (∀ j w, 0 < T j w) ∧ (∀ j, Integrable (T j) intensityLaw) ∧
      ∀ A : ℝ → ENNReal, Measurable A →
        (∫⁻ w, ∑' j, A (T j w) ∂intensityLaw) =
          ∫⁻ t in Ioi (0:ℝ), A t := by
  obtain ⟨M,hM,hEq,hTotal⟩ := intensity_total_sequence
  let N (w : IntensitySpace) (k : ℕ) := M k w
  let U (k i : ℕ) (w : IntensitySpace) := (w k).2 i
  let T (j : ℕ) := enumerationTime N U hTotal j
  have hm (j : ℕ) : Measurable (T j) :=
    enumerationTime_measurable N U hM intensity_mark_measurable hTotal j
  have hp (j : ℕ) (w : IntensitySpace) : 0 < T j w :=
    enumerationTime_pos N U hTotal j w
  refine ⟨T,hm,hp,?_,?_⟩
  · intro j
    let K (w : IntensitySpace) := occupiedWindow (N w) j (hTotal w j)
    have hK : Integrable (fun w => (K w:ℝ)) intensityLaw :=
      occupiedWindow_integrable intensity_count_measurable intensity_independent_counts
        intensity_count_law N hM hEq hTotal j
    refine (hK.add (integrable_const (1:ℝ))).mono' (hm j).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hp j w).le]
      change (K w:ℝ)+(if (U (K w) (j-prefixCount (N w) (K w)) w : ℝ)=0 then 1/2 else _) ≤ (K w:ℝ)+1
      split
      · linarith
      · gcongr
        exact (U _ _ w).property.2
  · intro A hA
    refine Eq.trans (lintegral_congr_ae ?_) (poisson_whole_intensity A hA)
    filter_upwards [intensity_uniform_ae_positive,hEq] with w hUw hEw
    simp only [T]
    rw [enumerationTime_tsum N U hTotal w hUw]
    apply tsum_congr
    intro k
    change (∑ i ∈ range (N w k), A ((k:ℝ)+(w k).2 i)) = _
    rw [show N w k=(w k).1 from hEw k]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Real Set
open scoped ENNReal

/-- A single positive enumerated point has an integrable inverse power
below exponent one once the complete Poisson first-moment identity is
available. Splitting at one avoids any tail assumption on that point. -/
theorem inverse_moment_of_intensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (T : ℕ → Ω → ℝ)
    (hT : ∀ j, Measurable (T j)) (h0 : ∀ᵐ w ∂μ, ∀ j, 0 < T j w)
    (hSum : ∀ A : ℝ → ENNReal, Measurable A →
      (∫⁻ w, ∑' j, A (T j w) ∂μ) = ∫⁻ t in Ioi (0:ℝ), A t)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (j : ℕ) :
    Integrable (fun w => (T j w)^(-s)) μ := by
  let S := Ioc (0:ℝ) 1
  let A (t : ℝ) := S.indicator (fun x => ENNReal.ofReal (x^(-s))) t
  have hA : Measurable A := (show Measurable (fun x : ℝ => ENNReal.ofReal (x^(-s))) by
    fun_prop).indicator measurableSet_Ioc
  have hm : Measurable (fun w => (T j w)^(-s)) := by fun_prop
  have hsI : IntegrableOn (fun t : ℝ => t^(-s)) S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s))
  have hnear : (∫⁻ t in Ioi (0:ℝ), A t) < ∞ := by
    dsimp only [A]
    rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioi_self : S ⊆ Ioi 0)]
    rw [←ofReal_integral_eq_lintegral_ofReal hsI
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Real.rpow_nonneg hx.1.le _)]
    exact ENNReal.ofReal_lt_top
  have hB : ∀ᵐ w ∂μ, ENNReal.ofReal ‖(T j w)^(-s)‖ ≤ 1+∑' i, A (T i w) := by
    filter_upwards [h0] with w hw
    have hpos := hw j
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    by_cases le : T j w ≤ 1
    · have e : ENNReal.ofReal ((T j w)^(-s))=A (T j w) :=
        (indicator_of_mem (show T j w∈S from ⟨hpos,le⟩)
          (fun x => ENNReal.ofReal (x^(-s)))).symm
      rw [e]
      exact (ENNReal.le_tsum j).trans (le_add_left le_rfl)
    · have hle : (T j w)^(-s) ≤ 1 := by
        rw [Real.rpow_neg hpos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_of_not_ge le) hs0.le)
      exact (ENNReal.ofReal_le_one.mpr hle).trans (le_add_right le_rfl)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  apply lt_of_le_of_lt (lintegral_mono_ae hB)
  rw [lintegral_add_left measurable_const (fun w => ∑' i, A (T i w)),lintegral_const,measure_univ,mul_one,hSum A hA]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hnear⟩

end Hist06.Hardy

namespace Hist06.Hardy
open Real MeasureTheory Filter

/-- A finite positive moment and a finite inverse moment give the
integrable logarithm required to construct a holomorphic outer amplitude. -/
theorem integrable_log_of_positive_inverse_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {t : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (ht : AEStronglyMeasurable t μ) (hpos : ∀ᵐ x ∂μ, 0 < t x)
    (hT : Integrable t μ) (hi : Integrable (fun x => (t x)^(-s)) μ) :
    Integrable (fun x => Real.log (t x)) μ := by
  have hneg (y : ℝ) (hy : 0 < y) : -Real.log y ≤ y^(-s)/s := by
    have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (-s))
    rw [Real.log_rpow hy] at he
    apply (le_div_iff₀ hs).mpr
    linarith
  have hposlog (y : ℝ) (hy : 0 < y) : Real.log y ≤ y :=
    (Real.log_le_sub_one_of_pos hy).trans (by linarith)
  refine (hT.add (hi.div_const s)).mono' ((Real.measurable_log.comp_aemeasurable ht.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [hpos] with x hx
  change ‖Real.log (t x)‖ ≤ t x+(t x)^(-s)/s
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hnon : 0 ≤ (t x)^(-s)/s := div_nonneg (Real.rpow_nonneg hx.le _) hs.le
  constructor
  · linarith [hneg (t x) hx]
  · linarith [hposlog (t x) hx]

theorem outer_intensity_exponential {p q t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Real.exp (q*(-Real.log t / p))=t^(-(q/p)) := by
  rw [Real.rpow_def_of_pos ht]
  congr 1
  field_simp [hp.ne']

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Set Filter OMA.X_mo_364960
open scoped Topology

noncomputable def outerFromLog (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Real.circleAverage (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 1)

theorem differentiable_outerFromLog {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1) :
    DifferentiableOn ℂ (outerFromLog g) (Metric.ball 0 1) := by
  have hg' : CircleIntegrable (fun z => (g z : ℂ)) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
    exact Complex.ofRealCLM.integrable_comp hg
  exact Complex.differentiable_exp.comp_differentiableOn
    (differentiableOn_circleAverage_herglotzRieszKernel_smul hg')

private theorem mean_phase_eq_avg_real (f : ℂ → ℝ) :
    (∫ x : Torus, f (phase x) ∂σ) = Real.circleAverage f 0 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [inv_one, one_smul, zero_add]
  have h (x : ℝ) : phase (x : Torus) = circleMap 0 1 ((2*Real.pi)*x) := by
    simp [phase, AddCircle.toCircle, circleMap]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (circleMap 0 1 x)) hπ.ne']
  simp [Real.circleAverage]

theorem norm_outerFromLog {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖outerFromLog g w‖ = Real.exp (∫ x : Torus, poissonKernel 0 w (phase x) * g (phase x) ∂σ) := by
  rw [outerFromLog, Complex.norm_exp, re_circleAverage_herglotzRieszKernel_smul hg
    (mem_ball_zero_iff.mpr hw), ← poissonKernel_eq_re_herglotzRieszKernel]
  exact congrArg Real.exp (mean_phase_eq_avg_real
    (fun z => poissonKernel 0 w z * g z)).symm

theorem poisson_mass {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ x : Torus, poissonKernel 0 w (phase x) ∂σ)=1 := by
  have h := poisson_constant 1 w hw
  simp only [Complex.real_smul,mul_one] at h
  have h' := congrArg Complex.re h
  rw [integral_complex_ofReal] at h'
  simpa only [Complex.ofReal_re, Complex.one_re] using h'

private theorem integrable_with_kernel {g : Torus → ℝ} (hg : Integrable g σ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun x => poissonKernel 0 w (phase x) * g x) σ := by
  simpa only [smul_eq_mul,Pi.mul_def] using hg.bdd_smul ((1+‖w‖)/(1-‖w‖))
    (poisson_phase_continuous hw).aestronglyMeasurable (Eventually.of_forall fun x => by
      have h := poisson_phase_bounds hw le_rfl x
      simpa only [Real.norm_of_nonneg h.1] using h.2)

theorem weighted_jensen_exponential {g : Torus → ℝ} (hg : Integrable g σ)
    (he : Integrable (Real.exp ∘ g) σ) {w : ℂ} (hw : ‖w‖ < 1) :
    Real.exp (∫ x : Torus, poissonKernel 0 w (phase x) * g x ∂σ) ≤
      ∫ x : Torus, poissonKernel 0 w (phase x) * Real.exp (g x) ∂σ := by
  let K (x : Torus) := poissonKernel 0 w (phase x)
  have hK : Continuous K := poisson_phase_continuous hw
  have hK0 (x : Torus) : 0 ≤ K x := (poisson_phase_bounds hw le_rfl x).1
  have hKi : Integrable K σ := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ν := σ.withDensity (fun x => ENNReal.ofReal (K x))
  let : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hK0),
      poisson_mass hw, ENNReal.ofReal_one]⟩
  have hm := hK.measurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂σ, ENNReal.ofReal (K x) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hready (f : Torus → ℝ) (hf : Integrable f σ) : Integrable f ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hfin]
    simpa only [ENNReal.toReal_ofReal (hK0 _), smul_eq_mul] using integrable_with_kernel hf hw
  have j := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ : Torus => mem_univ (g _))) (hready g hg) (hready _ he)
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin,
    integral_withDensity_eq_integral_toReal_smul hm hfin] at j
  simpa only [ENNReal.toReal_ofReal (hK0 _), smul_eq_mul,Function.comp_def] using j

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Set Filter OMA.X_mo_364960
open scoped Topology

private theorem norm_rphase {r : ℝ} (h0 : 0 ≤ r) (x : Torus) :
    ‖(r:ℂ)*phase x‖=r := by simp [Complex.norm_real,Real.norm_of_nonneg h0]

private theorem poisson_rotate_to_origin (r : ℝ) (x y : Torus) :
    poissonKernel 0 ((r:ℂ)*phase x) (phase y) =
      poissonKernel 0 (r:ℂ) (phase (y-x)) := by
  have hphase : phase (y-x) = phase y * phase (-x) := by
    simp only [phase,sub_eq_add_neg,AddCircle.toCircle_add,Circle.coe_mul]
  have hinv : phase x * phase (-x) = 1 := by
    change ((AddCircle.toCircle x : Circle) : ℂ) * ((AddCircle.toCircle (-x) : Circle) : ℂ) = 1
    rw [←Circle.coe_mul, ←AddCircle.toCircle_add,add_neg_cancel, AddCircle.toCircle_zero]
    rfl
  have hfact : phase y-(r:ℂ)*phase x = phase x*(phase (y-x)-(r:ℂ)) := by
    rw [hphase]
    linear_combination -phase y * hinv
  have hnorm : ‖phase y-(r:ℂ)*phase x‖=‖phase (y-x)-(r:ℂ)‖ := by
    rw [hfact,norm_mul,phase_norm,one_mul]
  simp only [poissonKernel,sub_zero,hnorm,norm_mul,phase_norm,mul_one]

/-- A nonnegative Poisson kernel has the same mass in either variable. -/
theorem poisson_circle_mass_in_pole {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y : Torus) :
    (∫ x : Torus, poissonKernel 0 ((r:ℂ)*phase x) (phase y) ∂σ)=1 := by
  have hr : ‖(r:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_of_nonneg hr0] using hr1
  simp only [poisson_rotate_to_origin]
  let S := MeasurableEquiv.subLeft y
  have hS : MeasurePreserving S σ σ := by
    change MeasurePreserving (fun x : Torus => y-x) σ σ
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left σ y).comp (Measure.measurePreserving_neg σ)
  exact (hS.integral_comp S.measurableEmbedding
    (fun x => poissonKernel 0 (r:ℂ) (phase x))).trans (poisson_mass hr)

/-- Integrating an integrable real Poisson average in the pole direction
preserves the angular mean. -/
theorem integral_poisson_avg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : Torus → ℝ} (hg : Integrable g σ) :
    (∫ x : Torus, ∫ y : Torus, poissonKernel 0 ((r:ℂ)*phase x) (phase y) * g y ∂σ ∂σ)
      = ∫ y, g y ∂σ := by
  have hr : ‖(r:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_of_nonneg hr0] using hr1
  let K (xy : Torus × Torus) := poissonKernel 0 ((r:ℂ)*phase xy.1) (phase xy.2)
  have hK : Continuous K := by
    simp only [K, poisson_rotate_to_origin]
    exact (poisson_phase_continuous hr).comp (continuous_snd.sub continuous_fst)
  have hKi : Integrable (fun xy => K xy * g xy.2) (σ.prod σ) := by
    have hgs : Integrable (g ∘ Prod.snd) (σ.prod σ) := hg.comp_snd σ
    have hbound (xy : Torus × Torus) : ‖K xy‖ ≤ (1+r)/(1-r) := by
      have h := poisson_phase_bounds hr1 (norm_rphase hr0 xy.1).le xy.2
      simpa only [K, Real.norm_of_nonneg h.1] using h.2
    simpa only [smul_eq_mul,Pi.mul_def,Function.comp_def] using
      hgs.bdd_smul ((1+r)/(1-r)) hK.aestronglyMeasurable (Eventually.of_forall hbound)
  calc
    _ = ∫ y : Torus, ∫ x : Torus, K (x,y)*g y ∂σ ∂σ := integral_integral_swap hKi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [integral_mul_const]
      simp only [K,poisson_circle_mass_in_pole hr0 hr1,one_mul]

theorem outer_power_integral_le {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1)
    (hl : Integrable (fun x : Torus => g (phase x)) σ) {p r : ℝ}
    (hp : Integrable (fun x : Torus => Real.exp (p*g (phase x))) σ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ x : Torus, ‖outerFromLog g ((r:ℂ)*phase x)‖^p ∂σ) ≤
      ∫ x : Torus, Real.exp (p*g (phase x)) ∂σ := by
  have hnorm (x : Torus) : ‖(r:ℂ)*phase x‖ < 1 := (norm_rphase hr0 x).trans_lt hr1
  have hcontinuous : Continuous (fun x : Torus => outerFromLog g ((r:ℂ)*phase x)) :=
    (differentiable_outerFromLog hg).continuousOn.comp_continuous
      (continuous_const.mul phase_continuous) (fun x => mem_ball_zero_iff.mpr (hnorm x))
  have hmeas : AEStronglyMeasurable (fun x : Torus => ‖outerFromLog g ((r:ℂ)*phase x)‖^p) σ :=
    (hcontinuous.norm.rpow_const (fun _ => Or.inl (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)))).aestronglyMeasurable
  let f (x : Torus) := Real.exp (p*g (phase x))
  have hupper (x : Torus) : ‖outerFromLog g ((r:ℂ)*phase x)‖^p ≤
      ∫ y : Torus, poissonKernel 0 ((r:ℂ)*phase x) (phase y) * f y ∂σ := by
    rw [norm_outerFromLog hg (hnorm x), ←Real.exp_mul]
    have hj := weighted_jensen_exponential (hl.const_mul p) hp (hnorm x)
    convert hj using 2
    rw [←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hu (x : Torus) : 0 ≤ ‖outerFromLog g ((r:ℂ)*phase x)‖^p := by positivity
  have hd : Integrable (fun x : Torus =>
      ∫ y : Torus, poissonKernel 0 ((r:ℂ)*phase x) (phase y) * f y ∂σ) σ := by
    have hR : ‖(r:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_of_nonneg hr0] using hr1
    have hc : Continuous (fun xy : Torus × Torus =>
        poissonKernel 0 ((r:ℂ)*phase xy.1) (phase xy.2)) := by
      simp only [poisson_rotate_to_origin]
      exact (poisson_phase_continuous hR).comp (continuous_snd.sub continuous_fst)
    apply Integrable.integral_prod_left (f := fun xy : Torus × Torus =>
      poissonKernel 0 ((r:ℂ)*phase xy.1) (phase xy.2) * f xy.2)
    have hfb : Integrable (f ∘ Prod.snd) (σ.prod σ) := hp.comp_snd σ
    simpa only [smul_eq_mul,Pi.mul_def,Function.comp_def] using
      hfb.bdd_smul ((1+r)/(1-r)) hc.aestronglyMeasurable (Eventually.of_forall fun xy => by
        have h := poisson_phase_bounds hr1 (norm_rphase hr0 xy.1).le xy.2
        simpa only [Real.norm_of_nonneg h.1] using h.2)
  have hfI : Integrable (fun x : Torus => ‖outerFromLog g ((r:ℂ)*phase x)‖^p) σ :=
    hd.mono' hmeas (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hu x)] using hupper x)
  exact (integral_mono_ae hfI hd (Eventually.of_forall hupper)).trans_eq
    (integral_poisson_avg hr0 hr1 hp)

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Set Filter OMA.X_mo_364960
open scoped Topology

noncomputable def poissonOnCircle (r : ℝ) (x y : Torus) : ℝ :=
  poissonKernel 0 ((r:ℂ)*phase x) (phase y)

noncomputable def poissonAverage (r : ℝ) (g : Torus → ℝ) (x : Torus) : ℝ :=
  ∫ y : Torus, poissonOnCircle r x y * g y ∂σ

private theorem phase_inj : Function.Injective phase := fun _ _ h =>
  AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

private theorem norm_rphase_peak {r : ℝ} (hr0 : 0 ≤ r) (x : Torus) :
    ‖(r:ℂ)*phase x‖=r := by simp [Complex.norm_real,Real.norm_of_nonneg hr0]

private theorem poisson_even_limit {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (x : Torus) {u : Set Torus} (hu : IsOpen u) (hx : x∈u) :
    TendstoUniformlyOn (fun n => poissonOnCircle (r n) x) 0 atTop uᶜ := by
  rcases (uᶜ).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact tendstoUniformlyOn_empty
  have hC : IsCompact uᶜ := hu.isClosed_compl.isCompact
  have hc : Continuous (fun y : Torus => ‖phase y-phase x‖) :=
    (phase_continuous.sub continuous_const).norm
  obtain ⟨z,hz,hmin⟩ := hC.exists_isMinOn hne hc.continuousOn
  let δ := ‖phase z-phase x‖
  have hδ : 0 < δ := by
    dsimp [δ]
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr fun he' => hz ((phase_inj he').symm ▸ hx)
  have hδle (y : Torus) (hy : y∈uᶜ) : δ ≤ ‖phase y-phase x‖ := hmin hy
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hl : Tendsto (fun n => (1-(r n)^2)/(δ/2)^2) atTop (𝓝 0) := by
    have h0' : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (h0'.sub (hr.pow 2)).div_const ((δ/2)^2)
    simpa only [one_pow,sub_self,zero_div] using h
  have hclose := (tendsto_order.mp hr).1 (1-δ/2) (by linarith)
  filter_upwards [hclose, (tendsto_order.mp hl).2 ε hε] with i hi heps y hy
  have hdist : δ/2 ≤ ‖phase y-(r i:ℂ)*phase x‖ := by
    have htriangle := norm_sub_le (phase y-(r i:ℂ)*phase x) (phase x-(r i:ℂ)*phase x)
    have hd : ‖phase x-(r i:ℂ)*phase x‖=1-r i := by
      rw [show phase x-(r i:ℂ)*phase x=(1-(r i:ℂ))*phase x by ring,
        norm_mul,phase_norm,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (h1 i).le)]
    have hsum : phase y-(r i:ℂ)*phase x-(phase x-(r i:ℂ)*phase x)=phase y-phase x := by ring
    rw [hd,hsum] at htriangle
    linarith [hδle y hy]
  have hn : 0 ≤ 1-(r i)^2 := by nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i).le)]
  have hp : 0 ≤ poissonOnCircle (r i) x y :=
    (poisson_phase_bounds (h1 i) (norm_rphase_peak (h0 i) x).le y).1
  simp only [Pi.zero_apply,dist_zero_left, Real.norm_of_nonneg hp]
  apply lt_of_le_of_lt _ heps
  unfold poissonOnCircle poissonKernel
  simp only [sub_zero,phase_norm,one_pow,norm_rphase_peak (h0 i)]
  exact div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ (by positivity) hdist 2)

theorem poissonAverage_tendsto_of_continuous {g : Torus → ℝ} (hg : Continuous g)
    {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1))
    (x : Torus) : Tendsto (fun n => poissonAverage (r n) g x) atTop (𝓝 (g x)) := by
  have hnr (n : ℕ) : ‖(r n:ℂ)*phase x‖ < 1 := (norm_rphase_peak (h0 n) x).trans_lt (h1 n)
  have hev := tendsto_integral_peak_smul_of_integrable_of_tendsto
    (μ:=σ) (t:=univ) (φ:=fun n => poissonOnCircle (r n) x) (x₀:=x)
    MeasurableSet.univ univ_mem (measure_ne_top _ _)
    (Eventually.of_forall fun n y => (poisson_phase_bounds (h1 n) (norm_rphase_peak (h0 n) x).le y).1)
    (fun u hu hx => poisson_even_limit h0 h1 hr x hu hx)
    (by simp only [setIntegral_univ,poissonOnCircle,poisson_mass (hnr _)]; exact tendsto_const_nhds)
    (Eventually.of_forall fun n => (poisson_phase_continuous (hnr n)).aestronglyMeasurable)
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hg.continuousAt.tendsto
  simpa only [poissonAverage,smul_eq_mul] using hev

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Set Filter OMA.X_mo_364960
open scoped Topology

private theorem radial_norm {r : ℝ} (hr0 : 0 ≤ r) (x : Torus) :
    ‖(r:ℂ)*phase x‖=r := by simp [Complex.norm_real,Real.norm_of_nonneg hr0]

private theorem poisson_continuous_prod {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Continuous (fun xy : Torus × Torus => poissonOnCircle r xy.1 xy.2) := by
  have hx : Continuous (fun xy : Torus × Torus => (r:ℂ)*phase xy.1) :=
    continuous_const.mul (phase_continuous.comp continuous_fst)
  have hy : Continuous (fun xy : Torus × Torus => phase xy.2) :=
    phase_continuous.comp continuous_snd
  simp only [poissonOnCircle,poissonKernel,sub_zero]
  refine (hy.norm.pow 2 |>.sub (hx.norm.pow 2)).div ((hy.sub hx).norm.pow 2) ?_
  intro xy
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have e := congrArg norm (sub_eq_zero.mp he)
  rw [phase_norm,radial_norm h0] at e
  linarith

private theorem integrable_poisson_weight {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (x : Torus) {f : Torus → ℝ} (hf : Integrable f σ) :
    Integrable (fun y => poissonOnCircle r x y * f y) σ := by
  have hc := poisson_phase_continuous ((radial_norm h0 x).trans_lt h1)
  simpa only [poissonOnCircle, smul_eq_mul,Pi.mul_def] using
    hf.bdd_smul ((1+r)/(1-r)) hc.aestronglyMeasurable (Eventually.of_forall fun y => by
      have h := poisson_phase_bounds h1 (radial_norm h0 x).le y
      simpa only [Real.norm_of_nonneg h.1] using h.2)

theorem poissonAverage_integrable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    {f : Torus → ℝ} (hf : Integrable f σ) : Integrable (poissonAverage r f) σ := by
  apply Integrable.integral_prod_left (f := fun xy : Torus×Torus =>
    poissonOnCircle r xy.1 xy.2 * f xy.2)
  simpa only [smul_eq_mul,Pi.mul_def] using
    (hf.comp_snd σ).bdd_smul ((1+r)/(1-r)) (poisson_continuous_prod h0 h1).aestronglyMeasurable
      (Eventually.of_forall fun xy => by
        have h := poisson_phase_bounds h1 (radial_norm h0 xy.1).le xy.2
        simpa only [poissonOnCircle,Real.norm_of_nonneg h.1] using h.2)

theorem poissonAverage_norm_integral_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    {f : Torus → ℝ} (hf : Integrable f σ) :
    (∫ x, ‖poissonAverage r f x‖ ∂σ) ≤ ∫ x, ‖f x‖ ∂σ := by
  have point (x : Torus) : ‖poissonAverage r f x‖ ≤ poissonAverage r (fun y => ‖f y‖) x := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [] with y
    have hp : 0 ≤ poissonOnCircle r x y := (poisson_phase_bounds h1 (radial_norm h0 x).le y).1
    rw [norm_mul,Real.norm_of_nonneg hp]
  exact (integral_mono_ae (poissonAverage_integrable h0 h1 hf).norm
    (poissonAverage_integrable h0 h1 hf.norm) (Eventually.of_forall point)).trans_eq
    (integral_poisson_avg h0 h1 hf.norm)

theorem poissonAverage_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {f g : Torus → ℝ}
    (hf : Integrable f σ) (hg : Integrable g σ) (x : Torus) :
    poissonAverage r (f-g) x = poissonAverage r f x - poissonAverage r g x := by
  simp only [poissonAverage,Pi.sub_apply,mul_sub]
  exact integral_sub (integrable_poisson_weight h0 h1 x hf) (integrable_poisson_weight h0 h1 x hg)

private theorem poissonAverage_L1_continuous {f : Torus → ℝ} (hf : Continuous f)
    {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, ‖poissonAverage (r n) f x-f x‖ ∂σ) atTop (𝓝 0) := by
  have hi : Integrable f σ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M,hM⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  have hbound (x : Torus) : ‖f x‖ ≤ M := hM _ ⟨x,mem_univ _,rfl⟩
  have hupper (n : ℕ) (x : Torus) : ‖poissonAverage (r n) f x‖ ≤ M := by
    have hn := (radial_norm (h0 n) x).trans_lt (h1 n)
    have hp (y : Torus) : 0 ≤ poissonOnCircle (r n) x y :=
      (poisson_phase_bounds (h1 n) (radial_norm (h0 n) x).le y).1
    change ‖∫ y, poissonOnCircle (r n) x y*f y ∂σ‖ ≤ M
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ = ∫ y, poissonOnCircle (r n) x y*‖f y‖ ∂σ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change ‖poissonOnCircle (r n) x y * f y‖ = poissonOnCircle (r n) x y * ‖f y‖
          rw [norm_mul,Real.norm_of_nonneg (hp y)]
      _ ≤ ∫ y, poissonOnCircle (r n) x y*M ∂σ :=
        integral_mono_ae (integrable_poisson_weight (h0 n) (h1 n) x hi.norm)
          (integrable_poisson_weight (h0 n) (h1 n) x (integrable_const M))
          (Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hbound y) (hp y))
      _ = M := by rw [integral_mul_const]; simp only [poissonOnCircle,poisson_mass hn,one_mul]
  have he := tendsto_integral_filter_of_dominated_convergence (μ:=σ)
    (F:=fun n x => ‖poissonAverage (r n) f x-f x‖) (f:=fun _ => (0:ℝ)) (fun _=>2*M)
    (Eventually.of_forall fun n => ((poissonAverage_integrable (h0 n) (h1 n) hi).sub hi).norm.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => by
      simp only [Real.norm_of_nonneg (norm_nonneg (_ - _))]
      exact (norm_sub_le _ _).trans (by linarith [hupper n x,hbound x]))
    (integrable_const _) (Eventually.of_forall fun x => by
      have he := ((poissonAverage_tendsto_of_continuous hf h0 h1 hr x).sub_const (f x)).norm
      simpa only [sub_self,norm_zero] using he)
  simpa only [integral_zero] using he

/-- Poisson averaging converges strongly in L1 for every integrable real
boundary datum. Continuous density and contraction make the kernel's
pointwise convergence sufficient. -/
theorem poissonAverage_L1 {f : Torus → ℝ} (hf : Integrable f σ)
    {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, ‖poissonAverage (r n) f x-f x‖ ∂σ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfP : MemLp f 1 σ := memLp_one_iff_integrable.mpr hf
  have dense : DenseRange (ContinuousMap.toLp 1 σ ℝ : C(Torus,ℝ) →L[ℝ] Lp ℝ 1 σ) :=
    ContinuousMap.toLp_denseRange _ _ _ ENNReal.one_ne_top
  obtain ⟨g,hgdist⟩ := dense.exists_dist_lt (hfP.toLp f) (show 0 < ε/4 by positivity)
  have hg : Integrable (⇑g) σ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgP : MemLp (⇑g) 1 σ := memLp_one_iff_integrable.mpr hg
  have hform : dist (hfP.toLp f) (hgP.toLp (⇑g)) = ∫ x, ‖f x-g x‖ ∂σ := by
    rw [Lp.dist_edist,Lp.edist_toLp_toLp,eLpNorm_one_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (f:=fun x=>f x-g x) (hf.sub hg).aestronglyMeasurable]
    rfl
  have hfg : (∫ x, ‖f x-g x‖ ∂σ) < ε/4 := by
    rw [←hform]
    change dist (hfP.toLp f) (ContinuousMap.toLp 1 σ ℝ g) < ε/4
    simpa only [dist_comm] using hgdist
  have hlim := poissonAverage_L1_continuous g.continuous h0 h1 hr
  rw [Metric.tendsto_nhds] at hlim
  filter_upwards [hlim (ε/2) (by positivity)] with n hn
  have hp (h : Torus → ℝ) (hi : Integrable h σ) :=
    poissonAverage_integrable (h0 n) (h1 n) hi
  have hnorm (x : Torus) : ‖poissonAverage (r n) f x-f x‖ ≤
      ‖poissonAverage (r n) (f-g) x‖ + ‖poissonAverage (r n) g x-g x‖ + ‖f x-g x‖ := by
    rw [poissonAverage_sub (h0 n) (h1 n) hf hg]
    have he : poissonAverage (r n) f x-f x =
        (poissonAverage (r n) f x-poissonAverage (r n) g x) +
        (poissonAverage (r n) g x-g x) - (f x-g x) := by ring
    nth_rw 1 [he]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hms : (∫ x, ‖poissonAverage (r n) f x-f x‖ ∂σ) ≤
      (∫ x, ‖poissonAverage (r n) (f-g) x‖ ∂σ) +
      (∫ x, ‖poissonAverage (r n) g x-g x‖ ∂σ) + ∫ x, ‖f x-g x‖ ∂σ := by
    have i₁ := (hp _ (hf.sub hg)).norm
    have i₂ := ((hp _ hg).sub hg).norm
    have i₃ := (hf.sub hg).norm
    have he := integral_mono_ae ((hp _ hf).sub hf).norm ((i₁.add i₂).add i₃)
      (Eventually.of_forall hnorm)
    simp only [Pi.add_apply,Pi.sub_apply] at he
    refine he.trans_eq ?_
    have e := (integral_add (i₁.add i₂) i₃).trans
      (congrArg (fun a => a+_) (integral_add i₁ i₂))
    simpa only [Pi.add_apply,Pi.sub_apply] using e
  have hm := poissonAverage_norm_integral_le (h0 n) (h1 n) (hf.sub hg)
  simp only [Pi.sub_apply] at hm
  have hn' : (∫ x, ‖poissonAverage (r n) g x-g x‖ ∂σ) < ε/2 :=
    (le_abs_self _).trans_lt (by simpa only [dist_eq_norm,sub_zero,Real.norm_eq_abs] using hn)
  rw [dist_zero_right,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  linarith

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

/-- Two convergences in measure suffice to identify an outer boundary
modulus. Taking a common a.e. subsequence bypasses any proof of a radial
limit for the imaginary part of the Herglotz integral. -/
theorem norm_ae_eq_exp_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} {L : ℕ → Ω → ℝ} {F : Ω → ℂ} {ℓ : Ω → ℝ}
    (hf : TendstoInMeasure μ f atTop F) (hL : TendstoInMeasure μ L atTop ℓ)
    (relation : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖=Real.exp (L n x)) :
    ∀ᵐ x ∂μ, ‖F x‖=Real.exp (ℓ x) := by
  obtain ⟨u,hu,huAE⟩ := hL.exists_seq_tendsto_ae
  obtain ⟨v,hv,hvAE⟩ := (hf.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [huAE,hvAE,ae_all_iff.2 relation] with x hxL hxF hrel
  have left := hxF.norm
  have right := Real.continuous_exp.continuousAt.tendsto.comp (hxL.comp hv.tendsto_atTop)
  apply tendsto_nhds_unique left
  convert right using 1
  funext n
  exact hrel (u (v n))

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Set Complex Real OMA.X_mo_364960
open scoped Topology

theorem poissonAverage_tendstoInMeasure {f : Torus → ℝ} (hf : Integrable f σ)
    {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    TendstoInMeasure σ (fun n => poissonAverage (r n) f) atTop f := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:= (1:ENNReal)) one_ne_zero
    (fun n => (poissonAverage_integrable (h0 n) (h1 n) hf).aestronglyMeasurable)
    hf.aestronglyMeasurable
  have hfinite (n : ℕ) : eLpNorm (poissonAverage (r n) f-f) 1 σ ≠ ⊤ :=
    (memLp_one_iff_integrable.mpr ((poissonAverage_integrable (h0 n) (h1 n) hf).sub hf)).2.ne
  apply (ENNReal.tendsto_toReal_zero_iff hfinite).mp
  have he (n : ℕ) : (eLpNorm (poissonAverage (r n) f-f) 1 σ).toReal =
      ∫ x, ‖poissonAverage (r n) f x-f x‖ ∂σ := by
    change _ = ∫ x, ‖(poissonAverage (r n) f-f) x‖ ∂σ
    rw [integral_norm_eq_lintegral_enorm ((poissonAverage_integrable (h0 n) (h1 n) hf).sub hf).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm]
  simpa only [Function.comp_def,he] using poissonAverage_L1 hf h0 h1 hr

/-- The Poisson construction realizes the modulus \(\exp g\) on its
\(L^p\) boundary whenever the relevant logarithm and exponential moment are
integrable. The supplied radial sequence may be chosen independently. -/
theorem outer_boundary_realizes_modulus {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1)
    (hi : Integrable (fun x : Torus => g (phase x)) σ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hmom : Integrable (fun x : Torus => Real.exp (p*g (phase x))) σ)
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    ∃ b : Lp ℂ (ENNReal.ofReal p) σ, ∃ hm : ∀ n,
      MemLp (radialOnCircle (outerFromLog g) (r n)) (ENNReal.ofReal p) σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle (outerFromLog g) (r n))) atTop (𝓝 b) ∧
      ∀ᵐ x : Torus ∂σ, ‖b x‖=Real.exp (g (phase x)) := by
  let a : ENNReal := ⨆ t ∈ Ico (0:ℝ) 1, ENNReal.ofReal ((radialPower p (outerFromLog g) t)^(1/p))
  have hfin : a < ⊤ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal ((∫ x : Torus, Real.exp (p*g (phase x)) ∂σ)^(1/p)))
      (iSup_le fun t => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_)
      ENNReal.ofReal_lt_top
    exact Real.rpow_le_rpow (radialPower_nonneg _ _ _) (outer_power_integral_le hg hi hmom ht.1 ht.2)
      (one_div_nonneg.mpr (zero_lt_one.trans hp).le)
  obtain ⟨b,hm,hb,_⟩ := radial_boundary_exact_norm hp (differentiable_outerFromLog hg) rfl hfin r h0 h1 hr
  refine ⟨b,hm,hb,?_⟩
  have hs := tendstoInMeasure_of_tendsto_Lp hb
  have hf : TendstoInMeasure σ (fun n => radialOnCircle (outerFromLog g) (r n)) atTop (⇑b) :=
    hs.congr (fun n => MemLp.coeFn_toLp (hm n)) (Filter.EventuallyEq.rfl)
  have hl := poissonAverage_tendstoInMeasure hi h0 h1 hr
  apply norm_ae_eq_exp_of_tendstoInMeasure hf hl
  intro n
  filter_upwards [] with x
  have hn : ‖(r n:ℂ)*phase x‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_of_nonneg (h0 n)] using h1 n
  exact norm_outerFromLog hg hn

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960

noncomputable def extendCircleReal (g : Torus → ℝ) (z : ℂ) : ℝ :=
  g (angle z.arg)

@[simp] theorem extendCircleReal_phase (g : Torus → ℝ) (x : Torus) :
    extendCircleReal g (phase x)=g x := by
  have h : angle ((phase x).arg)=x := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    change phase (angle ((phase x).arg)) = phase x
    rw [phase_angle]
    have e := Complex.norm_mul_exp_arg_mul_I (phase x)
    simpa only [phase_norm,Complex.ofReal_one,one_mul] using e
  rw [extendCircleReal,h]

theorem circleIntegrable_extendCircleReal {g : Torus → ℝ} (hg : Integrable g σ) :
    CircleIntegrable (extendCircleReal g) 0 1 := by
  have hσ : (volume : Measure Torus)=σ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  have he : IntegrableOn (fun x : ℝ => g (x : Torus)) (Ioc 0 1) volume := by
    have hg' : Integrable g (volume : Measure Torus) := by rw [hσ]; exact hg
    simpa only [zero_add,Function.comp_def,IntegrableOn] using
      (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hg'
  have hi : IntervalIntegrable (fun x : ℝ => g (x : Torus)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr he
  have hπ : 0 < 2*Real.pi := by positivity
  have hs := hi.comp_mul_left (c := (2*Real.pi)⁻¹)
  have h : IntervalIntegrable (fun t : ℝ => g (angle t)) volume 0 (2*Real.pi) := by
    simpa only [zero_div,div_inv_eq_mul,zero_mul,one_mul,inv_mul_eq_div,angle] using hs
  unfold CircleIntegrable
  have heq : (fun t : ℝ => extendCircleReal g (circleMap 0 1 t)) = fun t => g (angle t) := by
    funext t
    rw [show circleMap 0 1 t=phase (angle t) by rw [phase_angle]; simp [circleMap]]
    exact extendCircleReal_phase g _
  rw [heq]
  exact h

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Filter Set Complex Real OMA.X_mo_364960
open scoped Topology

/-- Arbitrary integrable real circle data with a finite exponential moment
produce the actual analytic amplitude and its exact boundary modulus. -/
theorem outer_amplitude_on_circle {g : Torus → ℝ} (hg : Integrable g σ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hmom : Integrable (fun x : Torus => Real.exp (p*g x)) σ)
    (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (Metric.ball 0 1) ∧
      ∃ b : Lp ℂ (ENNReal.ofReal p) σ, ∃ hm : ∀ n,
      MemLp (radialOnCircle A (r n)) (ENNReal.ofReal p) σ,
      Tendsto (fun n => (hm n).toLp (radialOnCircle A (r n))) atTop (𝓝 b) ∧
      ∀ᵐ x : Torus ∂σ, ‖b x‖=Real.exp (g x) := by
  let f := extendCircleReal g
  have hf : CircleIntegrable f 0 1 := circleIntegrable_extendCircleReal hg
  have hfg (x : Torus) : f (phase x)=g x := extendCircleReal_phase g x
  obtain ⟨b,hm,hconv,hmod⟩ := outer_boundary_realizes_modulus hf
    (by simpa only [hfg] using hg) hp (by simpa only [hfg] using hmom) r h0 h1 hr
  exact ⟨outerFromLog f,differentiable_outerFromLog hf,b,hm,hconv,
    hmod.mono fun x hx => by simpa only [hfg] using hx⟩

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Filter Set OMA.X_mo_364960
open scoped Topology

set_option maxHeartbeats 700000 in
/-- On a single Haar circle coordinate, realize the entire intensity law and
construct its collection of strictly positive holomorphic outer amplitudes. -/
theorem poisson_outer_amplitudes {p q : ℝ} (hq : 1 < q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal q)] (T : ℕ → IntensitySpace → ℝ)
    (hT : ∀ j, Measurable (T j)) (hPos : ∀ j w, 0 < T j w)
    (hInt : ∀ j, Integrable (T j) intensityLaw)
    (hW : ∀ W : ℝ → ENNReal, Measurable W →
        (∫⁻ w, ∑' j, W (T j w) ∂intensityLaw) = ∫⁻ t in Ioi (0:ℝ), W t)
    (R : Torus → IntensitySpace) (hR : MeasurePreserving R σ intensityLaw) (j : ℕ) :
      ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (Metric.ball 0 1) ∧
        ∃ b : Lp ℂ (ENNReal.ofReal q) σ,
          (∃ hm : ∀ n, MemLp (radialOnCircle A (standardRadius n)) (ENNReal.ofReal q) σ,
           Tendsto (fun n => (hm n).toLp (radialOnCircle A (standardRadius n))) atTop (𝓝 b)) ∧
          ∀ᵐ x : Torus ∂σ, ‖b x‖ = (T j (R x))^(-(1/p)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans hqp
  have hs0 : 0 < q/p := div_pos hq0 hp0
  have hs1 : q/p < 1 := (div_lt_one hp0).mpr hqp
  let t (x : Torus) := T j (R x)
  let g (x : Torus) := -Real.log (t x)/p
  have ht : Measurable t := (hT j).comp hR.measurable
  have hpT : ∀ᵐ x ∂σ, 0 < t x := Eventually.of_forall fun x => hPos j (R x)
  have hL : Integrable t σ := hR.integrable_comp_of_integrable (hInt j)
  have hPow : Integrable (fun x => (t x)^(-(q/p))) σ := by
    have h0 : ∀ᵐ w : IntensitySpace ∂intensityLaw, ∀ k, 0 < T k w :=
      Eventually.of_forall fun w k => hPos k w
    have e : Integrable (fun w : IntensitySpace => (T j w)^(-(q/p))) intensityLaw :=
      inverse_moment_of_intensity (μ:=intensityLaw) T hT h0 hW hs0 hs1 j
    change Integrable ((fun w : IntensitySpace => (T j w)^(-(q/p))) ∘ R) σ
    exact hR.integrable_comp_of_integrable (g:=fun w : IntensitySpace => (T j w)^(-(q/p))) e
  have hLog : Integrable g σ :=
    (integrable_log_of_positive_inverse_moment hs0 ht.aestronglyMeasurable hpT hL hPow).neg.div_const p
  have hExp : Integrable (fun x => Real.exp (q*g x)) σ :=
    hPow.congr (Eventually.of_forall fun x => (outer_intensity_exponential hp0 (hPos j (R x))).symm)
  obtain ⟨A,hA,b,hm,hb,hmod⟩ := outer_amplitude_on_circle hLog hq hExp
    standardRadius standardRadius_nonneg standardRadius_lt_one standardRadius_tendsto
  refine ⟨A,hA,b,⟨hm,hb⟩,?_⟩
  filter_upwards [hmod] with x hx
  rw [hx]
  simpa only [g,one_mul] using (outer_intensity_exponential (q:=1) hp0 (hPos j (R x)))

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Set Finset Function MeasurableEquiv

set_option maxHeartbeats 700000 in
/-- Regroup two independent streams into an independent stream of pairs.
The separated pullback uses exact finite marginal product measures. -/
theorem measurePreserving_infiniteZip {ι A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun z : (ι → A) × (ι → B) => fun i => (z.1 i,z.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
  let P := (Measure.infinitePi μ).prod (Measure.infinitePi ν)
  let Z (z : (ι → A) × (ι → B)) (i : ι) := (z.1 i,z.2 i)
  have hZ : Measurable Z := by unfold Z; fun_prop
  refine ⟨hZ,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let Ms : s → Measure A := fun i => μ i
  let Ns : s → Measure B := fun i => ν i
  have hm : MeasurePreserving (Finset.restrict s) (Measure.infinitePi μ) (Measure.pi Ms) :=
    ⟨measurable_restrict s,Measure.infinitePi_map_restrict μ (I:=s)⟩
  have hn : MeasurePreserving (Finset.restrict s) (Measure.infinitePi ν) (Measure.pi Ns) :=
    ⟨measurable_restrict s,Measure.infinitePi_map_restrict ν (I:=s)⟩
  have hR : MeasurePreserving (fun z : (ι → A) × (ι → B) =>
    fun i : s => (z.1 i,z.2 i)) P (Measure.pi fun i : s => (μ i).prod (ν i)) :=
    (measurePreserving_arrowProdEquivProdArrow A B s Ms Ns).symm.comp (hm.prod hn)
  let S : Set (s → A × B) := Set.univ.pi (fun i : s => t i)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun i => ht i
  have hp : Z ⁻¹' (Set.pi (↑s) t) =
      (fun z : (ι → A) × (ι → B) => fun i : s => (z.1 i,z.2 i)) ⁻¹' S := by
    ext z
    simp [Z,S,Set.mem_pi]
  rw [Measure.map_apply hZ (MeasurableSet.pi (countable_toSet _) (fun i _ => ht i)),hp,
    hR.measure_preimage hS.nullMeasurableSet,Measure.pi_pi]
  exact Finset.prod_coe_sort _ (fun i => ((μ i).prod (ν i)) (t i))

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Set Finset Function MeasurableEquiv

/-- Splitting the index set of a probability product into two disjoint
parts splits the measure into an ordinary binary product. -/
theorem measurePreserving_infiniteSumSplit {ι κ X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun f : ι ⊕ κ → X => (fun i : ι => f (.inl i),fun j : κ => f (.inr j)))
      (Measure.infinitePi fun _ : ι ⊕ κ => μ)
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ)) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => X)
  have hE : MeasurePreserving E.symm
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ))
      (Measure.infinitePi fun _ : ι ⊕ κ => μ) := by
    refine ⟨E.symm.measurable,Measure.eq_infinitePi _ ?_⟩
    intro s t ht
    have hs : MeasurableSet (Set.pi (↑s) t) :=
      MeasurableSet.pi (countable_toSet s) (fun i _ => ht i)
    have he : E.symm ⁻¹' (Set.pi (↑s) t) =
        Set.pi (↑s.toLeft) (t ∘ Sum.inl) ×ˢ Set.pi (↑s.toRight) (t ∘ Sum.inr) := by
      ext v
      change (∀ i∈(↑s : Set (ι ⊕ κ)), Sum.elim v.1 v.2 i ∈ t i) ↔ _
      simp only [mem_prod,mem_pi,Function.comp_apply,Finset.mem_coe,Finset.mem_toLeft,Finset.mem_toRight]
      constructor
      · exact fun h => ⟨fun i hi => h (.inl i) hi,fun j hj => h (.inr j) hj⟩
      · rintro ⟨hl,hr⟩ (i|j) hij
        · exact hl i hij
        · exact hr j hij
    rw [Measure.map_apply E.symm.measurable hs,he,Measure.prod_prod,
      Measure.infinitePi_pi,Measure.infinitePi_pi]
    · simpa only [Function.comp_apply,Finset.toLeft_disjSum_toRight] using
        (Finset.prod_disjSum (f:=fun i => μ (t i)) s.toLeft s.toRight).symm
    · exact fun i _ => ht (.inr i)
    · exact fun i _ => ht (.inl i)
  exact hE.symm E.symm

private def tripleIndex : Unit ⊕ (ℕ ⊕ ℕ) → ℕ
  | .inl _ => 0
  | .inr (.inl n) => 2*n+1
  | .inr (.inr n) => 2*n+2

private theorem tripleIndex_injective : Function.Injective tripleIndex := by
  intro a b h
  rcases a with u | (a | a) <;> rcases b with v | (b | b) <;>
    simp only [tripleIndex] at h
  · cases u; cases v; rfl
  all_goals first | (exfalso; omega) | (congr 2; omega)

/-- Coordinate zero is independent of the odd stream and the positive even
stream. This gives a Haar source, phases and evaluations on one disk. -/
theorem measurePreserving_threeStreams {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun f : ℕ → X =>
      (f 0,(fun n : ℕ => f (2*n+1)),fun n : ℕ => f (2*n+2)))
      (Measure.infinitePi fun _ : ℕ => μ)
      (μ.prod ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ))) := by
  have h1 : MeasurePreserving (fun f : ℕ → X => fun i => f (tripleIndex i))
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : Unit ⊕ (ℕ ⊕ ℕ) => μ) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (tripleIndex i),
      Measure.map_infinitePi_infinitePi_of_inj tripleIndex_injective⟩
  have h2 := measurePreserving_infiniteSumSplit (ι:=Unit) (κ:=ℕ ⊕ ℕ) μ
  have h3 := (measurePreserving_eval_infinitePi (fun _ : Unit => μ) ()).prod
    (measurePreserving_infiniteSumSplit (ι:=ℕ) (κ:=ℕ) μ)
  exact h3.comp (h2.comp h1)

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Filter Set Finset Complex

set_option maxHeartbeats 700000 in
/-- Product exponential law for any finite set of unit-intensity Poisson
windows on an exact countable product space. The weight may depend
measurably on the window and the individual mark. -/
theorem poisson_windows_product {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {b : ℕ → X → ℂ}
    (hbm : ∀ k, Measurable (b k)) (hb : ∀ k x, ‖b k x‖ ≤ 1) (K : ℕ) :
    let ν := (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => μ)
    (∫ ω : ℕ → (ℕ × (ℕ → X)),
      ∏ k ∈ range K, ∏ i ∈ range (ω k).1, b k ((ω k).2 i)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) =
        Complex.exp (∑ k ∈ range K, ((∫ x, b k x ∂μ)-1)) := by
  intro ν
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let B (k : ℕ) (z : ℕ × (ℕ → X)) := ∏ i ∈ range z.1, b k (z.2 i)
  have hBm (k : ℕ) : Measurable (B k) :=
    measurable_from_prod_countable_right (fun n =>
      Finset.measurable_prod (range n) fun i _ => (hbm k).comp (measurable_pi_apply i))
  have hmean (k : ℕ) : (∫ ω, B k (ω k) ∂P) =
      Complex.exp ((∫ x, b k x ∂μ)-1) := by
    have hk := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
    rw [←integral_map hk.measurable.aemeasurable (hBm k).aestronglyMeasurable,hk.map_eq]
    simpa only [NNReal.coe_one,Complex.ofReal_one,one_mul] using
      poisson_piece_characteristic μ 1 (b k) (hbm k) (hb k)
  have hInd : iIndepFun (fun k ω => B k (ω k)) P :=
    iIndepFun_infinitePi hBm
  have hIndK : iIndepFun (fun (i : Fin K) ω => B i.val (ω i.val)) P :=
    hInd.precomp (g:=Fin.val) (f:=fun k : ℕ => fun (ω : ℕ → ℕ × (ℕ → X)) => B k (ω k)) Fin.val_injective
  have he := hIndK.integral_fun_prod_eq_prod_integral (fun (k : Fin K) =>
    ((hBm k).comp (measurable_pi_apply k.val)).aestronglyMeasurable)
  simp only [hmean,←Complex.exp_sum] at he
  change (∫ ω, ∏ i ∈ range K, B i (ω i) ∂P) = _
  calc
    _ = ∫ ω, ∏ i : Fin K, B i.val (ω i.val) ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω =>
        (Fin.prod_univ_eq_prod_range (fun i : ℕ => B i (ω i)) K).symm
    _ = _ := he.trans (congrArg Complex.exp
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => ((∫ x, b i x ∂μ)-1)) K))

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped Topology

/-- Regroup the independent location and phase streams after the padded
mark assignment, without any finite-prefix truncation of their joint law. -/
theorem measurePreserving_markedWindows {U M : Type*} [MeasurableSpace U] [MeasurableSpace M]
    (u : Measure U) [IsProbabilityMeasure u] (m : Measure M) [IsProbabilityMeasure m] :
    let P := Measure.infinitePi (fun _ : ℕ => (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => u))
    MeasurePreserving (fun z : (ℕ → ℕ × (ℕ → U)) × (ℕ → M) => fun k : ℕ =>
      ((z.1 k).1,fun i : ℕ => ((z.1 k).2 i,z.2 (paddedMarkIndex (fun l => (z.1 l).1) (k,i)))))
      (P.prod (Measure.infinitePi fun _ : ℕ => m))
      (Measure.infinitePi fun _ : ℕ =>
        (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => u.prod m)) := by
  intro P
  let U0 := Measure.infinitePi (fun _ : ℕ => u)
  let M0 := Measure.infinitePi (fun _ : ℕ => m)
  let C := poissonMeasure 1
  let A := C.prod U0
  have hN (k : ℕ) : Measurable (fun z : ℕ → ℕ × (ℕ → U) => (z k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hPad := measurePreserving_paddedMarks P m (fun z k => (z k).1) hN
  let ch := MeasurableEquiv.curry ℕ ℕ M
  have hc : MeasurePreserving ch (Measure.infinitePi fun _ : ℕ × ℕ => m)
      (Measure.infinitePi fun _ : ℕ => M0) :=
    ⟨ch.measurable,Measure.infinitePi_map_curry (fun _ _ => m)⟩
  have hOuter := measurePreserving_infiniteZip (fun _ : ℕ => A) (fun _ : ℕ => M0)
  have hInner := measurePreserving_infiniteZip (fun _ : ℕ => u) (fun _ : ℕ => m)
  let Z (z : (ℕ × (ℕ → U)) × (ℕ → M)) :
      ℕ × (ℕ → U × M) := (z.1.1,fun i => (z.1.2 i,z.2 i))
  have hZ : MeasurePreserving Z (A.prod M0)
      (C.prod (Measure.infinitePi fun _ : ℕ => u.prod m)) :=
    ((MeasurePreserving.id C).prod hInner).comp (measurePreserving_prodAssoc C U0 M0)
  have hMap : MeasurePreserving (fun f : ℕ → ((ℕ × (ℕ → U)) × (ℕ → M)) => fun k => Z (f k))
      (Measure.infinitePi fun _ : ℕ => A.prod M0)
      (Measure.infinitePi fun _ : ℕ => C.prod (Measure.infinitePi fun _ : ℕ => u.prod m)) := by
    refine ⟨measurable_pi_iff.mpr (fun k => hZ.measurable.comp (measurable_pi_apply k)),?_⟩
    have e := Measure.infinitePi_map_pi (fun _ : ℕ => A.prod M0)
      (f:=fun _ => Z) (fun _ => hZ.measurable)
    simpa only [hZ.map_eq] using e
  have result := hMap.comp (hOuter.comp (((MeasurePreserving.id P).prod hc).comp hPad))
  convert result using 1
  funext z k
  rfl

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Real Finset Filter Set OMA.X_mo_364960

theorem prefixCount_product {M : Type*} [CommMonoid M]
    (N : ℕ → ℕ) (g : ℕ → M) (K : ℕ) :
    (∏ j ∈ range (prefixCount N K), g j) =
      ∏ k ∈ range K, ∏ i ∈ range (N k), g (prefixCount N k+i) := by
  induction K with
  | zero => simp [prefixCount]
  | succ k ih =>
    have he : prefixCount N (k+1)=prefixCount N k+N k := sum_range_succ N k
    rw [he,prod_range_add,ih,prod_range_succ]

/-- Every finite Poisson intensity cutoff is an exact prefix of the
enumeration in its original analytic label order. -/
theorem enumerationTime_prefix_product {Ω M : Type*} [CommMonoid M]
    (N : Ω → ℕ → ℕ) (U : ℕ → ℕ → Ω → unitInterval)
    (hN : ∀ w j, ∃ k, j < prefixCount (N w) (k+1))
    (w : Ω) (hU : ∀ k i, (U k i w:ℝ)≠0) (G : ℝ → ℕ → M) (K : ℕ) :
    (∏ j ∈ range (prefixCount (N w) K), G (enumerationTime N U hN j w) j) =
      ∏ k ∈ range K, ∏ i ∈ range (N w k), G ((k:ℝ)+U k i w) (prefixCount (N w) k+i) := by
  rw [prefixCount_product]
  apply prod_congr rfl
  intro k _
  apply prod_congr rfl
  intro i hi
  rw [enumerationTime_slot N U hN w (mem_range.mp hi) (hU k i)]

/-- Countably many phases may all depend through their shifts on one base
coordinate, without changing their joint independent Haar law. -/
theorem countable_phase_recenter {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν] {ι : Type*} (s : Ω → ι → Torus) (hs : Measurable s) :
    MeasurePreserving (fun q : Ω × (ι → Torus) => (q.1,s q.1+q.2))
      (ν.prod (Measure.infinitePi fun _ : ι => σ))
      (ν.prod (Measure.infinitePi fun _ : ι => σ)) := by
  refine (MeasurePreserving.id ν).skew_product (g:=fun a (b : ι → Torus) => s a+b) ?_ ?_
  · exact (hs.comp measurable_fst).add measurable_snd
  · refine Eventually.of_forall fun a => ?_
    have he (i : ι) : Measurable (fun z : Torus => s a i+z) :=
      measurable_const.add measurable_id
    have h := Measure.infinitePi_map_pi (fun _ : ι => σ)
      (f:=fun i (z : Torus) => s a i+z) he
    change Measure.map (fun b : ι → Torus => fun i => s a i+b i) _ = _
    simpa only [(measurePreserving_add_left σ (s a _)).map_eq] using h

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960

abbrev HaarStream := ℕ → Torus
noncomputable def haarStreamLaw : Measure HaarStream := Measure.infinitePi fun _ : ℕ => σ
instance : IsProbabilityMeasure haarStreamLaw := by unfold haarStreamLaw; infer_instance

noncomputable def amplitudeDirection (a : ℂ) : Torus := pointCoordinate (a/(‖a‖:ℂ))

private theorem amplitudeDirection_measurable : Measurable amplitudeDirection := by
  unfold amplitudeDirection
  exact measurable_pointCoordinate.comp (by fun_prop)

theorem amplitudeDirection_phase (a : ℂ) (u : Torus) :
    (‖a‖:ℝ) • phase (amplitudeDirection a+u)=a*phase u := by
  by_cases ha : a=0
  · simp [ha]
  have hn : ‖a‖≠0 := norm_ne_zero_iff.mpr ha
  have he : ‖a/(‖a‖:ℂ)‖=1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hn]
  simp only [amplitudeDirection,Complex.real_smul,phase,AddCircle.toCircle_add,Circle.coe_mul]
  change (‖a‖:ℂ)*(phase (pointCoordinate (a/(‖a‖:ℂ)))*phase u)=a*phase u
  rw [phase_pointCoordinate he]
  field_simp [Complex.ofReal_ne_zero.mpr hn]

/-- The analytic phase shifts depend exclusively on the seed. The
recentered phase and evaluation pair remains an independent mark
stream after mapping the seed to the Poisson intensity space. -/
theorem hardy_recentered_mark_law {m : ℕ → Torus → Torus}
    (hm : MeasurePreserving (fun x n => m n x) σ haarStreamLaw)
    (R : Torus → IntensitySpace) (hR : MeasurePreserving R σ intensityLaw)
    (b : ℕ → Torus → ℂ) (hb : ∀ j, Measurable (b j)) :
    let Z (x : Torus) := (R (m 0 x),fun j : ℕ =>
      (amplitudeDirection (b (j/2) (m 0 x))+m (2*j+1) x,m (2*j+2) x))
    MeasurePreserving Z σ (intensityLaw.prod (Measure.infinitePi fun _ : ℕ => σ.prod σ)) := by
  intro Z
  have htr := (measurePreserving_threeStreams σ).comp hm
  let s (x : Torus) (j : ℕ) := amplitudeDirection (b (j/2) x)
  have hs : Measurable s :=
    measurable_pi_iff.mpr fun j => amplitudeDirection_measurable.comp (hb (j/2))
  have hs' : Measurable (fun q : Torus × HaarStream × HaarStream => s q.1+q.2.1) :=
    (hs.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have hshift : MeasurePreserving (fun q : Torus × HaarStream × HaarStream =>
    (q.1,s q.1+q.2.1,q.2.2))
    (σ.prod (haarStreamLaw.prod haarStreamLaw)) (σ.prod (haarStreamLaw.prod haarStreamLaw)) := by
    refine (MeasurePreserving.id σ).skew_product (g:=fun a (q : HaarStream × HaarStream) =>
      (s a+q.1,q.2)) (hs'.prodMk (measurable_snd.comp measurable_snd)) ?_
    refine Eventually.of_forall fun a => ?_
    have he (j : ℕ) : Measurable (fun v : Torus => s a j+v) := measurable_const.add measurable_id
    have hmp : MeasurePreserving (fun v : HaarStream => s a+v) haarStreamLaw haarStreamLaw := by
      refine ⟨measurable_const.add measurable_id,?_⟩
      have hh := Measure.infinitePi_map_pi (fun _ : ℕ => σ)
        (f:=fun j (v : Torus) => s a j+v) he
      change Measure.map (fun v : HaarStream => fun j => s a j+v j) _ = _
      have e (j : ℕ) : σ.map (fun v : Torus => s a j+v)=σ :=
        (measurePreserving_add_left σ (s a j)).map_eq
      simpa only [e,haarStreamLaw] using hh
    exact (hmp.prod (MeasurePreserving.id haarStreamLaw)).map_eq
  have hz := hR.prod (measurePreserving_infiniteZip (fun _ : ℕ => σ) (fun _ : ℕ => σ))
  exact hz.comp (hshift.comp htr)

/-- Odd and even coordinates may be exposed as an independent phase
stream over the joint seed and evaluation base. -/
theorem hardy_coefficient_phase_law {m : ℕ → Torus → Torus}
    (hm : MeasurePreserving (fun x n => m n x) σ haarStreamLaw) :
    MeasurePreserving (fun x =>
      ((m 0 x,fun j : ℕ => m (2*j+2) x),fun j : ℕ => m (2*j+1) x)) σ
      ((σ.prod haarStreamLaw).prod haarStreamLaw) := by
  have h := (measurePreserving_threeStreams σ).comp hm
  exact ((measurePreserving_prodAssoc σ haarStreamLaw haarStreamLaw).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id σ).prod Measure.measurePreserving_swap).comp h)

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped Topology

set_option maxHeartbeats 780000 in
theorem analytic_finite_prefixes {q : ℝ} (hq : 1 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℕ → Torus → Torus} {V : ℕ → ℂ → ℂ}
    (hm : MeasurePreserving (fun x n => m n x) σ haarStreamLaw)
    (hV : ∀ j, DifferentiableOn ℂ (V j) (Metric.ball 0 1))
    (hmap : ∀ j, MapsTo (V j) (Metric.ball 0 1) (Metric.ball 0 1))
    (hr : ∀ j, ∀ᵐ x ∂σ, Tendsto (fun n => radialOnCircle (V j) (standardRadius n) x)
      atTop (𝓝 (phase (m j x))))
    (A : ℕ → ℂ → ℂ) (hA : ∀ j, DifferentiableOn ℂ (A j) (Metric.ball 0 1))
    (b : ℕ → Lp ℂ (ENNReal.ofReal q) σ)
    (hb : ∀ j, ∃ h : ∀ n, MemLp (radialOnCircle (A j) (standardRadius n)) (ENNReal.ofReal q) σ,
      Tendsto (fun n => (h n).toLp (radialOnCircle (A j) (standardRadius n))) atTop (𝓝 (b j))) :
    ∃ L : ℕ → Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q), ∀ n P,
      (⇑(L n P).val : Torus → ℂ)=ᵐ[σ]
        (fun x => ∑ j ∈ range n, b j (m 0 x)*P.eval (phase (m (4*j+2) x))*phase (m (4*j+1) x)) := by
  classical
  have hmj (j : ℕ) : MeasurePreserving (m j) σ σ :=
    (measurePreserving_eval_infinitePi _ j).comp hm
  let C (j : ℕ) := Lp.compMeasurePreserving (m 0) (hmj 0) (b j)
  have hC (j : ℕ) : C j∈closure (range (polynomialBoundary (ENNReal.ofReal q))) := by
    obtain ⟨h,ht⟩ := hb j
    have e := radial_boundary_mem_closed_polynomials (hA j) standardRadius standardRadius_nonneg
      standardRadius_lt_one (b j) h ht
    exact inner_preserves_closed_boundary hq (hV 0) (hmap 0) (hmj 0) (hr 0) e
  have hL (j : ℕ) : ∃ L : Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q),
      ∀ P, (⇑(L P).val : Torus → ℂ)=ᵐ[σ]
        (fun x => b j (m 0 x)*P.eval (phase (m (4*j+2) x))*phase (m (4*j+1) x)) := by
    obtain ⟨hD,hR⟩ := closed_polynomials_have_radial_boundary hq
      (hC j) standardRadius standardRadius_nonneg standardRadius_lt_one standardRadius_tendsto
    obtain ⟨L,hL⟩ := analytic_polynomial_weight (b:=C j) hq hD (hV (4*j+2)) (hV (4*j+1))
      (hmap (4*j+2)) (hmap (4*j+1)) (hmj (4*j+2)).measurable (hmj (4*j+1)).measurable
      (hr (4*j+2)) (hr (4*j+1)) hR
    refine ⟨L,fun P => ?_⟩
    filter_upwards [hL P,Lp.coeFn_compMeasurePreserving (b j) (hmj 0)] with x hx hy
    rw [hx]
    rw [hy]
    simp only [Function.comp_apply]
    ring
  choose L hL using hL
  refine ⟨fun n => ∑ j ∈ range n, L j,fun n P => ?_⟩
  induction n with
  | zero => simpa only [Finset.range_zero,sum_empty,LinearMap.zero_apply,Submodule.coe_zero,Pi.zero_def] using
      Lp.coeFn_zero ℂ (ENNReal.ofReal q) σ
  | succ n ih =>
    simp only [sum_range_succ,LinearMap.add_apply,Submodule.coe_add]
    filter_upwards [ih,hL n P,Lp.coeFn_add ((∑ j ∈ range n, L j) P).val (L n P).val] with x h₁ h₂ h₃
    rw [h₃,Pi.add_apply,h₁,h₂]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

private theorem phase_add_mul (x y : Torus) : phase (x+y)=phase x*phase y := by
  simp only [phase,AddCircle.toCircle_add,Circle.coe_mul]

/-- Every complex multiplier in a one-dimensional circular Haar projection
reduces to its absolute value, for both cosine and sine integrals. -/
theorem integral_circularProjection_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℂ) (F : ℝ → E) :
    (∫ x : Torus, F ((m*phase x).re) ∂σ) =
      ∫ x : Torus, F (‖m‖*(phase x).re) ∂σ := by
  by_cases h : m=0
  · simp [h]
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hm : m / (‖m‖:ℂ) ∈ Metric.sphere (0:ℂ) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hn]
  obtain ⟨y,hy⟩ := phase_surjective_on_sphere hm
  have hre (x : Torus) : (m*phase x).re=‖m‖*(phase (y+x)).re := by
    rw [phase_add_mul,hy,←Complex.re_ofReal_mul]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr hn]

  simp_rw [hre]
  exact (measurePreserving_add_left σ y).integral_comp
    (MeasurableEquiv.addLeft y).measurableEmbedding (fun x => F (‖m‖*(phase x).re))

/-- The single-phase sine mean vanishes by Haar translation by a half-turn. -/
theorem integral_sin_circularProjection (a : ℝ) :
    (∫ x : Torus, Real.sin (a*(phase x).re) ∂σ)=0 := by
  obtain ⟨y,hy⟩ := phase_surjective_on_sphere (z:=(-1:ℂ)) (by
    simp)
  have he := (measurePreserving_add_left σ y).integral_comp
    (MeasurableEquiv.addLeft y).measurableEmbedding (fun x : Torus => Real.sin (a*(phase x).re))
  change (∫ x : Torus, Real.sin (a*(phase (y+x)).re) ∂σ) = _ at he
  simp only [phase_add_mul,hy,neg_one_mul,Complex.neg_re,
    mul_neg,Real.sin_neg,integral_neg] at he
  linarith

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Real Set
open scoped Topology

noncomputable def cosineDefect (p a t : ℝ) : ℝ :=
  1-Real.cos (a*t^(-(1/p)))

theorem cosineDefect_nonneg (p a t : ℝ) : 0 ≤ cosineDefect p a t :=
  sub_nonneg.mpr (Real.cos_le_one _)

private theorem one_sub_cos_bound (x : ℝ) : 1-Real.cos x ≤ x^2/2 := by
  rw [show x=2*(x/2) by ring,Real.cos_two_mul_eq_one_sub]
  nlinarith [Real.sin_sq_le_sq (x:=x/2)]

theorem cosineDefect_integrable {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (a : ℝ) :
    IntegrableOn (cosineDefect p a) (Ioi 0) := by
  have hm : Measurable (cosineDefect p a) := by unfold cosineDefect; fun_prop
  have hsmall : IntegrableOn (cosineDefect p a) (Ioc 0 1) := by
    refine (integrableOn_const (by simp) (C:= (2:ℝ))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (cosineDefect_nonneg p a t)]
    unfold cosineDefect
    linarith [Real.neg_one_le_cos (a*t^(-(1/p)))]
  have hcoeff : -(2/p)< -1 := by linarith [(one_lt_div hp).2 hp2]
  have hbig : IntegrableOn (cosineDefect p a) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt hcoeff zero_lt_one).const_mul (a^2/2)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans (mem_Ioi.mp ht).le
    rw [Real.norm_of_nonneg (cosineDefect_nonneg p a t)]
    calc
      _ ≤ (a*t^(-(1/p)))^2/2 := one_sub_cos_bound _
      _ = a^2/2*t^(-(2/p)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast ht0]
        rw [show (-(1/p)) * ((2:ℕ):ℝ) = -(2/p) by push_cast; ring]
        ring
  have hset : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · linarith
    · intro h
      exact le_or_gt t 1 |>.imp (fun h' => ⟨h,h'⟩) id
  rw [←hset]
  exact hsmall.union hbig

/-- Scaling the intensity line extracts the pth power of the real
coefficient in the stable characteristic function. -/
theorem cosineDefect_integral_scale {p : ℝ} (hp : 0 < p) (a : ℝ) :
    (∫ t in Ioi (0:ℝ), cosineDefect p a t) =
      |a|^p * ∫ t in Ioi (0:ℝ), cosineDefect p 1 t := by
  have habs : cosineDefect p a = cosineDefect p |a| := by
    funext t
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      simp only [cosineDefect,neg_mul,Real.cos_neg]
  rw [habs]
  by_cases ha : a=0
  · simp [ha,cosineDefect,Real.zero_rpow hp.ne']
  have ha' : 0 < |a| := abs_pos.2 ha
  let b : ℝ := |a|^p
  have hb : 0 < b := Real.rpow_pos_of_pos ha' _
  have changeVar := integral_comp_mul_left_Ioi' (cosineDefect p |a|) (0:ℝ) hb
  simp only [mul_zero,smul_eq_mul] at changeVar
  rw [←changeVar]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 1-Real.cos (|a| * (b*t)^(-(1/p)))=1-Real.cos (1*t^(-(1/p)))
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hmul : p * (-(1/p)) = -1 := by field_simp [hp.ne']
  rw [Real.mul_rpow hb.le ht0]
  dsimp [b]
  rw [←Real.rpow_mul ha'.le, hmul, Real.rpow_neg_one,
    ←mul_assoc, mul_inv_cancel₀ ha'.ne',one_mul]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960

noncomputable def unitPhaseExp (a : ℝ) : ℂ :=
  Complex.exp ((a:ℂ)*Complex.I)

@[simp] theorem unitPhaseExp_norm (a : ℝ) : ‖unitPhaseExp a‖=1 := by
  simp [unitPhaseExp,Complex.norm_exp,Complex.mul_re]

theorem unitPhaseExp_real (a : ℝ) : (unitPhaseExp a).re=Real.cos a := by
  simp [unitPhaseExp,Complex.exp_re,Complex.mul_re,Complex.mul_im]

theorem unitPhaseExp_imag (a : ℝ) : (unitPhaseExp a).im=Real.sin a := by
  simp [unitPhaseExp,Complex.exp_im,Complex.mul_re,Complex.mul_im]

/-- The phase average is exactly real. Its defect from one is the circular
cosine defect that was integrated for the global stable exponent. -/
theorem circle_phaseExp_mean (m : ℂ) (p t : ℝ) :
    (∫ x : Torus, unitPhaseExp (((m*phase x).re)*t^(-(1/p))) ∂σ)-1 =
      -((∫ x : Torus, cosineDefect p ((m*phase x).re) t ∂σ):ℝ) := by
  let G (x : Torus) := unitPhaseExp (((m*phase x).re)*t^(-(1/p)))
  have hproj : Continuous (fun x : Torus => (m*phase x).re) :=
    Complex.continuous_re.comp (continuous_const.mul phase_continuous)
  have hC : Continuous G := by unfold G unitPhaseExp; fun_prop
  have hg : Integrable G σ :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hreal : (∫ x, G x ∂σ).re =
      ∫ x : Torus, Real.cos (((m*phase x).re)*t^(-(1/p))) ∂σ := by
    change Complex.reCLM (∫ x, G x ∂σ) = _
    rw [←Complex.reCLM.integral_comp_comm hg]
    simp only [Complex.reCLM_apply,G,unitPhaseExp_real]
  have himag : (∫ x, G x ∂σ).im=0 := by
    change Complex.imCLM (∫ x, G x ∂σ) = _
    rw [←Complex.imCLM.integral_comp_comm hg]
    simp only [Complex.imCLM_apply,G,unitPhaseExp_imag]
    rw [integral_circularProjection_mul m (fun v => Real.sin (v*t^(-(1/p))))]
    have he : (fun x : Torus => Real.sin ((‖m‖*(phase x).re)*t^(-(1/p)))) =
        fun x => Real.sin ((‖m‖*t^(-(1/p)))*(phase x).re) := by
      funext x; congr 1; ring
    rw [he,integral_sin_circularProjection]
  apply Complex.ext
  · change (∫ x, G x ∂σ).re - 1 = - (∫ x : Torus, cosineDefect p ((m*phase x).re) t ∂σ)
    rw [hreal]
    have hco : Integrable (fun x : Torus => Real.cos (((m*phase x).re)*t^(-(1/p)))) σ :=
      hg.re.congr (Filter.Eventually.of_forall (fun x => unitPhaseExp_real _))
    rw [show (fun x : Torus => cosineDefect p ((m*phase x).re) t) =
      fun x => 1-Real.cos (((m*phase x).re)*t^(-(1/p))) by rfl,
      integral_sub (integrable_const _) hco,integral_const,probReal_univ,one_smul]
    ring
  · change (∫ x, G x ∂σ).im - 0 = - (0:ℝ)
    rw [himag,sub_zero,neg_zero]

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

/-- A single measurable positive enumeration realizes the full rate-one
intensity. Every enumerated time also has an integrable positive first moment. -/
theorem intensity_exists_certified_times :
    ∃ T : ℕ → IntensitySpace → ℝ, (∀ j, Measurable (T j)) ∧
      (∀ j w, 0 < T j w) ∧ (∀ j, Integrable (T j) intensityLaw) ∧
      (∀ A : ℝ → ENNReal, Measurable A →
        (∫⁻ w, ∑' j, A (T j w) ∂intensityLaw) = ∫⁻ t in Ioi (0:ℝ), A t) ∧
      ∀ᵐ w ∂intensityLaw, ∀ K i, i<(w K).1 →
        T (prefixCount (fun j => (w j).1) K+i) w=(K:ℝ)+(w K).2 i := by
  obtain ⟨M,hM,hEq,hTotal⟩ := intensity_total_sequence
  let N (w : IntensitySpace) (k : ℕ) := M k w
  let U (k i : ℕ) (w : IntensitySpace) := (w k).2 i
  let T (j : ℕ) := enumerationTime N U hTotal j
  have hm (j : ℕ) : Measurable (T j) :=
    enumerationTime_measurable N U hM intensity_mark_measurable hTotal j
  have hp (j : ℕ) (w : IntensitySpace) : 0 < T j w :=
    enumerationTime_pos N U hTotal j w
  refine ⟨T,hm,hp,?_,?_,?_⟩
  · intro j
    let K (w : IntensitySpace) := occupiedWindow (N w) j (hTotal w j)
    have hK : Integrable (fun w => (K w:ℝ)) intensityLaw :=
      occupiedWindow_integrable intensity_count_measurable intensity_independent_counts
        intensity_count_law N hM hEq hTotal j
    refine (hK.add (integrable_const (1:ℝ))).mono' (hm j).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hp j w).le]
      change (K w:ℝ)+(if (U (K w) (j-prefixCount (N w) (K w)) w : ℝ)=0 then 1/2 else _) ≤ (K w:ℝ)+1
      split
      · linarith
      · gcongr
        exact (U _ _ w).property.2
  · intro A hA
    refine Eq.trans (lintegral_congr_ae ?_) (poisson_whole_intensity A hA)
    filter_upwards [intensity_uniform_ae_positive,hEq] with w hUw hEw
    simp only [T]
    rw [enumerationTime_tsum N U hTotal w hUw]
    apply tsum_congr
    intro k
    change (∑ i ∈ range (N w k), A ((k:ℝ)+(w k).2 i)) = _
    rw [show N w k=(w k).1 from hEw k]

  · filter_upwards [hEq,intensity_uniform_ae_positive] with w hw hp K i hi
    have hCounts : N w=(fun j => (w j).1) := funext (hw ·)
    have hi' : i < N w K := by rwa [hCounts]
    have e := enumerationTime_slot N U hTotal w hi' (hp K i)
    simpa only [T,U,hCounts] using e

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory ProbabilityTheory Complex Filter Finset

/-- A finite weighted product over the random windows in the original
indexing has the same exact expectation as independent native Poisson
windows. This transfer includes angular and evaluation-coordinate weights. -/
theorem padded_windows_product_test {U M : Type*} [MeasurableSpace U] [MeasurableSpace M]
    (u : Measure U) [IsProbabilityMeasure u] (m : Measure M) [IsProbabilityMeasure m]
    {b : ℕ → U × M → ℂ} (hm : ∀ k, Measurable (b k)) (hb : ∀ k x, ‖b k x‖ ≤ 1)
    (K : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => (poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => u))
    (∫ z : (ℕ → ℕ × (ℕ → U)) × (ℕ → M),
      ∏ k ∈ range K, ∏ i ∈ range (z.1 k).1,
        b k ((z.1 k).2 i,z.2 (paddedMarkIndex (fun l => (z.1 l).1) (k,i)))
      ∂P.prod (Measure.infinitePi fun _ : ℕ => m)) =
      Complex.exp (∑ k ∈ range K, ((∫ x, b k x ∂u.prod m)-1)) := by
  intro P
  let T (w : ℕ → ℕ × (ℕ → U × M)) :=
    ∏ k ∈ range K, ∏ i ∈ range (w k).1, b k ((w k).2 i)
  have ht (k : ℕ) : Measurable (fun z : ℕ × (ℕ → U × M) =>
    ∏ i ∈ range z.1, b k (z.2 i)) := measurable_from_prod_countable_right
      (fun n => Finset.measurable_prod (range n) (fun i _ => (hm k).comp (measurable_pi_apply i)))
  have hT : Measurable T := Finset.measurable_prod (range K)
    (fun k _ => (ht k).comp (measurable_pi_apply k))
  have e := (measurePreserving_markedWindows u m).hasLaw.integral_comp hT.aestronglyMeasurable
  exact e.trans (poisson_windows_product (u.prod m) hm hb K)

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped RealInnerProductSpace

noncomputable def stationaryWeight (p : ℝ) (f : Torus → ℂ) (z : ℂ)
    (k : ℕ) (v : unitInterval × (Torus × Torus)) : ℂ :=
  unitPhaseExp (((starRingEnd ℂ z * f v.2.2 * phase v.2.1).re)*((k:ℝ)+v.1)^(-(1/p)))

noncomputable def markedPrefix (p : ℝ) (T : ℕ → IntensitySpace → ℝ)
    (f : Torus → ℂ) (K : ℕ) (y : IntensitySpace × (ℕ → Torus × Torus)) : ℂ :=
  ∑ j ∈ range (prefixCount (fun k => (y.1 k).1) K),
    ((T j y.1)^(-(1/p)):ℝ) • (f (y.2 (2*j)).2*phase (y.2 (2*j)).1)

set_option maxHeartbeats 650000 in
theorem markedPrefix_measurable (p : ℝ) {T : ℕ → IntensitySpace → ℝ}
    (hT : ∀ j, Measurable (T j)) {f : Torus → ℂ} (hf : Measurable f) (K : ℕ) :
    Measurable (markedPrefix p T f K) := by
  have hN : Measurable (fun w : IntensitySpace => prefixCount (fun k => (w k).1) K) :=
    Finset.measurable_sum _ (fun j _ => intensity_count_measurable j)
  have hG : Measurable (fun n : ℕ × (IntensitySpace × (ℕ → Torus × Torus)) =>
    ∑ j ∈ range n.1, ((T j n.2.1)^(-(1/p)):ℝ) • (f (n.2.2 (2*j)).2*phase (n.2.2 (2*j)).1)) := by
    apply measurable_from_prod_countable_right
    intro N
    change Measurable (fun y : IntensitySpace × (ℕ → Torus × Torus) =>
      ∑ j ∈ range N, ((T j y.1)^(-(1/p)):ℝ) • (f (y.2 (2*j)).2*phase (y.2 (2*j)).1))
    apply Finset.measurable_sum
    intro j hj
    have hv (j : ℕ) : Measurable (fun y : IntensitySpace × (ℕ → Torus × Torus) => y.2 (2*j)) :=
      (measurable_pi_apply (2*j)).comp measurable_snd
    have hphase : Measurable (fun y : IntensitySpace × (ℕ → Torus × Torus) => phase (y.2 (2*j)).1) :=
      phase_continuous.measurable.comp (measurable_fst.comp (hv j))
    have hval : Measurable (fun y : IntensitySpace × (ℕ → Torus × Torus) => f (y.2 (2*j)).2) :=
      hf.comp (measurable_snd.comp (hv j))
    have hTj : Measurable (fun y : IntensitySpace × (ℕ → Torus × Torus) => T j y.1) :=
      (hT j).comp measurable_fst
    fun_prop
  exact hG.comp ((hN.comp measurable_fst).prodMk measurable_id)

set_option maxHeartbeats 900000 in
/-- The actual enumerated Poisson sum up to a random window cutoff has
the checker-ready finite characteristic law with an explicit exponent. -/
theorem marked_prefix_charFun {p : ℝ} {T : ℕ → IntensitySpace → ℝ}
    (hT : ∀ j, Measurable (T j))
    (hSlot : ∀ᵐ w ∂intensityLaw, ∀ K i, i<(w K).1 →
      T (prefixCount (fun j => (w j).1) K+i) w=(K:ℝ)+(w K).2 i)
    (f : Torus → ℂ) (hf : Measurable f) (K : ℕ) (z : ℂ) :
    let μ := intensityLaw.prod (Measure.infinitePi fun _ : ℕ => σ.prod σ)
    let F := markedPrefix p T f K
    charFun (μ.map F) z = Complex.exp (∑ k ∈ range K,
      ((∫ x, stationaryWeight p f z k x ∂(volume : Measure unitInterval).prod (σ.prod σ))-1)) := by
  intro μ F
  let b := stationaryWeight p f z
  have hb (k : ℕ) : Measurable (b k) := by
    unfold b stationaryWeight unitPhaseExp
    have hphase : Measurable (fun v : unitInterval × (Torus × Torus) => phase v.2.1) :=
      phase_continuous.measurable.comp (measurable_fst.comp measurable_snd)
    have hf' : Measurable (fun v : unitInterval × (Torus × Torus) => f v.2.2) :=
      hf.comp (measurable_snd.comp measurable_snd)
    fun_prop
  have hB (k : ℕ) (v : unitInterval × (Torus × Torus)) : ‖b k v‖ ≤ 1 := (unitPhaseExp_norm _).le
  have hF : Measurable F := markedPrefix_measurable p hT hf K
  rw [charFun_apply,integral_map hF.aemeasurable (f:=fun u =>
    Complex.exp ((⟪u,z⟫:ℂ)*Complex.I)) (by fun_prop)]
  trans ∫ y : IntensitySpace × (ℕ → Torus × Torus),
    ∏ k ∈ range K, ∏ i ∈ range (y.1 k).1,
      b k ((y.1 k).2 i,y.2 (paddedMarkIndex (fun l => (y.1 l).1) (k,i))) ∂μ
  · apply integral_congr_ae
    have e : ∀ᵐ y : IntensitySpace × (ℕ → Torus × Torus) ∂μ, ∀ K i, i<(y.1 K).1 →
        T (prefixCount (fun j => (y.1 j).1) K+i) y.1=(K:ℝ)+(y.1 K).2 i :=
      measurePreserving_fst.quasiMeasurePreserving.tendsto_ae hSlot
    filter_upwards [e] with y hy
    change unitPhaseExp (⟪F y,z⟫) = _
    have hsum : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      unitPhaseExp (∑ j ∈ s, a j)=∏ j ∈ s, unitPhaseExp (a j) := by
      intro s a
      classical
      induction s using Finset.induction_on with
      | empty => simp [unitPhaseExp]
      | insert j s hj ih =>
        rw [sum_insert hj,prod_insert hj,←ih]
        simp only [unitPhaseExp,Complex.ofReal_add,add_mul,Complex.exp_add]
    simp only [F,markedPrefix,sum_inner,real_inner_smul_left]
    rw [hsum,prefixCount_product]
    apply prod_congr rfl
    intro k hk
    apply prod_congr rfl
    intro i hi
    rw [hy k i (mem_range.mp hi)]
    simp only [b,stationaryWeight,paddedMarkIndex,if_pos (mem_range.mp hi)]
    congr 1
    rw [real_inner_comm,Complex.inner,mul_comm]
    congr 2
    ring
  · exact padded_windows_product_test (volume : Measure unitInterval) (σ.prod σ) hb hB K

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

noncomputable def cosineUnitIntegral (p : ℝ) : ENNReal :=
  ENNReal.ofReal (∫ t in Ioi (0:ℝ), cosineDefect p 1 t)

noncomputable def circularProjectionPower (p : ℝ) : ENNReal :=
  ∫⁻ x : Torus, ENNReal.ofReal (|(phase x).re|^p) ∂σ

theorem circularProjection_power_integral (p : ℝ) (hp : 0 ≤ p) (m : ℂ) :
    (∫⁻ x : Torus, ENNReal.ofReal (|(m*phase x).re|^p) ∂σ) =
      ENNReal.ofReal (‖m‖^p)*circularProjectionPower p := by
  let F (u : ℝ) := |u|^p
  have hF : Continuous F := (Real.continuous_rpow_const hp).comp continuous_abs
  have hm : Integrable (fun x : Torus => F ((m*phase x).re)) σ :=
    (hF.comp (Complex.continuous_re.comp (continuous_const.mul phase_continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : Integrable (fun x : Torus => F (‖m‖*(phase x).re)) σ :=
    (hF.comp (continuous_const.mul (Complex.continuous_re.comp phase_continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [←ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  rw [integral_circularProjection_mul m F,
    ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  have hpow : Measurable (fun x : Torus => ENNReal.ofReal (|(phase x).re|^p)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (hF.measurable.comp (Complex.continuous_re.measurable.comp phase_continuous.measurable))
  rw [circularProjectionPower,←lintegral_const_mul _ hpow]
  apply lintegral_congr
  intro x
  rw [show F (‖m‖*(phase x).re) = ‖m‖^p * |(phase x).re|^p by
    rw [show F (‖m‖*(phase x).re) = |‖m‖*(phase x).re|^p by rfl,abs_mul,
      abs_of_nonneg (norm_nonneg m),Real.mul_rpow (norm_nonneg m) (abs_nonneg _)]]
  exact ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)

theorem stable_exponent_integral {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (m : ℂ) :
    (∫⁻ t : ℝ in Ioi (0:ℝ), ∫⁻ x : Torus, ENNReal.ofReal
      (cosineDefect p ((m*phase x).re) t) ∂σ) =
    ENNReal.ofReal (‖m‖^p)*circularProjectionPower p*cosineUnitIntegral p := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let D (tx : ℝ × Torus) := ENNReal.ofReal (cosineDefect p ((m*phase tx.2).re) tx.1)
  have hD : Measurable D := by
    have ha : Measurable (fun tx : ℝ × Torus => (m*phase tx.2).re) :=
      Complex.continuous_re.measurable.comp (measurable_const.mul
        (phase_continuous.measurable.comp measurable_snd))
    have hpow : Measurable (fun tx : ℝ × Torus => tx.1^(-(1/p))) := by fun_prop
    exact (measurable_const.sub (Real.continuous_cos.measurable.comp (ha.mul hpow))).ennreal_ofReal
  change (∫⁻ t, ∫⁻ x, D (t,x) ∂σ ∂μ) = _
  rw [←lintegral_prod D hD.aemeasurable,lintegral_prod_symm' D hD]
  have he (x : Torus) : (∫⁻ t, D (t,x) ∂μ) =
      ENNReal.ofReal (|(m*phase x).re|^p)*cosineUnitIntegral p := by
    rw [show (fun t => D (t,x)) = fun t => ENNReal.ofReal (cosineDefect p ((m*phase x).re) t) by rfl,
      ←ofReal_integral_eq_lintegral_ofReal (cosineDefect_integrable hp hp2 ((m*phase x).re))
        (Eventually.of_forall fun _ => cosineDefect_nonneg _ _ _)]
    rw [cosineDefect_integral_scale hp,ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    rfl
  simp_rw [he]
  have ha : Continuous (fun x : Torus => (m*phase x).re) :=
    Complex.continuous_re.comp (continuous_const.mul phase_continuous)
  have hpow := (Real.continuous_rpow_const hp.le).comp (continuous_abs.comp ha)
  have hmeas : Measurable (fun x : Torus => ENNReal.ofReal (|(m*phase x).re|^p)) :=
    (ENNReal.continuous_ofReal.comp hpow).measurable
  rw [lintegral_mul_const _ hmeas,circularProjection_power_integral _ hp.le]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960

/-- Integrating the stable exponent over evaluation points produces the
exact p-power boundary moment, multiplied by the direction norm and universal
constants. The formula permits any measurable complex circle datum. -/
theorem stable_exponent_weighted {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (f : Torus → ℂ) (hf : Measurable f) (u : ℂ) :
    (∫⁻ t : ℝ in Ioi (0:ℝ), ∫⁻ y : Torus, ∫⁻ x : Torus,
      ENNReal.ofReal (cosineDefect p ((u*f y*phase x).re) t) ∂σ ∂σ) =
       ENNReal.ofReal (‖u‖^p) *
        (∫⁻ y : Torus, ENNReal.ofReal (‖f y‖^p) ∂σ) *
        circularProjectionPower p * cosineUnitIntegral p := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let E (t : ℝ) (y x : Torus) :=
    ENNReal.ofReal (cosineDefect p ((u*f y*phase x).re) t)
  let D (v : (ℝ × Torus) × Torus) := E v.1.1 v.1.2 v.2
  have hD : Measurable D := by
    have hφ : Measurable (fun v : (ℝ × Torus) × Torus => phase v.2) :=
      phase_continuous.measurable.comp measurable_snd
    have hy : Measurable (fun v : (ℝ × Torus) × Torus => f v.1.2) :=
      hf.comp (measurable_snd.comp measurable_fst)
    have ha : Measurable (fun v : (ℝ × Torus) × Torus => (u*f v.1.2*phase v.2).re) :=
      Complex.continuous_re.measurable.comp ((measurable_const.mul hy).mul hφ)
    have hpow : Measurable (fun v : (ℝ × Torus) × Torus => v.1.1^(-(1/p))) := by fun_prop
    exact (measurable_const.sub (Real.continuous_cos.measurable.comp (ha.mul hpow))).ennreal_ofReal
  have h2 : Measurable (fun tx : ℝ × Torus => ∫⁻ x, D (tx,x) ∂σ) :=
    hD.lintegral_prod_right'
  change (∫⁻ t, ∫⁻ y, (∫⁻ x, D ((t,y),x) ∂σ) ∂σ ∂μ) = _
  rw [←lintegral_prod _ h2.aemeasurable,lintegral_prod_symm' _ h2]
  simp_rw [show ∀ y, (∫⁻ t, ∫⁻ x, D ((t,y),x) ∂σ ∂μ) =
    ENNReal.ofReal (‖u*f y‖^p)*circularProjectionPower p*cosineUnitIntegral p from
      fun y => stable_exponent_integral hp hp2 (u*f y)]
  have hM : Measurable (fun y => ENNReal.ofReal (‖u*f y‖^p)) :=
    (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp.le).comp continuous_norm)).measurable.comp
      (measurable_const.mul hf)
  have hF : Measurable (fun y => ENNReal.ofReal (‖f y‖^p)) :=
    (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp.le).comp continuous_norm)).measurable.comp hf
  have hP : Measurable (fun y => ENNReal.ofReal (‖u*f y‖^p)*circularProjectionPower p) :=
    hM.mul measurable_const
  rw [lintegral_mul_const _ hP,lintegral_mul_const _ hM]
  have hs : (fun y => ENNReal.ofReal (‖u*f y‖^p)) =
      fun y => ENNReal.ofReal (‖u‖^p)*ENNReal.ofReal (‖f y‖^p) := by
    funext y
    rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hs,lintegral_const_mul _ hF]

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Set OMA.X_mo_364960
open scoped Topology

theorem cosineUnitIntegral_pos {p : ℝ} (hp : 0 < p) (hp2 : p < 2) : 0 < cosineUnitIntegral p := by
  have hi := cosineDefect_integrable hp hp2 1
  have hn : 0 < cosineDefect p 1 1 := by
    have e := Real.strictAntiOn_cos (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show (1:ℝ)∈Icc 0 Real.pi from ⟨zero_le_one,by linarith [Real.pi_gt_three]⟩) zero_lt_one
    simpa only [Real.cos_zero,cosineDefect,Real.one_rpow,one_mul,sub_pos] using e
  have hc : ContinuousAt (cosineDefect p 1) 1 := by
    have hpow := Real.continuousAt_rpow_const 1 (-(1/p)) (Or.inl one_ne_zero)
    have hc0 : ContinuousAt (fun _ : ℝ => (1:ℝ)) 1 := continuousAt_const
    have e := hc0.sub (Real.continuous_cos.continuousAt.comp hpow)
    convert e using 1
    funext t
    simp only [cosineDefect,Pi.sub_apply,Function.comp_def,one_mul]
  rw [cosineUnitIntegral,ENNReal.ofReal_pos,
    integral_pos_iff_support_of_nonneg (cosineDefect_nonneg p 1) hi]
  rw [Measure.restrict_apply (by
    apply measurableSet_support
    unfold cosineDefect
    fun_prop)]
  apply Measure.measure_pos_of_mem_nhds _ (x:=(1:ℝ))
  have hs : {t | 0 < cosineDefect p 1 t} ∈ 𝓝 (1:ℝ) := hc (IsOpen.mem_nhds isOpen_Ioi hn)
  exact Filter.inter_mem (Filter.mem_of_superset hs (fun _ h => ne_of_gt h))
    (Ioi_mem_nhds zero_lt_one)

theorem circularProjectionPower_pos {p : ℝ} (hp : 0 ≤ p) : 0 < circularProjectionPower p := by
  let F (x : Torus) := ENNReal.ofReal (|(phase x).re|^p)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp
    ((Real.continuous_rpow_const hp).comp (continuous_abs.comp (Complex.continuous_re.comp phase_continuous)))
  obtain ⟨x,hx⟩ := phase_surjective_on_sphere (z:=(1:ℂ)) (by simp)
  have h : 0 < F x := by simp [F,hx]
  change 0 < ∫⁻ x, F x ∂σ
  rw [lintegral_pos_iff_support hF.measurable]
  have hs : {y | 0 < F y} ∈ 𝓝 x := hF.continuousAt (IsOpen.mem_nhds isOpen_Ioi h)
  exact Measure.measure_pos_of_mem_nhds _ (Filter.mem_of_superset hs (fun _ h' => ne_of_gt h'))

theorem circularProjectionPower_le_one {p : ℝ} (hp : 0 ≤ p) : circularProjectionPower p ≤ 1 := by
  calc
    _ ≤ ∫⁻ _ : Torus, (1:ENNReal) ∂σ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_one.mpr
      exact Real.rpow_le_one (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq (phase_norm x)) hp
    _ = 1 := by simp

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped ENNReal

noncomputable def windowDefect (p : ℝ) (f : Torus → ℂ) (z : ℂ) (k : ℕ) : ℝ :=
  ∫ v : unitInterval × Torus, ∫ x : Torus, cosineDefect p
    ((starRingEnd ℂ z * f v.2 * phase x).re) ((k:ℝ)+v.1) ∂σ
    ∂(volume : Measure unitInterval).prod σ

/-- The finite mark law has real negative log exactly equal to its
corresponding cosine-defect integral. -/
theorem stationaryWeight_mean {p : ℝ} (f : Torus → ℂ) (hf : Measurable f)
    (z : ℂ) (k : ℕ) :
    (∫ v, stationaryWeight p f z k v ∂(volume : Measure unitInterval).prod (σ.prod σ))-1 =
       -((windowDefect p f z k : ℝ):ℂ) := by
  let μ : Measure unitInterval := volume
  let E : (unitInterval × (Torus × Torus)) ≃ᵐ (unitInterval × Torus) × Torus :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl unitInterval)
      (MeasurableEquiv.prodComm : Torus × Torus ≃ᵐ Torus × Torus)).trans
      (MeasurableEquiv.prodAssoc : (unitInterval × Torus) × Torus ≃ᵐ unitInterval × Torus × Torus).symm
  have hE : MeasurePreserving E (μ.prod (σ.prod σ)) ((μ.prod σ).prod σ) :=
    ((measurePreserving_prodAssoc μ σ σ).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)
  let b (v : (unitInterval × Torus) × Torus) :=
    unitPhaseExp (((starRingEnd ℂ z * f v.1.2 * phase v.2).re)*((k:ℝ)+v.1.1)^(-(1/p)))
  have hm : Measurable b := by
    unfold b unitPhaseExp
    have hp : Measurable (fun v : (unitInterval × Torus) × Torus => phase v.2) :=
      phase_continuous.measurable.comp measurable_snd
    have hfv : Measurable (fun v : (unitInterval × Torus) × Torus => f v.1.2) :=
      hf.comp (measurable_snd.comp measurable_fst)
    fun_prop
  have hi : Integrable b ((μ.prod σ).prod σ) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => le_of_eq (unitPhaseExp_norm _))
  change (∫ v, b (E v) ∂μ.prod (σ.prod σ))-1 = _
  rw [hE.integral_comp' b,integral_prod _ hi]
  have h1 : (∫ _ : unitInterval × Torus, (1:ℂ) ∂μ.prod σ)=1 := by simp
  rw [←h1,←integral_sub hi.integral_prod_left (integrable_const (1:ℂ))]
  have hreal (v : unitInterval × Torus) : (∫ x, b (v,x) ∂σ)-1 =
      -((∫ x : Torus, cosineDefect p ((starRingEnd ℂ z*f v.2*phase x).re) ((k:ℝ)+v.1) ∂σ):ℝ) :=
    circle_phaseExp_mean (starRingEnd ℂ z*f v.2) p ((k:ℝ)+v.1)
  simp_rw [hreal]
  rw [integral_neg]
  let D (v : unitInterval × Torus) :=
    ∫ x : Torus, cosineDefect p ((starRingEnd ℂ z*f v.2*phase x).re) ((k:ℝ)+v.1) ∂σ
  have hInt : (∫ v, (D v:ℂ) ∂μ.prod σ) = Complex.ofReal (∫ v, D v ∂μ.prod σ) :=
    integral_ofReal (𝕜:=ℂ) (μ:=μ.prod σ) (f:=D)
  exact congrArg Neg.neg hInt

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set Function OMA.X_mo_364960
open scoped ENNReal

private noncomputable def circularWeight (p : ℝ) (f : Torus → ℂ) (z : ℂ) (t : ℝ) : ENNReal :=
  ∫⁻ y : Torus, ∫⁻ x : Torus,
    ENNReal.ofReal (cosineDefect p ((starRingEnd ℂ z*f y*phase x).re) t) ∂σ ∂σ

private theorem circularWeight_measurable (p : ℝ) (f : Torus → ℂ) (hf : Measurable f) (z : ℂ) :
    Measurable (circularWeight p f z) := by
  let D (v : (ℝ × Torus) × Torus) :=
    ENNReal.ofReal (cosineDefect p ((starRingEnd ℂ z*f v.1.2*phase v.2).re) v.1.1)
  have hm : Measurable D := by
    unfold D cosineDefect
    have hp : Measurable (fun v : (ℝ × Torus) × Torus => phase v.2) :=
      phase_continuous.measurable.comp measurable_snd
    have hf' : Measurable (fun v : (ℝ × Torus) × Torus => f v.1.2) :=
      hf.comp (measurable_snd.comp measurable_fst)
    fun_prop
  exact hm.lintegral_prod_right'.lintegral_prod_right'

private theorem windowDefect_ofReal (p : ℝ) (f : Torus → ℂ) (hf : Measurable f)
    (z : ℂ) (k : ℕ) :
    ENNReal.ofReal (windowDefect p f z k) =
      ∫⁻ u : unitInterval, circularWeight p f z ((k:ℝ)+u) := by
  let D (v : (unitInterval × Torus) × Torus) :=
    cosineDefect p ((starRingEnd ℂ z*f v.1.2*phase v.2).re) ((k:ℝ)+v.1.1)
  have hD : Measurable D := by
    unfold D cosineDefect
    have hp : Measurable (fun v : (unitInterval × Torus) × Torus => phase v.2) :=
      phase_continuous.measurable.comp measurable_snd
    have hf' : Measurable (fun v : (unitInterval × Torus) × Torus => f v.1.2) :=
      hf.comp (measurable_snd.comp measurable_fst)
    fun_prop
  have h0 (v) : 0 ≤ D v := cosineDefect_nonneg p _ _
  have hB (v) : D v ≤ 2 := by
    unfold D cosineDefect
    linarith [Real.neg_one_le_cos (((starRingEnd ℂ z*f v.1.2*phase v.2).re)*((k:ℝ)+v.1.1)^(-(1/p)))]
  let μ : Measure (unitInterval × Torus) := (volume : Measure unitInterval).prod σ
  have hi : Integrable D (μ.prod σ) := (integrable_const (2:ℝ)).mono'
    hD.aestronglyMeasurable (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (h0 v)]; exact hB v)
  change ENNReal.ofReal (∫ v, ∫ x, D (v,x) ∂σ ∂μ)=_
  rw [←integral_prod _ hi,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0),
    lintegral_prod _ hD.ennreal_ofReal.aemeasurable]
  exact lintegral_prod _ hD.ennreal_ofReal.lintegral_prod_right'.aemeasurable

private theorem windowDefect_nonneg (p : ℝ) (f : Torus → ℂ) (z : ℂ) (k : ℕ) :
    0 ≤ windowDefect p f z k :=
  integral_nonneg fun _ => integral_nonneg fun _ => cosineDefect_nonneg p _ _

set_option maxHeartbeats 800000 in
/-- The summed real exponents are integrable and have exactly the
radial, polynomial and stable factors in the limiting law. -/
theorem stable_sum_windowDefect {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : Torus → ℂ) (hf : Measurable f) (hfLp : MemLp f (ENNReal.ofReal p) σ) (z : ℂ) :
    Summable (windowDefect p f z) ∧
      (∑' k, windowDefect p f z k) =
        (circularProjectionPower p * cosineUnitIntegral p).toReal * ‖z‖^p * ‖hfLp.toLp f‖^p := by
  let J := windowDefect p f z
  let W (k : ℕ) : Set ℝ := Ioc (k:ℝ) ((k:ℝ)+1)
  have hW : (⋃ k : ℕ, W k) = Ioi (0:ℝ) := by
    have he : ¬BddAbove (range (fun k : ℕ => (k:ℝ))) := by
      rintro ⟨u,hu⟩
      obtain ⟨n,hn⟩ := exists_nat_gt u
      exact (not_le_of_gt hn) (hu ⟨n,rfl⟩)
    have hy (k : ℕ) : Order.succ k=k+1 := rfl
    simpa only [W,hy,Nat.cast_add,Nat.cast_one,Nat.bot_eq_zero,Nat.cast_zero] using
      iUnion_Ioc_map_succ_eq_Ioi (f:=fun k : ℕ => (k:ℝ)) (fun k => by
        simpa only [Nat.bot_eq_zero,Nat.cast_zero] using (Nat.cast_nonneg k : (0:ℝ) ≤ k)) he
  have hdis : Pairwise (Disjoint on W) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · have he : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
      exact Set.disjoint_left.mpr fun x hx hy => (not_le_of_gt hy.1) (hx.2.trans he)
    · have he : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
      exact Set.disjoint_left.mpr fun x hx hy => (not_le_of_gt hx.1) (hy.2.trans he)
  have hs (k : ℕ) : ENNReal.ofReal (J k)=∫⁻ t in W k, circularWeight p f z t := by
    rw [windowDefect_ofReal p f hf,unit_interval_shift_lintegral _ (circularWeight_measurable p f hf z)]
    rfl
  have hnorm : (∫⁻ y, ENNReal.ofReal (‖f y‖^p) ∂σ)=ENNReal.ofReal (‖hfLp.toLp f‖^p) := by
    have he : Integrable (fun y => ‖f y‖^p) σ := by
      simpa only [ENNReal.toReal_ofReal hp.le] using hfLp.integrable_norm_rpow'
    rw [←ofReal_integral_eq_lintegral_ofReal he
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),←norm_toLp_power hp]
  have hS : (∑' k, ENNReal.ofReal (J k)) =
      ENNReal.ofReal (‖z‖^p)*ENNReal.ofReal (‖hfLp.toLp f‖^p)*circularProjectionPower p*cosineUnitIntegral p := by
    simp_rw [hs]
    rw [←lintegral_iUnion (fun _ => measurableSet_Ioc) hdis,hW]
    unfold circularWeight
    rw [stable_exponent_weighted hp hp2 f hf,hnorm]
    simp
  have hc : circularProjectionPower p ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (circularProjectionPower_le_one hp.le)
  have hf0 := ENNReal.ofReal_ne_top (r:=‖hfLp.toLp f‖^p)
  have hC0 := ENNReal.ofReal_ne_top (r:=‖z‖^p)
  have hi : cosineUnitIntegral p ≠ ∞ := ENNReal.ofReal_ne_top
  have hS' : (∑' k, ENNReal.ofReal (J k))≠∞ :=
    by rw [hS]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC0 hf0) hc) hi
  have hpos : ∀ k, 0 ≤ J k := windowDefect_nonneg p f z
  have hsum : Summable J :=
    by
      have he (k : ℕ) := ENNReal.toReal_ofReal (hpos k)
      simpa only [he] using ENNReal.summable_toReal hS'
  refine ⟨hsum,?_⟩
  have e := congrArg ENNReal.toReal hS
  rw [←ENNReal.ofReal_tsum_of_nonneg hpos hsum,ENNReal.toReal_ofReal (tsum_nonneg hpos)] at e
  rw [e,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg z) p),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg (hfLp.toLp f)) p)]
  ring

end Hist06.Hardy

namespace Hist06.Hardy
open MeasureTheory Complex Filter
open scoped Topology RealInnerProductSpace

/-- To identify the limiting characteristic function it suffices to pass
to the almost-everywhere subsequence shared by all test directions. -/
theorem charFun_limit_of_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : AEMeasurable g μ) (ht : TendstoInMeasure μ f atTop g)
    {Φ : E → ℂ} (hΦ : ∀ z, Tendsto (fun n => charFun (μ.map (f n)) z) atTop (𝓝 (Φ z))) :
    charFun (μ.map g) = Φ := by
  obtain ⟨k,hk,hkae⟩ := ht.exists_seq_tendsto_ae
  funext z
  let T (x : E) := Complex.exp ( (⟪x,z⟫:ℂ) * Complex.I)
  have hT : Continuous T := by
    dsimp [T]
    exact Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_inner.comp (continuous_id.prodMk continuous_const))).mul continuous_const))
  have hn (x : E) : ‖T x‖ = 1 := by
    simp [T,Complex.norm_exp,Complex.mul_re]
  have q (n : ℕ) : charFun (μ.map (f n)) z = ∫ w, T (f n w) ∂μ := by
    rw [charFun_apply,integral_map (hf n) hT.aestronglyMeasurable]
  have qq : charFun (μ.map g) z = ∫ w, T (g w) ∂μ := by
    rw [charFun_apply,integral_map hg hT.aestronglyMeasurable]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun n w => T (f (k n) w)) (f:= fun w => T (g w)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun n => (hT.measurable.comp_aemeasurable (hf (k n))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun w => (hn (f (k n) w)).le)
    (integrable_const _) (hkae.mono fun w hw => hT.continuousAt.tendsto.comp hw)
  rw [qq]
  refine tendsto_nhds_unique hlim ?_
  simpa only [Function.comp_def,q] using (hΦ z).comp hk.tendsto_atTop

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960
open scoped Topology ENNReal

private theorem measurable_seed_polynomial (P : Polynomial ℂ) :
    Measurable (fun x : Torus => P.eval (phase x)) :=
  P.continuous.measurable.comp phase_continuous.measurable

set_option maxHeartbeats 1300000 in
/-- The probabilistic and analytic partial sums have the same
deterministic coefficients, and the probability law of the
even-window sums passes to their common boundary limit. -/
theorem poisson_polynomial_limit {p q : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 1 ≤ q) (hqp : q < p) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {m : ℕ → Torus → Torus} (hm : MeasurePreserving (fun x n => m n x) σ haarStreamLaw)
    (R : Torus → IntensitySpace) (hR : MeasurePreserving R σ intensityLaw)
    (T : ℕ → IntensitySpace → ℝ) (hT : ∀ j, Measurable (T j)) (hT0 : ∀ j w, 0 < T j w)
    (hW : ∀ W : ℝ → ENNReal, Measurable W →
      (∫⁻ w, ∑' j, W (T j w) ∂intensityLaw) = ∫⁻ t in Ioi (0:ℝ), W t)
    (hSlot : ∀ᵐ w ∂intensityLaw, ∀ K i, i<(w K).1 →
      T (prefixCount (fun j => (w j).1) K+i) w=(K:ℝ)+(w K).2 i)
    (b : ℕ → Lp ℂ (ENNReal.ofReal q) σ)
    (hb : ∀ j, ∀ᵐ x ∂σ, ‖b j x‖=(T j (R x))^(-(1/p)))
    (L : ℕ → Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q))
    (hL : ∀ n P, (⇑(L n P).val : Torus → ℂ)=ᵐ[σ]
      (fun x => ∑ j ∈ range n, b j (m 0 x)*P.eval (phase (m (4*j+2) x))*phase (m (4*j+1) x))) :
    ∃ A : Polynomial ℂ →ₗ[ℂ] HardyBoundaryModule (ENNReal.ofReal q),
      ∀ P (z : ℂ), charFun (σ.map (⇑(A P).val)) z =
        Complex.exp (-((circularProjectionPower p*cosineUnitIntegral p).toReal:ℂ)*(‖z‖^p:ℝ)
          *(‖hardyPolynomialInclusion (ENNReal.ofReal p) P‖^p:ℝ)) := by
  classical
  let : CompleteSpace (HardyBoundaryModule (ENNReal.ofReal q)) :=
    (Submodule.isClosed_topologicalClosure
      (polynomialBoundaryLinear (ENNReal.ofReal q)).range).completeSpace_coe
  let Z (x : Torus) := ((m 0 x,fun j : ℕ => m (2*j+2) x),fun j : ℕ => m (2*(2*j)+1) x)
  let ν := σ.prod haarStreamLaw
  have he : MeasurePreserving (fun v : HaarStream => fun j : ℕ => v (2*j))
      haarStreamLaw haarStreamLaw := by
    refine ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (2*j),?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (fun i j e => by omega)
  have hZ : MeasurePreserving Z σ (ν.prod haarStreamLaw) :=
    ((MeasurePreserving.id ν).prod he).comp (hardy_coefficient_phase_law hm)
  have hbase : MeasurePreserving (Prod.fst : Torus × HaarStream → Torus) ν σ := measurePreserving_fst
  have hR' : MeasurePreserving (R ∘ Prod.fst : Torus × HaarStream → IntensitySpace) ν intensityLaw :=
    hR.comp hbase
  let k (n : ℕ) (w : Torus × HaarStream) := prefixCount (fun j => (R w.1 j).1) (2*n)
  have hk (n : ℕ) : Measurable (k n) :=
    Finset.measurable_sum _ (fun j _ => (intensity_count_measurable j).comp hR'.measurable)
  have hk' : ∀ᵐ w ∂ν, ∀ᶠ n in atTop, n ≤ k n w :=
    hR'.quasiMeasurePreserving.tendsto_ae intensity_even_prefix_ae
  have haux (P : Polynomial ℂ) :
      ∃ u : Lp ℂ (ENNReal.ofReal q) σ,
        Tendsto (fun n => (L n P).val) atTop (𝓝 u) ∧
        ∀ z : ℂ, charFun (σ.map (⇑u)) z =
          Complex.exp (-((circularProjectionPower p*cosineUnitIntegral p).toReal:ℂ)*(‖z‖^p:ℝ)
            *(‖hardyPolynomialInclusion (ENNReal.ofReal p) P‖^p:ℝ)) := by
    let f (x : Torus) := P.eval (phase x)
    have hf : Measurable f := measurable_seed_polynomial P
    obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) 1).image P.continuous).isBounded.exists_norm_le
    have hMb (x : Torus) : ‖f x‖ ≤ M :=
      hM _ ⟨phase x,by simp [Metric.mem_closedBall,dist_zero_right,phase_norm],rfl⟩
    let c (w : Torus × HaarStream) (j : ℕ) := b j w.1*f (w.2 (2*j))
    have hc (j : ℕ) : Measurable (fun w => c w j) :=
      ((Lp.stronglyMeasurable (b j)).measurable.comp measurable_fst).mul
        (hf.comp ((measurable_pi_apply (2*j)).comp measurable_snd))
    let a (w : Torus × HaarStream) (j : ℕ) := M^2*(T j (R w.1))^(-(2/p))
    have ha (j : ℕ) : Measurable (fun w => a w j) := by
      have e : Measurable (fun w : Torus × HaarStream => T j (R w.1)) := (hT j).comp hR'.measurable
      exact measurable_const.mul (e.pow_const (-(2/p)))
    have ha0 (w j) : 0 ≤ a w j := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hT0 j _).le _)
    have hca : ∀ᵐ w ∂ν, ∀ j, ‖c w j‖^2 ≤ a w j := by
      rw [ae_all_iff]
      intro j
      have he : ∀ᵐ w ∂ν, ‖b j w.1‖=(T j (R w.1))^(-(1/p)) :=
        hbase.quasiMeasurePreserving.tendsto_ae (hb j)
      filter_upwards [he] with w hw
      change ‖b j w.1*f (w.2 (2*j))‖^2 ≤ _
      rw [norm_mul,mul_pow,hw]
      have hpow : ((T j (R w.1))^(-(1/p)))^2=(T j (R w.1))^(-(2/p)) := by
        rw [←Real.rpow_mul_natCast (hT0 j _).le]
        congr 1
        norm_num
        ring
      rw [hpow]
      change _ ≤ M^2*(T j (R w.1))^(-(2/p))
      rw [mul_comm (M^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hMb _) 2)
        (Real.rpow_nonneg (hT0 j _).le _)
    obtain ⟨D,hD,hDS⟩ := quadratic_mass_of_intensity T hT hT0 hW (zero_lt_one.trans_le hq) hqp hp2
    let D' (w : Torus × HaarStream) := (M^2)^(q/2)*D (R w.1)
    have hDcomp : Integrable (D ∘ (R ∘ Prod.fst)) ν :=
      hR'.integrable_comp_of_integrable (g:=D) hD
    have hD' : Integrable D' ν := hDcomp.const_mul _
    have hDS' : ∀ᵐ w ∂ν, Summable (a w) ∧ (∑' j, a w j)^(q/2) ≤ D' w := by
      filter_upwards [hR'.quasiMeasurePreserving.tendsto_ae hDS] with w hw
      refine ⟨hw.1.mul_left _,?_⟩
      unfold a D'
      rw [tsum_mul_left,Real.mul_rpow (sq_nonneg _) (tsum_nonneg fun _ => Real.rpow_nonneg (hT0 _ _).le _)]
      exact mul_le_mul_of_nonneg_left hw.2 (Real.rpow_nonneg (sq_nonneg _) _)
    let F (n : ℕ) (x : Torus) := phasePrefix c (fun _ => n) (Z x)
    let G (n : ℕ) (x : Torus) := phasePrefix c (k n) (Z x)
    obtain ⟨hF,u,hu,hG⟩ := phase_prefix_series Z hZ c hc a ha ha0 hca hq (hqp.le.trans hp2.le)
      D' hD' hDS' k hk hk'
    have heLp (n : ℕ) : (hF n).toLp (F n)=(L n P).val := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (hF n),hL n P] with x h1 h2
      rw [h1,h2]
      apply sum_congr rfl
      intro j _
      change b j (m 0 x) * f (m (2*(2*j)+2) x) * phase (m (2*(2*j)+1) x) =
        b j (m 0 x) * f (m (4*j+2) x) * phase (m (4*j+1) x)
      rw [show 2*(2*j)+2=4*j+2 by omega,show 2*(2*j)+1=4*j+1 by omega]
    change Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 u) at hu
    simp_rw [heLp] at hu
    refine ⟨u,hu,?_⟩
    let Q (x : Torus) := (R (m 0 x),fun j : ℕ =>
      (amplitudeDirection (b (j/2) (m 0 x))+m (2*j+1) x,m (2*j+2) x))
    have hQ : MeasurePreserving Q σ (intensityLaw.prod (Measure.infinitePi fun _ : ℕ => σ.prod σ)) :=
      hardy_recentered_mark_law hm R hR (fun j => ⇑(b j)) (fun j => (Lp.stronglyMeasurable (b j)).measurable)
    -- The exact law transfer uses the same amplitude time in the slot
    -- identity and in the seed boundary modulus.
    have hV (n : ℕ) : ∀ z : ℂ, charFun (σ.map (G n)) z =
      Complex.exp (-((∑ j ∈ range (2*n), windowDefect p f z j : ℝ):ℂ)) := by
      intro z
      let S := markedPrefix p T f (2*n)
      have hS : (G n) =ᵐ[σ] S ∘ Q := by
        have hbd : ∀ᵐ x ∂σ, ∀ j, ‖b j (m 0 x)‖=(T j (R (m 0 x)))^(-(1/p)) := by
          rw [ae_all_iff]
          intro j
          have hm0 : MeasurePreserving (m 0) σ σ :=
            (measurePreserving_eval_infinitePi (fun _ : ℕ => σ) 0).comp hm
          let P (y : Torus) : Prop := ‖b j y‖=(T j (R y))^(-(1/p))
          have hP : ∀ᵐ y ∂σ, P y := hb j
          exact Filter.Tendsto.eventually hm0.quasiMeasurePreserving.tendsto_ae (p:=P) hP
        filter_upwards [hbd] with x hx
        apply sum_congr rfl
        intro j hj
        have hj₂ : (2*j)/2=j := by omega
        have hpolar := amplitudeDirection_phase (b j (m 0 x)) (m (2*(2*j)+1) x)
        simp only [Q,c,Z,hj₂]
        rw [←hx j]
        simp only [Complex.real_smul] at hpolar ⊢
        linear_combination -(f (m (2*(2*j)+2) x)) * hpolar
      rw [Measure.map_congr hS,←Measure.map_map (markedPrefix_measurable p hT hf (2*n))
        hQ.measurable,hQ.map_eq]
      rw [marked_prefix_charFun hT hSlot f hf]
      simp_rw [stationaryWeight_mean f hf,Finset.sum_neg_distrib,Complex.ofReal_sum]
    let phi (z : ℂ) := Complex.exp
      (-(((circularProjectionPower p*cosineUnitIntegral p).toReal:ℂ)*(‖z‖^p:ℝ)
        *(‖hardyPolynomialInclusion (ENNReal.ofReal p) P‖^p:ℝ)))
    have hPhi (z : ℂ) : Tendsto (fun n => charFun (σ.map (G n)) z) atTop (𝓝 (phi z)) := by
      obtain ⟨hS,hSum⟩ := stable_sum_windowDefect hp hp2 f hf (memLp_circle_continuous (p:=ENNReal.ofReal p)
        (P.continuous.comp phase_continuous)) z
      have hn : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
        tendsto_atTop_atTop.mpr fun k => ⟨k,fun n hn => by omega⟩
      have hs := hS.hasSum.tendsto_sum_nat.comp hn
      have hE : Continuous (fun t : ℝ => Complex.exp (-(t:ℂ))) :=
        Complex.continuous_exp.comp Complex.continuous_ofReal.neg
      have ht := hE.continuousAt.tendsto.comp hs
      simp only [Function.comp_def,←hV,hSum,Complex.ofReal_mul] at ht
      exact ht
    intro z
    have e := congrFun (charFun_limit_of_tendstoInMeasure
      (fun n => ((phasePrefix_measurable hc (hk n)).comp hZ.measurable).aemeasurable)
      (Lp.stronglyMeasurable u).measurable.aemeasurable hG hPhi) z
    simpa only [phi,neg_mul] using e
  have hC (P : Polynomial ℂ) : CauchySeq (fun n => L n P) := by
    obtain ⟨u,hu,-⟩ := haux P
    obtain ⟨g,g0,gB,gT⟩ := cauchySeq_iff_le_tendsto_0.mp hu.cauchySeq
    exact cauchySeq_iff_le_tendsto_0.mpr ⟨g,g0,gB,gT⟩
  obtain ⟨A,hA⟩ := linear_pointwise_limit L hC
  refine ⟨A,fun P z => ?_⟩
  obtain ⟨u,hu,huz⟩ := haux P
  have e : u=(A P).val := tendsto_nhds_unique hu (continuous_subtype_val.continuousAt.tendsto.comp (hA P))
  exact e ▸ huz z

end Hist06.Hardy

namespace Hist06.Hardy
open Complex Real MeasureTheory Filter Finset Set OMA.X_mo_364960

/-- Target of the local formal assembly for the exact registered open disk
and real exponent range. A separate statement-guard run remains required. -/
theorem hardy_isometric_embedding (p q : ℝ) (hq : 1 ≤ q) (hqp : q < p) (hp2 : p < 2) :
    ∃ T : (ℂ → ℂ) → (ℂ → ℂ),
      (∀ f, RegisteredHardy p f → RegisteredHardy q (T f)) ∧
      (∀ f g, RegisteredHardy p f → RegisteredHardy p g → T (f+g)=T f+T g) ∧
      (∀ (c : ℂ) f, RegisteredHardy p f → T (c • f)=c • T f) ∧
      (∀ f, RegisteredHardy p f → registeredHardyNorm q (T f)=registeredHardyNorm p f) := by
  classical
  let s := (q+p)/2
  have hp : 1 < p := hq.trans_lt hqp
  have hs : 1 < s := by dsimp [s]; linarith
  have hsp : s < p := by dsimp [s]; linarith
  have hqs : q ≤ s := by dsimp [s]; linarith
  have hp0 := zero_lt_one.trans hp
  have hpENN : 1 ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le
  have hqENN : 1 ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq
  have hsENN : 1 ≤ ENNReal.ofReal s :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hs.le
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨hpENN⟩
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨hqENN⟩
  let : Fact (1 ≤ ENNReal.ofReal s) := ⟨hsENN⟩
  obtain ⟨m,V,hm,hV,hmap,hr⟩ := countable_disk_maps_with_boundary
  obtain ⟨T,hT,hT0,hT1,hW,hSlot⟩ := intensity_exists_certified_times
  obtain ⟨R,hR⟩ := circle_realizes_intensity
  choose A hA b hrad hmod using fun j => poisson_outer_amplitudes hs hsp T hT hT0 hT1 hW R hR j
  obtain ⟨L,hL⟩ := analytic_finite_prefixes hs.le hm hV hmap hr A hA b hrad
  obtain ⟨U,hU⟩ := poisson_polynomial_limit hp0 hp2 hs.le hsp hm R hR T hT hT0 hW hSlot b hmod L hL
  have hc0 := circularProjectionPower_pos hp0.le
  have hc1 := cosineUnitIntegral_pos hp0 hp2
  have hcTop : circularProjectionPower p*cosineUnitIntegral p≠⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (circularProjectionPower_le_one hp0.le))
      ENNReal.ofReal_ne_top
  have hc : 0<(circularProjectionPower p*cosineUnitIntegral p).toReal :=
    ENNReal.toReal_pos (ENNReal.mul_pos hc0.ne' hc1.ne').ne' hcTop
  exact registered_hardy_of_stable_polynomials hp hq hqs hc U hU

end Hist06.Hardy

theorem OMA.solution : type_of% @OMA.S_mo_478743.main :=
  Hist06.Hardy.hardy_isometric_embedding
