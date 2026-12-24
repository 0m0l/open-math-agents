import OMAReductions.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*}
def count (I:Finset ι) (R:ι→Ω→ℝ) (T:ι→ℝ) (ω:Ω):ℝ:=
 ∑ i∈I,if R i ω≤T i then (1:ℝ) else 0
def bracket (I:Finset ι) (R:ι→Ω→ℝ) (T:ι→ℝ) (k:ℕ) (ω:Ω):ℝ:=
 (I.card:ℝ) - max (k:ℝ) (count I R T ω)
def yO (I:Finset ι) (R:ι→Ω→ℝ) (U:ℝ) (k:ℕ) (ω:Ω):ℝ:=
 max 0 ((k:ℝ) - count I R (fun _=>U) ω)
lemma yx (I:Finset ι) (R:ι→Ω→ℝ) (T:ι→ℝ) (ω:Ω):
  count I R T ω=((I.filter fun i=>R i ω≤T i).card:ℝ):=
 sum_boole _ _
lemma xJ (I:Finset ι) (R:ι→Ω→ℝ) (T:ι→ℝ) (ω:Ω):
  0≤count I R T ω:=by
 rw [yx]
 positivity
lemma xZ (I:Finset ι) (R:ι→Ω→ℝ) (T:ι→ℝ) (ω:Ω):
  count I R T ω≤(I.card:ℝ):=by
 rw [yx]
 exact_mod_cast card_filter_le _ _
lemma xI {I:Finset ι} (R:ι→Ω→ℝ) {T T':ι→ℝ}
  (le:∀i∈I,T i≤T' i) (ω:Ω):count I R T ω≤count I R T' ω:=by
 rw [yx,yx]
 apply Nat.cast_le.mpr
 apply card_le_card
 intro i hi
 obtain ⟨mem,below⟩:=mem_filter.mp hi
 exact mem_filter.mpr ⟨mem,below.trans (le i mem)⟩
variable [DecidableEq ι]
def yH (I:Finset ι) (R:ι→Ω→ℝ) (T:ι→ℝ) (U:ℝ)
  (k:ℕ) (i:ι):Set Ω:=
 {ω | U<R i ω∧R i ω≤T i∧
   (k:ℝ)≤count (I.erase i) R (fun _=>U) ω}
lemma Xf {I:Finset ι} (R:ι→Ω→ℝ)
  {T:ι→ℝ} {U:ℝ} (low:∀i∈I,U≤T i) (k:ℕ) (ω:Ω):
  bracket I R T k ω≤
   (I.card:ℝ) - count I R (fun _=>U) ω - yO I R U k ω -
    ∑ i∈I,(yH I R T U k i).indicator (1:Ω→ℝ) ω:=by
 let C:=count I R (fun _=>U) ω
 let D:=count I R T ω
 let F:=fun i=>(yH I R T U k i).indicator (1:Ω→ℝ) ω
 have old:C≤D:=xI R low ω
 have basic:∑ i∈I,F i≤D - C:=by
  unfold D C count
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have ord:=low i hi
  by_cases e:ω∈yH I R T U k i
  ·have h:U<R i ω∧R i ω≤T i∧_:=e
   simp [F,Set.indicator_of_mem e,h.2.1,not_le.mpr h.1]
  ·rw [show F i=0 from Set.indicator_of_notMem e _]
   split_ifs<;>linarith
 change (I.card:ℝ) - max (k:ℝ) D≤
  (I.card:ℝ) - C - max 0 ((k:ℝ) - C) - ∑ i∈I,F i
 by_cases enough:(k:ℝ)≤C
 ·rw [max_eq_right (enough.trans old),max_eq_left (sub_nonpos.mpr enough)]
  linarith
 ·have none:∑ i∈I,F i=0:=by
   apply sum_eq_zero
   intro i hi
   apply Set.indicator_of_notMem
   intro yes
   have h:U<R i ω∧R i ω≤T i∧
     (k:ℝ)≤count (I.erase i) R (fun _=>U) ω:=yes
   apply enough
   apply h.2.2.trans
   unfold C
   rw [yx,yx]
   exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  rw [none,max_eq_right (sub_nonneg.mpr (le_of_not_ge enough))]
  linarith only [le_max_left (k:ℝ) D]
section Probability
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
omit [DecidableEq ι] in
lemma xC (I:Finset ι) (R T:ι→Ω→ℝ)
  (hR:∀i∈I,Measurable (R i)) (hT:∀i∈I,Measurable (T i)):
  Measurable (fun ω=>count I R (fun i=>T i ω) ω):=by
 unfold count
 apply Finset.measurable_fun_sum
 intro i hi
 exact Measurable.ite (measurableSet_le (hR i hi) (hT i hi)) measurable_const measurable_const
omit [DecidableEq ι] in
lemma xL {I:Finset ι} {R:ι→Ω→ℝ} (T:ι→ℝ)
  (hR:∀i∈I,Measurable (R i)):
  Integrable (count I R T) μ:=by
 apply (integrable_const (I.card:ℝ)).mono'
 ·exact (xC I R (fun i _=>T i) hR (fun _ _=> measurable_const)).aestronglyMeasurable
 ·exact Filter.Eventually.of_forall (fun ω=>by
   rw [Real.norm_eq_abs,abs_of_nonneg (xJ I R T ω)]
   exact xZ I R T ω)
omit [DecidableEq ι] in
lemma xl {I:Finset ι} {R:ι→Ω→ℝ} (T:ι→ℝ) (k:ℕ)
  (hR:∀i∈I,Measurable (R i)):
  Integrable (bracket I R T k) μ:=by
 exact (integrable_const (I.card:ℝ)).sub
  ((integrable_const (k:ℝ)).sup (xL T hR))
omit [DecidableEq ι] in
lemma zj {I:Finset ι} {R:ι→Ω→ℝ} (U:ℝ) (k:ℕ)
  (hR:∀i∈I,Measurable (R i)):
  Integrable (yO I R U k) μ:=by
 exact (integrable_const (0:ℝ)).sup
  ((integrable_const (k:ℝ)).sub (xL (fun _=>U) hR))
lemma zq {I:Finset ι} {R:ι→Ω→ℝ}
  (T:ι→ℝ) (U:ℝ) (k:ℕ) (hR:∀i∈I,Measurable (R i))
  {i:ι} (hi:i∈I):MeasurableSet (yH I R T U k i):=by
 have hm:=xC (I.erase i) R (fun _ _=>U)
  (fun j hj=>hR j (mem_erase.mp hj).2) (fun _ _=> measurable_const)
 exact (measurableSet_lt measurable_const (hR i hi)).inter
  ((measurableSet_le (hR i hi) measurable_const).inter
   (measurableSet_le measurable_const hm))
omit [DecidableEq ι] in
lemma xM {I:Finset ι} {R:ι→Ω→ℝ} (U:ℝ)
  (hR:∀i∈I,Measurable (R i)) {p:ℝ}
  (common:∀i∈I,μ.real {ω | R i ω≤U}=p):
  (∫ ω,count I R (fun _=>U) ω ∂μ)=(I.card:ℝ)*p:=by
 classical
 let E:ι→Set Ω:=fun i=>{ω | R i ω≤U}
 have meas (i:ι) (hi:i∈I):MeasurableSet (E i):=
  measurableSet_le (hR i hi) measurable_const
 have it (i:ι) (hi:i∈I):Integrable ((E i).indicator (1:Ω→ℝ)) μ:=
  (integrable_const (1:ℝ)).indicator (meas i hi)
 have eq (ω:Ω):count I R (fun _=>U) ω=
   ∑ i∈I,(E i).indicator (1:Ω→ℝ) ω:=by
  unfold count
  apply sum_congr rfl
  intro i _
  simp [E,Set.indicator_apply]
 simp_rw [eq]
 rw [integral_finsetSum I it]
 calc
  _=∑ _i∈I,p:=by
   apply sum_congr rfl
   intro i hi
   rw [integral_indicator_one (meas i hi)]
   exact common i hi
  _=_:=by rw [sum_const,nsmul_eq_mul]
def loss (μ:Measure Ω) (I:Finset ι) (R:ι→Ω→ℝ) (U:ℝ) (k:ℕ):=
 (∫ ω,yO I R U k ω ∂μ)/(I.card:ℝ)
lemma rx {I:Finset ι} {R:ι→Ω→ℝ}
  {T:ι→ℝ} {U:ℝ} (k:ℕ) (large:0<I.card)
  (low:∀i∈I,U≤T i) (hR:∀i∈I,Measurable (R i)) {p:ℝ}
  (common:∀i∈I,μ.real {ω | R i ω≤U}=p):
  (∫ ω,bracket I R T k ω ∂μ)≤
   ∑ i∈I,(1 - p - loss μ I R U k - μ.real (yH I R T U k i)):=by
 let E:=fun i=>yH I R T U k i
 have ms (i:ι) (hi:i∈I):MeasurableSet (E i):=zq T U k hR hi
 have it (i:ι) (hi:i∈I):Integrable ((E i).indicator (1:Ω→ℝ)) μ:=
  (integrable_const (1:ℝ)).indicator (ms i hi)
 have int0:Integrable (fun _:Ω=>(I.card:ℝ)) μ:=integrable_const _
 have int1:=xL (μ:=μ) (fun _=>U) hR
 have int2:=zj (μ:=μ) U k hR
 have int3:=integrable_finsetSum I it
 have h:=integral_mono (xl T k hR)
  (((int0.sub int1).sub int2).sub int3) (Xf R low k)
 rw [integral_sub' ((int0.sub int1).sub int2) int3,integral_sub' (int0.sub int1) int2,
  integral_sub' int0 int1,integral_const,probReal_univ,
  one_smul,xM U hR common,integral_finsetSum I it] at h
 have exactSum:(∑ i∈I,∫ ω,(E i).indicator (1:Ω→ℝ) ω ∂μ)=
   ∑ i∈I,μ.real (yH I R T U k i):=
  sum_congr rfl (fun i hi=> integral_indicator_one (ms i hi))
 rw [exactSum] at h
 rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
 unfold loss
 rw [mul_sub,mul_div_cancel₀ _ (by exact_mod_cast large.ne':(I.card:ℝ)≠0)]
 linarith only [h]
end Probability
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*}
def ye (d u x:ℝ):=(Real.sqrt (d*(d-2)))⁻¹*((d-1)*u+x)
lemma wd {d:ℝ} (hd:3≤d) (u v x:ℝ):
  ye d u x≤ye d v x↔u≤v:=by
 have pos:0<d-2:=by linarith
 have pos':0<d-1:=by linarith
 have pos'':0<d:=by linarith
 unfold ye
 rw [mul_le_mul_iff_right₀ (by positivity),add_le_add_iff_right,mul_le_mul_iff_right₀ pos']
def tail (ν:Measure (ι→ℝ)) (J:Finset ι) (k:ℕ) (u:ℝ):=
 ν.real {w | (k:ℝ)≤count J (fun j w=>w j) (fun _=>u) w}
lemma vb {X:Type*} [MeasurableSpace X] (ν:Measure X)
  [IsProbabilityMeasure ν] (E:Set (ℝ×X)) (meas:MeasurableSet E):
  ((gaussianReal 0 1).prod ν).real E=
   ∫ x,gaussianPDFReal 0 1 x*ν.real {y | (x,y)∈E}:=by
 have hf:Integrable (E.indicator (1:ℝ×X→ℝ)) ((gaussianReal 0 1).prod ν):=
  (integrable_const (1:ℝ)).indicator meas
 rw [←integral_indicator_one meas,integral_prod _ hf,
  integral_gaussianReal_eq_integral_smul one_ne_zero]
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro x
 have ms:=meas.preimage (measurable_const.prodMk measurable_id:
  Measurable (fun y:X=>(x,y)))
 simp only [smul_eq_mul]
 exact congrArg (fun a=>gaussianPDFReal 0 1 x*a) (integral_indicator_one ms)
variable [DecidableEq ι]
def rest (I:Finset ι) (R:ι→Ω→ℝ) (i:ι) (ω:Ω) (j:ι):=
 if j∈I.erase i then ye I.card (R j ω) (R i ω) else 0
def xR (I:Finset ι) (i:ι) (U V:ℝ) (k:ℕ):Set (ℝ×(ι→ℝ)):=
 {z | z.1∈Set.Ioc U V∧
  (k:ℝ)≤count (I.erase i) (fun j (a:ℝ×(ι→ℝ))=>a.2 j)
   (fun _=>ye I.card U z.1) z}
lemma zr (I:Finset ι) (i:ι) (U V:ℝ) (k:ℕ):
  MeasurableSet (xR I i U V k):=by
 apply (measurableSet_Ioc.preimage measurable_fst).inter
 have hm:=xC (I.erase i) (fun j (a:ℝ×(ι→ℝ))=>a.2 j)
  (fun _ z=>ye I.card U z.1) (fun j _=>(measurable_pi_apply j).comp measurable_snd)
  (by intros;unfold ye;fun_prop)
 exact measurableSet_le measurable_const hm
lemma Q7 (I:Finset ι) (i:ι) (U V:ℝ) (k:ℕ)
  (ν:Measure (ι→ℝ)) [IsProbabilityMeasure ν]:
  ((gaussianReal 0 1).prod ν).real (xR I i U V k)=
   ∫ x in Set.Ioc U V,gaussianPDFReal 0 1 x*
    tail ν (I.erase i) k (ye I.card U x):=by
 rw [vb ν _ (zr I i U V k),←integral_indicator measurableSet_Ioc]
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro x
 by_cases hx:x∈Set.Ioc U V
 ·rw [Set.indicator_of_mem hx]
  simp only [xR,Set.mem_ofPred_eq,hx,true_and]
  rfl
 ·rw [Set.indicator_of_notMem hx]
  simp only [xR,Set.mem_ofPred_eq,hx,false_and,Set.ofPred_false,measureReal_empty,mul_zero]
lemma kX {I:Finset ι} (R:ι→Ω→ℝ)
  (i:ι) (U:ℝ) (T:ι→ℝ) (k:ℕ) (hd:3≤I.card):
  yH I R T U k i=
   (fun ω=>(R i ω,rest I R i ω)) ⁻¹' xR I i U (T i) k:=by
 ext ω
 have eq:count (I.erase i) (fun j (a:ℝ×(ι→ℝ))=>a.2 j)
   (fun _=>ye I.card U (R i ω)) (R i ω,rest I R i ω)=
    count (I.erase i) R (fun _=>U) ω:=by
  unfold count
  apply sum_congr rfl
  intro j hj
  simp [rest,hj,wd (by exact_mod_cast hd:(3:ℝ)≤I.card)]
 simp only [Set.mem_preimage,xR,Set.mem_ofPred_eq,Set.mem_Ioc,yH,eq,and_assoc]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
lemma xo {I:Finset ι} {R:ι→Ω→ℝ}
  (hR:∀i∈I,Measurable (R i)) {i:ι} (hi:i∈I):
  Measurable (rest I R i):=by
 apply measurable_pi_lambda
 intro j
 by_cases hj:j∈I.erase i
 ·simp only [rest,hj,if_true,ye]
  have a:=hR i hi
  have b:=hR j (mem_erase.mp hj).2
  fun_prop
 ·simp only [rest,hj,if_false]
  exact measurable_const
def correction (I:Finset ι) (i:ι) (U V:ℝ) (k:ℕ) (ν:Measure (ι→ℝ)):=
 ∫ x in Set.Ioc U V,gaussianPDFReal 0 1 x*tail ν (I.erase i) k (ye I.card U x)
lemma vZ {I:Finset ι} {R:ι→Ω→ℝ}
  (T:ι→ℝ) (U:ℝ) (k:ℕ) (hd:3≤I.card)
  (hR:∀i∈I,Measurable (R i)) {i:ι} (hi:i∈I)
  (hn:μ.map (R i)=gaussianReal 0 1)
  (hind:IndepFun (R i) (rest I R i) μ):
  μ.real (yH I R T U k i)=
   correction I i U (T i) k (μ.map (rest I R i)):=by
 have hm:=xo hR hi
 have:IsProbabilityMeasure (μ.map (rest I R i)):=
  Measure.isProbabilityMeasure_map hm.aemeasurable
 have law:=hind.map_prod_eq_prod_map_map (hR i hi).aemeasurable hm.aemeasurable
 rw [hn] at law
 rw [kX R i U T k hd,Measure.real,
←Measure.map_apply ((hR i hi).prodMk hm) (zr I i U (T i) k),law]
 exact Q7 I i U (T i) k _
def yV (μ:Measure Ω) (I:Finset ι) (R:ι→Ω→ℝ)
  (i:ι) (U V:ℝ) (k:ℕ):=
 1 - (gaussianReal 0 1).real (Set.Iic U) - loss μ I R U k -
  correction I i U V k (μ.map (rest I R i))
lemma ru {I:Finset ι} {R:ι→Ω→ℝ}
  {T:ι→ℝ} {U:ℝ} (k:ℕ) (hd:3≤I.card)
  (low:∀i∈I,U≤T i) (hR:∀i∈I,Measurable (R i))
  (hn:∀i∈I,μ.map (R i)=gaussianReal 0 1)
  (hind:∀i∈I,IndepFun (R i) (rest I R i) μ):
  (∫ ω,bracket I R T k ω ∂μ)≤∑ i∈I,yV μ I R i U (T i) k:=by
 have hc:∀i∈I,μ.real {ω | R i ω≤U}=(gaussianReal 0 1).real (Set.Iic U):=by
  intro i hi
  rw [←hn i hi,Measure.real,Measure.real,Measure.map_apply (hR i hi) measurableSet_Iic]
  rfl
 refine (rx k (by omega) low hR hc).trans_eq ?_
 apply sum_congr rfl
 intro i hi
 unfold yV
 rw [vZ T U k hd hR hi (hn i hi) (hind i hi)]
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
abbrev phi:=gaussianPDFReal 0 1
def yg (x:ℝ):=(gaussianReal 0 1).real (Iic x)
lemma mass {a b:ℝ} (h:a≤b):
  yg b - yg a=∫ x in Ioc a b,phi x:=by
 have eq (t:ℝ):yg t=∫ x in Iic t,phi x:=by
  rw [yg,Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,
   ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
 rw [eq,eq,sub_eq_iff_eq_add,add_comm,←setIntegral_union (Set.Iic_disjoint_Ioc (le_refl a))
  measurableSet_Ioc (integrable_gaussianPDFReal ..).integrableOn
   (integrable_gaussianPDFReal ..).integrableOn,Set.Iic_union_Ioc_eq_Iic h]
def xF (Q:ℝ→ℝ) (d U x:ℝ):=phi x*Q (ye d U x)
structure xi (Q:ℝ→ℝ):Prop where
 mono:Monotone Q
 nonneg:∀x,0≤Q x
 le_one:∀x,Q x≤1
omit [DecidableEq ι] in
lemma Xv (ν:Measure (ι→ℝ)) [IsProbabilityMeasure ν] (J:Finset ι) (k:ℕ):
  xi (tail ν J k):=by
 refine ⟨?_,fun _=> measureReal_nonneg,fun _=> measureReal_le_one⟩
 intro a b h
 refine measureReal_mono ?_
 intro w hw
 exact le_trans hw (xI (I:=J) (fun i y=>y i)
  (T:=fun _=>a) (T':=fun _=>b) (fun _ _=>h) w)
variable {Q:ℝ→ℝ} {d U:ℝ}
lemma xi.integrable (h:xi Q) (d U:ℝ):Integrable (xF Q d U):=by
 have m:Measurable (ye d U):=by unfold ye;fun_prop
 refine (integrable_gaussianPDFReal 0 1).mono' ((measurable_gaussianPDFReal ..).mul
  (h.mono.measurable.comp m)).aestronglyMeasurable (ae_of_all _ ?_)
 intro x
 simp only [xF,phi,Real.norm_eq_abs,abs_of_nonneg
  (mul_nonneg (gaussianPDFReal_nonneg ..) (h.nonneg _))]
 exact mul_le_of_le_one_right (gaussianPDFReal_nonneg ..) (h.le_one _)
lemma xi.lower (h:xi Q) (d U:ℝ) {a b:ℝ} (hab:a≤b):
  Q (ye d U a)*(yg b - yg a)≤
   ∫ x in a..b,xF Q d U x:=by
 rw [mass hab,←integral_const_mul,intervalIntegral.integral_of_le hab]
 apply setIntegral_mono_on ((integrable_gaussianPDFReal ..).const_mul _).integrableOn
  (h.integrable d U).integrableOn measurableSet_Ioc
 intro x hx
 rw [mul_comm]
 apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
 apply h.mono
 unfold ye
 exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1.le) (by positivity)
lemma kW (h:xi Q) (d U T:ℝ) (n:ℕ) (x y:ℕ→ℝ)
  (start:x 0=U) (stop:x n≤T)
  (inc:∀i<n,x i≤x (i+1))
  (low:∀i<n,y i≤Q (ye d U (x i))*
   (yg (x (i+1)) - yg (x i))):
  ∑ i∈range n,y i≤∫ z in Ioc U T,xF Q d U z:=by
 have aux:∀j,j≤n→U≤x j∧
   ∑ i∈range j,y i≤∫ z in U..x j,xF Q d U z:=by
  intro j
  induction j with
  | zero=> simp [start]
  | succ i ih=>
   intro hi
   obtain ⟨l,w⟩:=ih (by omega)
   have H:=h.integrable d U
   refine ⟨l.trans (inc i hi),?_⟩
   rw [sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals
    (H.intervalIntegrable (a:=U) (b:=x i)) H.intervalIntegrable]
   exact add_le_add w ((low i hi).trans (h.lower d U (inc i hi)))
 obtain ⟨l,w⟩:=aux n le_rfl
 rw [intervalIntegral.integral_of_le l] at w
 exact w.trans (setIntegral_mono_set (h.integrable d U).integrableOn
  (ae_of_all _ fun _=> mul_nonneg (gaussianPDFReal_nonneg ..) (h.nonneg _))
  (ae_of_all _ fun _ hz=>⟨hz.1,hz.2.trans stop⟩))
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
abbrev G:ℤ:=100000000
def val (a:ℤ):ℝ:=(a:ℝ)/100000000
def lower (a:ℤ):ℤ:=a.tdiv G - 1
def product (a b:ℤ):ℤ:=(a*b).tdiv G
def raised (a b:ℤ):ℤ:=(a*b+G-1).tdiv G
def sg (a:ℤ):ℤ:=if a<0 then -1 else 1
def yl (f:ℤ→ℤ) (F:ℝ→ℝ) (tol:ℤ):=
 ∀x,val (f x - tol)≤F (val x)∧F (val x)≤val (f x+tol)
lemma yY:Monotone val:=fun _ _ h=>by unfold val;gcongr
lemma xt {a:ℤ} (h:0≤a):0≤val a:=by unfold val;positivity
lemma wI (a b:ℤ):val (a+b)=val a+val b:=by simp [val,add_div]
lemma wJ (a b:ℤ):val (a-b)=val a - val b:=by simp [val,sub_div]
lemma zm (a:ℤ):val (lower a)≤(a:ℝ)/100000000^2:=by
 have h:=Int.tdiv_mul_le a (b:=G) (by decide)
 have le:lower a*G≤a:=by
  unfold lower
  norm_num [G] at h ⊢
  split at h<;>omega
 have e:((lower a:ℤ):ℝ)*100000000≤(a:ℝ):=by exact_mod_cast le
 unfold val
 linarith
lemma QE {a b:ℤ} (ha:0≤a) (hb:0≤b):
  val (product a b)≤val a*val b:=by
 have h:product a b*G≤a*b:=by
  rw [product,Int.tdiv_eq_ediv_of_nonneg (mul_nonneg ha hb)]
  exact Int.ediv_mul_le _ (by decide)
 have e:((product a b:ℤ):ℝ)*100000000≤(a:ℝ)*b:=by exact_mod_cast h
 unfold val
 linarith
lemma rV {a b:ℤ} (ha:0≤a) (hb:0≤b):
  val a*val b≤val (raised a b):=by
 have h:a*b≤raised a b*G:=by
  have p:=mul_nonneg ha hb
  rw [raised,Int.tdiv_eq_ediv_of_nonneg (by unfold G;omega)]
  have e:=Int.lt_ediv_add_one_mul_self (a*b+G-1) (b:=G) (by decide)
  unfold G at*
  omega
 have e:(a:ℝ)*b≤((raised a b:ℤ):ℝ)*100000000:=by exact_mod_cast h
 unfold val
 linarith
def loT (A B x z:ℤ):=lower ((A-2*sg x)*x - (B+2*sg z)*z)
lemma zA (A x:ℤ) (a:ℝ) (hl:val (A-2)≤a) (hh:a≤val (A+2)):
  val (A-2*sg x)*val x≤a*val x∧a*val x≤val (A+2*sg x)*val x:=by
 by_cases h:x<0
 ·have xn:val x≤0:=(yY h.le).trans_eq (by simp [val])
  simp only [sg,h,if_true,mul_neg_one,sub_neg_eq_add,←sub_eq_add_neg]
  exact ⟨mul_le_mul_of_nonpos_right hh xn,mul_le_mul_of_nonpos_right hl xn⟩
 ·simp only [sg,h,if_false,mul_one]
  exact ⟨mul_le_mul_of_nonneg_right hl (xt (le_of_not_gt h)),
   mul_le_mul_of_nonneg_right hh (xt (le_of_not_gt h))⟩
lemma r1 {A B x z:ℤ} {a b t:ℝ} (apos:0≤a)
  (al:val (A-2)≤a) (ah:a≤val (A+2))
  (bl:val (B-2)≤b) (bh:b≤val (B+2)) (hx:val x≤t):
  val (loT A B x z)≤a*t - b*val z:=by
 have p:=(zA A x a al ah).1.trans (mul_le_mul_of_nonneg_left hx apos)
 have q:=(zA B z b bl bh).2
 refine (zm _).trans (le_trans ?_ (sub_le_sub p q))
 simp only [val,Int.cast_sub,Int.cast_mul]
 push_cast
 exact le_of_eq (by ring)
def argument (d c u a:ℤ):ℤ:=
 let m:=(d-1)*u+a
 lower (m*(c-(if m<0 then -1 else 0)))
lemma kv (d c u a:ℤ)
  (hl:val c≤(Real.sqrt ((d:ℝ)*(d-2)))⁻¹)
  (hh:(Real.sqrt ((d:ℝ)*(d-2)))⁻¹≤val (c+1)):
  val (argument d c u a)≤ye d (val u) (val a):=by
 let m:=(d-1)*u+a
 have e:(d-1:ℝ)*val u+val a=val m:=by unfold m val;push_cast;ring
 rw [ye,e]
 have h:val (c-(if m<0 then -1 else 0))*val m≤
   (Real.sqrt ((d:ℝ)*(d-2)))⁻¹*val m:=by
  split
  ·next h=>
   rw [sub_neg_eq_add]
   exact mul_le_mul_of_nonpos_right hh ((yY h.le).trans_eq (by simp [val]))
  ·next h=>rw [sub_zero];exact mul_le_mul_of_nonneg_right hl (xt (le_of_not_gt h))
 refine (zm _).trans (le_trans ?_ h)
 simp only [val,Int.cast_mul]
 exact le_of_eq (by ring)
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
def point (m:ℕ) (u t:ℤ) (i:ℕ):=u+((i:ℤ)*(t-u)).tdiv m
lemma point_eq {m:ℕ} {u t:ℤ} (h:u≤t) (i:ℕ):
  point m u t i=u+(i:ℤ)*(t-u)/m:=by
 rw [point,Int.tdiv_eq_ediv_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))]
lemma point_start (m:ℕ) (u t:ℤ):point m u t 0=u:=by simp [point]
lemma point_stop {m:ℕ} (hm:0< m) {u t:ℤ} (h:u≤t):point m u t m=t:=by
 rw [point_eq h,Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]
 ring
lemma zG {m:ℕ} (hm:0< m) {u t:ℤ} (h:u≤t):Monotone (point m u t):=by
 intro i j ij
 rw [point_eq h,point_eq h]
 exact add_le_add le_rfl (Int.ediv_le_ediv (by exact_mod_cast hm)
  (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) (sub_nonneg.mpr h)))
def piece (F Q:ℤ→ℤ) (d c u a b:ℤ):=
 product (max 0 (Q (argument d c u a)-6)) (max 0 (F b-F a-4))
def corr (m:ℕ) (F Q:ℤ→ℤ) (d c u t:ℤ):=
 ∑ i∈range m,piece F Q d c u (point m u t i) (point m u t (i+1))
def entry (m:ℕ) (F Q L:ℤ→ℤ) (d c u t:ℤ):=
 G - F u+2 - L u+6 - corr m F Q d c u t
def xk (d c:ℤ):=
 val c≤(Real.sqrt ((d:ℝ)*(d-2)))⁻¹∧
 (Real.sqrt ((d:ℝ)*(d-2)))⁻¹≤val (c+1)
lemma r2 {F:ℤ→ℤ} (hF:yl F yg 2) {a b:ℤ} (h:a≤b):
  val (max 0 (F b-F a-4))≤yg (val b) - yg (val a):=by
 rw [←show (F b-2)-(F a+2)=F b-F a-4 by ring]
 rcases le_total 0 (F b-2-(F a+2)) with e|e
 ·rw [max_eq_right e,wJ]
  exact sub_le_sub (hF b).1 (hF a).2
 ·rw [max_eq_left e,show val 0=0 by simp [val]]
  exact sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr (yY h)))
variable {F Q L:ℤ→ℤ} {q:ℝ→ℝ} {d c u a b t:ℤ}
lemma QC (law:xi q) (hF:yl F yg 2)
  (hQ:yl Q q 6) (hc:xk d c) (h:a≤b):
  val (piece F Q d c u a b)≤
   q (ye d (val u) (val a))*(yg (val b) - yg (val a)):=by
 refine (QE (le_max_left _ _) (le_max_left _ _)).trans
  (mul_le_mul ?_ (r2 hF h) (xt (le_max_left _ _)) (law.nonneg _))
 have bnd:=(hQ (argument d c u a)).1.trans (law.mono (kv d c u a hc.1 hc.2))
 rcases le_total 0 (Q (argument d c u a)-6) with le|le
 ·rw [max_eq_right le];exact bnd
 ·rw [max_eq_left le,show val 0=0 by simp [val]]
  exact law.nonneg _
lemma kV {m:ℕ} (hm:0< m) (law:xi q) (hF:yl F yg 2)
  (hQ:yl Q q 6) (hc:xk d c) (ut:u≤t)
  {T:ℝ} (ht:val t≤T):
  val (corr m F Q d c u t)≤∫ z in Set.Ioc (val u) T,xF q d (val u) z:=by
 have e (n:ℕ) (f:ℕ→ℤ):val (∑ i∈range n,f i)=
   ∑ i∈range n,val (f i):=by simp [val,sum_div]
 rw [corr,e]
 apply kW law d (val u) T m (fun i=>val (point m u t i))
 ·rw [point_start]
 ·rw [point_stop hm ut];exact ht
 ·intro i _
  exact yY (zG hm ut (Nat.le_succ i))
 ·intro i _
  exact QC law hF hQ hc (zG hm ut (Nat.le_succ i))
lemma rp {m:ℕ} (hm:0< m) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
  (I:Finset ι) (R:ι→Ω→ℝ) (i:ι) (hi:i∈I) (k:ℕ) (hR:∀j∈I,Measurable (R j))
  (hF:yl F yg 2)
  (hQ:yl Q (tail (μ.map (rest I R i)) (I.erase i) k) 6)
  (hL:yl L (fun x=>loss μ I R x k) 6)
  (hc:xk I.card c) (ut:u≤t) {T:ℝ} (ht:val t≤T):
  yV μ I R i (val u) T k≤val (entry m F Q L I.card c u t):=by
 have:IsProbabilityMeasure (μ.map (rest I R i)):=
  Measure.isProbabilityMeasure_map (xo hR hi).aemeasurable
 have h:=kV hm (Xv _ _ _) hF hQ hc ut ht
 rw [Int.cast_natCast] at h
 change _≤correction I i (val u) T k (μ.map (rest I R i)) at h
 have hbase:val (G-F u+2-L u+6)=1 - val (F u-2) - val (L u-6):=by
  simp only [wI,wJ]
  norm_num [G,val]
  ring
 rw [entry,wJ,hbase]
 exact sub_le_sub (sub_le_sub (sub_le_sub le_rfl (hF u).1) (hL u).1) h
end D7Q
end
section
namespace DC
structure Row where
 m:ℕ
 v:ℕ
 h:ℕ
structure Wit where
 p:ℕ
 a:ℕ
 b:ℕ
 z:ℕ
def vy (w:Wit):Bool:=w.a≤20000*w.p
def Wit.quantile (w:Wit):ℚ:=(w.p:ℚ)/1000
def Wit.alpha (w:Wit):ℚ:=(w.a:ℚ)/10000000
def Wit.beta (w:Wit):ℚ:=(w.b:ℚ)/10000000
def Wit.gamma (w:Wit):ℚ:=(w.z:ℚ)/10000000
def wz:List ℕ:=
 (List.range 40).map (fun i=>200+2*i)++
 ((List.range 67).map (fun i=>280+6*i)++[674,680])
def vS:ℕ→List Row→Bool
 | old,[]=>old==15010
 | old,r::tail=>old==r.m && vS r.v tail
lemma Qo {w:Wit} (h:vy w=true):
  0≤w.quantile∧0≤w.alpha∧0≤w.beta∧0≤w.gamma∧w.alpha≤2*w.quantile:=by
 simp only [vy,decide_eq_true_eq] at h
 have h':(w.a:ℚ)≤20000*w.p:=by exact_mod_cast h
 unfold Wit.quantile Wit.alpha Wit.beta Wit.gamma
 refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
 linarith only [h']
def rows:List Row:=
 [ ⟨10560,10702,350⟩,
  ⟨10702,10827,350⟩,
  ⟨10827,10938,349⟩,
  ⟨10938,11038,349⟩,
  ⟨11038,11130,346⟩,
  ⟨11130,11215,333⟩,
  ⟨11215,11296,333⟩,
  ⟨11296,11374,332⟩,
  ⟨11374,11450,331⟩,
  ⟨11450,11524,331⟩,
  ⟨11524,11598,330⟩,
  ⟨11598,11672,329⟩,
  ⟨11672,11747,329⟩,
  ⟨11747,11824,328⟩,
  ⟨11824,11903,325⟩,
  ⟨11903,11983,320⟩,
  ⟨11983,12067,316⟩,
  ⟨12067,12147,297⟩,
  ⟨12147,12223,278⟩,
  ⟨12223,12297,259⟩,
  ⟨12297,12370,236⟩,
  ⟨12370,12434,227⟩,
  ⟨12434,12489,223⟩,
  ⟨12489,12537,217⟩,
  ⟨12537,12579,217⟩,
  ⟨12579,12617,217⟩,
  ⟨12617,12651,217⟩,
  ⟨12651,12682,217⟩,
  ⟨12682,12710,217⟩,
  ⟨12710,12735,217⟩,
  ⟨12735,12758,217⟩,
  ⟨12758,12779,217⟩,
  ⟨12779,12798,217⟩,
  ⟨12798,12816,217⟩,
  ⟨12816,12832,217⟩,
  ⟨12832,12847,217⟩,
  ⟨12847,12861,217⟩,
  ⟨12861,12874,217⟩,
  ⟨12874,12886,217⟩,
  ⟨12886,12898,217⟩,
  ⟨12898,12909,218⟩,
  ⟨12909,12919,218⟩,
  ⟨12919,12929,218⟩,
  ⟨12929,12938,218⟩,
  ⟨12938,12947,218⟩,
  ⟨12947,12955,218⟩,
  ⟨12955,12963,214⟩,
  ⟨12963,12970,214⟩,
  ⟨12970,12977,214⟩,
  ⟨12977,12984,214⟩,
  ⟨12984,12990,214⟩,
  ⟨12990,12996,213⟩,
  ⟨12996,13002,213⟩,
  ⟨13002,13008,213⟩,
  ⟨13008,13013,209⟩,
  ⟨13013,13018,209⟩,
  ⟨13018,13023,209⟩,
  ⟨13023,13028,209⟩,
  ⟨13028,13033,209⟩,
  ⟨13033,13038,209⟩,
  ⟨13038,13043,209⟩,
  ⟨13043,13047,209⟩,
  ⟨13047,13051,209⟩,
  ⟨13051,13055,205⟩,
  ⟨13055,13059,205⟩,
  ⟨13059,13063,205⟩,
  ⟨13063,13067,205⟩,
  ⟨13067,13071,205⟩,
  ⟨13071,13075,204⟩,
  ⟨13075,13079,204⟩,
  ⟨13079,13083,204⟩,
  ⟨13083,13087,204⟩,
  ⟨13087,13091,204⟩,
  ⟨13091,13095,204⟩,
  ⟨13095,13099,204⟩,
  ⟨13099,13103,200⟩,
  ⟨13103,13107,200⟩,
  ⟨13107,13111,200⟩,
  ⟨13111,13115,200⟩,
  ⟨13115,13119,200⟩,
  ⟨13119,13123,200⟩,
  ⟨13123,13127,200⟩,
  ⟨13127,13131,200⟩,
  ⟨13131,13135,199⟩,
  ⟨13135,13139,199⟩,
  ⟨13139,13143,199⟩,
  ⟨13143,13147,198⟩,
  ⟨13147,13151,198⟩,
  ⟨13151,13155,198⟩,
  ⟨13155,13159,198⟩,
  ⟨13159,13163,198⟩,
  ⟨13163,13167,198⟩,
  ⟨13167,13171,198⟩,
  ⟨13171,13175,198⟩,
  ⟨13175,13179,198⟩,
  ⟨13179,13183,198⟩,
  ⟨13183,13187,197⟩,
  ⟨13187,13191,194⟩,
  ⟨13191,13195,194⟩,
  ⟨13195,13199,194⟩,
  ⟨13199,13204,194⟩,
  ⟨13204,13209,193⟩,
  ⟨13209,13214,193⟩,
  ⟨13214,13219,193⟩,
  ⟨13219,13224,193⟩,
  ⟨13224,13229,193⟩,
  ⟨13229,13234,193⟩,
  ⟨13234,13240,189⟩,
  ⟨13240,13246,189⟩,
  ⟨13246,13252,189⟩,
  ⟨13252,13258,189⟩,
  ⟨13258,13265,188⟩,
  ⟨13265,13272,188⟩,
  ⟨13272,13279,188⟩,
  ⟨13279,13287,184⟩,
  ⟨13287,13295,184⟩,
  ⟨13295,13304,184⟩,
  ⟨13304,13313,184⟩,
  ⟨13313,13323,183⟩,
  ⟨13323,13333,179⟩,
  ⟨13333,13344,179⟩,
  ⟨13344,13356,179⟩,
  ⟨13356,13369,179⟩,
  ⟨13369,13383,175⟩,
  ⟨13383,13398,174⟩,
  ⟨13398,13414,174⟩,
  ⟨13414,13432,170⟩,
  ⟨13432,13452,169⟩,
  ⟨13452,13474,165⟩,
  ⟨13474,13499,165⟩,
  ⟨13499,13527,160⟩,
  ⟨13527,13559,160⟩,
  ⟨13559,13596,155⟩,
  ⟨13596,13639,150⟩,
  ⟨13639,13690,145⟩,
  ⟨13690,13752,140⟩,
  ⟨13752,13828,131⟩,
  ⟨13828,13924,122⟩,
  ⟨13924,14049,112⟩,
  ⟨14049,14219,93⟩,
  ⟨14219,14464,73⟩,
  ⟨14464,14853,28⟩,
  ⟨14853,15010,10⟩ ]
def grid:List Wit:=
 [ ⟨200,2605164,0,0⟩,
  ⟨202,2608122,8568,0⟩,
  ⟨204,2611036,17062,0⟩,
  ⟨206,2613899,25487,0⟩,
  ⟨208,2616704,33848,0⟩,
  ⟨210,2619446,42150,0⟩,
  ⟨212,2622119,50398,0⟩,
  ⟨214,2624719,58596,0⟩,
  ⟨216,2627243,66746,0⟩,
  ⟨218,2629686,74853,0⟩,
  ⟨220,2632045,82918,0⟩,
  ⟨222,2634318,90945,0⟩,
  ⟨224,2636503,98937,0⟩,
  ⟨226,2638597,106894,0⟩,
  ⟨228,2640598,114819,0⟩,
  ⟨230,2642506,122714,0⟩,
  ⟨232,2644319,130580,0⟩,
  ⟨234,2646035,138418,0⟩,
  ⟨236,2647655,146230,0⟩,
  ⟨238,2649177,154017,0⟩,
  ⟨240,2656219,157767,0⟩,
  ⟨242,2663215,161455,0⟩,
  ⟨244,2670102,165128,0⟩,
  ⟨246,2676878,168788,0⟩,
  ⟨248,2683544,172434,0⟩,
  ⟨250,2690098,176068,0⟩,
  ⟨252,2696542,179690,0⟩,
  ⟨254,2702875,183301,0⟩,
  ⟨256,2709097,186901,0⟩,
  ⟨258,2715208,190491,0⟩,
  ⟨260,2721208,194071,0⟩,
  ⟨262,2727098,197641,0⟩,
  ⟨264,2732878,201202,0⟩,
  ⟨266,2738549,204752,0⟩,
  ⟨268,2744111,208295,0⟩,
  ⟨270,2749564,211828,0⟩,
  ⟨272,2754910,215352,0⟩,
  ⟨274,2760147,218868,0⟩,
  ⟨276,2765278,222374,0⟩,
  ⟨278,2770304,225872,0⟩,
  ⟨280,2779166,226544,0⟩,
  ⟨286,2808524,226081,0⟩,
  ⟨292,2836978,225521,0⟩,
  ⟨298,2864532,224874,0⟩,
  ⟨304,2891187,224147,0⟩,
  ⟨310,2916948,223350,0⟩,
  ⟨316,2941827,222484,0⟩,
  ⟨322,2965816,221562,0⟩,
  ⟨328,2988918,220593,0⟩,
  ⟨334,3011135,219585,0⟩,
  ⟨340,3032469,218544,0⟩,
  ⟨346,3052927,217474,0⟩,
  ⟨352,3072798,217304,1128⟩,
  ⟨358,3092354,218965,4502⟩,
  ⟨364,3111098,220824,8125⟩,
  ⟨370,3129744,225227,14847⟩,
  ⟨376,3148192,231846,24262⟩,
  ⟨382,3166298,240155,35736⟩,
  ⟨388,3183725,249082,47948⟩,
  ⟨394,3202000,258146,61502⟩,
  ⟨400,3220211,267759,76154⟩,
  ⟨406,3237595,277775,91208⟩,
  ⟨412,3253740,287868,103267⟩,
  ⟨418,3268026,298305,107180⟩,
  ⟨424,3281397,308184,110785⟩,
  ⟨430,3293780,316218,113468⟩,
  ⟨436,3305053,320289,114221⟩,
  ⟨442,3315439,324316,114905⟩,
  ⟨448,3324938,328303,115521⟩,
  ⟨454,3333551,332252,116069⟩,
  ⟨460,3341276,336167,116549⟩,
  ⟨466,3348112,340051,116962⟩,
  ⟨472,3354060,343905,117307⟩,
  ⟨478,3359118,347732,117585⟩,
  ⟨484,3363286,351536,117796⟩,
  ⟨490,3358169,209020,48390⟩,
  ⟨496,3358252,172665,29397⟩,
  ⟨502,3359103,165240,24100⟩,
  ⟨508,3359065,157893,18782⟩,
  ⟨514,3362250,222210,47483⟩,
  ⟨520,3365086,295984,80626⟩,
  ⟨526,3367012,345561,104014⟩,
  ⟨532,3368026,374833,119203⟩,
  ⟨538,3368126,373208,121954⟩,
  ⟨544,3367308,371058,124414⟩,
  ⟨550,3365570,368376,126579⟩,
  ⟨556,3362910,360819,126711⟩,
  ⟨562,3359324,352520,126462⟩,
  ⟨568,3354811,344248,126139⟩,
  ⟨574,3349366,336008,125741⟩,
  ⟨580,3342987,327803,125270⟩,
  ⟨586,3335670,319638,124726⟩,
  ⟨592,3327413,311514,124110⟩,
  ⟨598,3318212,303438,123423⟩,
  ⟨604,3308065,295410,122666⟩,
  ⟨610,3296966,287436,121840⟩,
  ⟨616,3284913,279517,120944⟩,
  ⟨622,3271901,271660,119982⟩,
  ⟨628,3257929,263863,118953⟩,
  ⟨634,3242990,238438,110781⟩,
  ⟨640,3227081,211429,101883⟩,
  ⟨646,3210197,183201,92406⟩,
  ⟨652,3192334,153751,82348⟩,
  ⟨658,3173486,123076,71707⟩,
  ⟨664,3153652,103378,60483⟩,
  ⟨670,3132823,75465,34584⟩,
  ⟨676,3122435,30814,0⟩,
  ⟨674,3118382,45906,6301⟩,
  ⟨680,3148787,0,0⟩ ]
set_option maxRecDepth 4096 in
lemma wX:
  rows.length=143∧grid.length=109∧grid.map Wit.p=wz∧
  grid.all vy=true∧vS 10560 rows=true:=by decide+kernel
lemma rM (w:Wit) (hw:w∈grid):
  0≤w.quantile∧0≤w.alpha∧0≤w.beta∧0≤w.gamma∧w.alpha≤2*w.quantile:=
 Qo (List.all_eq_true.mp wX.2.2.2.1 w hw)
end DC
end
section
namespace DC
structure Kind where
 degree:ℕ
 level:ℕ
 flag:Bool
def kinds:List Kind:=
 [⟨2,0,false⟩,⟨2,1,false⟩,⟨3,0,false⟩,⟨3,1,false⟩,
  ⟨4,0,false⟩,⟨4,1,false⟩,⟨4,2,false⟩,⟨5,1,false⟩,⟨5,2,false⟩,
  ⟨6,2,false⟩,⟨6,3,false⟩,⟨7,3,false⟩,
  ⟨2,0,true⟩,⟨3,0,true⟩,⟨4,0,true⟩,⟨5,0,true⟩,⟨6,0,true⟩]
def withRepetition:List Kind→List (Kind×Kind)
 | []=>[]
 | i::tail=>((i::tail).map fun j=>(i,j))++withRepetition tail
def typePairs:=withRepetition kinds
def Kind.flagged (i:Kind):ℕ:=if i.flag then 1 else 0
def Kind.high (i:Kind):ℕ:=if 6≤ i.degree then 1 else 0
def Kind.low (i:Kind):ℕ:=if i.degree<6 then 1 else 0
def Kind.amplitude (i:Kind):ℕ:=
 if i.flag then 0 else
 match i.degree,i.level with
 | 2,0=>140
 | 3,0=>50
 | 4,0=>50
 | 4,1=>40
 | 5,1=>40
 | 6,2=>30
 | _,_=>0
def ramp (p:ℕ):=min 160 (min (2*(p-200)) (680-p))
def Kind.offset (i:Kind) (w:Wit):=i.amplitude*ramp w.p*625
def Kind.shift (i:Kind) (w:Wit):=if 2< i.degree then i.offset w else 0
def vi (w:Wit) (ij:Kind×Kind) (v:ℕ):Bool:=
 let i:=ij.1
 let j:=ij.2
 let d:=i.degree
 let e:=j.degree
 let u:=i.shift w
 let t:=j.shift w
 10*v*d*e+10*(2*i.level+1)*u*e+10*(2*j.level+1)*t*d+
  100*w.a*(d+e)+350*w.z*(i.high*e+j.high*d)+69*w.z*i.low*j.low*d*e<
 100*w.a*d*e+100*w.b*(i.flagged*e+j.flagged*d)+100*w.z*i.high*j.high*d*e+
  1000*d*e+10*d*e*(u+t)+69*w.z*i.low*j.low*(d+e)
def allPaired {α β:Type} (f:α→β→Bool):List α→List β→Bool
 | [],[]=>true
 | x::xs,y::ys=>f x y && allPaired f xs ys
 | _,_=>false
def zC (w:Wit) (vs:List ℕ):Bool:=
 allPaired (vi w) typePairs vs
def Kind.d (i:Kind):ℚ:=i.degree
def Kind.shiftTerm (i:Kind) (w:Wit):ℚ:=
 (2*(i.level:ℚ)+1-i.d)*((i.shift w:ℚ)/100000000)/i.d
def wx (w:Wit) (i j:Kind) (v:ℕ):ℚ:=
 (v:ℚ)/100000000+i.shiftTerm w+j.shiftTerm w
def yX (i j:Kind):ℚ:=1 - 1/i.d - 1/j.d
def xa (i j:Kind):ℚ:=(i.flagged:ℚ)/i.d+(j.flagged:ℚ)/j.d
def xb (i j:Kind):ℚ:=
 (i.high:ℚ)*j.high - (7/2)*((i.high:ℚ)/i.d+(j.high:ℚ)/j.d)
  - (69/100)*i.low*j.low*yX i j
def x6 (w:Wit) (ij:Kind×Kind) (v:ℕ):Prop:=
 let i:=ij.1
 let j:=ij.2
 wx w i j v<
  w.alpha*yX i j+w.beta*xa i j+w.gamma*xb i j+1/1000000
set_option maxHeartbeats 1000000 in
lemma rc (w:Wit) (i j:Kind) (v:ℕ)
  (hd:0< i.degree) (he:0<j.degree)
  (h:vi w (i,j) v=true):x6 w (i,j) v:=by
 have hd':0<(i.degree:ℚ):=by exact_mod_cast hd
 have he':0<(j.degree:ℚ):=by exact_mod_cast he
 simp only [vi,decide_eq_true_eq] at h
 have hw:=(Nat.cast_lt (α:=ℚ)).mpr h
 push_cast at hw
 dsimp only [x6,wx,Kind.shiftTerm,yX,xa,xb,
  Kind.d,Wit.alpha,Wit.beta,Wit.gamma]
 field_simp
 linarith only [hw]
lemma wD {α β:Type} {f:α→β→Bool} {P:α→β→Prop}
  {xs:List α} {ys:List β}
  (h:allPaired f xs ys=true)
  (hp:∀x∈xs,∀y,f x y=true→P x y):
  List.Forall₂ P xs ys:=by
 induction xs generalizing ys with
 | nil=>
  cases ys with
  | nil=>exact .nil
  | cons=> simp [allPaired] at h
 | cons x xs ih=>
  cases ys with
  | nil=> simp [allPaired] at h
  | cons y ys=>
   simp only [allPaired,Bool.and_eq_true] at h
   exact .cons (hp x (by simp) y h.1)
    (ih h.2 (fun a ha=>hp a (List.mem_cons_of_mem x ha)))
lemma rR:typePairs.all (fun pair=>
  decide (0<pair.1.degree) && decide (0<pair.2.degree))=true:=by decide+kernel
lemma ra (w:Wit) (vs:List ℕ) (h:zC w vs=true):
  List.Forall₂ (x6 w) typePairs vs:=by
 apply wD h
 rintro ⟨i,j⟩ hij v hv
 have hk:=List.all_eq_true.mp rR (i,j) hij
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
 exact rc w i j v hk.1 hk.2 hv
lemma wC {α β:Type} {P:α→β→Prop} {xs:List α} {ys:List β}
  {x:α} {y:β} (hs:List.Forall₂ P xs ys)
  (k:ℕ) (hx:xs[k]?=some x) (hy:ys[k]?=some y):P x y:=by
 induction hs generalizing k with
 | nil=> simp at hx
 | cons h _ ih=>
  cases k with
  | zero=>
   simp only [List.getElem?_cons_zero,Option.some.injEq] at hx hy
   exact hx ▸ hy ▸ h
  | succ k=>
   exact ih k (by simpa using hx) (by simpa using hy)
lemma r0 {ks:List Kind} {i j:Kind} (hi:i∈ks) (hj:j∈ks):
  (i,j)∈withRepetition ks∨(j,i)∈withRepetition ks:=by
 induction ks with
 | nil=> simp at hi
 | cons k ks ih=>
  simp only [withRepetition,List.mem_append]
  rcases List.mem_cons.mp hi with hik | hi
  ·subst i
   exact Or.inl (Or.inl (List.mem_map.mpr ⟨j,hj,rfl⟩))
  rcases List.mem_cons.mp hj with hjk | hj
  ·subst j
   exact Or.inr (Or.inl (List.mem_map.mpr ⟨i,List.mem_cons_of_mem _ hi,rfl⟩))
  exact (ih hi hj).imp Or.inr Or.inr
def maximalCharge (w:Wit) (ij:Kind×Kind):ℕ:=
 let i:=ij.1
 let j:=ij.2
 let d:=i.degree
 let e:=j.degree
 let u:=i.shift w
 let t:=j.shift w
 let left:=10*(2*i.level+1)*u*e+10*(2*j.level+1)*t*d+
  100*w.a*(d+e)+350*w.z*(i.high*e+j.high*d)+69*w.z*i.low*j.low*d*e
 let right:=100*w.a*d*e+100*w.b*(i.flagged*e+j.flagged*d)+100*w.z*i.high*j.high*d*e+
  1000*d*e+10*d*e*(u+t)+69*w.z*i.low*j.low*(d+e)
 (right-left-1)/(10*d*e)
def sampled:List (List ℕ):=grid.map fun w=>typePairs.map (maximalCharge w)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma kr:allPaired zC grid sampled=true:=by decide+kernel
lemma vK:
  List.Forall₂ (fun w vs=>List.Forall₂ (x6 w) typePairs vs) grid sampled:=
 wD kr (fun w _ vs h=>ra w vs h)
lemma rk (r c:ℕ) (w:Wit) (ij:Kind×Kind) (vs:List ℕ) (v:ℕ)
  (rw:grid[r]?=some w) (rv:sampled[r]?=some vs)
  (ci:typePairs[c]?=some ij) (cv:vs[c]?=some v):
  x6 w ij v:=
 by
  have hs:=wC vK r rw rv
  exact wC hs c ci cv
end DC
end
section
namespace DC
open Finset
def Cell (w:Wit) (ij:Kind×Kind) (v:ℕ):Prop:=
 ∃(r c:ℕ) (vs:List ℕ),grid[r]?=some w∧sampled[r]?=some vs∧
  typePairs[c]?=some ij∧vs[c]?=some v
lemma kJ {w:Wit} {ij:Kind×Kind} {v:ℕ}
  (h:Cell w ij v):
  wx w ij.1 ij.2 v≤
  w.alpha*yX ij.1 ij.2+w.beta*xa ij.1 ij.2+
  w.gamma*xb ij.1 ij.2+1/1000000:=by
 obtain ⟨r,c,vs,rw,rv,ci,cv⟩:=h
 have he:=rk r c w ij vs v rw rv ci cv
 exact le_of_lt he
variable {ι:Type*}
lemma zB {α β:Type} {P:α→β→Prop} {xs:List α} {ys:List β}
  (h:List.Forall₂ P xs ys) (x:α) (hx:x∈xs):
  ∃(n:ℕ) (y:β),xs[n]?=some x∧ys[n]?=some y∧P x y:=by
 induction h with
 | nil=> simp at hx
 | cons h _ ih=>
  rcases List.mem_cons.mp hx with hx | hx
  ·subst x
   exact ⟨0,_,rfl,rfl,h⟩
  ·obtain ⟨n,y,hn,hy,hxy⟩:=ih hx
   exact ⟨n+1,y,by simpa using hn,by simpa using hy,hxy⟩
lemma kK (w:Wit) (hw:w∈grid) (ij:Kind×Kind)
  (hij:ij∈typePairs):∃v,Cell w ij v:=by
 obtain ⟨r,vs,rw,rv,he⟩:=zB vK w hw
 obtain ⟨c,v,ci,cv,_⟩:=zB he ij hij
 exact ⟨v,r,c,vs,rw,rv,ci,cv⟩
end DC
end
section
namespace DC
open Finset
set_option maxRecDepth 4096 in
lemma Q8:
  grid.all (fun w=>decide (10000*w.p+w.a+w.b+w.z≤10000000))=true:=
 by decide+kernel
variable {ι:Type*}
end DC
end
section
namespace DegreeSevenDeletion
open Finset
inductive Rule where
 | unchanged
 | ordinary (k:ℤ)
 | special
def policy (d l:ℤ):Rule:=
 if 1≤l then .ordinary (l+1)
 else if l=-1∧5≤d then .ordinary (d-3)
 else if d=2∧l=0 then .special
 else .unchanged
section Graph
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
end Graph
def xH (d l:ℤ):ℚ:=
 if d=2∧l=0 then 140/1000
 else if (d=3∨d=4)∧l=0 then 50/1000
 else if (d=4∨d=5)∧l=1 then 40/1000
 else if d=6∧l=2 then 30/1000
 else 0
def yP (p:ℚ):=
 max 0 (min 1 (min ((p-20/100)/(8/100)) ((68/100-p)/(16/100))))
def yr (d l:ℤ) (p:ℚ):=p+xH d l*yP p
lemma wq (d l:ℤ):
  0≤xH d l∧xH d l≤14/100:=by
 unfold xH
 split_ifs<;>norm_num
lemma ki {a b c d z:ℚ} (h:a≤b+z) (k:c≤d+z):
  min a c≤ min b d+z:=by
 rcases le_total b d with bd | db
 ·rw [min_eq_left bd]
  exact (min_le_left _ _).trans h
 ·rw [min_eq_right db]
  exact (min_le_right _ _).trans k
lemma kh {p q z:ℚ} (hz:0≤z)
  (h1:(25/2)*(p-q)≤z) (h2:(25/4)*(q-p)≤z):
  yP p≤yP q+z:=by
 unfold yP
 apply max_le
 ·exact add_nonneg (le_max_left _ _) hz
 ·refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
  apply ki (by linarith only [hz]:(1:ℚ)≤1+z)
  apply ki<;>linarith
lemma v4 (d l:ℤ) {p q:ℚ} (hp:p≤q):
  (q-p)/8≤yr d l q - yr d l p∧
  yr d l q - yr d l p≤(11/4)*(q-p):=by
 obtain ⟨c0,c1⟩:=wq d l
 have z:0≤q-p:=sub_nonneg.mpr hp
 have a:yP p≤yP q+25/4*(q-p):=by
  apply kh<;>linarith
 have b:yP q≤yP p+25/2*(q-p):=by
  apply kh<;>linarith
 have h:=mul_le_mul_of_nonneg_right c1 z
 have ha:=mul_le_mul_of_nonneg_left a c0
 have hb:=mul_le_mul_of_nonneg_left b c0
 unfold yr
 constructor<;>linarith only [ha,hb,h]
lemma wY (d l:ℤ) {p:ℚ} (hp:0≤p) (hp':p≤1):
  0≤p∧p≤yr d l p∧yr d l p≤1:=by
 have one:yr d l 1=1:=by norm_num [yr,yP]
 have slope:=(v4 d l hp').1
 refine ⟨hp,?_,by linarith⟩
 exact le_add_of_nonneg_right (mul_nonneg (wq d l).1 (le_max_left _ _))
lemma k8 (d l:ℤ) {p q:ℚ} (h:p≤q):
  yr d l p≤yr d l q:=by linarith only [(v4 d l h).1,h]
section ActualGraph
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
end ActualGraph
end DegreeSevenDeletion
end
section
namespace DegreeSevenDeletion
open Finset DC
lemma kT (i:Kind) (hi:i∈kinds):
  xH i.degree (if i.flag then -1 else (i.level:ℤ))=
   (i.amplitude:ℚ)/1000:=by
 simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at hi
 rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
  norm_num [Kind.amplitude,xH]
lemma XF (w:Wit):
  yP w.quantile=(ramp w.p:ℚ)/160:=by
 unfold yP Wit.quantile ramp
 by_cases low:w.p<200
 ·have h:(w.p:ℚ)<200:=by exact_mod_cast low
  rw [Nat.sub_eq_zero_of_le low.le,mul_zero,min_eq_left (Nat.zero_le _),
   min_eq_right (Nat.zero_le _),Nat.cast_zero,zero_div]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
 by_cases high:680<w.p
 ·have h:(680:ℚ)<w.p:=by exact_mod_cast high
  rw [Nat.sub_eq_zero_of_le high.le,min_eq_right (Nat.zero_le _),
   min_eq_right (Nat.zero_le _),Nat.cast_zero,zero_div]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
 have b:200≤w.p:=Nat.le_of_not_lt low
 have e:w.p≤680:=Nat.le_of_not_lt high
 have h1:(200:ℚ)≤w.p:=by exact_mod_cast b
 have h2:(w.p:ℚ)≤680:=by exact_mod_cast e
 rw [max_eq_right (le_min (by norm_num) (le_min (by linarith) (by linarith)))]
 rw [Nat.cast_min,Nat.cast_min,Nat.cast_mul,Nat.cast_sub b,Nat.cast_sub e]
 push_cast
 rw [←min_div_div_right (by norm_num:(0:ℚ)≤160),
←min_div_div_right (by norm_num:(0:ℚ)≤160)]
 norm_num
 congr 2<;>ring
lemma XE (i:Kind) (hi:i∈kinds) (w:Wit):
  yr i.degree (if i.flag then -1 else (i.level:ℤ)) w.quantile - w.quantile=
   (i.offset w:ℚ)/100000000:=by
 unfold yr Kind.offset
 rw [kT i hi,XF]
 push_cast
 ring
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
end DegreeSevenDeletion
end
noncomputable section
open Real MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
namespace yn
def turn (a:ℝ) (p:ℝ×ℝ):ℝ:=cos a*p.1+sin a*p.2
abbrev normal:=gaussianReal 0 1
end yn
end
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace yn
variable {ι:Type} [Fintype ι]
abbrev law (ι:Type) [Fintype ι]:=Measure.pi (fun _:ι=>normal)
def yE (u:ι→ℝ) (x:ι→ℝ):ℝ:=∑ i,u i*x i
lemma zn (u:ι→ℝ):Measurable (yE u):=by
 unfold yE
 exact Finset.measurable_sum _ (fun _ _=> measurable_const.mul (measurable_pi_apply _))
open Complex in
lemma rF (u:ι→ℝ):
  (∫ x,exp ((yE u x:ℂ)*I) ∂law ι)=
   exp (-((∑ i,(u i)^2:ℝ):ℂ)/2):=by
 unfold yE law normal
 simp_rw [ofReal_sum,Finset.sum_mul,exp_sum,ofReal_mul,
  integral_fintype_prod_eq_prod (E:=fun _:ι=>ℝ)
   (f:=fun i x=>exp ((u i:ℂ)*(x:ℂ)*I)),
←charFun_apply_real,charFun_gaussianReal,←exp_sum]
 simp [ofReal_pow,Finset.sum_div,neg_div]
open Complex in
lemma rG (s t:ℝ):
  (∫ p,exp (((s*p.1+t*p.2:ℝ):ℂ)*I) ∂normal.prod normal)=
   exp (-((s^2+t^2:ℝ):ℂ)/2):=by
 simp only [ofReal_add,ofReal_mul,add_mul,exp_add]
 rw [integral_prod_mul (fun x:ℝ=>exp ((s:ℂ)*x*I)) (fun y:ℝ=>exp ((t:ℂ)*y*I)),
←charFun_apply_real,←charFun_apply_real]
 unfold normal
 rw [charFun_gaussianReal,charFun_gaussianReal,←exp_add]
 simp only [ofReal_zero,NNReal.coe_one,ofReal_one,ofReal_pow]
 congr 1
 ring
def two (u v:ι→ℝ) (x:ι→ℝ):ℝ×ℝ:=(yE u x,yE v x)
def wc (a:ℝ) (p:ℝ×ℝ):=(p.1,turn a p)
lemma zp (u v:ι→ℝ):Measurable (two u v):=
 (zn u).prodMk (zn v)
lemma zo (a:ℝ):Measurable (wc a):=by
 unfold wc turn
 fun_prop
lemma ze (L:StrongDual ℝ (ℝ×ℝ)) (x y:ℝ):
  L (x,y)=L (1,0)*x+L (0,1)*y:=by
 have h:(x,y)=x • ((1,0):ℝ×ℝ)+y • ((0,1):ℝ×ℝ):=by ext<;> simp
 rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
 ring
lemma Xj {u v:ι→ℝ} (hu:∑ i,(u i)^2=1) (hv:∑ i,(v i)^2=1)
  {a:ℝ} (h:∑ i,u i*v i=Real.cos a) (s t:ℝ):
  ∑ i,(s*u i+t*v i)^2=(s+t*Real.cos a)^2+(t*Real.sin a)^2:=by
 calc
  _=∑ i,(s^2*(u i)^2+(2*s*t)*(u i*v i)+t^2*(v i)^2):=by
   apply Finset.sum_congr rfl
   intro i _
   ring
  _=_:=by
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
←Finset.mul_sum,hu,hv,h]
   linarith only [congrArg (fun x:ℝ=>t^2*x) (Real.sin_sq_add_cos_sq a)]
lemma Qs {u v:ι→ℝ} (hu:∑ i,(u i)^2=1) (hv:∑ i,(v i)^2=1)
  {a:ℝ} (h:∑ i,u i*v i=Real.cos a):
  (law ι).map (two u v)=(normal.prod normal).map (wc a):=by
 apply Measure.ext_of_charFunDual
 funext L
 let s:=L (1,0)
 let t:=L (0,1)
 have e1:∀x,L (two u v x)=yE (fun i=> s*u i+t*v i) x:=by
  intro x
  unfold two yE
  rw [ze,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold s t
  ring
 have e2:∀p,L (wc a p)=(s+t*Real.cos a)*p.1+(t*Real.sin a)*p.2:=by
  intro p
  unfold wc turn
  rw [ze]
  unfold s t
  ring
 rw [charFunDual_apply,charFunDual_apply,
  integral_map (zp u v).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
  integral_map (zo a).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
 simp_rw [e1,e2]
 rw [rF,rG,Xj hu hv h]
end yn
end
section
namespace xT
open Finset
variable {ι α:Type*}
noncomputable def vJ (S:Finset α) (p q:α→ℝ):ℝ:=
 ∑ a∈S,Real.sqrt (p a)*Real.sqrt (q a)
section StarModel
variable [DecidableEq ι]
noncomputable def xj (I:Finset ι) (_:ι):ℝ:=1/(I.card:ℝ)
noncomputable def yF (I:Finset ι) (i:ι) (j:ℝ) (a:ι):ℝ:=
 if a=i then (j-1)/j else 1/(j*((I.card:ℝ)-1))
omit [DecidableEq ι] in
lemma kN (I:Finset ι) (h:2≤I.card):
  ∑ a∈I,xj I a=1:=by
 have hd:(0:ℝ)<I.card:=by exact_mod_cast (by omega:0<I.card)
 unfold xj
 rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hd.ne']
lemma zZ {I:Finset ι} {i:ι} (hi:i∈I)
  (f:ι→ℝ) (c:ℝ) (hc:∀a∈I,a≠i→f a=c):
  ∑ a∈I,f a=f i+((I.card:ℝ)-1)*c:=by
 have h:1≤I.card:=card_pos.mpr ⟨i,hi⟩
 have eq:∑ a∈I.erase i,f a=∑ _a∈I.erase i,c:=by
  apply sum_congr rfl
  exact fun a ha=>hc a (mem_erase.mp ha).2 (mem_erase.mp ha).1
 rw [←add_sum_erase I f hi,eq,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
  Nat.cast_sub h,Nat.cast_one]
lemma Xa {I:Finset ι} {i:ι} {j:ℝ} (hi:i∈I)
  (h:2≤I.card) (hj:1<j):
  ∑ a∈I,yF I i j a=1:=by
 have hd:1<(I.card:ℝ):=by exact_mod_cast (by omega:1<I.card)
 have hd':=sub_pos.mpr hd
 have hj':0<j:=by linarith
 rw [zZ hi _ (1/(j*((I.card:ℝ)-1))) (by intro a _ neq;simp [yF,neq])]
 simp only [yF,if_true]
 field_simp
 ring
lemma Xb {I:Finset ι} (i:ι) (j:ℝ) (a:ι)
  (h:2≤I.card) (hj:1<j):0≤yF I i j a:=by
 have hd:1<(I.card:ℝ):=by exact_mod_cast (by omega:1<I.card)
 have hd':=sub_pos.mpr hd
 have hj':0<j:=by linarith
 have hj1:=sub_pos.mpr hj
 unfold yF
 split<;>positivity
lemma Xc {I:Finset ι} {i:ι} {j:ℝ} (hi:i∈I)
  (h:2≤I.card) (hj:1<j):
  vJ I (xj I) (yF I i j)=
   (Real.sqrt ((I.card:ℝ)-1)+Real.sqrt (j-1))/Real.sqrt ((I.card:ℝ)*j):=by
 have hd:1<(I.card:ℝ):=by exact_mod_cast (by omega:1<I.card)
 have hd0:0<(I.card:ℝ):=by linarith
 have hj0:0<j:=by linarith
 have hd':=sub_pos.mpr hd
 have hj':=sub_pos.mpr hj
 unfold vJ
 rw [zZ hi _ (Real.sqrt (1/(I.card:ℝ))*Real.sqrt (1/(j*((I.card:ℝ)-1))))
  (by intro a _ neq;simp [yF,xj,neq])]
 simp only [xj,yF,if_true,Real.sqrt_div (by norm_num:(0:ℝ)≤1),
  Real.sqrt_div hj'.le,Real.sqrt_one,Real.sqrt_mul hd0.le,Real.sqrt_mul hj0.le]
 have h1:=Real.sqrt_pos.mpr hd'
 have h2:=Real.sqrt_pos.mpr hd0
 have h3:=Real.sqrt_pos.mpr hj0
 field_simp
 nlinarith only [Real.sq_sqrt hd'.le]
end StarModel
end xT
end
section
namespace D7Norm
open MeasureTheory Set Real
open scoped BigOperators
noncomputable def poly (n:ℕ) (u:ℝ):ℝ:=
 ∑ i∈Finset.range n,(-u)^i/(i.factorial:ℝ)
lemma poly_add (n:ℕ) (u:ℝ):
  poly (n+1) u=poly n u+(-u)^n/(n.factorial:ℝ):=by
 exact Finset.sum_range_succ _ n
lemma poly_continuous (n:ℕ):Continuous (poly n):=by
 unfold poly
 exact continuous_finsetSum _ (fun _ _=>by fun_prop)
lemma integrate_poly (n:ℕ) (u:ℝ):
  poly (n+1) u=1 - ∫ x in (0:ℝ)..u,poly n x:=by
 induction n with
 | zero=> simp [poly]
 | succ n ih=>
  have h:=(poly_continuous n).intervalIntegrable (μ:=volume) 0 u
  have g:IntervalIntegrable (fun x:ℝ=>(-1:ℝ)^n/(n.factorial:ℝ)*x^n)
    volume 0 u:=(by fun_prop:Continuous _).intervalIntegrable _ _
  have eq (x:ℝ):poly (n+1) x=
    poly n x+((-1:ℝ)^n/(n.factorial:ℝ))*x^n:=by
   rw [poly_add,neg_pow]
   ring
  rw [poly_add (n+1),ih]
  simp_rw [eq]
  rw [intervalIntegral.integral_add h g,intervalIntegral.integral_const_mul,
    integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  rw [neg_pow,pow_succ (-1:ℝ),div_mul_eq_div_div]
  ring
lemma alternating_bound (n:ℕ):
  ∀u:ℝ,0≤u→
   (n % 2=0→poly n u≤exp (-u))∧
   (n % 2=1→exp (-u)≤poly n u):=by
 induction n with
 | zero=>
  intro u _
  simp [poly,(exp_pos (-u)).le]
 | succ n ih=>
  intro u hu
  have hexp:exp (-u)=1 - ∫ x in (0:ℝ)..u,exp (-x):=by
   rw [intervalIntegral.integral_comp_neg exp,integral_exp,neg_zero,exp_zero]
   ring
  have h:=(poly_continuous n).intervalIntegrable (μ:=volume) 0 u
  have g:IntervalIntegrable (fun x:ℝ=>exp (-x)) volume 0 u:=
   (by fun_prop:Continuous (fun x:ℝ=>exp (-x))).intervalIntegrable _ _
  rw [integrate_poly n,hexp]
  constructor
  ·intro he
   apply sub_le_sub_left
   exact intervalIntegral.integral_mono_on hu g h (fun x hx=>(ih x hx.1).2 (by omega))
  ·intro ho
   apply sub_le_sub_left
   exact intervalIntegral.integral_mono_on hu h g (fun x hx=>(ih x hx.1).1 (by omega))
end D7Norm
end
section
namespace D7Norm
open MeasureTheory Set Real ProbabilityTheory
noncomputable def bell (x:ℝ):=exp (-(x^2/2))
lemma vL (x:ℝ):HasDerivAt bell (-x*bell x) x:=by
 have h:HasDerivAt (fun t:ℝ=>-(t^2/2)) (-x) x:=by
  have e:=(((hasDerivAt_id' x).pow 2).div_const 2).neg
  convert! e using 1
  norm_num
 unfold bell
 rw [mul_comm (-x)]
 exact h.exp
lemma xV:Continuous bell:=
 continuous_iff_continuousAt.mpr (fun x=>(vL x).continuousAt)
lemma vM (x:ℝ):0<bell x:=exp_pos _
lemma wR (x:ℝ):bell (-x)=bell x:=by
 simp [bell]
lemma pdf_bell (x:ℝ):
  gaussianPDFReal 0 1 x=(1/√(2*π))*bell x:=by
 unfold gaussianPDFReal bell
 simp only [NNReal.coe_one,mul_one,sub_zero,neg_div,one_div]
lemma Qn:
  ∫ x in Iic (0:ℝ),gaussianPDFReal 0 1 x=1/2:=by
 have mirror:=integral_comp_neg_Iic 0 (gaussianPDFReal 0 1)
 have same (x:ℝ):gaussianPDFReal 0 1 (-x)=gaussianPDFReal 0 1 x:=by
  rw [pdf_bell,pdf_bell,wR]
 simp only [neg_zero,same] at mirror
 have total:=integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) (integrable_gaussianPDFReal 0 1)
 rw [compl_Iic,integral_gaussianPDFReal_eq_one 0 one_ne_zero,←mirror] at total
 linarith only [total]
lemma xq (z:ℝ):
  cdf (gaussianReal 0 1) z=
  1/2+(1/√(2*π))*∫ x in (0:ℝ)..z,bell x:=by
 have h:0≤∫ x in Iic z,gaussianPDFReal 0 1 x:=
  integral_nonneg (gaussianPDFReal_nonneg 0 1)
 rw [cdf_eq_real,Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,
  ENNReal.toReal_ofReal h]
 have hv:=integrable_gaussianPDFReal 0 1
 have e:=intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=z)
  hv.integrableOn hv.integrableOn
 rw [Qn] at e
 rw [←intervalIntegral.integral_const_mul]
 simp_rw [←pdf_bell]
 linarith only [e]
lemma zO (y:ℝ):
  cdf (gaussianReal 0 1) (-y)=
  1/2 - (1/√(2*π))*∫ x in (0:ℝ)..y,bell x:=by
 have e:=intervalIntegral.integral_comp_neg (a:=0) (b:=y) bell
 simp only [wR,neg_zero] at e
 rw [xq,e,intervalIntegral.integral_symm (-y) 0]
 ring
end D7Norm
end
noncomputable section
open MeasureTheory Set ProbabilityTheory Real Filter D7Norm
open scoped ENNReal Topology
namespace yn
lemma v9 {p:ℚ} (hp:0<p) (hq:p<1):
  ∃z:ℝ,cdf normal z=(p:ℝ):=by
 have cont:Continuous (cdf normal):=by
  have repr:⇑(cdf normal)=fun z=>1/2+(1/√(2*π))*∫ x in (0:ℝ)..z,bell x:=
   funext xq
  rw [repr]
  exact continuous_const.add (continuous_const.mul
   (intervalIntegral.continuous_primitive (fun a b=>xV.intervalIntegrable a b) 0))
 obtain ⟨a,ha⟩:=((tendsto_cdf_atBot normal).eventually_lt_const (show (0:ℝ)<p by
  exact_mod_cast hp)).exists
 obtain ⟨b,hb⟩:=((tendsto_cdf_atTop normal).eventually_const_lt (show (p:ℝ)<1 by
  exact_mod_cast hq)).exists
 exact intermediate_value_univ a b cont (show (p:ℝ)∈Icc _ _ from ⟨ha.le,hb.le⟩)
def cut (p:ℚ):ℝ:=if h:0<p∧p<1 then (v9 h.1 h.2).choose else 0
lemma x5 {p:ℚ} (hp:0<p) (hq:p<1):cdf normal (cut p)=(p:ℝ):=by
 rw [cut,dif_pos ⟨hp,hq⟩]
 exact (v9 hp hq).choose_spec
def wo (p:ℚ) (x:ℝ):Prop:=0<p∧(1≤p∨x≤cut p)
lemma kS {p q:ℚ} (hpq:p≤q) {x:ℝ} (h:wo p x):wo q x:=by
 rcases hpq.eq_or_lt with rfl|lt
 ·exact h
 refine ⟨h.1.trans lt,?_⟩
 rcases le_or_gt 1 q with hq|hq
 ·exact Or.inl hq
 have sub:cut p≤cut q:=by
  by_contra! bad
  have e:=monotone_cdf normal bad.le
  rw [x5 (h.1.trans lt) hq,x5 h.1 (lt.trans hq)] at e
  exact (not_le_of_gt (show (p:ℝ)<q by exact_mod_cast lt)) e
 exact Or.inr ((h.2.resolve_left (not_le.mpr (lt.trans hq))).trans sub)
variable {V:Type} [Fintype V]
open xT Finset
variable [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
end yn
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
structure yf (μ:Measure Ω) (I:Finset ι) (R:ι→Ω→ℝ):Prop where
 measurable:∀i∈I,Measurable (R i)
 joint:HasGaussianLaw (fun ω i=>R i ω) μ
 marginal:∀i∈I,μ.map (R i)=gaussianReal 0 1
 corr:∀i∈I,∀j∈I,i≠j→covariance (R i) (R j) μ=-1/((I.card:ℝ)-1)
omit [IsProbabilityMeasure μ] [DecidableEq ι] [Fintype ι] in
lemma yf.diagonal (h:yf μ I R) {i:ι} (hi:i∈I):
  covariance (R i) (R i) μ=1:=by
 have hm:=(h.measurable i hi).aemeasurable (μ:=μ)
 rw [covariance_self hm,←Function.id_comp (R i),
←variance_map measurable_id.aemeasurable hm,h.marginal i hi,variance_id_gaussianReal]
 rfl
omit [IsProbabilityMeasure μ] in
lemma yf.joint_rest (h:yf μ I R) (i:ι):
  HasGaussianLaw (fun ω=>(fun _:Unit=>R i ω,rest I R i ω)) μ:=by
 let proj:ι→(ι→ℝ)→L[ℝ] ℝ:=fun j=>ContinuousLinearMap.proj j
 let first:(ι→ℝ)→L[ℝ] (Unit→ℝ):=ContinuousLinearMap.pi (fun _=>proj i)
 let second:(ι→ℝ)→L[ℝ] (ι→ℝ):=ContinuousLinearMap.pi (fun j=>
  if j∈I.erase i then
   (Real.sqrt ((I.card:ℝ)*(I.card-2)))⁻¹ • (((I.card:ℝ)-1) • proj j+proj i) else 0)
 have eq:(first.prod second) ∘ (fun ω i=>R i ω)=
   (fun ω=>(fun _:Unit=>R i ω,rest I R i ω)):=by
  funext ω
  apply Prod.ext
  ·rfl
  ·funext j
   by_cases hj:j∈I.erase i<;>
    simp only [Function.comp_apply,ContinuousLinearMap.prod_apply,second,ContinuousLinearMap.pi_apply,rest,hj,if_true,if_false]<;>rfl
 rw [←eq]
 exact h.joint.map _
omit [Fintype ι] in
lemma yf.uncorrelated (h:yf μ I R) (hd:3≤I.card)
  {i:ι} (hi:i∈I) (j:ι):
  covariance (R i) (fun ω=>rest I R i ω j) μ=0:=by
 by_cases hj:j∈I.erase i
 ·have ln:=(h.joint.eval i).memLp_two
  have rn:=(h.joint.eval j).memLp_two.const_mul ((I.card:ℝ)-1)
  have pos:(I.card:ℝ)-1≠0:=by
   have:(3:ℝ)≤I.card:=by exact_mod_cast hd
   linarith
  simp only [rest,hj,if_true,ye]
  rw [covariance_const_mul_right]
  erw [covariance_add_right ln rn ln,covariance_const_mul_right,
   h.diagonal hi,h.corr i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm,
   mul_div_cancel₀ _ pos,neg_add_cancel,mul_zero]
 ·simp only [rest,hj,if_false]
  exact covariance_const_right 0
lemma yf.independent (h:yf μ I R) (hd:3≤I.card)
  {i:ι} (hi:i∈I):
  IndepFun (R i) (rest I R i) μ:=by
 have a:=HasGaussianLaw.indepFun_of_covariance_eval
  (X:=fun _:Unit=>R i) (Y:=fun j ω=>rest I R i ω j)
  (h.joint_rest i) (fun _ j=>h.uncorrelated hd hi j)
 exact a.comp (measurable_pi_apply ()) measurable_id
lemma yf.star_bound (h:yf μ I R)
  {T:ι→ℝ} {U:ℝ} (k:ℕ) (hd:3≤I.card) (low:∀i∈I,U≤T i):
  (∫ ω,bracket I R T k ω ∂μ)≤∑ i∈I,yV μ I R i U (T i) k:=
 ru k hd low h.measurable h.marginal (fun _ hi=>h.independent hd hi)
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
omit [DecidableEq ι] [Fintype ι] [IsProbabilityMeasure μ] in
lemma yf.centered (h:yf μ I R) {i:ι} (hi:i∈I):
  (∫ ω,R i ω ∂μ)=0:=by
 have eq:=integral_map (μ:=μ) (h.measurable i hi).aemeasurable
  (f:=fun x:ℝ=>x) measurable_id.aestronglyMeasurable
 rw [h.marginal i hi,integral_id_gaussianReal] at eq
 exact eq.symm
omit [Fintype ι] [IsProbabilityMeasure μ] in
lemma yf.centered_rest (h:yf μ I R) {i j:ι}
  (hi:i∈I) (hj:j∈I.erase i):
  (∫ ω,rest I R i ω j ∂μ)=0:=by
 simp only [rest,hj,if_true,ye]
 rw [integral_const_mul,integral_add ((h.joint.eval j).integrable.const_mul _)
  (h.joint.eval i).integrable,integral_const_mul,h.centered hi,h.centered (mem_erase.mp hj).2]
 ring
lemma yf.rest_covariance (h:yf μ I R) (hd:3≤I.card)
  {i j l:ι} (hi:i∈I) (hj:j∈I.erase i) (hl:l∈I.erase i):
  covariance (fun ω=>rest I R i ω j) (fun ω=>rest I R i ω l) μ=
  (((I.card:ℝ)-1)^2*covariance (R j) (R l) μ - 1)/((I.card:ℝ)*(I.card-2)):=by
 let d:=(I.card:ℝ)
 let b:=(Real.sqrt (d*(d-2)))⁻¹
 let Y:=fun l ω=>rest I R i ω l
 have g:HasGaussianLaw (fun ω j=>Y j ω) μ:=(h.joint_rest i).snd
 have ident (u:ι) (hu:u∈I.erase i):
   Y u=(fun ω=>b*(((fun x=>(d-1)*R u x)+R i) ω)):=by
  funext ω
  simp only [Y,rest,hu,if_true,ye]
  rfl
 have one_side:covariance (R j) (Y l) μ=
   b*((d-1)*covariance (R j) (R l) μ+-1/(d-1)):=by
  rw [ident l hl,covariance_const_mul_right,covariance_add_right (h.joint.eval j).memLp_two
   ((h.joint.eval l).memLp_two.const_mul (d-1)) (h.joint.eval i).memLp_two,
   covariance_const_mul_right,h.corr j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1]
 have un:covariance (R i) (Y l) μ=0:=h.uncorrelated hd hi l
 change covariance (Y j) (Y l) μ=((d-1)^2*covariance (R j) (R l) μ - 1)/(d*(d-2))
 rw [ident j hj,covariance_const_mul_left,covariance_add_left
  ((h.joint.eval j).memLp_two.const_mul (d-1)) (h.joint.eval i).memLp_two
  (g.eval l).memLp_two,covariance_const_mul_left,un,one_side]
 have hd':3≤d:=by unfold d;exact_mod_cast hd
 have hpos:0<d-1:=by linarith
 have hsq:b^2=(d*(d-2))⁻¹:=by
  unfold b
  rw [inv_pow,Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
 calc
  _=b^2*((d-1)^2*covariance (R j) (R l) μ+(d-1)*(-1/(d-1))):=by ring
  _=_:=by rw [hsq,mul_div_cancel₀ _ hpos.ne',div_eq_inv_mul];ring
lemma yf.next (h:yf μ I R) (hd:3≤I.card)
  {i:ι} (hi:i∈I):
  yf μ (I.erase i) (fun j ω=>rest I R i ω j):=by
 have d0:(3:ℝ)≤I.card:=by exact_mod_cast hd
 have p:0<(I.card:ℝ):=by linarith
 have p1:0<(I.card:ℝ)-1:=by linarith
 have p2:0<(I.card:ℝ)-2:=by linarith
 have g:HasGaussianLaw (fun ω j=>rest I R i ω j) μ:=(h.joint_rest i).snd
 refine ⟨fun j _=>(xo h.measurable hi).eval,g,?_,?_⟩
 ·intro j hj
  have a:HasGaussianLaw (fun ω=>rest I R i ω j) μ:=
   HasGaussianLaw.eval (X:=fun j ω=>rest I R i ω j) g j
  have v:=h.rest_covariance hd hi hj hj
  rw [covariance_self a.aemeasurable,h.diagonal (mem_erase.mp hj).2] at v
  rw [a.map_eq_gaussianReal,h.centered_rest hi hj,v]
  have eq:(((I.card:ℝ)-1)^2*1 - 1)/(I.card*(I.card-2))=1:=by
   field_simp
   ring
  rw [eq,Real.toNNReal_one]
 ·intro j hj l hl ne
  rw [h.rest_covariance hd hi hj hl,h.corr j (mem_erase.mp hj).2 l (mem_erase.mp hl).2 ne,
   card_erase_of_mem hi,Nat.cast_sub (by omega:1≤I.card),Nat.cast_one,
   show (I.card:ℝ)-1-1=(I.card:ℝ)-2 from by ring]
  field_simp
  ring
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι]
abbrev yd (ι:Type*) [Fintype ι]:=Measure.pi (fun _:ι=>gaussianReal 0 1)
abbrev yb (ι:Type*) [Fintype ι]:=(Fintype.card ι:ℝ)
abbrev coord (i:ι) (x:ι→ℝ):=x i
def center (x:ι→ℝ):=(Real.sqrt (yb ι))⁻¹*(∑ i,x i)
def yc (i:ι) (x:ι→ℝ):=
 (Real.sqrt (yb ι - 1))⁻¹*(Real.sqrt (yb ι)*x i - center x)
omit [DecidableEq ι] in
lemma wW (i:ι):(yd ι).map (coord i)=gaussianReal 0 1:=
 (measurePreserving_eval (fun _:ι=>gaussianReal 0 1) i).map_eq
omit [DecidableEq ι] in
lemma yG (i:ι):HasGaussianLaw (coord i) (yd ι):=by
 constructor
 rw [wW]
 infer_instance
omit [DecidableEq ι] in
lemma vW:iIndepFun (coord (ι:=ι)) (yd ι):=
 iIndepFun_pi (μ:=fun _:ι=>gaussianReal 0 1) (X:=fun _=> id)
  (fun _=> measurable_id.aemeasurable)
omit [DecidableEq ι] in
lemma vX (i:ι):(∫ x,coord i x ∂yd ι)=0:=by
 have eq:=integral_map (yG i).aemeasurable
  (f:=fun x:ℝ=>x) measurable_id.aestronglyMeasurable
 rw [wW,integral_id_gaussianReal] at eq
 exact eq.symm
lemma wV (i j:ι):
  covariance (coord i) (coord j) (yd ι)=if i=j then 1 else 0:=by
 split_ifs with h
 ·subst j
  have hm:=(yG i).aemeasurable
  rw [covariance_self hm,←Function.id_comp (coord i),
←variance_map measurable_id.aemeasurable hm,wW,variance_id_gaussianReal]
  rfl
 ·exact (vW.indepFun h).covariance_eq_zero
   (yG i).memLp_two (yG j).memLp_two
omit [DecidableEq ι] in
lemma wA:
  HasGaussianLaw (fun x:ι→ℝ=>(fun _:Unit=>center x,fun i=>yc i x))
   (yd ι):=by
 let proj:ι→(ι→ℝ)→L[ℝ] ℝ:=fun j=>ContinuousLinearMap.proj j
 let c:=(Real.sqrt (yb ι))⁻¹ • ∑ i,proj i
 let a:(ι→ℝ)→L[ℝ] (Unit→ℝ):=ContinuousLinearMap.pi (fun _=>c)
 let b:(ι→ℝ)→L[ℝ] (ι→ℝ):=ContinuousLinearMap.pi (fun j=>
  (Real.sqrt (yb ι-1))⁻¹ • (Real.sqrt (yb ι) • proj j - c))
 have law:HasGaussianLaw (fun x:ι→ℝ=>fun i=>coord i x) (yd ι):=
  vW.hasGaussianLaw yG
 have he:(a.prod b) ∘ (fun x:ι→ℝ=>fun i=>coord i x)=
   (fun x:ι→ℝ=>(fun _:Unit=>center x,fun i=>yc i x)):=by
  funext x
  apply Prod.ext<;>funext j<;>
   simp only [a,b,c,proj,Function.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.pi_apply,smul_apply,
    _root_.sum_apply,sub_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,coord,yc,center]
 rw [←he]
 exact law.map _
set_option maxHeartbeats 600000 in
omit [DecidableEq ι] in
lemma xY:HasGaussianLaw center (yd ι):=
 HasGaussianLaw.eval (X:=fun _:Unit=>center) (wA (ι:=ι)).fst ()
set_option maxHeartbeats 600000 in
omit [DecidableEq ι] in
lemma zx (i:ι):HasGaussianLaw (yc i) (yd ι):=
 HasGaussianLaw.eval (X:=yc (ι:=ι)) (wA (ι:=ι)).snd i
omit [DecidableEq ι] in
lemma vQ:(∫ x,center x ∂yd ι)=0:=by
 unfold center
 rw [integral_const_mul,integral_finsetSum _ (f:=coord)
  (fun i _=>(yG i).integrable)]
 simp only [vX,sum_const_zero,mul_zero]
lemma wT (i:ι):
  covariance center (coord i) (yd ι)=(Real.sqrt (yb ι))⁻¹:=by
 unfold center
 rw [covariance_const_mul_left]
 erw [covariance_fun_sum_left (fun j=>(yG j).memLp_two)
  (yG i).memLp_two]
 simp only [wV,sum_ite_eq',mem_univ,if_true,mul_one]
lemma vP (hd:2≤yb ι):
  covariance center center (yd ι)=1:=by
 have eq:center (ι:=ι)=fun x=>(Real.sqrt (yb ι))⁻¹*∑ i,coord i x:=rfl
 nth_rw 2 [eq]
 rw [covariance_const_mul_right,covariance_fun_sum_right
  (fun j=>(yG j).memLp_two) xY.memLp_two]
 simp only [wT,sum_const,card_univ,nsmul_eq_mul]
 change (Real.sqrt (yb ι))⁻¹*(yb ι*(Real.sqrt (yb ι))⁻¹)=1
 have p:0<yb ι:=by linarith
 field_simp
 exact (Real.sq_sqrt p.le).symm
lemma kO (hd:2≤yb ι):(yd ι).map center=gaussianReal 0 1:=by
 have g:=xY (ι:=ι)
 have a:=vP hd
 rw [covariance_self g.aemeasurable] at a
 rw [g.map_eq_gaussianReal,vQ,a,Real.toNNReal_one]
omit [DecidableEq ι] in
lemma Qc (i:ι):(∫ x,yc i x ∂yd ι)=0:=by
 unfold yc
 erw [integral_const_mul,integral_sub ((yG i).integrable.const_mul _)
  (xY (ι:=ι)).integrable,integral_const_mul,vX,vQ]
 ring
lemma vR (hd:2≤yb ι) (i:ι):
  covariance center (yc i) (yd ι)=0:=by
 have p:0<yb ι:=by linarith
 have h:=(xY (ι:=ι)).memLp_two
 unfold yc
 erw [covariance_const_mul_right,covariance_sub_right h
  ((yG i).memLp_two.const_mul _) h,covariance_const_mul_right,
  wT,vP hd,mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr p),
  sub_self,mul_zero]
lemma kM (hd:2≤yb ι):
  IndepFun center (fun x i=>yc i x) (yd ι):=by
 have a:=HasGaussianLaw.indepFun_of_covariance_eval
  (X:=fun _:Unit=>center) (Y:=yc (ι:=ι))
  (wA (ι:=ι)) (fun _ i=>vR hd i)
 exact a.comp (measurable_pi_apply ()) measurable_id
lemma zv (hd:2≤yb ι) (i j:ι):
  covariance (yc i) (yc j) (yd ι)=
   (yb ι*covariance (coord i) (coord j) (yd ι)-1)/(yb ι-1):=by
 let d:=yb ι
 let a:=Real.sqrt d
 let b:=(Real.sqrt (d-1))⁻¹
 have p:0<d:=by unfold d;linarith
 have p':0<d-1:=by unfold d;linarith
 have a0:a≠0:=Real.sqrt_ne_zero'.mpr p
 have a2:a^2=d:=Real.sq_sqrt p.le
 have b2:b^2=(d-1)⁻¹:=by unfold b;rw [inv_pow,Real.sq_sqrt p'.le]
 have h:=(xY (ι:=ι)).memLp_two
 have ident (u:ι):
   yc u=fun x=>b*(((fun y=>a*coord u y) - center (ι:=ι)) x):=rfl
 have u:covariance (coord i) (yc j) (yd ι)=
   b*(a*covariance (coord i) (coord j) (yd ι) - a⁻¹):=by
  rw [ident j,covariance_const_mul_right,covariance_sub_right
   (yG i).memLp_two ((yG j).memLp_two.const_mul a) h,
   covariance_const_mul_right,covariance_comm (coord i) center,wT]
 rw [ident i,covariance_const_mul_left,covariance_sub_left
  ((yG i).memLp_two.const_mul a) h (zx j).memLp_two,
  covariance_const_mul_left,vR hd j,u]
 calc
  _=b^2*(a^2*covariance (coord i) (coord j) (yd ι)-a*a⁻¹):=by ring
  _=_:=by rw [a2,b2,mul_inv_cancel₀ a0,div_eq_inv_mul]
lemma xN (hd:2≤yb ι):
  yf (yd ι) univ yc:=by
 refine ⟨fun i _=>?_,(wA (ι:=ι)).snd,?_,?_⟩
 ·unfold yc center
  fun_prop
 ·intro i _
  have g:=zx i
  have a:=zv hd i i
  have p:yb ι - 1≠0:=by linarith
  rw [covariance_self g.aemeasurable,wV,if_pos rfl,mul_one,div_self p] at a
  rw [g.map_eq_gaussianReal,Qc,a,Real.toNNReal_one]
 ·intro i _ j _ ne
  rw [zv hd i j,wV,if_neg ne,mul_zero,zero_sub,card_univ]
lemma Qb {T:ι→ℝ} {U:ℝ} (k:ℕ) (hd:3≤Fintype.card ι)
  (low:∀i,U≤T i):
  (∫ x,bracket univ yc T k x ∂yd ι)≤
   ∑ i,yV (yd ι) univ yc i U (T i) k:=by
 have dim:2≤yb ι:=by
  unfold yb
  exact_mod_cast (show 2≤Fintype.card ι by omega)
 exact (xN dim).star_bound k (by simpa only [card_univ] using hd) (fun i _=>low i)
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι:Type*} [Fintype ι]
def corr (d j:ℝ):=(Real.sqrt (j-1)+Real.sqrt (d-1))/(Real.sqrt d*Real.sqrt j)
def slope (d j:ℝ):=(Real.sqrt (d-1)*Real.sqrt (j-1) - 1)/(Real.sqrt d*Real.sqrt j)
lemma vY (d j:ℝ) (hd:3≤d) (hj:2≤j):
  (corr d j)^2+(slope d j)^2=1:=by
 have h0:0<d:=by linarith
 have k0:0<j:=by linarith
 unfold corr slope
 rw [div_pow,div_pow,←add_div,mul_pow,Real.sq_sqrt h0.le,Real.sq_sqrt k0.le,
  div_eq_iff (mul_pos h0 k0).ne',one_mul]
 calc
  _=((Real.sqrt (d-1))^2+1)*((Real.sqrt (j-1))^2+1):=by ring
  _=_:=by rw [Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)];ring
lemma wf (d j:ℝ) (hd:3≤d) (hj:2≤j):0< slope d j:=by
 have h0:0<d:=by linarith
 have k0:0<j:=by linarith
 apply div_pos _ (by positivity)
 rw [←Real.sqrt_mul (by linarith)]
 have h:1<(d-1)*(j-1):=by nlinarith [mul_nonneg (show 0≤d-3 by linarith) (show 0≤j-2 by linarith)]
 exact sub_pos.mpr (by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h)
def yS (j:ℝ) (i:ι) (x:ι→ℝ):=
 (Real.sqrt (j-1)*x i+((∑ t,x t) - x i)/Real.sqrt (yb ι - 1))/Real.sqrt j
lemma Qe (i:ι) (x:ι→ℝ) {j:ℝ} (hd:3≤yb ι) (hj:2≤j):
  yS j i x=corr (yb ι) j*center x+slope (yb ι) j*yc i x:=by
 have h0:0<yb ι:=by linarith
 have h1:0<yb ι - 1:=by linarith
 have k0:0<j:=by linarith
 let a:=Real.sqrt (yb ι)
 let b:=Real.sqrt (yb ι - 1)
 let c:=Real.sqrt (j-1)
 let e:=Real.sqrt j
 have a0:0<a:=Real.sqrt_pos_of_pos h0
 have b0:0<b:=Real.sqrt_pos_of_pos h1
 have e0:0<e:=Real.sqrt_pos_of_pos k0
 have eq:b^2+1=a^2:=by
  unfold a b
  rw [Real.sq_sqrt h1.le,Real.sq_sqrt h0.le]
  ring
 let t:=∑ u,x u
 change (c*x i+(t-x i)/b)/e=(c+b)/(a*e)*(a⁻¹*t)+
   (b*c-1)/(a*e)*(b⁻¹*(a*x i-a⁻¹*t))
 field_simp
 nlinarith only [congrArg (fun u:ℝ=>u*t) eq]
def threshold (d j z q:ℝ):=(q - corr d j*z)/slope d j
lemma Qf (i:ι) (x:ι→ℝ) {j q:ℝ} (hd:3≤yb ι) (hj:2≤j):
  yS j i x≤q↔yc i x≤threshold (yb ι) j (center x) q:=by
 rw [Qe i x hd hj,threshold,le_div_iff₀ (wf _ _ hd hj),mul_comm (yc i x),
  le_sub_iff_add_le,add_comm]
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι:Type*} [Fintype ι]
lemma rP [DecidableEq ι] (hd:2≤yb ι)
  (g:ℝ×(ι→ℝ)→ℝ) (hm:Measurable g) {M:ℝ} (hb:∀x,|g x|≤M)
  (q:ℝ):
  (∫ x,(if center x≤q then g (center x,fun i=>yc i x) else 0) ∂yd ι)=
  ∫ z in Set.Iic q,gaussianPDFReal 0 1 z*
   (∫ x,g (z,fun i=>yc i x) ∂yd ι):=by
 let R:=fun (x:ι→ℝ) i=>yc i x
 let H:=fun x:ι→ℝ=>(center x,R x)
 let K:=Prod.map (id:ℝ→ℝ) R
 let P:=(gaussianReal 0 1).prod (yd ι)
 have mc:Measurable (center (ι:=ι)):=by unfold center;fun_prop
 have mr:Measurable R:=by unfold R yc;fun_prop
 have mh:Measurable H:=mc.prodMk mr
 have mk:Measurable K:=measurable_id.prodMap mr
 have laws:(yd ι).map H=P.map K:=by
  have law:=(kM hd).map_prod_eq_prod_map_map mc.aemeasurable mr.aemeasurable
  rw [kO hd] at law
  have a:=Measure.map_prod_map (gaussianReal 0 1) (yd ι) measurable_id mr
  rw [Measure.map_id] at a
  exact law.trans a
 let f:=fun y:ℝ×(ι→ℝ)=> if y.1≤q then g y else 0
 have mf:Measurable f:=Measurable.ite (measurableSet_le measurable_fst measurable_const)
  hm measurable_const
 have it:Integrable (fun y=>f (K y)) P:=by
  apply (integrable_const M).mono' (mf.comp mk).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs]
  simp only [Function.comp_apply,f]
  split
  ·exact hb _
  ·rw [abs_zero];exact (abs_nonneg _).trans (hb (K y))
 change (∫ x,f (H x) ∂yd ι)=_
 rw [←integral_map mh.aemeasurable mf.aestronglyMeasurable,laws,
  integral_map mk.aemeasurable mf.aestronglyMeasurable,integral_prod _ it,
  integral_gaussianReal_eq_integral_smul one_ne_zero,←integral_indicator measurableSet_Iic]
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro z
 by_cases h:z≤q
 ·rw [Set.indicator_of_mem (show z∈Set.Iic q from h)]
  simp only [f,K,Prod.map_apply,id_eq,h,if_true,smul_eq_mul,R]
 ·rw [Set.indicator_of_notMem (show z∉Set.Iic q from h)]
  simp only [f,K,Prod.map_apply,id_eq,h,if_false,integral_zero,smul_zero]
def xe (j a:ι→ℝ) (k:ℕ) (y:ℝ×(ι→ℝ)):=
 (yb ι) - max (k:ℝ) (count univ (fun i x=>x.2 i)
  (fun i=>threshold (yb ι) (j i) y.1 (a i)) y)
def xf (j a:ι→ℝ) (k:ℕ) (q:ℝ) (x:ι→ℝ):=
 if center x≤q then bracket univ (fun i=>yS (j i) i) a k x else 0
lemma Xh (j a:ι→ℝ) (k:ℕ):Measurable (xe j a k):=by
 have h:=xC (univ:Finset ι) (fun i (y:ℝ×(ι→ℝ))=>y.2 i)
  (fun i y=>threshold (yb ι) (j i) y.1 (a i))
  (by intros;fun_prop) (by intros;unfold threshold;fun_prop)
 exact measurable_const.sub (measurable_const.max h)
lemma Xg (j a:ι→ℝ) (k:ℕ) (y:ℝ×(ι→ℝ)):
  |xe j a k y|≤yb ι+(k:ℝ):=by
 let T:=fun i=>threshold (yb ι) (j i) y.1 (a i)
 have b:=xZ (univ:Finset ι) (fun i (y:ℝ×(ι→ℝ))=>y.2 i) T y
 rw [card_univ] at b
 unfold xe yb
 rw [abs_le]
 unfold T at b
 have kn:0≤(k:ℝ):=by positivity
 have dn:0≤(Fintype.card ι:ℝ):=by positivity
 cases le_total (k:ℝ) (count univ (fun i (y:ℝ×(ι→ℝ))=>y.2 i)
  (fun i=>threshold (Fintype.card ι) (j i) y.1 (a i)) y) with
 | inl e=>rw [max_eq_right e];constructor<;>linarith
 | inr e=>rw [max_eq_left e];constructor<;>linarith
def yD (j a:ι→ℝ) (k:ℕ) (z:ℝ):=
 ∫ x,xe j a k (z,fun i=>yc i x) ∂yd ι
lemma Xd [DecidableEq ι] (j a:ι→ℝ) (k:ℕ) (q:ℝ)
  (hd:3≤Fintype.card ι) (hj:∀i,2≤j i):
  (∫ x,xf j a k q x ∂yd ι)=
   ∫ z in Set.Iic q,gaussianPDFReal 0 1 z*yD j a k z:=by
 have dim:3≤yb ι:=by unfold yb;exact_mod_cast hd
 have eq (x:ι→ℝ):
   xf j a k q x=
    if center x≤q then xe j a k (center x,fun i=>yc i x) else 0:=by
  unfold xf bracket xe yb count
  rw [card_univ]
  simp only [Qf _ _ dim (hj _),yb]
 simp_rw [eq]
 exact rP (by linarith:2≤yb ι) _ (Xh j a k)
  (Xg j a k) q
lemma Q1 [DecidableEq ι] (j a:ι→ℝ) (k:ℕ) (z U:ℝ)
  (hd:3≤Fintype.card ι) (low:∀i,U≤threshold (yb ι) (j i) z (a i)):
  yD j a k z≤
   ∑ i,yV (yd ι) univ yc i U (threshold (yb ι) (j i) z (a i)) k:=by
 have d:=Qb (T:=fun i=>threshold (yb ι) (j i) z (a i)) k hd low
 unfold bracket at d
 rw [card_univ] at d
 exact d
end ya
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory DegreeSevenDeletion
open yn xT ya
namespace DM
def ruleK:Rule→ℕ
 | .ordinary k=>k.toNat
 | _=>0
open scoped Classical in
lemma r3 (d l:ℤ) {p:ℚ} (lo:1/5≤p) (hi:p≤68/100):
  0<yr d l p∧yr d l p<1:=by
 have hn:=(wY d l (by linarith only [lo]:0≤p)
  (by linarith only [hi])).2.1
 have cap:yP p≤1:=max_le zero_le_one (min_le_left _ _)
 have h:=(mul_le_of_le_one_right (wq d l).1 cap).trans (wq d l).2
 refine ⟨by linarith only [lo,hn],?_⟩
 unfold yr
 linarith only [h,hi]
lemma vT {q:ℚ} (h:0<q∧q<1) (z:ℝ):
  wo q z↔z≤cut q:=by
 simp [wo,h.1,not_le.mpr h.2]
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
variable {Y K:Finset V} {x:V} {p:ℚ}
end DM
end
noncomputable section
open D7Norm yn DegreeSevenDeletion DC
open ProbabilityTheory Real MeasureTheory
namespace DM
lemma kx:
  (755/1000:ℝ)≤∫ x in (0:ℝ)..85/100,bell x:=by
 let F (x:ℝ):=x - x^3/6+x^5/40 - x^7/336
 let P (x:ℝ):=1 - x^2/2+x^4/8 - x^6/48
 have low (x:ℝ):P x≤bell x:=by
  have h:=(alternating_bound 4 (x^2/2) (by positivity)).1 rfl
  norm_num [poly,Finset.sum_range_succ,Nat.factorial] at h
  unfold P bell
  linarith only [h]
 have deriv (x:ℝ):HasDerivAt F (P x) x:=by
  have i:=hasDerivAt_id' x
  unfold F P
  convert! (((i.sub ((i.pow 3).div_const 6)).add ((i.pow 5).div_const 40)).sub
   ((i.pow 7).div_const 336)) using 1
  norm_num
  ring
 have cont:Continuous P:=by unfold P;fun_prop
 have int:=cont.intervalIntegrable (μ:=volume) 0 (85/100)
 have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt
  (f:=F) (f':=P) (fun x _=>deriv x) int
 apply le_trans _ (intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤85/100)
  int (xV.intervalIntegrable _ _) (fun x _=>low x))
 rw [eq]
 norm_num [F]
lemma k7 (d l:ℤ) {p:ℚ} (lo:1/5≤p) (hi:p≤68/100):
  1/5≤yr d l p∧yr d l p≤68/100:=by
 have endpt:yr d l (68/100)=68/100:=by norm_num [yr,yP]
 exact ⟨lo.trans (wY d l (by linarith only [lo]) (by linarith only [hi])).2.1,
  (k8 d l hi).trans endpt.le⟩
end DM
end
noncomputable section
open D7Norm yn
open ProbabilityTheory Real MeasureTheory Set Filter
open scoped Topology
namespace DM
def xh (D V:ℝ→ℝ):Prop:=∀x y:ℝ,x≤y→|D y - D x|≤V y - V x
lemma xh.mono {D V:ℝ→ℝ} (h:xh D V):Monotone V:=by
 intro x y le
 exact sub_nonneg.mp ((abs_nonneg _).trans (h x y le))
lemma r8 {g D V:ℝ→ℝ} (der:∀x,HasDerivAt g (D x) x)
  (var:xh D V) (m:ℝ) {x w:ℝ} (x0:0≤x) (xw:x≤w):
  g (m-x)+g (m+x)≤2*g m+x*(V (m+w)-V (m-w)):=by
 rcases x0.eq_or_lt with eq|pos
 ·subst x
  simp [two_mul]
 have co:Continuous g:=continuous_iff_continuousAt.mpr (fun z=>(der z).continuousAt)
 obtain ⟨a,ha,A⟩:=exists_hasDerivAt_eq_slope g D (sub_lt_self m pos)
  co.continuousOn (fun z _=>der z)
 obtain ⟨b,hb,B⟩:=exists_hasDerivAt_eq_slope g D (lt_add_of_pos_right m pos)
  co.continuousOn (fun z _=>der z)
 rw [sub_sub_cancel,eq_div_iff pos.ne'] at A
 rw [add_sub_cancel_left,eq_div_iff pos.ne'] at B
 have h:D b - D a≤V (m+w)-V (m-w):=by
  refine ((le_abs_self _).trans (var a b (ha.2.trans hb.1).le)).trans (sub_le_sub ?_ ?_)
  ·exact var.mono (hb.2.le.trans (by linarith only [xw]))
  ·exact var.mono (le_trans (by linarith only [xw]) ha.1.le)
 linarith only [A,B,mul_le_mul_of_nonneg_left h pos.le]
lemma r6 {g D V:ℝ→ℝ} (der:∀x,HasDerivAt g (D x) x)
  (var:xh D V) (m:ℝ) {w:ℝ} (hw:0≤w):
  (∫ x in (m-w)..(m+w),g x)≤2*w*g m+w^2/2*(V (m+w)-V (m-w)):=by
 have co:Continuous g:=continuous_iff_continuousAt.mpr (fun z=>(der z).continuousAt)
 have cl:Continuous (fun x=>g (m-x)):=co.comp (continuous_const.sub continuous_id)
 have cr:Continuous (fun x=>g (m+x)):=co.comp (continuous_const.add continuous_id)
 let R:=V (m+w)-V (m-w)
 have ck:Continuous (fun x:ℝ=>x*R):=continuous_id.mul continuous_const
 have bound:=intervalIntegral.integral_mono_on (μ:=volume) hw
  ((cl.add cr).intervalIntegrable _ _)
  (((continuous_const (y:=2*g m)).add ck).intervalIntegrable _ _)
  (fun x hx=>r8 der var m hx.1 hx.2)
 simp only [Pi.add_apply] at bound
 rw [intervalIntegral.integral_add (cl.intervalIntegrable 0 w) (cr.intervalIntegrable 0 w),
  intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
  add_zero,sub_zero,intervalIntegral.integral_add_adjacent_intervals
   (co.intervalIntegrable _ _) (co.intervalIntegrable _ _),
  intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 w)
   (ck.intervalIntegrable 0 w),intervalIntegral.integral_const,
  intervalIntegral.integral_mul_const,integral_id,smul_eq_mul] at bound
 unfold R at bound
 linarith only [bound]
lemma r7 {g D V:ℝ→ℝ} (der:∀x,HasDerivAt g (D x) x)
  (var:xh D V) (a:ℝ) {h:ℝ} (hh:0≤h) (n:ℕ):
  (∫ x in a..(a+n*h),g x)≤
   h*∑ i∈Finset.range n,g (a+(i:ℝ)*h+h/2)+
    h^2/8*(V (a+n*h) - V a):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  have co:Continuous g:=continuous_iff_continuousAt.mpr (fun z=>(der z).continuousAt)
  have plus:a+(n:ℝ)*h+h/2+h/2=a+((n+1:ℕ):ℝ)*h:=by push_cast;ring
  have cell:=r6 der var (a+(n:ℝ)*h+h/2) (div_nonneg hh (show (0:ℝ)≤2 by norm_num))
  rw [plus,add_sub_cancel_right] at cell
  rw [←intervalIntegral.integral_add_adjacent_intervals (co.intervalIntegrable a (a+n*h))
   (co.intervalIntegrable _ _),Finset.sum_range_succ]
  linarith only [ih,cell]
def yI (g:ℝ→ℝ) (v:ℝ):=
 (1/100:ℝ)*∑ i∈Finset.range 700,g (v-7+(i:ℝ)*(1/100)+(1/100)/2)
lemma r5 {g D V:ℝ→ℝ} (der:∀x,HasDerivAt g (D x) x)
  (var:xh D V) (v:ℝ) (cap:V v - V (v-7)≤605/100):
  (∫ x in (v-7)..v,g x)≤yI g v+75625/1000000000:=by
 have b:=r7 der var (v-7) (by norm_num:(0:ℝ)≤1/100) 700
 rw [show v-7+(700:ℕ)*(1/100:ℝ)=v by push_cast;ring] at b
 unfold yI
 exact b.trans (add_le_add le_rfl (by linarith only [cap]))
def phi (x:ℝ):=gaussianPDFReal 0 1 x
lemma yN (x:ℝ):HasDerivAt phi (-x*phi x) x:=by
 have e:=(vL x).const_mul (1/√(2*π))
 have eq:phi=fun t=>(1/√(2*π))*bell t:=funext pdf_bell
 rw [eq]
 convert! e using 1
 ring
lemma xD:Continuous phi:=
 continuous_iff_continuousAt.mpr (fun x=>(yN x).continuousAt)
lemma phNN (x:ℝ):0≤phi x:=gaussianPDFReal_nonneg 0 1 x
lemma scale_cap:(1/√(2*π))≤4/10:=by
 apply (div_le_iff₀ (sqrt_pos.mpr (by positivity:0<2*π))).mpr
 apply le_of_sq_le_sq _ (by positivity)
 rw [mul_pow,sq_sqrt (by positivity:0≤2*π)]
 linarith only [pi_gt_d6]
lemma zd:exp (-(1/2:ℝ))≤61/100:=by
 have h:=(alternating_bound 5 (1/2) (by norm_num)).2 rfl
 norm_num [poly,Finset.sum_range_succ,Nat.factorial] at h
 linarith only [h]
lemma Qz:phi (-6)≤12/1000000000:=by
 have eq:bell (-6)=exp (-(1/2:ℝ))^36:=by
  unfold bell
  rw [←exp_nat_mul]
  norm_num
 have ef:=pow_le_pow_left₀ (exp_pos _).le zd 36
 rw [←eq] at ef
 rw [phi,pdf_bell]
 exact (mul_le_mul scale_cap ef (vM _).le (by norm_num)).trans (by norm_num)
lemma xG (x:ℝ):cdf normal x=∫ t in Iic x,phi t:=by
 have h:0≤∫ t in Iic x,phi t:=integral_nonneg phNN
 unfold phi at h ⊢
 rw [show normal=gaussianReal 0 1 from rfl,cdf_eq_real,Measure.real,
  gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal h]
lemma kI:cdf normal (-6)≤2/1000000000:=by
 have small:∀ᶠ a:ℝ in atBot,cdf normal (-6)≤cdf normal a+2/1000000000:=by
  filter_upwards [eventually_le_atBot (-6:ℝ)] with a ha
  have d:IntervalIntegrable (fun x=>-x*phi x) volume a (-6):=
   (continuous_id.neg.mul xD).intervalIntegrable a (-6)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=phi)
   (f':=fun x=>-x*phi x) (fun x _=>yN x) d
  have bound:=intervalIntegral.integral_mono_on ha
   (((continuous_const (y:=(6:ℝ))).mul xD).intervalIntegrable _ _) d
   (fun x hx=> mul_le_mul_of_nonneg_right (by linarith only [hx.2]) (phNN x))
  simp only [Pi.mul_apply] at bound
  rw [intervalIntegral.integral_const_mul,eq] at bound
  rw [xG,xG]
  have it:Integrable phi:=integrable_gaussianPDFReal 0 1
  have mass:=intervalIntegral.integral_Iic_sub_Iic (a:=a) (b:=-6)
   it.integrableOn it.integrableOn
  linarith only [mass,bound,phNN a,Qz]
 simpa only [zero_add] using ge_of_tendsto ((tendsto_cdf_atBot normal).add_const
  (2/1000000000:ℝ)) small
lemma r9 {g D V:ℝ→ℝ} (der:∀x,HasDerivAt g (D x) x)
  (var:xh D V) {u v:ℝ} (upper:u≤v) (limit:v≤1)
  (cap:V v - V (v-7)≤605/100)
  (density:∀x,0≤g x∧g x≤phi x):
  (∫ x in Iic u,g x)≤yI g v+757/10000000:=by
 have co:Continuous g:=continuous_iff_continuousAt.mpr (fun z=>(der z).continuousAt)
 have ip:Integrable phi:=integrable_gaussianPDFReal 0 1
 have ig:Integrable g:=ip.mono' co.aestronglyMeasurable
  (Eventually.of_forall (fun x=>by rw [norm_of_nonneg (density x).1];exact (density x).2))
 have inc:(∫ x in Iic u,g x)≤∫ x in Iic v,g x:=
  setIntegral_mono_set ig.integrableOn (Eventually.of_forall (fun x=>(density x).1))
   (Filter.Eventually.of_forall (fun _ hx=>le_trans hx upper))
 have left:(∫ x in Iic (v-7),g x)≤cdf normal (v-7):=by
  rw [xG]
  exact integral_mono ig.integrableOn ip.integrableOn (fun x=>(density x).2)
 have tiny:=(left.trans (monotone_cdf normal (by linarith only [limit]:v-7≤-6))).trans kI
 have eq:=intervalIntegral.integral_Iic_sub_Iic (a:=v-7) (b:=v)
  ig.integrableOn ig.integrableOn
 have localBound:=r5 der var v cap
 linarith only [inc,tiny,eq,localBound]
end DM
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory DegreeSevenDeletion
open yn ya
namespace DM
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def yW (v:ℝ) (n:ℕ):ℝ:=v-7+(n:ℝ)*(1/100)+(1/100)/2
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
variable {Y K:Finset V} {x:V} {p:ℚ}
end DM
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory DegreeSevenDeletion
open yn ya DC
namespace DM
def yq (i:Kind) (w:Wit):ℚ:=
 w.quantile+(i.offset w:ℚ)/100000000
def yC (i:Kind) (w:Wit):ℚ:=
 if i.degree=2 then w.quantile else yq i w
def nodeK (i:Kind):ℕ:=
 ruleK (policy i.degree (if i.flag then -1 else i.level))
def xW (d k:ℕ) (U T:ℝ):ℝ:=
 if h:0<d then
  ya.yV (yd (Fin d)) univ yc ⟨0,h⟩ U T k
 else 0
def y7 (w:Wit) (i j:Kind) (U:ℝ→ℝ) (z:ℝ):ℝ:=
 if i.degree=2∧(nodeK i≠0∨j.degree=2) then 0
 else if nodeK i=0 then
  1 - cdf (gaussianReal 0 1) (threshold i.degree j.degree z (cut (yq j w)))
 else
  xW i.degree (nodeK i) (U z)
   (threshold i.degree j.degree z (cut (yq j w)))
def yv (w:Wit) (i j:Kind) (v:ℝ) (U:ℝ→ℝ):ℝ:=
 yI (fun z=>gaussianPDFReal 0 1 z*y7 w i j U z) v+757/10000000
end DM
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DC DM
def node (v:ℤ) (n:ℕ):=v - (2*(n:ℤ)+1)*500000
def weight (P C:ℤ→ℤ) (z:ℤ):=raised (P z+2) (max 0 (C z))
def accum (P C:ℤ→ℤ) (v:ℤ):=
 ∑ n∈range 700,weight P C (node v n)
lemma zM (v:ℤ) (n:ℕ) (hn:n<700):
  yW (val v) (700-1-n)=val (node v n):=by
 unfold yW val node
 rw [Nat.cast_sub (by omega:n≤700-1)]
 push_cast
 norm_num
 ring
lemma XC {P C:ℤ→ℤ} (hp:yl P phi 2) (z:ℤ) (x:ℝ)
  (hx:x≤val (C z)):phi (val z)*x≤val (weight P C z):=by
 have h0:0≤phi (val z):=gaussianPDFReal_nonneg ..
 have p:=(hp z).2
 have np:0≤P z+2:=by
  have:=h0.trans p
  unfold val at this
  have hh:(0:ℝ)≤((P z+2:ℤ):ℝ):=by linarith
  exact_mod_cast hh
 refine le_trans ?_ (rV np (le_max_left 0 (C z)))
 have H:=hx.trans (yY (le_max_right 0 _))
 exact (mul_le_mul_of_nonneg_left H h0).trans
  (mul_le_mul_of_nonneg_right p (xt (le_max_left _ _)))
lemma vG {P C:ℤ→ℤ} (hp:yl P phi 2) (v:ℤ) (f:ℝ→ℝ)
  (h:∀n<700,f (val (node v n))≤val (C (node v n))):
  yI (fun z=>phi z*f z) (val v)≤val (accum P C v)/100:=by
 let g:=fun n=>phi (yW (val v) n)*f (yW (val v) n)
 change (1/100:ℝ)*∑ n∈range 700,g n≤_
 rw [←sum_range_reflect g 700,one_div,inv_mul_eq_div]
 refine div_le_div_of_nonneg_right ?_ (by norm_num)
 have e:val (accum P C v)=∑ n∈range 700,val (weight P C (node v n)):=by
  simp only [accum,val,Int.cast_sum,sum_div]
 rw [e]
 apply sum_le_sum
 intro n hn
 have lt:=mem_range.mp hn
 unfold g
 rw [zM v n lt]
 exact XC hp _ _ (h n lt)
def wN (w:Wit) (i j:Kind) (v:ℤ) (U:ℝ→ℝ) (C:ℤ→ℤ):=
 ∀n<700,y7 w i j U (val (node v n))≤val (C (node v n))
lemma Q0 {w:Wit} {i j:Kind} {v v':ℤ} {U U':ℝ→ℝ}
  {P C C':ℤ→ℤ} {s:ℕ} (hp:yl P phi 2)
  (h:wN w i j v U C) (h':wN w j i v' U' C')
  (total:accum P C v+accum P C' v'≤100*(s:ℤ)):
  yv w i j (val v) U+yv w j i (val v') U'≤
   (s:ℝ)/100000000+152/1000000:=by
 have a:=vG hp v _ (C:=C) h
 have b:=vG hp v' _ (C:=C') h'
 have e:=yY total
 rw [wI,show val (100*(s:ℤ))=100*(s:ℝ)/100000000 by simp [val]] at e
 unfold yv
 unfold phi at a b
 linarith only [a,b,e]
end D7Q
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory
namespace ya
variable {ι Ω:Type*} [DecidableEq ι]
def kth (I:Finset ι) (f:ι→ℝ) (k:ℕ) (i:ι):Prop:=
 ((I.erase i).filter fun j=>f j≤f i).card=k
lemma rT {I:Finset ι} {f:ι→ℝ} (inj:Set.InjOn f ↑I)
  {k:ℕ} (hk:k<I.card):∃i∈I,kth I f k i:=by
 induction k generalizing I with
 | zero=>
  obtain ⟨i,hi,hmin⟩:=exists_min_image I f (card_pos.mp hk)
  refine ⟨i,hi,?_⟩
  rw [kth,card_eq_zero,eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨mem,le⟩:=mem_filter.mp hj
  obtain ⟨ne,m⟩:=mem_erase.mp mem
  exact ne (inj m hi (le_antisymm le (hmin j m)))
 | succ k ih=>
  obtain ⟨j,hj,hmin⟩:=exists_min_image I f (card_pos.mp (by omega))
  have small:k<(I.erase j).card:=by rw [card_erase_of_mem hj];omega
  have inj':Set.InjOn f ↑(I.erase j):=
   fun _ h _ q=> inj (mem_erase.mp h).2 (mem_erase.mp q).2
  obtain ⟨i,hi,rank⟩:=ih inj' small
  obtain ⟨ne,m⟩:=mem_erase.mp hi
  have mem:j∈(I.erase i).filter (fun a=>f a≤f i):=
   mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hj⟩,hmin i m⟩
  refine ⟨i,m,?_⟩
  unfold kth at rank ⊢
  rw [erase_right_comm,filter_erase] at rank
  rw [←card_erase_add_one mem,rank]
lemma xB {I:Finset ι} {f:ι→ℝ} {k:ℕ} {i:ι}
  (hi:i∈I) (rank:kth I f k i) (x:ℝ):
  k<(I.filter fun j=>f j≤x).card↔f i≤x:=by
 unfold kth at rank
 constructor
 ·intro lower
  by_contra h
  have u:(I.filter fun j=>f j≤x)⊆((I.erase i).filter fun j=>f j≤f i):=by
   intro j hj
   obtain ⟨m,below⟩:=mem_filter.mp hj
   have ne:j≠i:=by rintro rfl;exact h below
   exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,m⟩,below.trans (lt_of_not_ge h).le⟩
  exact (not_lt_of_ge ((card_le_card u).trans_eq rank)) lower
 ·intro upper
  have m:i∈I.filter (fun j=>f j≤f i):=mem_filter.mpr ⟨hi,le_rfl⟩
  rw [filter_erase] at rank
  have u:(I.filter fun j=>f j≤f i)⊆(I.filter fun j=>f j≤x):=by
   intro j hj
   obtain ⟨mem,below⟩:=mem_filter.mp hj
   exact mem_filter.mpr ⟨mem,below.trans upper⟩
  apply lt_of_lt_of_le _ (card_le_card u)
  rw [←card_erase_add_one m,rank]
  exact Nat.lt_succ_self k
lemma rU {I:Finset ι} {f:ι→ℝ} (inj:Set.InjOn f ↑I)
  {k:ℕ} {i j:ι} (hi:i∈I) (hj:j∈I)
  (a:kth I f k i) (b:kth I f k j):i=j:=by
 apply inj hi hj
 exact le_antisymm ((xB hi a _).mp ((xB hj b _).mpr le_rfl))
  ((xB hj b _).mp ((xB hi a _).mpr le_rfl))
def yk (I:Finset ι) (R:ι→Ω→ℝ) (k:ℕ) (u:ℝ):Set Ω:=
 {ω | (k:ℝ)≤count I R (fun _=>u) ω}
def hit (I:Finset ι) (R:ι→Ω→ℝ) (k:ℕ) (a b:ℝ) (i:ι):Set Ω:=
 {ω | R i ω∈Set.Ioc a b∧kth I (fun j=>R j ω) k i}
omit [DecidableEq ι] in
lemma wi (I:Finset ι) (R:ι→Ω→ℝ) (k:ℕ) (u:ℝ) (ω:Ω):
  ω∈yk I R (k+1) u↔k<(I.filter fun j=>R j ω≤u).card:=by
 simp only [yk,Set.mem_ofPred_eq,yx,Nat.cast_le]
 rfl
lemma rq (I:Finset ι) (R:ι→Ω→ℝ) (k:ℕ) (a b:ℝ) (ω:Ω)
  (inj:Set.InjOn (fun j=>R j ω) ↑I):
  (yk I R (k+1) b \ yk I R (k+1) a).indicator (1:Ω→ℝ) ω=
   ∑ i∈I,(hit I R k a b i).indicator (1:Ω→ℝ) ω:=by
 classical
 have matchHit (i:ι) (hi:i∈I) (rank:kth I (fun j=>R j ω) k i):
   ω∈yk I R (k+1) b \ yk I R (k+1) a↔ω∈hit I R k a b i:=by
  rw [Set.mem_sdiff,wi,wi,xB hi rank,xB hi rank]
  simp only [hit,Set.mem_ofPred_eq,Set.mem_Ioc,rank,true_and,not_le,and_comm]
 by_cases hk:k<I.card
 ·obtain ⟨i,hi,rank⟩:=rT inj hk
  rw [sum_eq_single_of_mem i hi]
  ·simp only [Set.indicator_apply,matchHit i hi rank]
  ·intro j hj ne
   apply Set.indicator_of_notMem
   exact fun h=>ne (rU inj hj hi h.2 rank)
 ·have none (x:ℝ):¬ k<(I.filter fun j=>R j ω≤x).card:=
   not_lt.mpr ((card_filter_le _ _).trans (not_lt.mp hk))
  rw [Set.indicator_of_notMem (show ω∉yk I R (k+1) b \ yk I R (k+1) a from
   fun h=>none b ((wi _ _ _ _ _).mp h.1))]
  symm
  apply sum_eq_zero
  intro i hi
  apply Set.indicator_of_notMem
  exact fun h=>none (R i ω) ((xB hi h.2 _).mpr le_rfl)
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
omit [DecidableEq ι] in
lemma yf.ae_neq (h:yf μ I R) (hd:2≤I.card)
  {i j:ι} (hi:i∈I) (hj:j∈I) (ne:i≠j):
  ∀ᵐ ω ∂μ,R i ω≠R j ω:=by
 let proj:ι→(ι→ℝ)→L[ℝ] ℝ:=fun k=>ContinuousLinearMap.proj k
 have g:HasGaussianLaw (R i - R j) μ:=h.joint.map (proj i - proj j)
 have p:0<(I.card:ℝ)-1:=by
  have:(2:ℝ)≤I.card:=by exact_mod_cast hd
  linarith
 have vp:0<variance (R i - R j) μ:=by
  rw [variance_sub (h.joint.eval i).memLp_two (h.joint.eval j).memLp_two,
←covariance_self (h.joint.eval i).aemeasurable,←covariance_self (h.joint.eval j).aemeasurable,
   h.diagonal hi,h.diagonal hj,h.corr i hi j hj ne]
  linarith only [div_neg_of_neg_of_pos (show (-1:ℝ)<0 by norm_num) p]
 have z:(μ.map (R i - R j)) {0}=0:=by
  rw [g.map_eq_gaussianReal]
  have:=nullSingletonClass_gaussianReal
   (μ:=∫ x,(R i-R j) x ∂μ) (Real.toNNReal_pos.mpr vp).ne'
  exact measure_singleton _
 rw [Measure.map_apply ((h.measurable i hi).sub (h.measurable j hj)) (measurableSet_singleton _)] at z
 rw [ae_iff]
 simpa only [Set.preimage,Set.mem_singleton_iff,Pi.sub_apply,sub_eq_zero,ne_eq,not_not] using z
omit [DecidableEq ι] in
lemma yf.ae_inj (h:yf μ I R) (hd:2≤I.card):
  ∀ᵐ ω ∂μ,Set.InjOn (fun j=>R j ω) ↑I:=by
 have good:∀ᵐ ω ∂μ,∀i∈(I:Set ι),∀j∈(I:Set ι),
   R i ω=R j ω→i=j:=by
  rw [ae_ball_iff I.countable_toSet]
  intro i hi
  rw [ae_ball_iff I.countable_toSet]
  intro j hj
  by_cases ne:i=j
  ·exact Filter.Eventually.of_forall (fun _ _=>ne)
  exact (h.ae_neq hd hi hj ne).mono (fun _ e a=>(e a).elim)
 exact good.mono fun _ e _ hi _ hj=>e _ hi _ hj
omit [Fintype ι] [DecidableEq ι] in
lemma yQ (k:ℕ) (u:ℝ) (hm:∀j∈I,Measurable (R j)):
  MeasurableSet (yk I R k u):=
 measurableSet_le measurable_const (xC I R (fun _ _=>u) hm
  (fun _ _=> measurable_const))
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] in
lemma wj {a b:ℝ} (ab:a≤b) (k:ℕ):
  yk I R k a⊆yk I R k b:=
 fun ω h=>(show (k:ℝ)≤count I R (fun _=>a) ω from h).trans
  (xI R (fun _ _=>ab) ω)
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] in
lemma vF (u:ℝ) (k:ℕ):
  yk I R (k+1) u⊆yk I R k u:=
 fun ω h=>le_trans (Nat.cast_le.mpr (Nat.le_succ k))
  (show ((k+1:ℕ):ℝ)≤count I R (fun _=>u) ω from h)
def y5 (I:Finset ι) (i:ι) (a b:ℝ) (k:ℕ):Set (ℝ×(ι→ℝ)):=
 {z | z.1∈Set.Ioc a b∧(k:ℝ)≤count (I.erase i) (fun j (p:ℝ×(ι→ℝ))=>p.2 j)
  (fun _=>ye I.card z.1 z.1) z}
omit [Fintype ι] in
lemma xP (I:Finset ι) (i:ι) (a b:ℝ) (k:ℕ):
  MeasurableSet (y5 I i a b k):=by
 have m:=xC (I.erase i) (fun j (p:ℝ×(ι→ℝ))=>p.2 j)
  (fun _ z=>ye I.card z.1 z.1) (fun j _=>(measurable_pi_apply j).comp measurable_snd)
  (by intros;unfold ye;fun_prop)
 exact (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_le measurable_const m)
omit [Fintype ι] [MeasurableSpace Ω] in
lemma zi (hd:3≤I.card) (i:ι) (a b:ℝ) (k:ℕ):
  hit I R k a b i=(fun ω=>(R i ω,rest I R i ω)) ⁻¹'
   (y5 I i a b k \ y5 I i a b (k+1)):=by
 ext ω
 have eq:count (I.erase i) (fun j (p:ℝ×(ι→ℝ))=>p.2 j)
   (fun _=>ye I.card (R i ω) (R i ω)) (R i ω,rest I R i ω)=
   count (I.erase i) R (fun _=>R i ω) ω:=by
  unfold count
  apply sum_congr rfl
  intro j hj
  simp [rest,hj,wd (by exact_mod_cast hd:(3:ℝ)≤I.card)]
 simp only [Set.mem_preimage,Set.mem_sdiff,y5,Set.mem_ofPred_eq,eq,hit,kth]
 simp only [yx,Nat.cast_le]
 by_cases m:R i ω∈Set.Ioc a b<;> simp only [m,true_and,false_and]
 omega
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
def Q (μ:Measure Ω) (I:Finset ι) (R:ι→Ω→ℝ) (k:ℕ) (x:ℝ):=
 μ.real (yk I R k x)
omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
lemma z7 {W:Ω→(ι→ℝ)} (hm:Measurable W) (J:Finset ι) (k:ℕ) (x:ℝ):
  tail (μ.map W) J k x=Q μ J (fun j ω=>W ω j) k x:=by
 have m:=yQ (R:=fun j (w:ι→ℝ)=>w j) (I:=J) k x
  (fun j _=> measurable_pi_apply j)
 change (μ.map W).real (yk J (fun j (w:ι→ℝ)=>w j) k x)=_
 rw [Measure.real,Measure.map_apply hm m]
 rfl
omit [Fintype ι] in
lemma QH (ν:Measure (ι→ℝ)) [IsProbabilityMeasure ν]
  (I:Finset ι) (i:ι) (a b:ℝ) (k:ℕ):
  ((gaussianReal 0 1).prod ν).real (y5 I i a b k \ y5 I i a b (k+1))=
   ∫ x in Set.Ioc a b,gaussianPDFReal 0 1 x*
    (tail ν (I.erase i) k (ye I.card x x) -
    tail ν (I.erase i) (k+1) (ye I.card x x)):=by
 have ms:=(xP I i a b k).diff (xP I i a b (k+1))
 rw [vb ν _ ms,←integral_indicator measurableSet_Ioc]
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro x
 by_cases hx:x∈Set.Ioc a b
 ·rw [Set.indicator_of_mem hx]
  let w:=fun j (y:ι→ℝ)=>y j
  let t:=ye I.card x x
  have m:MeasurableSet (yk (I.erase i) w (k+1) t):=
   yQ _ _ (fun j _=> measurable_pi_apply j)
  have e:{y | (x,y)∈y5 I i a b k \ y5 I i a b (k+1)}=
    yk (I.erase i) w k t \ yk (I.erase i) w (k+1) t:=by
   ext y
   simp only [Set.mem_sdiff,Set.mem_ofPred_eq,y5,hx,true_and]
   rfl
  simp only [e]
  rw [measureReal_sdiff (vF t k) m]
  rfl
 ·rw [Set.indicator_of_notMem hx]
  simp only [Set.mem_sdiff,Set.mem_ofPred_eq,y5,hx,false_and,Set.ofPred_false,
   measureReal_empty,mul_zero]
omit [Fintype ι] [IsProbabilityMeasure μ] in
lemma yf.hit_meas (h:yf μ I R) (hd:3≤I.card)
  {i:ι} (hi:i∈I) (a b:ℝ) (k:ℕ):
  MeasurableSet (hit I R k a b i):=by
 rw [zi hd]
 exact ((xP _ _ _ _ _).diff (xP _ _ _ _ _)).preimage
  ((h.measurable i hi).prodMk (xo h.measurable hi))
lemma yf.hit_probability (h:yf μ I R) (hd:3≤I.card)
  {i:ι} (hi:i∈I) (a b:ℝ) (k:ℕ):
  μ.real (hit I R k a b i)=
   ∫ x in Set.Ioc a b,gaussianPDFReal 0 1 x*
    (Q μ (I.erase i) (fun j ω=>rest I R i ω j) k (ye I.card x x) -
    Q μ (I.erase i) (fun j ω=>rest I R i ω j) (k+1) (ye I.card x x)):=by
 have hm:=xo h.measurable hi
 have:IsProbabilityMeasure (μ.map (rest I R i)):=
  Measure.isProbabilityMeasure_map hm.aemeasurable
 have law:=(h.independent hd hi).map_prod_eq_prod_map_map
  (h.measurable i hi).aemeasurable hm.aemeasurable
 rw [h.marginal i hi] at law
 have ms:=(xP I i a b k).diff (xP I i a b (k+1))
 rw [zi hd,Measure.real,←Measure.map_apply ((h.measurable i hi).prodMk hm) ms,law]
 have e:=QH (μ.map (rest I R i)) I i a b k
 simp_rw [z7 hm] at e
 exact e
lemma yf.recurrence (h:yf μ I R) (hd:3≤I.card)
  {a b:ℝ} (hab:a≤b) (k:ℕ):
  Q μ I R (k+1) b - Q μ I R (k+1) a=
   ∑ i∈I,∫ x in Set.Ioc a b,gaussianPDFReal 0 1 x*
    (Q μ (I.erase i) (fun j ω=>rest I R i ω j) k (ye I.card x x) -
    Q μ (I.erase i) (fun j ω=>rest I R i ω j) (k+1) (ye I.card x x)):=by
 let E:=yk I R (k+1) b \ yk I R (k+1) a
 have m (u:ℝ):=yQ (k+1) u h.measurable
 have ms:MeasurableSet E:=(m b).diff (m a)
 have e:Q μ I R (k+1) b - Q μ I R (k+1) a=μ.real E:=
  (measureReal_sdiff (wj hab _) (m a)).symm
 have eq:E.indicator (1:Ω→ℝ)=ᵐ[μ] (fun ω=>
   ∑ i∈I,(hit I R k a b i).indicator (1:Ω→ℝ) ω):=
  (h.ae_inj (by omega)).mono (fun ω inj=>rq I R k a b ω inj)
 have it (i:ι) (hi:i∈I):
   Integrable ((hit I R k a b i).indicator (1:Ω→ℝ)) μ:=
  (integrable_const (1:ℝ)).indicator (h.hit_meas hd hi a b k)
 rw [e,←integral_indicator_one ms,integral_congr_ae eq,integral_finsetSum I it]
 apply sum_congr rfl
 intro i hi
 rw [integral_indicator_one (h.hit_meas hd hi a b k),h.hit_probability hd hi]
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
lemma yf.Phi (h:yf μ I R) {i:ι} (hi:i∈I) (u:ℝ):
  μ.real {ω | R i ω≤u}=(gaussianReal 0 1).real (Set.Iic u):=by
 rw [←h.marginal i hi,Measure.real,Measure.real,
  Measure.map_apply (h.measurable i hi) measurableSet_Iic]
 rfl
omit [Fintype ι] [DecidableEq ι] in
lemma yT (μ:Measure Ω) [IsProbabilityMeasure μ] (I:Finset ι)
  (R:ι→Ω→ℝ) (u:ℝ):Q μ I R 0 u=1:=by
 have:yk I R 0 u=Set.univ:=by
  ext ω
  simp only [yk,Set.mem_ofPred_eq,Set.mem_univ,iff_true,Nat.cast_zero]
  exact xJ _ _ _ _
 rw [Q,this,probReal_univ]
omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
lemma xv {k:ℕ} (hk:I.card<k) (u:ℝ):Q μ I R k u=0:=by
 have:yk I R k u=∅:=by
  ext ω
  simp only [yk,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
  exact not_le.mpr (lt_of_le_of_lt (xZ _ _ _ _) (Nat.cast_lt.mpr hk))
 rw [Q,this,measureReal_empty]
omit [Fintype ι] [DecidableEq ι] in
lemma yf.opposite_pair (h:yf μ I R) (hd:I.card=2)
  {i j:ι} (hi:i∈I) (hj:j∈I) (ne:i≠j):
  ∀ᵐ ω ∂μ,R i ω+R j ω=0:=by
 have yi:=(h.joint.eval i).memLp_two
 have yj:=(h.joint.eval j).memLp_two
 have z:variance (R i+R j) μ=0:=by
  rw [variance_add yi yj,←covariance_self (h.joint.eval i).aemeasurable,
←covariance_self (h.joint.eval j).aemeasurable,h.diagonal hi,h.diagonal hj,
   h.corr i hi j hj ne,hd]
  norm_num
 have a:=ae_eq_integral_of_variance_eq_zero (yi.add yj) z
 rw [integral_add' (h.joint.eval i).integrable (h.joint.eval j).integrable,
  h.centered hi,h.centered hj,zero_add] at a
 exact a
omit [Fintype ι] in
lemma yf.base_pair (h:yf μ I R) (hd:I.card=2) (u:ℝ):
  Q μ I R 1 u=min 1 (2*(gaussianReal 0 1).real (Set.Iic u))∧
  Q μ I R 2 u=max 0 (2*(gaussianReal 0 1).real (Set.Iic u)-1):=by
 obtain ⟨i,j,ne,ij⟩:=card_eq_two.mp hd
 have hi:i∈I:=by simp [ij]
 have hj:j∈I:=by simp [ij]
 let A:={ω | R i ω≤u}
 let B:={ω | R j ω≤u}
 have e1:yk I R 1 u=A∪B:=by
  ext ω
  simp only [yk,Set.mem_ofPred_eq,count,ij,sum_insert (show i∉({j}:Finset ι) by simp [ne]),sum_singleton]
  by_cases a:R i ω≤u<;>by_cases b:R j ω≤u<;>
   norm_num [A,B,a,b]
 have e2:yk I R 2 u=A∩B:=by
  ext ω
  simp only [yk,Set.mem_ofPred_eq,count,ij,sum_insert (show i∉({j}:Finset ι) by simp [ne]),sum_singleton]
  by_cases a:R i ω≤u<;>by_cases b:R j ω≤u<;>
   norm_num [A,B,a,b]
 have z:μ.real (A∪B)+μ.real (A∩B)=2*(gaussianReal 0 1).real (Set.Iic u):=by
  have m:MeasurableSet B:=measurableSet_le (h.measurable j hj) measurable_const
  rw [measureReal_union_add_inter m,show μ.real A=_ from h.Phi hi u,
   show μ.real B=_ from h.Phi hj u,two_mul]
 have opp:=h.opposite_pair hd hi hj ne
 rw [Q,Q,e1,e2]
 rcases lt_or_ge u 0 with neg | pos
 ·have zero:μ.real (A∩B)=0:=by
   rw [←measureReal_empty (μ:=μ)]
   apply measureReal_congr
   filter_upwards [opp] with ω he
   apply propext
   change (R i ω≤u∧R j ω≤u)↔False
   exact iff_false_intro (fun a=>by linarith [a.1,a.2])
  have ub:μ.real (A∪B)≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [min_eq_right (by linarith),max_eq_left (by linarith)]
  exact ⟨by linarith,zero⟩
 ·have one:μ.real (A∪B)=1:=by
   rw [←probReal_univ (μ:=μ)]
   apply measureReal_congr
   filter_upwards [opp] with ω he
   apply propext
   change (R i ω≤u∨R j ω≤u)↔True
   exact iff_true_intro (by by_contra! e;linarith [e.1,e.2])
  have lb:0≤μ.real (A∩B):=measureReal_nonneg
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]
  exact ⟨one,by linarith⟩
end ya
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ya
variable {ι Ω:Type} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
def tails (d k:ℕ) (u:ℝ):=Q (yd (Fin d)) univ yc k u
lemma yU {d:ℕ} (hd:2≤d):
  yf (yd (Fin d)) univ yc:=by
 apply xN
 unfold yb
 rw [Fintype.card_fin]
 exact_mod_cast hd
omit [DecidableEq ι] [Fintype ι] in
lemma yf.small_left (h:yf μ I R) (k:ℕ):
  Tendsto (Q μ I R (k+1)) atBot (𝓝 0):=by
 have bound (u:ℝ):Q μ I R (k+1) u≤(I.card:ℝ)*cdf (gaussianReal 0 1) u:=by
  have m:=yQ (k+1) u h.measurable
  have le:(yk I R (k+1) u).indicator (1:Ω→ℝ)≤count I R (fun _=>u):=by
   intro ω
   by_cases mem:ω∈yk I R (k+1) u
   ·rw [Set.indicator_of_mem mem]
    have lb:((k+1:ℕ):ℝ)≤count I R (fun _=>u) ω:=mem
    exact le_trans (by simp:(1:ℝ)≤((k+1:ℕ):ℝ)) lb
   ·rw [Set.indicator_of_notMem mem]
    exact xJ _ _ _ _
  have cmp:=integral_mono ((integrable_const (μ:=μ) (1:ℝ)).indicator m)
   (xL _ h.measurable) le
  rw [integral_indicator_const _ m,smul_eq_mul,mul_one,xM _ h.measurable (fun _ hi=>h.Phi hi u)] at cmp
  rw [cdf_eq_real]
  exact cmp
 have conv:=(tendsto_cdf_atBot (gaussianReal 0 1)).const_mul (I.card:ℝ)
 rw [mul_zero] at conv
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds conv
  (fun _=> measureReal_nonneg) bound
def wP (d:ℕ):Prop:=
 ∀{ι Ω:Type} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {I:Finset ι} {R:ι→Ω→ℝ},
  yf μ I R→I.card=d→∀(k:ℕ) (u:ℝ),Q μ I R k u=tails d k u
def yK (d k:ℕ) (x:ℝ):=
 gaussianPDFReal 0 1 x*
  (tails (d-1) k (ye d x x) - tails (d-1) (k+1) (ye d x x))
lemma yf.rec_step (h:yf μ I R) {d:ℕ} (eq:I.card=d)
  (hd:3≤d) (ind:wP (d-1)) {a b:ℝ} (ab:a≤b) (k:ℕ):
  Q μ I R (k+1) b - Q μ I R (k+1) a=
   (d:ℝ)*∫ x in Set.Ioc a b,yK d k x:=by
 have dim:3≤I.card:=eq.symm ▸ hd
 rw [h.recurrence dim ab k,←eq,←nsmul_eq_mul,←sum_const]
 apply sum_congr rfl
 intro i hi
 have e:(I.erase i).card=d-1:=by rw [card_erase_of_mem hi,eq]
 have ih:=ind (h.next dim hi) e
 unfold yK
 simp_rw [ih,eq]
lemma wh (d:ℕ) (hd:2≤d):wP d:=by
 induction d using Nat.strong_induction_on with
 | h d ih=>
  intro ι Ω _ _ _ μ _ I R h eq k u
  have can:=yU hd
  have c:(univ:Finset (Fin d)).card=d:=by simp
  rcases hd.eq_or_lt with h2 | h3
  ·subst h2
   unfold tails
   have b:=h.base_pair eq u
   have b':=can.base_pair c u
   match k with
   | 0=>rw [yT,yT]
   | 1=>exact b.1.trans b'.1.symm
   | 2=>exact b.2.trans b'.2.symm
   | k+3=>rw [xv (by omega:I.card<k+3),xv (by omega:(univ:Finset (Fin 2)).card<k+3)]
  ·cases k with
   | zero=>unfold tails;rw [yT,yT]
   | succ k=>
    have ind:wP (d-1):=ih (d-1) (by omega) (by omega)
    have e:(fun a=>Q μ I R (k+1) u - Q μ I R (k+1) a)=ᶠ[atBot]
      (fun a=>tails d (k+1) u - tails d (k+1) a):=by
     filter_upwards [eventually_le_atBot u] with a ha
     exact (h.rec_step eq h3 ind ha k).trans (can.rec_step c h3 ind ha k).symm
    have one:=(tendsto_const_nhds (x:=Q μ I R (k+1) u)).sub (h.small_left k)
    have two:=(tendsto_const_nhds (x:=tails d (k+1) u)).sub (can.small_left k)
    rw [sub_zero] at one two
    exact tendsto_nhds_unique (one.congr' e) two
lemma ke {d:ℕ} (hd:3≤d) {a b:ℝ} (ab:a≤b) (k:ℕ):
  tails d (k+1) b - tails d (k+1) a=(d:ℝ)*∫ x in Set.Ioc a b,yK d k x:=
 (yU (by omega:2≤d)).rec_step (by simp) hd
  (wh (d-1) (by omega)) ab k
end ya
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ya
variable {ι Ω:Type} [DecidableEq ι] [Fintype ι]
variable [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {I:Finset ι} {R:ι→Ω→ℝ}
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] in
lemma Q4 (I:Finset ι) (R:ι→Ω→ℝ) (u:ℝ) (k:ℕ) (ω:Ω):
  yO I R u (k+1) ω=
   yO I R u k ω+(1 - (yk I R (k+1) u).indicator (1:Ω→ℝ) ω):=by
 by_cases e:ω∈yk I R (k+1) u
 ·rw [Set.indicator_of_mem e]
  have z:((k+1:ℕ):ℝ)≤count I R (fun _=>u) ω:=e
  have z':(k:ℝ)≤count I R (fun _=>u) ω:=
   le_trans (Nat.cast_le.mpr (Nat.le_succ k)) z
  rw [yO,yO,max_eq_left (sub_nonpos.mpr z),max_eq_left (sub_nonpos.mpr z')]
  simp
 ·rw [Set.indicator_of_notMem e]
  have z:count I R (fun _=>u) ω≤(k:ℝ):=by
   rw [yx]
   exact Nat.cast_le.mpr (not_lt.mp (mt (wi I R k u ω).mpr e))
  have z':=z.trans (Nat.cast_le.mpr (Nat.le_succ k))
  rw [yO,yO,max_eq_right (sub_nonneg.mpr z'),max_eq_right (sub_nonneg.mpr z)]
  push_cast
  ring
omit [Fintype ι] [DecidableEq ι] in
lemma rQ (h:yf μ I R) (u:ℝ) (k:ℕ):
  (∫ ω,yO I R u k ω ∂μ)=∑ j∈range k,(1 - Q μ I R (j+1) u):=by
 induction k with
 | zero=>
  have eq (ω:Ω):yO I R u 0 ω=0:=by
   rw [yO,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (xJ I R _ ω))]
  simp_rw [eq]
  simp
 | succ k ih=>
  have m:=yQ (k+1) u h.measurable
  have it:Integrable ((yk I R (k+1) u).indicator (1:Ω→ℝ)) μ:=
   (integrable_const (1:ℝ)).indicator m
  have one:=integrable_const (μ:=μ) (1:ℝ)
  simp_rw [Q4]
  erw [integral_add (zj u k h.measurable) (one.sub it),
   integral_sub' one it,integral_const,probReal_univ,one_smul,integral_indicator_one m,ih,
   sum_range_succ]
  rfl
def L (d k:ℕ) (u:ℝ):=(∑ j∈range k,(1 - tails d (j+1) u))/(d:ℝ)
lemma yf.loss_formula (h:yf μ I R) (hd:2≤I.card)
  (k:ℕ) (u:ℝ):loss μ I R u k=L I.card k u:=by
 rw [loss,L,rQ h]
 simp_rw [wh I.card hd h rfl]
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DC DM yn
lemma kG {m:ℕ} (hm:0< m) {d k:ℕ} (large:3≤d)
  {F Q B:ℤ→ℤ} {c u t:ℤ} {T:ℝ}
  (hF:yl F yg 2) (hQ:yl Q (tails (d-1) k) 6)
  (hB:yl B (L d k) 6) (hc:xk d c) (ut:u≤t) (ht:val t≤T):
  DM.xW d k (val u) T≤val (entry m F Q B d c u t):=by
 rw [DM.xW,dif_pos (show 0<d by omega)]
 let i:Fin d:=⟨0,by omega⟩
 have h:=yU (d:=d) (by omega)
 have hd:3≤(univ:Finset (Fin d)).card:=by simpa
 have a:=wh ((univ:Finset (Fin d)).card-1) (by omega)
  (h.next hd (mem_univ i)) (card_erase_of_mem (mem_univ i))
 have eqQ:tail ((yd (Fin d)).map (rest univ yc i)) (univ.erase i) k=
   tails (d-1) k:=by
  funext x
  rw [z7 (xo h.measurable (mem_univ i)),a]
  simp
 have eqB:(fun x=>loss (yd (Fin d)) univ yc x k)=L d k:=by
  funext x
  rw [h.loss_formula (by omega)]
  simp
 rw [←eqQ] at hQ
 rw [←eqB] at hB
 have hc':xk (univ:Finset (Fin d)).card c:=by simpa using hc
 simpa only [card_univ,Fintype.card_fin] using
  rp hm _ _ _ i (mem_univ _) k h.measurable hF hQ hB hc' ut ht
def scheduledPieces:Kind→Kind→ℕ
 | ⟨2,0,false⟩,⟨3,1,false⟩=>8
 | ⟨3,1,false⟩,⟨2,0,false⟩=>8
 | ⟨2,0,false⟩,⟨4,2,false⟩=>8
 | ⟨4,2,false⟩,⟨2,0,false⟩=>8
 | ⟨2,0,false⟩,⟨5,2,false⟩=>8
 | ⟨5,2,false⟩,⟨2,0,false⟩=>8
 | ⟨2,0,false⟩,⟨6,2,false⟩=>8
 | ⟨6,2,false⟩,⟨2,0,false⟩=>8
 | ⟨2,0,false⟩,⟨6,3,false⟩=>8
 | ⟨6,3,false⟩,⟨2,0,false⟩=>8
 | ⟨2,0,false⟩,⟨7,3,false⟩=>8
 | ⟨7,3,false⟩,⟨2,0,false⟩=>8
 | ⟨2,0,false⟩,⟨6,0,true⟩=>8
 | ⟨6,0,true⟩,⟨2,0,false⟩=>8
 | ⟨3,1,false⟩,⟨2,0,true⟩=>8
 | ⟨2,0,true⟩,⟨3,1,false⟩=>8
 | ⟨4,1,false⟩,⟨7,3,false⟩=>4
 | ⟨7,3,false⟩,⟨4,1,false⟩=>4
 | ⟨5,2,false⟩,⟨6,2,false⟩=>4
 | ⟨6,2,false⟩,⟨5,2,false⟩=>4
 | ⟨5,2,false⟩,⟨2,0,true⟩=>8
 | ⟨2,0,true⟩,⟨5,2,false⟩=>8
 | ⟨6,2,false⟩,⟨6,2,false⟩=>4
 | ⟨6,2,false⟩,⟨7,3,false⟩=>4
 | ⟨7,3,false⟩,⟨6,2,false⟩=>4
 | ⟨6,2,false⟩,⟨2,0,true⟩=>8
 | ⟨2,0,true⟩,⟨6,2,false⟩=>8
 | ⟨7,3,false⟩,⟨2,0,true⟩=>8
 | ⟨2,0,true⟩,⟨7,3,false⟩=>8
 | ⟨2,0,true⟩,⟨6,0,true⟩=>8
 | ⟨6,0,true⟩,⟨2,0,true⟩=>8
 | _,_=>1
def pieces (i j:Kind):ℕ:=
 if nodeK i=0 then 1 else scheduledPieces i j
lemma QD (i j:Kind):0<pieces i j:=by
 unfold pieces
 split
 ·decide
 ·unfold scheduledPieces
  split<;>decide
def directedInt (i j:Kind) (F Q B:ℤ→ℤ) (c u t:ℤ):ℤ:=
 if i.degree=2∧(nodeK i≠0∨j.degree=2) then 0
 else if nodeK i=0 then G-F t+2 else entry (pieces i j) F Q B i.degree c u t
structure TableRow (i:Kind) where
 Q:ℤ→ℤ
 B:ℤ→ℤ
 c:ℤ
def TableRow.Acc7 {i:Kind} (r:TableRow i):=
 3≤ i.degree→nodeK i≠0→
  yl r.Q (tails (i.degree-1) (nodeK i)) 6∧
  yl r.B (L i.degree (nodeK i)) 6∧xk i.degree r.c
lemma Q2 {i j:Kind} (di:2≤ i.degree) (r:TableRow i)
  (acc:r.Acc7) {w:Wit} {F:ℤ→ℤ} (hF:yl F yg 2)
  {U:ℝ→ℝ} {z u t:ℤ} (e:U (val z)=val u)
  (ut:3≤ i.degree→nodeK i≠0→u≤t)
  (ht:¬ (i.degree=2∧(nodeK i≠0∨j.degree=2))→
   val t≤threshold i.degree j.degree (val z) (cut (yq j w))):
  y7 w i j U (val z)≤val (directedInt i j F r.Q r.B r.c u t):=by
 unfold y7 directedInt
 split
 ·simp [val]
 ·next g=>
  have le:=ht g
  split
  ·rw [cdf_eq_real,show val (G-F t+2)=1 - val (F t-2) by
    norm_num [val,G];ring]
   exact sub_le_sub le_rfl ((hF t).1.trans (measureReal_mono (Set.Iic_subset_Iic.mpr le)))
  ·next nz=>
   have large:3≤ i.degree:=by
    by_contra! h
    exact g ⟨by omega,Or.inl nz⟩
   obtain ⟨q,b,c⟩:=acc large nz
   rw [e]
   exact kG (QD i j) large hF q b c (ut large nz) le
structure Line (d j:ℕ) where
 A:ℤ
 B:ℤ
def Line.Good {d j:ℕ} (l:Line d j):=
 let a:=(slope d j)⁻¹
 let b:=ya.corr d j/slope d j
 0≤a∧val (l.A-2)≤a∧a≤val (l.A+2)∧val (l.B-2)≤b∧b≤val (l.B+2)
lemma rZ {d j:ℕ} {l:Line d j} (h:l.Good) {z x:ℤ} {q:ℝ} (hx:val x≤q):
  val (loT l.A l.B x z)≤threshold d j (val z) q:=by
 obtain ⟨a,b,c,e,f⟩:=h
 apply (r1 a b c e f hx).trans_eq
 unfold threshold
 ring
end D7Q
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory ya
namespace DM
variable {ι κ:Type} [Fintype ι] [Fintype κ]
def y6 (e:ι ≃ κ):=MeasurableEquiv.piCongrLeft (fun _:κ=>ℝ) e
lemma zQ (e:ι ≃ κ):
  MeasurePreserving (y6 e) (yd ι) (yd κ):=
 measurePreserving_piCongrLeft (fun _:κ=>gaussianReal 0 1) e
omit [Fintype ι] [Fintype κ] in
lemma zP (e:ι ≃ κ) (z:ι→ℝ) (i:ι):
  y6 e z (e i)=z i:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:κ=>ℝ) e z i
lemma vq (e:ι ≃ κ) (z:ι→ℝ) (i:ι):
  yc (e i) (y6 e z)=yc i z:=by
 have h:∑ j,y6 e z j=∑ i,z i:=by
  rw [←e.sum_comp (y6 e z)]
  exact sum_congr rfl fun j _=>zP e z j
 unfold yc center yb
 rw [zP,h,Fintype.card_congr e]
lemma QW (e:ι ≃ κ) (z:ι→ℝ) (U:ℝ):
  count univ yc (fun _=>U) (y6 e z)=count univ yc (fun _=>U) z:=by
 unfold count
 rw [←e.sum_comp (fun j=> if yc j (y6 e z)≤U then (1:ℝ) else 0)]
 simp only [vq]
lemma QY (e:ι ≃ κ) (U:ℝ) (k:ℕ):
  loss (yd κ) univ yc U k=loss (yd ι) univ yc U k:=by
 unfold loss
 rw [card_univ,card_univ,Fintype.card_congr e,
←(zQ e).integral_comp (y6 e).measurableEmbedding]
 simp only [yO,QW]
variable [DecidableEq ι] [DecidableEq κ]
lemma QX (e:ι ≃ κ) (z:ι→ℝ) (i:ι) (U:ℝ):
  count (univ.erase (e i)) yc (fun _=>U) (y6 e z)=
   count (univ.erase i) yc (fun _=>U) z:=by
 unfold count
 refine sum_bij' (fun b _=>e.symm b) (fun a _=>e a) ?_ ?_ ?_ ?_ ?_
 ·intro b hb
  exact mem_erase.mpr ⟨fun h=>(mem_erase.mp hb).1 (e.symm_apply_eq.mp h),mem_univ _⟩
 ·intro a ha
  exact mem_erase.mpr ⟨e.injective.ne (mem_erase.mp ha).1,mem_univ _⟩
 ·exact fun b _=>e.apply_symm_apply b
 ·exact fun a _=>e.symm_apply_apply a
 ·intro b _
  have h:=vq e z (e.symm b)
  rw [e.apply_symm_apply] at h
  rw [h]
lemma zw (hd:3≤Fintype.card ι) (k:ℕ) (U T:ℝ) (i:ι):
  yV (yd ι) univ yc i U T k=
   1 - (gaussianReal 0 1).real (Set.Iic U) - loss (yd ι) univ yc U k -
   (yd ι).real (yH univ yc (fun _=>T) U k i):=by
 have h:=xN (show 2≤yb ι by
  exact_mod_cast (show 2≤Fintype.card ι by omega))
 have le:3≤(univ:Finset ι).card:=by simpa only [card_univ] using hd
 rw [vZ (T:=fun _=>T) U k le h.measurable (mem_univ i)
  (h.marginal i (mem_univ i)) (h.independent le (mem_univ i))]
 rfl
lemma rh (e:ι ≃ κ) (hd:3≤Fintype.card ι)
  (k:ℕ) (U T:ℝ) (i:ι):
  yV (yd ι) univ yc i U T k=
   yV (yd κ) univ yc (e i) U T k:=by
 have hd':3≤Fintype.card κ:=by rwa [←Fintype.card_congr e]
 have h:=xN (show 2≤yb κ by
  exact_mod_cast (show 2≤Fintype.card κ by omega))
 have ms:=zq (fun _=>T) U k h.measurable (mem_univ (e i))
 rw [zw hd,zw hd',QY e,
←(zQ e).measureReal_preimage ms.nullMeasurableSet]
 have eq:(y6 e) ⁻¹' (yH univ yc (fun _=>T) U k (e i))=
   yH univ yc (fun _=>T) U k i:=by
  ext z
  simp only [Set.mem_preimage,yH,Set.mem_ofPred_eq,vq,QX]
 rw [eq]
lemma rf {d:ℕ} (h:Fintype.card ι=d) (hd:3≤d)
  (k:ℕ) (U T:ℝ) (i:ι):
  yV (yd ι) univ yc i U T k=xW d k U T:=by
 have hp:0<d:=by omega
 let e:ι ≃ Fin d:=Fintype.equivFinOfCardEq h
 let f:=e.trans (Equiv.swap (e i) (⟨0,hp⟩:Fin d))
 have zero:f i=(⟨0,hp⟩:Fin d):=Equiv.swap_apply_left _ _
 rw [rh f (by omega),zero,xW,dif_pos hp]
end DM
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory DegreeSevenDeletion
open yn xT ya
namespace DM
def xO (d j a b:ℝ):ℝ:=
 (normal.prod normal).real {z | z.1≤a∧b<turn (Real.arccos (corr d j)) z}
lemma Qp {ι:Type} [Fintype ι] {u v:ι→ℝ} {d j:ℝ}
  (hu:∑ i,(u i)^2=1) (hv:∑ i,(v i)^2=1)
  (dot:∑ i,u i*v i=corr d j) (a b:ℝ):
  (yd ι).real {x | yE u x≤a∧b<yE v x}=xO d j a b:=by
 let t:=Real.arccos (corr d j)
 let R:Set (ℝ×ℝ):={z | z.1≤a∧b<z.2}
 have m:MeasurableSet R:=(measurableSet_le measurable_fst measurable_const).inter
  (measurableSet_lt measurable_const measurable_snd)
 have range:(corr d j)^2≤1:=by
  simpa only [hu,hv,one_mul,dot] using sum_mul_sq_le_sq_mul_sq univ u v
 have eq:∑ i,u i*v i=Real.cos t:=by
  rw [dot]
  exact (Real.cos_arccos (by nlinarith) (by nlinarith)).symm
 have h:=congrArg (fun μ:Measure (ℝ×ℝ)=>μ R) (Qs hu hv eq)
 rw [Measure.map_apply (zp ..) m,Measure.map_apply (zo ..) m] at h
 exact congrArg ENNReal.toReal h
lemma Qr {a b:ℝ} (le:a≤b):xO 2 2 a b=0:=by
 have one:corr 2 2=1:=by
  unfold corr
  rw [←pow_two,Real.sq_sqrt (by norm_num)]
  norm_num
 unfold xO
 rw [one,Real.arccos_one]
 have eq:{z:ℝ×ℝ | z.1≤a∧b<turn 0 z}=∅:=by
  ext z
  simp [turn]
  exact fun h=>h.trans le
 rw [eq,measureReal_empty]
lemma Xx {ι:Type} [Fintype ι] (j a:ι→ℝ) (q:ℝ):
  (∫ x,xf j a 0 q x ∂yd ι)=
   ∑ i,(yd ι).real {x | center x≤q∧a i<yS (j i) i x}:=by
 let E:=fun i=>{x | center x≤q∧a i<yS (j i) i x}
 let F:=fun i=>(E i).indicator (fun _=>(1:ℝ))
 have m (i:ι):MeasurableSet (E i):=by
  have c:Measurable (center (ι:=ι)):=by unfold center;fun_prop
  have n:Measurable (yS (j i) i):=by unfold yS;fun_prop
  exact (measurableSet_le c measurable_const).inter (measurableSet_lt measurable_const n)
 have y:∀i∈univ,Integrable (F i) (yd ι):=
  fun i _=>(integrable_const _).indicator (m i)
 have eq:xf j a 0 q=fun x=>∑ i,F i x:=by
  funext x
  unfold xf bracket
  rw [Nat.cast_zero,max_eq_right (xJ _ _ _ _)]
  by_cases h:center x≤q
  ·rw [if_pos h,←nsmul_one,←sum_const]
   unfold count
   rw [←sum_sub_distrib]
   apply sum_congr rfl
   intro i _
   by_cases b:yS (j i) i x≤a i
   ·simp [F,E,h,b,not_lt.mpr b]
   ·simp [F,E,h,b,lt_of_not_ge b]
  ·simp [F,E,h]
 rw [eq,integral_finsetSum _ y]
 exact sum_congr rfl fun i _=> integral_indicator_one (m i)
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
variable {Y K:Finset V} {x:V} {p:ℚ}
lemma Qq {d j:ℝ} (hd:2≤d) (hj:2≤j)
  (large:3≤d∨3≤j) (a b:ℝ):
  xO d j a b=
   ∫ z in Set.Iic a,gaussianPDFReal 0 1 z*
    (1 - cdf (gaussianReal 0 1) (threshold d j z b)):=by
 have sym:corr d j=corr j d:=by unfold corr;rw [add_comm,mul_comm]
 have sy:ya.slope d j=ya.slope j d:=by unfold ya.slope;rw [mul_comm,mul_comm (Real.sqrt d)]
 have norm:corr d j^2+ya.slope d j^2=1:=by
  rcases large with h|h
  ·exact vY d j h hj
  ·rw [sym,sy];exact vY j d h hd
 have pos:0<ya.slope d j:=by
  rcases large with h|h
  ·exact wf d j h hj
  ·rw [sy];exact wf j d h hd
 have sine:Real.sin (Real.arccos (corr d j))=ya.slope d j:=by
  rw [Real.sin_arccos,←eq_sub_of_add_eq' norm,Real.sqrt_sq pos.le]
 have cosine:Real.cos (Real.arccos (corr d j))=corr d j:=
  Real.cos_arccos (by nlinarith) (by nlinarith)
 let E:Set (ℝ×ℝ):={z | z.1≤a∧b<turn (Real.arccos (corr d j)) z}
 have tm:Measurable (turn (Real.arccos (corr d j))):=by unfold turn;fun_prop
 have m:MeasurableSet E:=(measurableSet_le measurable_fst measurable_const).inter
  (measurableSet_lt measurable_const tm)
 change ((gaussianReal 0 1).prod normal).real E=_
 rw [vb normal E m,←integral_indicator measurableSet_Iic]
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro z
 by_cases le:z≤a
 ·rw [Set.indicator_of_mem (show z∈Set.Iic a from le)]
  have h:{y | (z,y)∈E}=(Set.Iic (threshold d j z b))ᶜ:=by
   ext y
   simp only [Set.mem_ofPred_eq,E,le,true_and,turn,cosine,sine,Set.mem_compl_iff,
    Set.mem_Iic,not_le,threshold,div_lt_iff₀ pos]
   rw [sub_lt_iff_lt_add,mul_comm y,add_comm]
  dsimp only
  rw [h,measureReal_compl measurableSet_Iic,probReal_univ,cdf_eq_real]
 ·rw [Set.indicator_of_notMem (show z∉Set.Iic a from le)]
  simp [E,le]
lemma rB {ι:Type} [Fintype ι] [DecidableEq ι] (j a:ι→ℝ)
  (z:ℝ) (hd:2≤Fintype.card ι):
  yD j a 0 z=
   ∑ i,(1 - cdf (gaussianReal 0 1) (threshold (yb ι) (j i) z (a i))):=by
 let T:=fun i=>threshold (yb ι) (j i) z (a i)
 have dim:2≤yb ι:=by unfold yb;exact_mod_cast hd
 have m:=xN dim
 have eq (x:ι→ℝ):xe j a 0 (z,fun i=>yc i x)=
   ∑ i,(1 - if yc i x≤T i then (1:ℝ) else 0):=by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_one]
  unfold xe
  rw [Nat.cast_zero,max_eq_right (xJ _ _ _ _)]
  rfl
 let E (i:ι):={x | yc i x≤T i}
 have ms (i:ι):MeasurableSet (E i):=
  measurableSet_le (m.measurable i (mem_univ _)) measurable_const
 have it (i:ι):Integrable (fun x=> if yc i x≤T i then (1:ℝ) else 0) (yd ι):=by
  have eq':(fun x=> if yc i x≤T i then (1:ℝ) else 0)=
    (E i).indicator (fun _=>(1:ℝ)):=by
   funext x
   simp only [E,Set.indicator,Set.mem_ofPred_eq]
  rw [eq']
  exact (integrable_const (μ:=yd ι) (1:ℝ)).indicator (ms i)
 have each:∀i∈univ,Integrable (fun x=>
   1 - if yc i x≤T i then (1:ℝ) else 0) (yd ι):=
  fun i _=>(integrable_const _).sub (it i)
 unfold yD
 simp_rw [eq]
 rw [integral_finsetSum _ each]
 apply sum_congr rfl
 intro i _
 rw [integral_sub (integrable_const _) (it i),integral_const,probReal_univ,one_smul,cdf_eq_real,
←m.marginal i (mem_univ _),Measure.real,Measure.map_apply (m.measurable i (mem_univ _)) measurableSet_Iic]
 have h:=integral_indicator_one (μ:=yd ι) (ms i)
 simp only [Set.indicator,E,Set.mem_ofPred_eq,Pi.one_apply] at h
 rw [h]
 rfl
end DM
end
noncomputable section
open D7Norm Real MeasureTheory
namespace DM
def yM (f:ℝ→ℝ) (a:ℝ):Prop:=
 ∃V:ℝ→ℝ,xh f V∧∀x y,V y - V x≤a
def yA (f:ℝ→ℝ) (m a:ℝ):Prop:=
 (∀x,|f x|≤ m)∧yM f a
variable {f g:ℝ→ℝ} {m n a b:ℝ}
lemma yM.add (hf:yM f a) (hg:yM g b):
  yM (fun x=>f x+g x) (a+b):=by
 obtain ⟨V,cf,bf⟩:=hf
 obtain ⟨W,cg,bg⟩:=hg
 refine ⟨fun x=>V x+W x,?_,fun x y=>?_⟩
 ·intro x y le
  rw [show f y+g y - (f x+g x)=(f y-f x)+(g y-g x) by ring]
  exact (abs_add_le _ _).trans (by linarith only [cf x y le,cg x y le])
 ·linarith only [bf x y,bg x y]
lemma wK (inc:Monotone f) (bounds:∀x,a≤f x∧f x≤b):
  yM f (b-a):=by
 refine ⟨f,fun x y h=>?_,fun x y=> sub_le_sub (bounds y).2 (bounds x).1⟩
 exact (abs_of_nonneg (sub_nonneg.mpr (inc h))).le
lemma vz (dec:Antitone f) (bounds:∀x,a≤f x∧f x≤b):
  yM f (b-a):=by
 refine ⟨fun x=>-f x,fun x y h=>?_,fun x y=>?_⟩
 ·rw [abs_of_nonpos (sub_nonpos.mpr (dec h))]
  exact le_of_eq (by ring)
 ·linarith only [(bounds x).2,(bounds y).1]
lemma yM.sub_const (hf:yM f a) (c:ℝ):
  yM (fun x=>f x - c) a:=by
 obtain ⟨V,cf,bf⟩:=hf
 exact ⟨V,fun x y h=>by simpa only [sub_sub_sub_cancel_right] using cf x y h,bf⟩
lemma yA.prod (hf:yA f m a) (hg:yA g n b):
  yA (fun x=>f x*g x) (m*n) (n*a+m*b):=by
 obtain ⟨sf,V,cf,bf⟩:=hf
 obtain ⟨sg,W,cg,bg⟩:=hg
 have mm:=(abs_nonneg _).trans (sf 0)
 have nn:=(abs_nonneg _).trans (sg 0)
 refine ⟨fun x=>?_,fun x=>n*V x+m*W x,?_,fun x y=>?_⟩
 ·rw [abs_mul]
  exact mul_le_mul (sf x) (sg x) (abs_nonneg _) mm
 ·intro x y h
  rw [show f y*g y-f x*g x=g y*(f y-f x)+f x*(g y-g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (sg y) (cf x y h) (abs_nonneg _) nn,
   mul_le_mul (sf x) (cg x y h) (abs_nonneg _) mm]
 ·linarith only [mul_le_mul_of_nonneg_left (bf x y) nn,mul_le_mul_of_nonneg_left (bg x y) mm]
lemma yA.antitone (hf:yA f m a) (dec:Antitone g):
  yA (fun x=>f (g x)) m a:=by
 obtain ⟨sf,V,cf,bf⟩:=hf
 refine ⟨fun x=> sf (g x),fun x=>-V (g x),?_,fun x y=>?_⟩
 ·intro x y h
  rw [abs_sub_comm]
  linarith only [cf _ _ (dec h)]
 ·linarith only [bf (g y) (g x)]
lemma XA (inc:Monotone f) (range:∀x,0≤f x∧f x≤1):
  yA f 1 1:=by
 refine ⟨fun x=>?_,by simpa using wK inc range⟩
 rw [abs_of_nonneg (range x).1]
 exact (range x).2
lemma Xz (dec:Antitone f) (range:∀x,0≤f x∧f x≤1):
  yA f 1 1:=by
 refine ⟨fun x=>?_,by simpa using vz dec range⟩
 rw [abs_of_nonneg (range x).1]
 exact (range x).2
lemma vA (f:ℝ→ℝ) (k:ℝ)
  (l:yM (fun x=>f (min x k)) a)
  (r:yM (fun x=>f (max x k)) b):yM f (a+b):=by
 have e:(fun x=>f (min x k)+f (max x k) - f k)=f:=by
  funext x
  rcases le_total x k with h|h
  ·simp [min_eq_left h,max_eq_right h]
  ·simp [min_eq_right h,max_eq_left h]
 exact e ▸ (l.add r).sub_const (f k)
lemma phi_cap (x:ℝ):phi x≤4/10:=by
 rw [phi,pdf_bell]
 refine le_trans (mul_le_of_le_one_right (by positivity) ?_) scale_cap
 exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
lemma zF:yA phi (4/10) (8/10):=by
 have pos (x:ℝ):=phNN x
 have h {x y:ℝ} (sq:y^2≤x^2):phi x≤phi y:=by
  unfold phi
  rw [pdf_bell,pdf_bell]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [sq])) (by positivity)
 refine ⟨fun x=>by rw [abs_of_nonneg (pos x)];exact phi_cap x,?_⟩
 rw [show (8/10:ℝ)=(4/10-0)+(4/10-0) by norm_num]
 apply vA phi 0
 ·apply wK _ (fun x=>⟨pos _,phi_cap _⟩)
  intro x y le
  apply h
  have hh:min x 0≤ min y 0:=min_le_min le le_rfl
  exact sq_le_sq.mpr (by
   rw [abs_of_nonpos (min_le_right _ _),abs_of_nonpos (min_le_right _ _)]
   exact neg_le_neg hh)
 ·apply vz _ (fun x=>⟨pos _,phi_cap _⟩)
  intro x y le
  exact h (pow_le_pow_left₀ (le_max_right _ _) (max_le_max le le_rfl) 2)
def dPhi (x:ℝ):=-x*phi x
lemma xK (x:ℝ):HasDerivAt dPhi ((x^2-1)*phi x) x:=by
 unfold dPhi
 convert! ((hasDerivAt_id' x).neg.mul (yN x)) using 1
 simp only [Pi.neg_apply]
 ring
lemma v5 {x y:ℝ} (lt:x<y):
  ∃t∈Set.Ioo x y,(t^2-1)*phi t*(y-x)=dPhi y-dPhi x:=by
 have co:Continuous dPhi:=
  continuous_iff_continuousAt.mpr (fun z=>(xK z).continuousAt)
 obtain ⟨t,ht,h⟩:=exists_hasDerivAt_eq_slope dPhi (fun z=>(z^2-1)*phi z)
  lt co.continuousOn (fun z _=>xK z)
 exact ⟨t,ht,(eq_div_iff (sub_pos.mpr lt).ne').mp h⟩
lemma wv {x y:ℝ} (le:x≤y) (side:y≤-1∨1≤x):
  dPhi x≤dPhi y:=by
 rcases le.eq_or_lt with e|lt
 ·exact e ▸ le_rfl
 obtain ⟨t,ht,h⟩:=v5 lt
 have z:0≤t^2-1:=by
  rcases side with h|h
  ·nlinarith only [ht.2,h]
  ·nlinarith only [ht.1,h]
 exact sub_nonneg.mp (h ▸ mul_nonneg (mul_nonneg z (phNN t)) (sub_nonneg.mpr lt.le))
lemma wZ {x y:ℝ} (le:x≤y) (l:-1≤x) (r:y≤1):
  dPhi y≤dPhi x:=by
 rcases le.eq_or_lt with e|lt
 ·exact e ▸ le_rfl
 obtain ⟨t,ht,h⟩:=v5 lt
 have z:t^2-1≤0:=by
  nlinarith only [l.trans ht.1.le,ht.2.le.trans r]
 have zz:=mul_nonpos_of_nonpos_of_nonneg
  (mul_nonpos_of_nonpos_of_nonneg z (phNN t)) (sub_nonneg.mpr lt.le)
 exact sub_nonpos.mp (h.ge.trans zz)
lemma wu:dPhi (-1)≤1/4∧-(1/4)≤dPhi 1:=by
 have h:=mul_le_mul scale_cap zd (exp_pos _).le (by norm_num)
 unfold dPhi phi
 rw [pdf_bell,pdf_bell,wR]
 simp only [bell,one_pow,neg_neg,one_mul,neg_mul]
 constructor<;>linarith only [h]
lemma w0 {x:ℝ} (hx:x≤-1):
  0≤dPhi x∧dPhi x≤1/4:=
 ⟨mul_nonneg (by linarith only [hx]) (phNN x),
  (wv hx (Or.inl le_rfl)).trans wu.1⟩
lemma w1 {x:ℝ} (hx:1≤x):
  -(1/4)≤dPhi x∧dPhi x≤0:=
 ⟨wu.2.trans (wv hx (Or.inr le_rfl)),
  mul_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) (phNN x)⟩
lemma y8 (x:ℝ):-(1/4)≤dPhi x∧dPhi x≤1/4:=by
 rcases le_total x (-1) with l|l
 ·exact ⟨(by norm_num:-(1/4:ℝ)≤0).trans (w0 l).1,(w0 l).2⟩
 rcases le_total 1 x with r|r
 ·exact ⟨(w1 r).1,(w1 r).2.trans (by norm_num)⟩
 exact ⟨wu.2.trans (wZ r l le_rfl),(wZ l le_rfl r).trans wu.1⟩
lemma w4:yA dPhi (1/4) 1:=by
 refine ⟨fun x=>abs_le.mpr (y8 x),?_⟩
 rw [show (1:ℝ)=(1/4-0)+((1/4- -(1/4))+(0- -(1/4))) by norm_num]
 apply vA dPhi (-1)
 ·apply wK _ (fun _=>w0 (min_le_right _ _))
  exact fun _ _ le=>wv (min_le_min le le_rfl) (Or.inl (min_le_right _ _))
 apply vA (fun x=>dPhi (max x (-1))) 1
 ·apply vz _ (fun _=>y8 _)
  exact fun _ _ le=>wZ (max_le_max (min_le_min le le_rfl) le_rfl)
   (le_max_right _ _) (max_le (min_le_right _ _) (by norm_num))
 ·have e (x:ℝ):max (max x 1) (-1)=max x 1:=
   max_eq_left ((by norm_num:(-1:ℝ)≤1).trans (le_max_right _ _))
  simp only [e]
  apply wK _ (fun _=>w1 (le_max_right _ _))
  exact fun _ _ le=>wv (max_le_max le le_rfl) (Or.inr (le_max_right _ _))
lemma XD {ι:Type*} (s:Finset ι) {f:ι→ℝ→ℝ} {c:ι→ℝ}
  (h:∀i,yA (f i) m a) (hc:∀i∈s,0≤c i)
  (total:∑ i∈s,c i≤6) (hm:0≤ m) (ha:0≤a):
  yA (fun x=>∑ i∈s,c i*f i x) (6*m) (6*a):=by
 choose V hv using fun i=>(h i).2
 refine ⟨fun x=>?_,fun x=>∑ i∈s,c i*V i x,?_,fun x y=>?_⟩
 ·apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right total hm)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (hc i hi)]
  exact mul_le_mul_of_nonneg_left ((h i).1 x) (hc i hi)
 ·intro x y le
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [←mul_sub,←mul_sub,abs_mul,abs_of_nonneg (hc i hi)]
  exact mul_le_mul_of_nonneg_left ((hv i).1 x y le) (hc i hi)
 ·refine le_trans ?_ (mul_le_mul_of_nonneg_right total ha)
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left ((hv i).2 x y) (hc i hi)
lemma vV {ι:Type*} (s:Finset ι)
  {c:ι→ℝ} {B T:ι→ℝ→ℝ} {D:ℝ→ℝ}
  (coeff:∀i∈s,0≤c i) (sum:∑ i∈s,c i≤6)
  (dec:∀i,Antitone (T i)) (prob:∀i,Antitone (B i))
  (range:∀i x,0≤B i x∧B i x≤1)
  (repr:∀x,D x=∑ i∈s,c i*(phi (T i x)*B i x)):
  yA D (24/10) (72/10):=by
 have h (i:ι):=
  (zF.antitone (dec i)).prod (Xz (prob i) (range i))
 rw [funext repr]
 have v:=XD s h coeff sum (by norm_num) (by norm_num)
 norm_num at v ⊢
 exact v
lemma zY {H D:ℝ→ℝ} (der:∀x,HasDerivAt H (D x) x)
  (inc:Monotone H) (range:∀x,0≤H x∧H x≤1)
  (bounds:yA D (24/10) (72/10))
  {u v:ℝ} (upper:u≤v) (limit:v≤1):
  (∫ x in Set.Iic u,phi x*H x)≤
   yI (fun x=>phi x*H x) v+757/10000000:=by
 obtain ⟨V,control,total⟩:=
  (w4.prod (XA inc range)).2.add (zF.prod bounds).2
 apply r9 (g:=fun x=>phi x*H x) (fun x=>(yN x).mul (der x))
  control upper limit
 ·linarith only [total (v-7) v]
 ·exact fun x=>⟨mul_nonneg (phNN x) (range x).1,
   mul_le_of_le_one_right (phNN x) (range x).2⟩
end DM
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset DM yn
namespace ya
variable {ι Ω:Type*} [DecidableEq ι]
def gate (I:Finset ι) (U:ι→ℝ) (k:ℕ) (i:ι):Set (ι→ℝ):=
 {y | (k:ℝ)≤count (I.erase i) (fun j (y:ι→ℝ)=>y j) (fun j=>ye I.card (U j) (U i)) y}
def xr (I:Finset ι) (R:ι→Ω→ℝ) (U:ι→ℝ) (k:ℕ) (i:ι) (t:ℝ):Set Ω:=
 (R i ⁻¹' Set.Iic t)∩(rest I R i ⁻¹' gate I U k i)
lemma va (I:Finset ι) (U:ι→ℝ) (k:ℕ) (i:ι):
  MeasurableSet (gate I U k i):=
 measurableSet_le measurable_const (xC (I.erase i) (fun j (y:ι→ℝ)=>y j)
  (fun j _=>ye I.card (U j) (U i)) (fun j _=> measurable_pi_apply j)
  (fun _ _=> measurable_const))
private lemma zT {d x y:ℝ} (u:ℝ) (h:x≤y):
  ye d u x≤ye d u y:=
 mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)
lemma rJ {I:Finset ι} {R:ι→Ω→ℝ} {U:ι→ℝ} {k:ℕ} {ω:Ω}
  (hd:3≤I.card) {i:ι} (hi:i∈I) (s:R i ω≤U i)
  (c:(k:ℝ)<count I R U ω):rest I R i ω∈gate I U k i:=by
 have low:(k:ℝ)≤count (I.erase i) R U ω:=by
  have a:count (I.erase i) R U ω+1=count I R U ω:=by
   unfold count
   simpa only [if_pos s] using sum_erase_add I
    (fun j=> if R j ω≤U j then (1:ℝ) else 0) hi
  rw [←a,yx] at c
  rw [yx]
  exact_mod_cast Nat.le_of_lt_succ (show k<((I.erase i).filter fun j=>R j ω≤U j).card+1
   by exact_mod_cast c)
 apply le_trans low
 unfold count
 apply sum_le_sum
 intro j hj
 by_cases below:R j ω≤U j
 ·have dim:(3:ℝ)≤I.card:=by exact_mod_cast hd
  have h:=((wd dim _ _ _).mpr below).trans (zT (U j) s)
  simp only [rest,hj,if_true,below,h,le_refl]
 ·simp only [if_neg below]
  split<;>norm_num
lemma rI {I:Finset ι} {R:ι→Ω→ℝ} {U:ι→ℝ} {k:ℕ} {ω:Ω}
  (hd:3≤I.card) {i:ι} (s:U i<R i ω)
  (c:count I R U ω<(k:ℝ)):rest I R i ω∉gate I U k i:=by
 intro yes
 apply c.not_ge
 refine le_trans yes ?_
 rw [yx,yx]
 apply Nat.cast_le.mpr
 apply card_le_card
 intro j hj
 obtain ⟨mem,below⟩:=mem_filter.mp hj
 have dim:(3:ℝ)≤I.card:=by exact_mod_cast hd
 simp only [rest,mem,if_true] at below
 exact mem_filter.mpr ⟨(mem_erase.mp mem).2,(wd dim _ _ _).mp
  (below.trans (zT (U j) s.le))⟩
lemma Xk {I:Finset ι} {R:ι→Ω→ℝ} {U T:ι→ℝ}
  (hd:3≤I.card) (k:ℕ) (ω:Ω)
  (ord:(∀i∈I,T i≤U i)∨(∀i∈I,U i≤T i)):
  bracket I R T k ω - bracket I R U k ω≤
   ∑ i∈I,((xr I R U k i (U i)).indicator (1:Ω→ℝ) ω -
    (xr I R U k i (T i)).indicator (1:Ω→ℝ) ω):=by
 classical
 let C:=count I R U ω
 let N:=count I R T ω
 let H (i:ι) (t:ℝ):=(xr I R U k i t).indicator (1:Ω→ℝ) ω
 have val (i:ι) (t:ℝ):
   H i t=if R i ω≤t∧rest I R i ω∈gate I U k i then 1 else 0:=by
  simp [H,xr,Set.indicator]
 change (I.card:ℝ) - max (k:ℝ) N - ((I.card:ℝ) - max (k:ℝ) C)≤
  ∑ i∈I,(H i (U i)-H i (T i))
 by_cases cases1:(k:ℝ)<C∨(k:ℝ)=C∧(∀i∈I,U i≤T i)
 ·have enough:(k:ℝ)≤C:=cases1.elim le_of_lt (fun h=>h.1.le)
  rw [max_eq_right enough]
  refine le_trans (b:=C-N) (by linarith only [le_max_right (k:ℝ) N]) ?_
  unfold C N count
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rw [val,val]
  by_cases gateYes:rest I R i ω∈gate I U k i
  ·simp [gateYes]
  simp only [gateYes,and_false,if_false,sub_zero]
  by_cases s:R i ω≤U i
  ·have ut:=(cases1.resolve_left (fun lt=>gateYes (rJ hd hi s lt))).2 i hi
   simp [s,s.trans ut]
  simp only [if_neg s]
  split<;>norm_num
 ·have low:C≤(k:ℝ):=le_of_not_gt (fun gt=>cases1 (Or.inl gt))
  rw [max_eq_left low]
  refine le_trans (b:=0) (by linarith only [le_max_left (k:ℝ) N]) ?_
  apply sum_nonneg
  intro i hi
  rw [val,val]
  by_cases gateYes:rest I R i ω∈gate I U k i
  ·simp only [gateYes,and_true]
   by_cases s:R i ω≤U i
   ·rw [if_pos s];split<;>norm_num
   have equal:(k:ℝ)=C:=
    (low.eq_or_lt.resolve_right (fun lt=>rI hd (lt_of_not_ge s) lt gateYes)).symm
   have tu:=ord.resolve_right (fun all=>cases1 (Or.inr ⟨equal,all⟩))
   simp [s,not_le.mpr ((tu i hi).trans_lt (lt_of_not_ge s))]
  simp [gateYes]
variable [Fintype ι] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {I:Finset ι} {R:ι→Ω→ℝ}
def yR (μ:Measure Ω) (I:Finset ι) (R:ι→Ω→ℝ)
  (U:ι→ℝ) (k:ℕ) (i:ι):ℝ:=μ.real (rest I R i ⁻¹' gate I U k i)
omit [Fintype ι] in
lemma rK (U:ι→ℝ) (k:ℕ) (i:ι):
  0≤yR μ I R U k i∧yR μ I R U k i≤1:=
 ⟨measureReal_nonneg,measureReal_le_one⟩
lemma yf.hit_moment (h:yf μ I R) (hd:3≤I.card)
  (U:ι→ℝ) (k:ℕ) {i:ι} (hi:i∈I) (t:ℝ):
  Integrable ((xr I R U k i t).indicator (1:Ω→ℝ)) μ∧
  (∫ ω,(xr I R U k i t).indicator (1:Ω→ℝ) ω ∂μ)=
   cdf normal t*yR μ I R U k i:=by
 have m:MeasurableSet (xr I R U k i t):=
  (measurableSet_Iic.preimage (h.measurable i hi)).inter
   ((va I U k i).preimage (xo h.measurable hi))
 refine ⟨(integrable_const _).indicator m,?_⟩
 rw [integral_indicator_one m,xr,yR,cdf_eq_real,Measure.real,Measure.real,Measure.real,
  (h.independent hd hi).measure_inter_preimage_eq_mul _ _ measurableSet_Iic (va I U k i),
  ENNReal.toReal_mul,←Measure.map_apply (h.measurable i hi) measurableSet_Iic,h.marginal i hi]
lemma yf.support (h:yf μ I R) (hd:3≤I.card)
  (k:ℕ) {U T:ι→ℝ} (ord:(∀i∈I,T i≤U i)∨(∀i∈I,U i≤T i)):
  (∫ ω,bracket I R T k ω ∂μ) - (∫ ω,bracket I R U k ω ∂μ)≤
   ∑ i∈I,yR μ I R U k i*(cdf normal (U i) - cdf normal (T i)):=by
 have hi (i:ι) (hi:i∈I):=(h.hit_moment hd U k hi (U i)).1.sub
  (h.hit_moment hd U k hi (T i)).1
 rw [←integral_sub (xl T k h.measurable)
  (xl U k h.measurable)]
 apply le_trans (integral_mono ((xl T k h.measurable).sub
  (xl U k h.measurable)) (integrable_finsetSum _ hi)
  (fun ω=>Xk hd k ω ord))
 rw [integral_finsetSum _ hi]
 apply le_of_eq
 apply sum_congr rfl
 intro i mem
 have hu:=h.hit_moment hd U k mem (U i)
 have ht:=h.hit_moment hd U k mem (T i)
 simp only [Pi.sub_apply]
 rw [integral_sub hu.1 ht.1,hu.2,ht.2]
 ring
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset DM yn Filter
open scoped Topology
namespace ya
variable {ι Ω:Type*} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {I:Finset ι} {R:ι→Ω→ℝ}
lemma yf.gate_cont (h:yf μ I R) (hd:3≤I.card)
  {T:ℝ→ι→ℝ} (cont:∀j,Continuous (fun z=>T z j))
  (k:ℕ) {i:ι} (hi:i∈I):
  Continuous (fun z=>yR μ I R (T z) k i):=by
 let S:=rest I R i
 let E:=fun z=>S ⁻¹' gate I (T z) k i
 let F:=fun z=>(E z).indicator (1:Ω→ℝ)
 let q (z:ℝ) (j:ι):=ye I.card (T z j) (T z i)
 have m (z:ℝ):MeasurableSet (E z):=
  (va _ _ _ _).preimage (xo h.measurable hi)
 have co (j:ι):Continuous (fun z=>q z j):=by
  have cj:=cont j
  have ci:=cont i
  unfold q ye
  fun_prop
 have eq (z:ℝ):yR μ I R (T z) k i=∫ ω,F z ω ∂μ:=
  (integral_indicator_one (m z)).symm
 simp_rw [eq]
 apply continuous_iff_continuousAt.mpr
 intro z
 refine continuousAt_of_dominated (bound:=fun _=>(1:ℝ))
  (Eventually.of_forall (fun x=>(measurable_const.indicator (m x)).aestronglyMeasurable))
  (Eventually.of_forall (fun x=>ae_of_all _ (fun ω=>?_))) (integrable_const _) ?_
 ·by_cases a:ω∈E x<;> simp [F,a]
 have nex:=h.next hd hi
 have good:∀ᵐ ω ∂μ,∀j∈I.erase i,S ω j≠q z j:=by
  rw [eventually_all_finset]
  intro j hj
  have zero:(μ.map (fun ω=>S ω j)) {q z j}=0:=by
   rw [nex.marginal j hj]
   have:=nullSingletonClass_gaussianReal (μ:=0) (by norm_num:(1:NNReal)≠0)
   exact measure_singleton _
  rw [Measure.map_apply (nex.measurable j hj) (measurableSet_singleton _)] at zero
  rw [ae_iff]
  simpa only [Set.preimage,Set.mem_singleton_iff,ne_eq,not_not] using zero
 filter_upwards [good] with ω neq
 have same:∀ᶠ y in 𝓝 z,∀j∈I.erase i,(S ω j≤q y j↔S ω j≤q z j):=by
  rw [eventually_all_finset]
  intro j hj
  rcases lt_or_gt_of_ne (neq j hj) with lt|gt
  ·exact ((co j).continuousAt.eventually_const_lt lt).mono
    (fun y hy=> iff_of_true hy.le lt.le)
  ·exact ((co j).continuousAt.eventually_lt_const gt).mono
    (fun y hy=> iff_of_false hy.not_ge gt.not_ge)
 apply (continuousAt_const (y:=F z ω)).congr
 filter_upwards [same] with y hy
 have ce:count (I.erase i) (fun j (r:ι→ℝ)=>r j) (q y) (S ω)=
      count (I.erase i) (fun j (r:ι→ℝ)=>r j) (q z) (S ω):=by
  exact sum_congr rfl (fun j hj=>by simp only [hy j hj])
 have he:ω∈E y↔ω∈E z:=by
  unfold E gate
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]
  rw [show (fun j=>ye I.card (T y j) (T y i))=q y from rfl,ce]
 by_cases mem:ω∈E z<;> simp [F,he,mem]
omit [Fintype ι] [DecidableEq ι] in
lemma re {F:ℝ→ℝ} {B Q:ι→ℝ→ℝ} {x:ℝ} {D:ι→ℝ}
  (supporting:∀a b,F b - F a≤∑ i∈I,B i a*(Q i b-Q i a))
  (cont:∀i∈I,ContinuousAt (B i) x)
  (der:∀i∈I,HasDerivAt (Q i) (D i) x):
  HasDerivAt F (∑ i∈I,B i x*D i) x:=by
 let A (a y:ℝ):=∑ i∈I,B i a*_root_.slope (Q i) x y
 let C:=∑ i∈I,B i x*D i
 have lx:Tendsto (fun y=>A x y) (𝓝[≠] x) (𝓝 C):=
  tendsto_finsetSum I (fun i hi=>(der i hi).tendsto_slope.const_mul (B i x))
 have ly:Tendsto (fun y=>A y y) (𝓝[≠] x) (𝓝 C):=by
  apply tendsto_finsetSum
  intro i hi
  exact ((cont i hi).tendsto.mono_left nhdsWithin_le_nhds).mul (der i hi).tendsto_slope
 have small:=lx.min ly
 have large:=lx.max ly
 rw [min_self] at small
 rw [max_self] at large
 have both (y:ℝ):min (A x y) (A y y)≤_root_.slope F x y∧
   _root_.slope F x y≤ max (A x y) (A y y):=by
  have eq (a:ℝ):
    A a y=(∑ i∈I,B i a*(Q i y-Q i x))/(y-x):=by
   simp only [A,slope_def_field,←mul_div_assoc,Finset.sum_div]
  rw [eq,eq,slope_def_field]
  have l:∑ i∈I,B i y*(Q i y-Q i x)≤F y - F x:=by
   have h:=supporting y x
   rw [show (∑ i∈I,B i y*(Q i x-Q i y))=-(∑ i∈I,B i y*(Q i y-Q i x)) by
    rw [←Finset.sum_neg_distrib];exact sum_congr rfl (fun _ _=>by ring)] at h
   linarith only [h]
  have u:=supporting x y
  rcases le_total x y with h|h
  ·exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_right l (sub_nonneg.mpr h)),
    (div_le_div_of_nonneg_right u (sub_nonneg.mpr h)).trans (le_max_left _ _)⟩
  ·exact ⟨(min_le_left _ _).trans (div_le_div_of_nonpos_of_le (sub_nonpos.mpr h) u),
    (div_le_div_of_nonpos_of_le (sub_nonpos.mpr h) l).trans (le_max_right _ _)⟩
 exact hasDerivAt_iff_tendsto_slope.mpr
  (tendsto_of_tendsto_of_tendsto_of_le_of_le small large
   (fun y=>(both y).1) (fun y=>(both y).2))
omit [Fintype ι] in
lemma rH {T:ℝ→ι→ℝ} (anti:∀j,Antitone (fun z=>T z j))
  (k:ℕ) (i:ι) (hd:3≤I.card):
  Antitone (fun z=>yR μ I R (T z) k i):=by
 intro x y le
 refine measureReal_mono ?_
 intro ω h
 simp only [Set.mem_preimage,gate,Set.mem_ofPred_eq] at h ⊢
 apply le_trans h
 apply xI
 intro j _
 have d:(3:ℝ)≤I.card:=by exact_mod_cast hd
 refine ((wd d _ _ _).mpr (anti j le)).trans ?_
 exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (anti i le)) (by positivity)
lemma yf.star_deriv (h:yf μ I R) (hd:3≤I.card)
  {T:ℝ→ι→ℝ} (cont:∀j,Continuous (fun z=>T z j))
  (anti:∀j,Antitone (fun z=>T z j)) (k:ℕ) {x:ℝ} {D:ι→ℝ}
  (der:∀i∈I,HasDerivAt (fun z=>1-cdf normal (T z i)) (D i) x):
  HasDerivAt (fun z=>∫ ω,bracket I R (T z) k ω ∂μ)
   (∑ i∈I,yR μ I R (T x) k i*D i) x:=by
 apply re (B:=fun i z=>yR μ I R (T z) k i)
  (Q:=fun i z=>1-cdf normal (T z i)) _
  (fun _ hi=>(h.gate_cont hd cont k hi).continuousAt) der
 intro a b
 have ord:(∀i∈I,T b i≤T a i)∨(∀i∈I,T a i≤T b i):=by
  rcases le_total a b with le|le
  ·exact Or.inl (fun i _=>anti i le)
  ·exact Or.inr (fun i _=>anti i le)
 exact (h.support hd k ord).trans_eq (sum_congr rfl (fun _ _=>by ring))
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset DM yn
open Real D7Norm
namespace ya
def beta (d j:ℝ):=corr d j/slope d j
lemma wk {d j:ℝ} (h:3≤d∧2≤j∨2≤d∧3≤j):
  0≤beta d j∧beta d j≤6:=by
 have hd:2≤d:=by rcases h with h|h<;>linarith [h.1]
 have hj:2≤j:=by rcases h with h|h<;>linarith [h.2]
 have a:0<d:=by linarith
 have b:0<j:=by linarith
 have pos:0< slope d j:=by
  rcases h with h|h
  ·exact wf d j h.1 hj
  ·rw [show slope d j=slope j d by unfold slope;rw [mul_comm,mul_comm (√d)]]
   exact wf j d h.2 hd
 refine ⟨div_nonneg (by unfold corr;positivity) pos.le,(div_le_iff₀ pos).mpr ?_⟩
 unfold corr slope
 rw [←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
 have bound {x y:ℝ} (hx:3≤x) (hy:2≤y):
   √(y-1)+√(x-1)≤6*(√(x-1)*√(y-1)-1):=by
  have l:7/5≤√(x-1):=
   le_of_sq_le_sq (by rw [sq_sqrt (by linarith)];linarith only [hx]) (by positivity)
  have r:1≤√(y-1):=
   le_of_sq_le_sq (by rw [sq_sqrt (by linarith)];linarith only [hy]) (by positivity)
  linarith only [l,r,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
 rcases h with h|h
 ·exact bound h.1 hj
 ·linarith only [bound h.2 hd]
lemma wG {d j:ℝ} (a:ℝ) (h:3≤d∧2≤j∨2≤d∧3≤j):
  Antitone (fun z=>threshold d j z a):=by
 intro z w le
 simp only [threshold,sub_div,mul_div_right_comm (corr d j)]
 exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left le (wk h).1)
lemma xz (x:ℝ):HasDerivAt (fun z=>cdf normal z) (phi x) x:=by
 have eq:(fun z=>cdf normal z)=
   fun z=>1/2+(1/√(2*π))*∫ y in (0:ℝ)..z,bell y:=funext xq
 rw [eq,phi,pdf_bell]
 have e:=intervalIntegral.integral_hasDerivAt_right
  (xV.intervalIntegrable (μ:=volume) 0 x)
  xV.aestronglyMeasurable.stronglyMeasurableAtFilter xV.continuousAt
 exact (e.const_mul _).const_add _
lemma zu (d j a z:ℝ):
  HasDerivAt (fun y=>1-cdf normal (threshold d j y a))
   (beta d j*phi (threshold d j z a)) z:=by
 have e:HasDerivAt (fun y=>threshold d j y a) (-beta d j) z:=by
  unfold threshold beta
  convert! ((((hasDerivAt_id' z).const_mul (corr d j)).const_sub a).div_const (slope d j)) using 1
  ring
 convert! ((xz _).comp z e).const_sub 1 using 1
 ring
lemma Q6 {j:ℝ} (a:ℝ) {u v:ℝ} (hj:3≤j)
  (upper:u≤v) (limit:v≤1):
  (∫ z in Set.Iic u,gaussianPDFReal 0 1 z*(1-cdf (gaussianReal 0 1) (threshold 2 j z a)))≤
   yI (fun z=>gaussianPDFReal 0 1 z*(1-cdf (gaussianReal 0 1) (threshold 2 j z a))) v
+757/10000000:=by
 have dim:3≤(2:ℝ)∧2≤j∨(2:ℝ)≤2∧3≤j:=Or.inr ⟨le_rfl,hj⟩
 have dec:=wG a dim
 refine zY (fun x=>zu 2 j a x) ?_ ?_ ?_ upper limit
 ·exact fun x y h=> sub_le_sub le_rfl (monotone_cdf _ (dec h))
 ·intro x
  exact ⟨sub_nonneg.mpr (cdf_le_one _ _),sub_le_self _ (cdf_nonneg _ _)⟩
 ·refine vV (univ:Finset Unit)
   (c:=fun _=>beta 2 j) (B:=fun _ _=>1) (T:=fun _ z=>threshold 2 j z a)
   (fun _ _=>(wk dim).1) ?_ (fun _=>dec) (fun _ _ _ _=>le_rfl)
   (fun _ _=>⟨zero_le_one,le_rfl⟩) ?_
  ·simpa using (wk dim).2
  ·intro x
   simp
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def y4 (j a:ι→ℝ) (z:ℝ) (i:ι):=threshold (yb ι) (j i) z (a i)
omit [DecidableEq ι] in
lemma w8 (j a:ι→ℝ) (k:ℕ):
  yD j a k=fun z=>∫ x,bracket univ yc (y4 j a z) k x ∂yd ι:=by
 funext z
 simp only [yD,xe,bracket,card_univ]
 rfl
omit [DecidableEq ι] in
lemma zg (j a:ι→ℝ) (k:ℕ) (hk:k≤Fintype.card ι) (z:ℝ):
  0≤yD j a k z∧yD j a k z≤yb ι:=by
 rw [w8]
 have hR (i:ι) (_:i∈(univ:Finset ι)):Measurable (yc i):=by
  unfold yc center
  fun_prop
 have hk':(k:ℝ)≤(univ:Finset ι).card:=by rw [card_univ];exact_mod_cast hk
 constructor
 ·apply integral_nonneg
  intro x
  exact sub_nonneg.mpr (max_le hk' (xZ _ _ _ _))
 ·apply le_trans (b:=∫ _x,yb ι ∂yd ι)
  ·apply integral_mono (xl _ _ hR) (integrable_const _)
   intro x
   unfold bracket
   rw [card_univ]
   exact sub_le_self _ ((Nat.cast_nonneg k).trans (le_max_left _ _))
  ·simp
omit [DecidableEq ι] in
lemma rD (j a:ι→ℝ) (k:ℕ) (dim:3≤yb ι) (hj:∀i,2≤j i):
  Monotone (yD j a k):=by
 rw [w8]
 have hR (i:ι) (_:i∈(univ:Finset ι)):Measurable (yc i):=by
  unfold yc center
  fun_prop
 intro x y xy
 apply integral_mono (xl _ _ hR) (xl _ _ hR)
 intro ω
 apply sub_le_sub le_rfl
 exact max_le_max le_rfl (xI yc
  (fun i _=>wG (a i) (Or.inl ⟨dim,hj i⟩) xy) ω)
def wy (j a:ι→ℝ) (k:ℕ) (x:ℝ):=
 ∑ i,yR (yd ι) univ yc (y4 j a x) k i*
  (beta (yb ι) (j i)*phi (y4 j a x i))
lemma rC (j a:ι→ℝ) (k:ℕ) (hd:3≤Fintype.card ι)
  (hj:∀i,2≤j i) (x:ℝ):HasDerivAt (yD j a k) (wy j a k x) x:=by
 have dim:3≤yb ι:=by unfold yb;exact_mod_cast hd
 have h:=xN (show 2≤yb ι by linarith)
 rw [w8]
 exact h.star_deriv (by simpa only [card_univ] using hd)
  (T:=y4 j a) (fun i=>by unfold y4 threshold;fun_prop)
  (fun i=>wG (a i) (Or.inl ⟨dim,hj i⟩)) k
  (D:=fun i=>beta (yb ι) (j i)*phi (y4 j a x i))
  (fun _ _=>zu _ _ _ _)
lemma rE (j a:ι→ℝ) (k:ℕ) (hd:3≤Fintype.card ι)
  (hj:∀i,2≤j i):
  yA (fun x=>wy j a k x/yb ι) (24/10) (72/10):=by
 have dim:3≤yb ι:=by unfold yb;exact_mod_cast hd
 have pos:0<yb ι:=by linarith
 have dec (i:ι):Antitone (fun x=>y4 j a x i):=
  wG (a i) (Or.inl ⟨dim,hj i⟩)
 have cap (i:ι):=wk (d:=yb ι) (j:=j i) (Or.inl ⟨dim,hj i⟩)
 refine vV univ (c:=fun i=>beta (yb ι) (j i)/yb ι)
  (T:=fun i x=>y4 j a x i)
  (B:=fun i x=>yR (yd ι) univ yc (y4 j a x) k i)
  (fun i _=>div_nonneg (cap i).1 pos.le) ?_ dec
  (fun i=>rH (T:=y4 j a) dec k i (by simpa only [card_univ] using hd))
  (fun i x=>rK _ k i) ?_
 ·rw [←Finset.sum_div,(div_le_iff₀ pos)]
  apply le_trans (b:=∑ _:ι,(6:ℝ)) (sum_le_sum (fun i _=>(cap i).2))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
 ·intro x
  rw [wy,Finset.sum_div]
  exact sum_congr rfl (fun _ _=>by ring)
lemma rA (j a:ι→ℝ) (k:ℕ) {u v:ℝ}
  (hd:3≤Fintype.card ι) (hj:∀i,2≤j i) (hk:k≤Fintype.card ι)
  (upper:u≤v) (limit:v≤1):
  (∫ z in Set.Iic u,gaussianPDFReal 0 1 z*yD j a k z)≤
   yI (fun z=>gaussianPDFReal 0 1 z*yD j a k z) v+
    (Fintype.card ι:ℝ)*(757/10000000):=by
 have dim:3≤yb ι:=by unfold yb;exact_mod_cast hd
 have pos:0<yb ι:=by linarith
 have h:=zY (H:=fun x=>yD j a k x/yb ι)
  (D:=fun x=>wy j a k x/yb ι)
  (fun x=>(rC j a k hd hj x).div_const _)
  (fun _ _ le=>div_le_div_of_nonneg_right (rD j a k dim hj le) pos.le)
  (fun x=>⟨div_nonneg (zg j a k hk x).1 pos.le,
   (div_le_one pos).mpr (zg j a k hk x).2⟩)
  (rE j a k hd hj) upper limit
 unfold yI at h ⊢
 simp only [←mul_div_assoc,integral_div,←Finset.sum_div,phi] at h
 have hp:=mul_le_mul_of_nonneg_right h pos.le
 rw [add_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne'] at hp
 simpa only [yb,mul_comm (757/10000000:ℝ),mul_div_assoc] using hp
end ya
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory DegreeSevenDeletion
open yn ya DC
namespace DM
structure xu (w:Wit) (v:Kind→ℝ) (U:Kind→ℝ→ℝ):Prop where
 upper:∀i∈kinds,cut (yC i w)≤v i
 limit:∀i∈kinds,v i≤1
 low:∀i∈kinds,3≤ i.degree→nodeK i≠0→∀j∈kinds,∀n<700,
  U i (yW (v i) n)≤threshold i.degree j.degree (yW (v i) n)
   (cut (yq j w))
def knotBand (n:ℕ):Bool:=decide (280≤n∧n≤520)
def vC:Prop:=
 ∀w∈grid,knotBand w.p=true→∃(v:Kind→ℝ) (U:Kind→ℝ→ℝ),xu w v U∧
  ∀i j s,Cell w (i,j) s→
   yv w i j (v i) (U i)+yv w j i (v j) (U j)≤
    (s:ℝ)/100000000+152/1000000
lemma wB (w:Wit) (hw:w∈grid):
  1/5≤w.quantile∧w.quantile≤68/100:=by
 have h:w.p∈wz:=by
  rw [←wX.2.2.1]
  exact List.mem_map.mpr ⟨w,hw,rfl⟩
 simp only [wz,List.mem_append,List.mem_map,List.mem_range] at h
 have bound:200≤w.p∧w.p≤680:=by
  rcases h with ⟨n,hn,e⟩|⟨n,hn,e⟩|last
  ·omega
  ·omega
  ·simp at last
   omega
 have la:(200:ℚ)≤w.p:=by exact_mod_cast bound.1
 have ha:(w.p:ℚ)≤680:=by exact_mod_cast bound.2
 unfold Wit.quantile
 constructor<;>linarith
lemma zy (i:Kind) (hi:i∈kinds) (w:Wit):
  yq i w=yr i.degree (if i.flag then -1 else i.level) w.quantile:=by
 unfold yq
 linarith only [XE i hi w]
variable {w:Wit} {v:Kind→ℝ} {U:Kind→ℝ→ℝ}
lemma Ql (hw:w∈grid) (env:xu w v U)
  (i j:Kind) (hi:i∈kinds) (hj:j∈kinds)
  (hd:i.degree=2) (hk:nodeK i=0) (hj':2≤j.degree):
  xO i.degree j.degree (cut (yC i w)) (cut (yq j w))≤
   yv w i j (v i) (U i):=by
 rcases hj'.eq_or_lt with eq|big
 ·have lp:=wB w hw
  have le:cut (yC i w)≤cut (yq j w):=by
   rw [yC,if_pos hd,zy j hj]
   have pos:0<w.quantile∧w.quantile<1:=by constructor<;>linarith
   have good:=r3 (j.degree:ℤ) (if j.flag then -1 else (j.level:ℤ)) lp.1 lp.2
   have mon:=(wY (j.degree:ℤ) (if j.flag then -1 else (j.level:ℤ))
    pos.1.le pos.2.le).2.1
   exact (vT good _).mp (kS mon ((vT pos _).mpr le_rfl))
  rw [hd,←eq,Nat.cast_ofNat,Qr le]
  simp only [yv,y7,hd,eq.symm,or_true,and_self,if_true,yI,
   mul_zero,sum_const_zero,zero_add]
  norm_num
 ·have hn:j.degree≠2:=by omega
  have h3:3≤(j.degree:ℝ):=by exact_mod_cast (show 3≤j.degree by omega)
  simp only [yv,y7,hd,hk,hn,if_true,Nat.cast_ofNat]
  rw [Qq le_rfl (by linarith) (Or.inr h3)]
  exact Q6 _ h3 (env.upper i hi) (env.limit i hi)
variable {ι:Type} [Fintype ι] [DecidableEq ι]
lemma Qi (env:xu w v U)
  (i:Kind) (j:ι→Kind) (hi:i∈kinds) (hj:∀y,j y∈kinds)
  (size:Fintype.card ι=i.degree) (hd:3≤ i.degree)
  (n:ℕ) (hn:n<700):
  let z:=yW (v i) n
  yD (fun y=>((j y).degree:ℝ)) (fun y=>cut (yq (j y) w))
   (nodeK i) z≤∑ y,y7 w i (j y) (U i) z:=by
 let z:=yW (v i) n
 let J:=fun y=>((j y).degree:ℝ)
 let a:=fun y=>cut (yq (j y) w)
 have dim:3≤Fintype.card ι:=by omega
 have size':yb ι=(i.degree:ℝ):=by unfold yb;rw [size]
 have ne:i.degree≠2:=by omega
 dsimp only
 by_cases hk:nodeK i=0
 ·rw [hk,rB _ _ _ (by omega),size']
  exact le_of_eq (sum_congr rfl (fun y _=>by simp [y7,ne,hk]))
 ·have low (y:ι):U i z≤threshold (yb ι) (J y) z (a y):=by
   rw [size']
   exact env.low i hi hd hk (j y) (hj y) n hn
  refine (Q1 J a (nodeK i) z (U i z) dim low).trans_eq ?_
  refine sum_congr rfl (fun y _=>?_)
  rw [rf size hd,size']
  simp [y7,ne,hk,J,a,z]
omit [DecidableEq ι] in
lemma Qa {H:ℝ→ℝ} {F:ι→ℝ→ℝ} {b:ℝ}
  (le:∀n<700,H (yW b n)≤∑ i,F i (yW b n)):
  yI H b≤∑ i,yI (F i) b:=by
 unfold yI
 rw [←mul_sum,sum_comm (s:=univ) (t:=range 700)]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun n hn=>le n (mem_range.mp hn)) (by norm_num)
lemma Qj (env:xu w v U) (i:Kind) (j:ι→Kind)
  (hi:i∈kinds) (hj:∀y,j y∈kinds)
  (size:Fintype.card ι=i.degree) (hd:3≤ i.degree)
  (hj':∀y,2≤(j y).degree) (hk:nodeK i≤ i.degree):
  (∫ z in Set.Iic (cut (yC i w)),gaussianPDFReal 0 1 z*
   yD (fun y=>((j y).degree:ℝ)) (fun y=>cut (yq (j y) w))
    (nodeK i) z)≤∑ y,yv w i (j y) (v i) (U i):=by
 have dim:3≤Fintype.card ι:=by omega
 have minJ (y:ι):2≤((j y).degree:ℝ):=by exact_mod_cast hj' y
 have cap:nodeK i≤Fintype.card ι:=by omega
 refine (rA _ _ _ dim minJ cap (env.upper i hi) (env.limit i hi)).trans ?_
 unfold yv
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
 refine add_le_add (Qa (fun n hn=>?_)) le_rfl
 rw [←mul_sum]
 exact mul_le_mul_of_nonneg_left (Qi env i j hi hj size hd n hn)
  (gaussianPDFReal_nonneg _ _ _)
end DM
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DC DM yn
lemma x8 {w:Wit} (hw:w∈grid) {i:Kind} (hi:i∈kinds):
  1/5≤yq i w∧yq i w≤68/100:=by
 rw [zy i hi]
 exact k7 _ _ (wB w hw).1 (wB w hw).2
lemma wn {w:Wit} (hw:w∈grid) {i:Kind} (hi:i∈kinds):
  1/5≤yC i w∧yC i w≤68/100:=by
 unfold yC
 split
 ·exact wB w hw
 ·exact x8 hw hi
lemma kC {F:ℤ→ℤ} (hf:yl F yg 2) {x:ℤ}
  {p:ℚ} (h:1/5≤p∧p≤68/100) (b:(F x:ℚ)+5≤p*100000000):
  val x≤cut p:=by
 have c:=x5 (by linarith [h.1]:0<p) (by linarith [h.2])
 have r:(F x:ℝ)+5≤(p:ℝ)*100000000:=by exact_mod_cast b
 have t:=(hf x).2
 have e:yg (val x)=cdf normal (val x):=(cdf_eq_real _ _).symm
 rw [e] at t
 by_contra! bad
 have v:=monotone_cdf normal bad.le
 rw [c] at v
 unfold val at t v
 push_cast at t
 linarith
lemma kD {F:ℤ→ℤ} (hf:yl F yg 2) {x:ℤ}
  {p:ℚ} (h:1/5≤p∧p≤68/100) (b:p*100000000+5≤(F x:ℚ)):
  cut p≤val x:=by
 have c:=x5 (by linarith [h.1]:0<p) (by linarith [h.2])
 have r:(p:ℝ)*100000000+5≤(F x:ℝ):=by exact_mod_cast b
 have t:=(hf x).1
 have e:yg (val x)=cdf normal (val x):=(cdf_eq_real _ _).symm
 rw [e] at t
 by_contra! bad
 have v:=monotone_cdf normal bad.le
 rw [c] at v
 unfold val at t v
 push_cast at t
 linarith
structure Program where
 F:ℤ→ℤ
 P:ℤ→ℤ
 row:∀i,TableRow i
 line:∀d j,Line d j
structure Program.Acc7 (D:Program):Prop where
 density:yl D.P phi 2
 cumulative:yl D.F yg 2
 residual:∀i∈kinds,(D.row i).Acc7
 coeff:∀d j:ℕ,2≤d→d≤7→2≤j→j≤7→(3≤d∨3≤j)→
  (D.line d j).Good
structure Input where
 v:Kind→ℤ
 x:Kind→ℤ
 u:Kind→ℤ→ℤ
def Input.U (p:Input) (i:Kind) (z:ℝ):=val (p.u i ⌊z*100000000⌋)
lemma Input.U_val (p:Input) (i:Kind) (z:ℤ):p.U i (val z)=val (p.u i z):=by
 unfold Input.U val
 rw [div_mul_cancel₀ _ (by norm_num:(100000000:ℝ)≠0),Int.floor_intCast]
def Program.t (D:Program) (p:Input) (i j:Kind) (z:ℤ):=
 let l:=D.line i.degree j.degree
 loT l.A l.B (p.x j) z
def Program.cost (D:Program) (p:Input) (i j:Kind) (z:ℤ):=
 let r:=D.row i
 directedInt i j D.F r.Q r.B r.c (p.u i z) (D.t p i j z)
structure xS (D:Program) (w:Wit) (p:Input):Prop where
 left:∀i∈kinds,(D.F (p.x i):ℚ)+5≤yq i w*100000000
 right:∀i∈kinds,yC i w*100000000+5≤(D.F (p.v i):ℚ)
 cap:∀i∈kinds,p.v i≤G
 low:∀i∈kinds,3≤ i.degree→nodeK i≠0→∀j∈kinds,∀n<700,
  p.u i (node (p.v i) n)≤D.t p i j (node (p.v i) n)
 sums:∀i j s,Cell w (i,j) s→
  accum D.P (D.cost p i j) (p.v i)+accum D.P (D.cost p j i) (p.v j)≤100*(s:ℤ)
lemma kind_dim {i:Kind} (hi:i∈kinds):2≤ i.degree∧i.degree≤7:=by
 have h:∀x∈kinds,2≤x.degree∧x.degree≤7:=by decide+kernel
 exact h i hi
lemma Qt {w:Wit} {i j:Kind} {s:ℕ} (hs:Cell w (i,j) s):
  i∈kinds∧j∈kinds:=by
 obtain ⟨r,c,vs,_,_,a,_⟩:=hs
 have h:(i,j)∈typePairs:=List.mem_of_getElem? a
 suffices ∀l:List Kind,(i,j)∈withRepetition l→i∈l∧j∈l from this kinds h
 intro l
 induction l with
 | nil=> simp [withRepetition]
 | cons x l ih=>
  rw [withRepetition,List.mem_append,List.mem_map]
  rintro (⟨y,hy,eq⟩|hj)
  ·cases eq
   exact ⟨by simp,hy⟩
  ·exact ⟨List.mem_cons_of_mem _ (ih hj).1,List.mem_cons_of_mem _ (ih hj).2⟩
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DM DC yn
variable {D:Program} {p:Input} {w:Wit} {i j:Kind}
lemma t_le (acc:D.Acc7) (hw:w∈grid) (ck:xS D w p)
  (hi:i∈kinds) (hj:j∈kinds) (g:3≤ i.degree∨3≤j.degree)
  (z:ℤ):
  val (D.t p i j z)≤threshold i.degree j.degree (val z) (cut (yq j w)):=
 rZ (acc.coeff _ _ (kind_dim hi).1 (kind_dim hi).2 (kind_dim hj).1 (kind_dim hj).2 g)
  (kC acc.cumulative (x8 hw hj) (ck.left j hj))
lemma QV (v:ℤ) (n:ℕ) (hn:n<700):
  yW (val v) n=val (node v (699-n)):=by
 rw [←zM v (699-n) (by omega),show 700-1-(699-n)=n by omega]
lemma ro (acc:D.Acc7) (hw:w∈grid) (ck:xS D w p):
  xu w (fun i=>val (p.v i)) p.U:=by
 refine ⟨fun i hi=>kD acc.cumulative (wn hw hi) (ck.right i hi),
  fun i hi=>(yY (ck.cap i hi)).trans_eq (by norm_num [val,G]),?_⟩
 intro i hi di nz j hj n hn
 rw [QV _ n hn,Input.U_val]
 exact (yY (ck.low i hi di nz j hj (699-n) (by omega))).trans
  (t_le acc hw ck hi hj (Or.inl di) _)
lemma rounded (acc:D.Acc7) (hw:w∈grid) (ck:xS D w p)
  (hi:i∈kinds) (hj:j∈kinds):
  wN w i j (p.v i) (p.U i) (D.cost p i j):=by
 intro n hn
 have di:=(kind_dim hi).1
 have dj:=(kind_dim hj).1
 refine Q2 di (D.row i) (acc.residual i hi) acc.cumulative (p.U_val i _)
  (fun a b=>ck.low i hi a b j hj n hn) ?_
 intro ne
 have g:3≤ i.degree∨3≤j.degree:=by
  by_contra! bad
  exact ne ⟨by omega,Or.inr (by omega)⟩
 exact t_le acc hw ck hi hj g _
def vB:Prop:=
 ∃D:Program,D.Acc7∧∀w∈grid,knotBand w.p=true→∃p:Input,xS D w p
lemma rg (cert:vB):vC:=by
 obtain ⟨D,acc,table⟩:=cert
 intro w hw hb
 obtain ⟨p,ck⟩:=table w hw hb
 refine ⟨fun i=>val (p.v i),p.U,ro acc hw ck,?_⟩
 intro i j s hs
 obtain ⟨hi,hj⟩:=Qt hs
 exact Q0 acc.density (rounded acc hw ck hi hj)
  (rounded acc hw ck hj hi) (ck.sums i j s hs)
end D7Q
end
noncomputable section
open Set Real
namespace D7Q
def ym (i:ℤ):ℝ:=(i:ℝ)/8192-8
def tab (A:ℤ→ℤ) (x:ℤ):ℤ:=
 if 8*G≤x then A 131072
 else if x≤-8*G then A 0
 else
  let y:=8192*(x+8*G)
  let j:=y.tdiv G
  A j+((A (j+1) - A j)*(y-j*G)).tdiv G
def yz (A:ℤ→ℤ) (F:ℝ→ℝ) (ε:ℝ):Prop:=
 ∀i:ℤ,0≤ i→i≤131072→|val (A i) - F (ym i)|≤ε
def xg (F:ℝ→ℝ):Prop:=
 (∀x,x≤-8→|F (-8)-F x|≤1/10^14)∧
 (∀x,8≤x→|F 8-F x|≤1/10^14)
def yw (F:ℝ→ℝ) (C:ℝ):Prop:=
 Continuous F∧∃D:ℝ→ℝ,
  (∀x,x≠0→HasDerivAt F (D x) x)∧
  (∀x y,(x<0∧y<0∨0<x∧0<y)→|D y - D x|≤C*|y-x|)
variable {A:ℤ→ℤ} {F:ℝ→ℝ} {C ε:ℝ}
lemma yw.neg (h:yw F C):yw (fun x=>-F x) C:=by
 obtain ⟨co,D,d,lip⟩:=h
 refine ⟨co.neg,fun x=>-D x,fun x hx=>(d x hx).neg,fun x y hxy=>?_⟩
 rw [neg_sub_neg,abs_sub_comm (D x)]
 exact lip x y hxy
lemma yw.chord (h:yw F C) (hc:0≤C)
  {a b θ:ℝ} (ab:a≤b) (sign:b≤0∨0≤a) (lo:0≤θ) (hi:θ≤1):
  F ((1-θ)*a+θ*b)≤(1-θ)*F a+θ*F b+C*(b-a)^2/8:=by
 obtain ⟨co,D,d,lip⟩:=h
 let Q (x:ℝ):=C*x^2/2
 have hq (x:ℝ):HasDerivAt Q (C*x) x:=by
  unfold Q
  convert! (((hasDerivAt_id' x).pow 2).const_mul C).div_const 2 using 1
  ring
 have dd (x:ℝ) (hx:x∈Ioo a b):
   HasDerivAt (fun t=>F t+Q t) (D x+C*x) x:=by
  have ne:x≠0:=sign.elim
   (fun s=>(hx.2.trans_le s).ne) (fun s=>(s.trans_lt hx.1).ne')
  exact (d x ne).add (hq x)
 have convex:ConvexOn ℝ (Icc a b) (fun x=>F x+Q x):=by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc a b)
   ((co.add (show Continuous Q by unfold Q;fun_prop)).continuousOn)
  ·rw [interior_Icc]
   exact fun x hx=>(dd x hx).differentiableAt.differentiableWithinAt
  ·rw [interior_Icc]
   intro x hx y hy xy
   change deriv (fun t=>F t+Q t) x≤deriv (fun t=>F t+Q t) y
   rw [(dd x hx).deriv,(dd y hy).deriv]
   have e:=lip x y (sign.elim
    (fun s=>Or.inl ⟨hx.2.trans_le s,hy.2.trans_le s⟩)
    (fun s=>Or.inr ⟨s.trans_lt hx.1,s.trans_lt hy.1⟩))
   rw [abs_of_nonneg (sub_nonneg.mpr xy)] at e
   linarith only [(abs_le.mp e).1]
 have e:=convex.2 (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)
  (sub_nonneg.mpr hi) lo (sub_add_cancel 1 θ)
 simp only [smul_eq_mul,Q] at e
 have bound:=mul_nonneg (mul_nonneg hc (sq_nonneg (b-a))) (sq_nonneg (θ-1/2))
 linarith only [e,bound]
lemma Qh (h:yw F C) (hc:0≤C) (nodes:yz A F ε)
  {i:ℤ} (nonneg:0≤ i) (small:i<131072)
  {θ:ℝ} (lo:0≤θ) (hi:θ≤1):
  |(1-θ)*val (A i)+θ*val (A (i+1)) -
   F ((1-θ)*ym i+θ*ym (i+1))|≤ε+C*(1/8192)^2/8:=by
 have width:ym (i+1)-ym i=1/8192:=by
  unfold ym
  push_cast
  ring
 have ab:ym i≤ym (i+1):=by linarith only [width]
 have sign:ym (i+1)≤0∨0≤ym i:=by
  unfold ym
  by_cases k:i<65536
  ·have ij:((i+1:ℤ):ℝ)≤65536:=by exact_mod_cast (show i+1≤65536 by omega)
   left
   linarith only [ij]
  ·have ij:65536≤(i:ℝ):=by exact_mod_cast (show 65536≤ i by omega)
   right
   linarith only [ij]
 have up:=h.chord hc ab sign lo hi
 have down:=h.neg.chord hc ab sign lo hi
 rw [width] at up down
 obtain ⟨ll,lr⟩:=abs_le.mp (nodes i nonneg small.le)
 obtain ⟨rl,rr⟩:=abs_le.mp (nodes (i+1) (by omega) (by omega))
 rw [abs_le]
 constructor
 ·linarith only [up,mul_le_mul_of_nonneg_left ll (sub_nonneg.mpr hi),
   mul_le_mul_of_nonneg_left rl lo]
 ·linarith only [down,mul_le_mul_of_nonneg_left lr (sub_nonneg.mpr hi),
   mul_le_mul_of_nonneg_left rr lo]
lemma Xy (a:ℤ):
  |val (a.tdiv G) - (a:ℝ)/100000000^2|≤1/100000000:=by
 have eq:=Int.tdiv_mul_add_tmod a G
 have up:=Int.tmod_lt_of_pos a (b:=G) (by decide)
 have low:=Int.tmod_lt_of_pos (-a) (b:=G) (by decide)
 rw [Int.neg_tmod] at low
 have h:-100000000≤((a.tdiv G:ℤ):ℝ)*100000000 - (a:ℝ)∧
   ((a.tdiv G:ℤ):ℝ)*100000000 - (a:ℝ)≤100000000:=by
  unfold G at*
  exact_mod_cast (show -100000000≤a.tdiv 100000000*100000000 - a∧
   a.tdiv 100000000*100000000 - a≤100000000 by omega)
 unfold val
 exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
lemma Xn (h:yw F C) (hc:0≤C) (nodes:yz A F ε)
  {x:ℤ} (l:-8*G<x) (r:x<8*G):
  |val (tab A x) - F (val x)|≤1/100000000+(ε+C*(1/8192)^2/8):=by
 let y:=8192*(x+8*G)
 let i:=y.tdiv G
 let rem:=y-i*G
 let θ:=val rem
 have y0:0≤y:=by unfold y G;unfold G at l;omega
 have y1:y<131072*G:=by unfold y G;unfold G at r;omega
 have idx:i=y/G:=Int.tdiv_eq_ediv_of_nonneg y0
 have i0:0≤ i:=by rw [idx];exact Int.ediv_nonneg y0 (by decide)
 have i1:i<131072:=by rw [idx];exact (Int.ediv_lt_iff_lt_mul (by decide:0<G)).mpr y1
 have rem0:0≤rem:=by unfold rem;rw [idx];exact sub_nonneg.mpr (Int.ediv_mul_le _ (by decide))
 have rem1:rem≤G:=by
  have bound:=Int.lt_ediv_add_one_mul_self y (b:=G) (by decide)
  unfold rem
  rw [idx]
  unfold G at*
  omega
 have θ0:0≤θ:=xt rem0
 have θ1:θ≤1:=(yY rem1).trans_eq (by norm_num [val,G])
 have arg:(1-θ)*ym i+θ*ym (i+1)=val x:=by
  unfold ym θ rem y val G
  push_cast
  ring
 have err:=Qh h hc nodes i0 i1 θ0 θ1
 rw [arg] at err
 let a:=(A (i+1)-A i)*rem
 have eval:val (tab A x)=val (A i)+val (a.tdiv G):=by
  rw [tab,if_neg r.not_ge,if_neg l.not_ge]
  exact wI _ _
 have ee:(1-θ)*val (A i)+θ*val (A (i+1))=val (A i)+(a:ℝ)/100000000^2:=by
  unfold θ a val
  push_cast
  ring
 rw [eval]
 rw [ee] at err
 have t:=Xy a
 exact abs_le.mpr ⟨by linarith only [(abs_le.mp err).1,(abs_le.mp t).1],
  by linarith only [(abs_le.mp err).2,(abs_le.mp t).2]⟩
lemma z4 {tol:ℤ} (nodes:yz A F ε) (h:yw F C)
  (hc:0≤C) (tail:xg F)
  (cell:1/100000000+(ε+C*(1/8192)^2/8)≤val tol)
  (ends:ε+1/10^14≤val tol):yl (tab A) F tol:=by
 intro x
 have err:|val (tab A x) - F (val x)|≤val tol:=by
  by_cases high:8*G≤x
  ·have hx:8≤val x:=(show (8:ℝ)≤val (8*G) by norm_num [val,G]).trans (yY high)
   have e:=nodes 131072 (by decide) (by decide)
   rw [show ym 131072=8 by norm_num [ym]] at e
   rw [tab,if_pos high]
   exact (abs_sub_le _ (F 8) _).trans ((add_le_add e (tail.2 _ hx)).trans ends)
  by_cases low:x≤-8*G
  ·have hx:val x≤-8:=(yY low).trans (by norm_num [val,G])
   have e:=nodes 0 (by decide) (by decide)
   rw [show ym 0=-8 by norm_num [ym]] at e
   rw [tab,if_neg high,if_pos low]
   exact (abs_sub_le _ (F (-8)) _).trans ((add_le_add e (tail.1 _ hx)).trans ends)
  exact (Xn h hc nodes (lt_of_not_ge low) (lt_of_not_ge high)).trans cell
 rw [wJ,wI]
 obtain ⟨a,b⟩:=abs_le.mp err
 constructor<;>linarith only [a,b]
lemma z5 (nodes:yz A F (1/200000000+2/10^15))
  (h:yw F (14/10)) (tail:xg F):yl (tab A) F 2:=
 z4 nodes h (by norm_num) tail (by norm_num [val]) (by norm_num [val])
lemma vt (nodes:yz A F (1/200000000+2/10^9))
  (h:yw F 14) (tail:xg F):yl (tab A) F 6:=
 z4 nodes h (by norm_num) tail (by norm_num [val]) (by norm_num [val])
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Set Real D7Norm yn Filter
open DM (yN xD phi_cap phNN dPhi w4 xK
 scale_cap xG)
namespace D7Q
lemma v7 {f D:ℝ→ℝ} {M:ℝ}
  (der:∀x,HasDerivAt f (D x) x)
  (cap:∀x,|D x|≤M) (x y:ℝ):|f y - f x|≤M*|y-x|:=by
 have h (a b:ℝ) (lt:a<b):|f b - f a|≤M*|b-a|:=by
  have co:=continuous_iff_continuousAt.mpr (fun z=>(der z).continuousAt)
  obtain ⟨c,_,h⟩:=exists_hasDerivAt_eq_slope f D lt co.continuousOn (fun z _=>der z)
  rw [←(eq_div_iff (sub_pos.mpr lt).ne').mp h,abs_mul]
  exact mul_le_mul_of_nonneg_right (cap c) (abs_nonneg _)
 rcases lt_trichotomy x y with lt|rfl|gt
 ·exact h _ _ lt
 ·simp
 ·rw [abs_sub_comm,abs_sub_comm y]
  exact h _ _ gt
lemma Qy (x y:ℝ):|phi y - phi x|≤3/10*|y-x|:=
 v7 yN (fun z=>(w4.1 z).trans (by norm_num)) x y
lemma yB (x:ℝ):yg x=cdf normal x:=
 (cdf_eq_real normal x).symm
lemma w5 (x:ℝ):HasDerivAt yg (phi x) x:=by
 rw [show yg=fun y=>cdf normal y from funext yB]
 exact ya.xz x
lemma rj:yw yg (14/10):=by
 refine ⟨continuous_iff_continuousAt.mpr (fun x=>(w5 x).continuousAt),
  phi,fun x _=>w5 x,fun x y _=>(Qy x y).trans ?_⟩
 exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
lemma zE (x:ℝ):|(x^2-1)*phi x|≤14/10:=by
 have qq:x^2*phi x≤2*(4/10):=by
  rw [phi,pdf_bell,bell,exp_neg,←div_eq_mul_inv,mul_div_left_comm,mul_comm]
  have e:=add_one_le_exp (x^2/2)
  have le:x^2/exp (x^2/2)≤2:=by
   rw [div_le_iff₀ (exp_pos _)]
   linarith only [e]
  exact mul_le_mul le scale_cap (by positivity) (by norm_num)
 have a:0≤x^2*phi x:=mul_nonneg (sq_nonneg _) (phNN x)
 have b:phi x≤4/10:=phi_cap x
 have c:0≤phi x:=phNN x
 exact abs_le.mpr ⟨by linarith only [a,b],by linarith only [qq,c]⟩
lemma QA:yw phi (14/10):=
 ⟨xD,dPhi,fun x _=>yN x,fun x y _=>v7 xK zE x y⟩
lemma vk {x:ℝ} (bound:8≤|x|):phi x≤7/10^15:=by
 have e:exp (-(1/2:ℝ))≤607/1000:=by
  have h:=(alternating_bound 7 (1/2) (by norm_num)).2 rfl
  norm_num [poly,Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]
 have ef:=pow_le_pow_left₀ (exp_pos _).le e 64
 rw [←exp_nat_mul] at ef
 have xx:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤8) bound 2
 rw [sq_abs] at xx
 have ex:bell x≤(607/1000)^64:=by
  apply le_trans _ ef
  apply exp_le_exp.mpr
  push_cast
  linarith only [xx]
 rw [phi,pdf_bell]
 exact (mul_le_mul scale_cap ex (vM _).le (by norm_num)).trans (by norm_num)
lemma xX:cdf normal (-8)≤1/10^15:=by
 have small:∀ᶠ a:ℝ in atBot,cdf normal (-8)≤cdf normal a+1/10^15:=by
  filter_upwards [eventually_le_atBot (-8:ℝ)] with a ha
  have d:IntervalIntegrable (fun x=>-x*phi x) volume a (-8):=
   (continuous_id.neg.mul xD).intervalIntegrable a (-8)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=phi)
   (f':=fun x=>-x*phi x) (fun x _=>yN x) d
  have bound:=intervalIntegral.integral_mono_on ha
   (((continuous_const (y:=(8:ℝ))).mul xD).intervalIntegrable _ _) d
   (fun x hx=> mul_le_mul_of_nonneg_right (by linarith only [hx.2]) (phNN x))
  simp only [Pi.mul_apply] at bound
  rw [intervalIntegral.integral_const_mul,eq] at bound
  rw [xG,xG]
  have it:Integrable phi:=integrable_gaussianPDFReal 0 1
  have mass:=intervalIntegral.integral_Iic_sub_Iic (a:=a) (b:=-8)
   it.integrableOn it.integrableOn
  change (∫ x in Iic (-8:ℝ),phi x)≤(∫ x in Iic a,phi x)+1/10^15
  change 8*(∫ x in a..(-8:ℝ),phi x)≤phi (-8) - phi a at bound
  have ha0:0≤phi a:=phNN a
  linarith only [mass,bound,ha0,vk (x:=-8) (by norm_num)]
 simpa only [zero_add] using ge_of_tendsto ((tendsto_cdf_atBot normal).add_const
  (1/10^15:ℝ)) small
lemma wm:1 - cdf normal 8≤1/10^15:=by
 have e:=xX
 rw [show normal=gaussianReal 0 1 from rfl,zO] at e
 rw [show normal=gaussianReal 0 1 from rfl,xq]
 linarith only [e]
lemma Qx:xg phi:=by
 have clip {x y:ℝ} (l:8≤|x|) (r:8≤|y|):
   |phi x-phi y|≤1/10^14:=by
  have p:0≤phi x:=phNN x
  have q:0≤phi y:=phNN y
  exact abs_le.mpr ⟨by linarith only [p,vk r],by linarith only [q,vk l]⟩
 exact ⟨fun x hx=>clip (by norm_num) (by rw [abs_of_nonpos (by linarith)];linarith),
  fun x hx=>clip (by norm_num) (hx.trans (le_abs_self _))⟩
lemma ri:xg yg:=by
 constructor
 ·intro x hx
  rw [yB,yB,abs_of_nonneg (sub_nonneg.mpr (monotone_cdf normal hx))]
  linarith only [xX,cdf_nonneg normal x]
 ·intro x hx
  rw [yB,yB,abs_of_nonpos (sub_nonpos.mpr (monotone_cdf normal hx))]
  linarith only [wm,cdf_le_one normal x]
lemma Xo {A:ℤ→ℤ} (nodes:yz A phi (1/200000000+2/10^15)):
  yl (tab A) phi 2:=
 z5 nodes QA Qx
lemma Xm {A:ℤ→ℤ} (nodes:yz A yg (1/200000000+2/10^15)):
  yl (tab A) yg 2:=
 z5 nodes rj ri
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory yn D7Norm Filter
open D7Q (phi yg yB w5)
open scoped Topology
namespace wL
lemma Qm:StrictMono (fun x:ℝ=>cdf normal x):=by
 apply strictMono_of_deriv_pos
 intro x
 rw [(ya.xz x).deriv]
 exact gaussianPDFReal_pos 0 1 x one_ne_zero
end wL
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ya
lemma zD:
  Continuous (fun x:ℝ=>(gaussianReal 0 1).real (Set.Iic x)):=by
 let μ:=gaussianReal 0 1
 have:NullSingletonClass μ:=nullSingletonClass_gaussianReal one_ne_zero
 have e {a b:ℝ} (ab:a≤b):(∫ _ in a..b,(1:ℝ) ∂μ)=
   μ.real (Set.Iic b) - μ.real (Set.Iic a):=by
  rw [intervalIntegral.integral_of_le ab,setIntegral_const,smul_eq_mul,mul_one,
←measureReal_sdiff (Set.Iic_subset_Iic.mpr ab) measurableSet_Iic]
  congr 1
  ext z
  simp only [Set.mem_sdiff,Set.mem_Iic,Set.mem_Ioc,not_le,and_comm]
 have eq:(fun x:ℝ=>μ.real (Set.Iic x))=
   (fun x:ℝ=>μ.real (Set.Iic 0)+∫ _ in (0:ℝ)..x,(1:ℝ) ∂μ):=by
  funext x
  rcases le_total 0 x with lo | hi
  ·rw [e lo];ring
  ·rw [intervalIntegral.integral_symm,e hi];ring
 rw [←show μ=gaussianReal 0 1 from rfl,eq]
 exact continuous_const.add (intervalIntegral.continuous_primitive
  (continuous_const.intervalIntegrable) _)
lemma vw:∀k:ℕ,Continuous (tails 2 k):=by
 have law:=yU (by decide:2≤2)
 have c:(univ:Finset (Fin 2)).card=2:=by simp
 intro k
 match k with
 | 0=>
  have e:tails 2 0=fun _=>1:=funext (yT _ _ _)
  rw [e]
  exact continuous_const
 | 1=>
  have e:tails 2 1=fun u=> min 1 (2*(gaussianReal 0 1).real (Set.Iic u)):=
   funext (fun u=>(law.base_pair c u).1)
  rw [e]
  exact continuous_const.min (continuous_const.mul zD)
 | 2=>
  have e:tails 2 2=fun u=> max 0 (2*(gaussianReal 0 1).real (Set.Iic u)-1):=
   funext (fun u=>(law.base_pair c u).2)
  rw [e]
  exact continuous_const.max ((continuous_const.mul zD).sub continuous_const)
 | k+3=>
  have e:tails 2 (k+3)=fun _=>0:=funext (xv (by omega:(univ:Finset (Fin 2)).card<k+3))
  rw [e]
  exact continuous_const
lemma vu {d:ℕ} (prev:∀k,Continuous (tails (d-1) k)) (k:ℕ):
  Continuous (yK d k):=by
 have phi:Continuous (gaussianPDFReal 0 1):=by unfold gaussianPDFReal;fun_prop
 have sh:Continuous (fun x=>ye d x x):=by unfold ye;fun_prop
 exact phi.mul (((prev k).comp sh).sub ((prev (k+1)).comp sh))
lemma vd {d:ℕ} (hd:3≤d) (k:ℕ) (ct:Continuous (yK d k))
  (x:ℝ):HasDerivAt (tails d (k+1)) ((d:ℝ)*yK d k x) x:=by
 have step:=intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable x x)
  (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt
 refine ((step.const_mul (d:ℝ)).const_add (tails d (k+1) x)).congr_of_eventuallyEq ?_
 apply Eventually.of_forall
 intro y
 dsimp only
 rcases le_total x y with lo | hi
 ·rw [intervalIntegral.integral_of_le lo,←ke hd lo k]
  ring
 ·rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hi,mul_neg,
←ke hd hi k]
  ring
lemma wg (d:ℕ) (hd:2≤d):∀k,Continuous (tails d k):=by
 induction d,hd using Nat.le_induction with
 | base=>exact vw
 | succ d hd ih=>
  intro k
  cases k with
  | zero=>
   have e:tails (d+1) 0=fun _=>1:=funext (yT _ _ _)
   rw [e]
   exact continuous_const
  | succ k=>
   have ct:Continuous (yK (d+1) k):=vu (d:=d+1) ih k
   exact continuous_iff_continuousAt.mpr
    (fun x=>(vd (by omega:3≤d+1) k ct x).continuousAt)
lemma kc {d:ℕ} (hd:3≤d) (k:ℕ) (x:ℝ):
  HasDerivAt (tails d (k+1)) ((d:ℝ)*gaussianPDFReal 0 1 x*
   (tails (d-1) k (ye d x x) - tails (d-1) (k+1) (ye d x x))) x:=by
 rw [mul_assoc]
 exact vd hd k (vu (wg _ (by omega)) k) x
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open D7Q (yw)
open D7Norm DM yn
open scoped Topology
namespace ya
lemma zJ (x y:ℝ):|phi y - phi x|≤1/4*|y-x|:=by
 have e:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (f:=phi) (f':=dPhi) (C:=1/4)
  (fun z _=>(yN z).hasDerivWithinAt)
  (fun z _=>by rw [Real.norm_eq_abs];exact abs_le.mpr (y8 z))
  (convex_univ:Convex ℝ (Set.univ:Set ℝ)) (Set.mem_univ x) (Set.mem_univ y)
 simpa only [Real.norm_eq_abs] using e
lemma QG (x y:ℝ):
  |cdf normal y - cdf normal x|≤4/10*|y-x|:=by
 have e:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (f:=fun z=>cdf normal z) (f':=phi) (C:=4/10)
  (fun z _=>(xz z).hasDerivWithinAt)
  (fun z _=>by rw [Real.norm_eq_abs,abs_of_nonneg (phNN z)];exact phi_cap z)
  (convex_univ:Convex ℝ (Set.univ:Set ℝ)) (Set.mem_univ x) (Set.mem_univ y)
 simpa only [Real.norm_eq_abs] using e
lemma zI {ι Ω:Type} (I:Finset ι) (R:ι→Ω→ℝ) (k:ℕ)
  {x y:ℝ} (le:x≤y) (ω:Ω):
  (yk I R k y).indicator (1:Ω→ℝ) ω - (yk I R k x).indicator (1:Ω→ℝ) ω≤
   count I R (fun _=>y) ω - count I R (fun _=>x) ω:=by
 have c:=sub_nonneg.mpr (xI (I:=I) (T:=fun _=>x)
  (T':=fun _=>y) R (fun _ _=>le) ω)
 by_cases a:ω∈yk I R k x
 ·have b:=wj le k a
  rw [Set.indicator_of_mem a,Set.indicator_of_mem b,sub_self]
  exact c
 rw [Set.indicator_of_notMem a]
 by_cases b:ω∈yk I R k y
 ·rw [Set.indicator_of_mem b,sub_zero,yx,yx]
  simp only [yk,Set.mem_ofPred_eq,yx,Nat.cast_le] at a b
  change (1:ℝ)≤_
  rw [le_sub_iff_add_le]
  exact_mod_cast (show 1+(I.filter fun i=>R i ω≤x).card≤
   (I.filter fun i=>R i ω≤y).card by omega)
 ·rw [Set.indicator_of_notMem b,sub_zero]
  exact c
lemma vn {d:ℕ} (hd:2≤d) (k:ℕ)
  {x y:ℝ} (le:x≤y):
  0≤tails d k y - tails d k x∧
  tails d k y - tails d k x≤(d:ℝ)*(4/10)*(y-x):=by
 let μ:=yd (Fin d)
 let I:=(univ:Finset (Fin d))
 let R:=yc (ι:=Fin d)
 have h:yf μ I R:=yU hd
 have it (z:ℝ):Integrable ((yk I R k z).indicator (1:(Fin d→ℝ)→ℝ)) μ:=
  (integrable_const (1:ℝ)).indicator (yQ k z h.measurable)
 have ct (z:ℝ):=xL (μ:=μ) (I:=I) (fun _=>z) h.measurable
 have cmp:=integral_mono ((it y).sub (it x)) ((ct y).sub (ct x)) (zI I R k le)
 rw [integral_sub' (it y) (it x),integral_sub' (ct y) (ct x),
  integral_indicator_one (yQ _ _ h.measurable),
  integral_indicator_one (yQ _ _ h.measurable),
  xM y h.measurable (fun _ hi=>h.Phi hi y),
  xM x h.measurable (fun _ hi=>h.Phi hi x),
←mul_sub,show I.card=d by simp [I],←cdf_eq_real,←cdf_eq_real] at cmp
 refine ⟨sub_nonneg.mpr (measureReal_mono (wj le k)),cmp.trans ?_⟩
 have m:=(abs_le.mp (QG x y)).2
 rw [abs_of_nonneg (sub_nonneg.mpr le)] at m
 rw [mul_assoc]
 exact mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)
def xd (d k:ℕ) (x:ℝ):=tails d k x - tails d (k+1) x
lemma xQ (d k:ℕ) (x:ℝ):
  0≤xd d k x∧xd d k x≤1:=by
 have z:tails d k x≤1:=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
 exact ⟨sub_nonneg.mpr (measureReal_mono (vF x k)),
  (sub_le_self _ (show 0≤tails d (k+1) x from measureReal_nonneg)).trans z⟩
lemma Q5 {d:ℕ} (hd:2≤d) (k:ℕ) (x y:ℝ):
  |xd d k y - xd d k x|≤(d:ℝ)*(4/10)*|y-x|:=by
 have step {x y:ℝ} (h:x≤y):
   |xd d k y - xd d k x|≤(d:ℝ)*(4/10)*|y-x|:=by
  obtain ⟨l,u⟩:=vn hd k h
  obtain ⟨l',u'⟩:=vn hd (k+1) h
  unfold xd
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
  constructor<;>linarith
 rcases le_total x y with le | le
 ·exact step le
 ·rw [abs_sub_comm,abs_sub_comm y x]
  exact step le
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open D7Q (yw)
open D7Norm DM yn
open scoped Topology
namespace ya
lemma zS {d:ℕ} (hd:3≤d) (x y:ℝ):
  |ye d y y - ye d x x|≤(7/4)*|y-x|:=by
 have d3:(3:ℝ)≤d:=by exact_mod_cast hd
 have p:0<(d:ℝ) - 2:=by linarith
 have p':0<(d:ℝ):=by linarith
 let c:=(d:ℝ)/Real.sqrt (d*((d:ℝ)-2))
 have pos:0≤c:=by unfold c;positivity
 have cap:c≤7/4:=by
  unfold c
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr d3) p'.le,p']
 have eq (z:ℝ):ye d z z=c*z:=by unfold ye c;ring
 rw [eq,eq,←mul_sub,abs_mul,abs_of_nonneg pos]
 exact mul_le_mul_of_nonneg_right cap (abs_nonneg _)
lemma Xu {d:ℕ} (lo:3≤d) (hi:d≤7) (k:ℕ) (x y:ℝ):
  |yK d k y - yK d k x|≤2*|y-x|:=by
 let m:=fun z=>xd (d-1) k (ye d z z)
 have count6:((d-1:ℕ):ℝ)≤6:=by exact_mod_cast (show d-1≤6 by omega)
 have h:|m y - m x|≤21/5*|y-x|:=by
  have b:=Q5 (by omega:2≤d-1) k (ye d x x) (ye d y y)
  refine b.trans ?_
  have c:=mul_le_mul (mul_le_mul_of_nonneg_right count6 (by norm_num:(0:ℝ)≤4/10))
   (zS lo x y) (abs_nonneg _) (by norm_num)
  linarith only [c]
 have eq:yK d k y - yK d k x=
   (phi y-phi x)*m y+phi x*(m y-m x):=by
  change phi y*m y - phi x*m x=_
  ring
 rw [eq]
 apply (abs_add_le _ _).trans
 rw [abs_mul,abs_mul,abs_of_nonneg (xQ _ _ _).1,
  abs_of_nonneg (phNN x)]
 have h1:=mul_le_of_le_one_right (abs_nonneg (phi y-phi x))
  (show m y≤1 from (xQ _ _ _).2)
 have h2:=mul_le_mul (phi_cap x) h (abs_nonneg _) (by norm_num)
 linarith only [h1,h2,zJ x y,abs_nonneg (y-x)]
lemma vr (c:ℝ):yw (fun _=>c) 14:=by
 refine ⟨continuous_const,fun _=>0,fun x _=>hasDerivAt_const x c,?_⟩
 intro x y _
 rw [sub_self,abs_zero]
 positivity
lemma Q9 (k:ℕ):yw (tails 2 k) 14:=by
 have hc:=yU (by decide:2≤2)
 have size:(univ:Finset (Fin 2)).card=2:=by simp
 have z:cdf normal 0=1/2:=by rw [xq];simp
 have neg {x:ℝ} (hx:x<0):2*cdf normal x≤1:=by
  linarith only [monotone_cdf normal hx.le,z]
 have pos {x:ℝ} (hx:0<x):1≤2*cdf normal x:=by
  linarith only [monotone_cdf normal hx.le,z]
 have lo (x:ℝ):tails 2 1 x=min 1 (2*cdf normal x):=by
  rw [cdf_eq_real]
  exact (hc.base_pair size x).1
 have hi (x:ℝ):tails 2 2 x=max 0 (2*cdf normal x-1):=by
  rw [cdf_eq_real]
  exact (hc.base_pair size x).2
 have lip (x y:ℝ):|2*phi y - 2*phi x|≤14*|y-x|:=by
  rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  linarith only [zJ x y,abs_nonneg (y-x)]
 match k with
 | 0=>
  have e:tails 2 0=fun _=>1:=funext (yT _ _ _)
  rw [e]
  exact vr 1
 | 1=>
  refine ⟨vw _,fun x=> if x<0 then 2*phi x else 0,?_,?_⟩
  ·intro x hx
   dsimp only
   rcases lt_or_gt_of_ne hx with l | r
   ·rw [if_pos l]
    apply ((xz x).const_mul 2).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y hy
    exact (lo y).trans (min_eq_right (neg hy))
   ·rw [if_neg (not_lt.mpr r.le)]
    apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds r] with y hy
    exact (lo y).trans (min_eq_left (pos hy))
  ·intro x y s
   dsimp only
   rcases s with negs | poss
   ·rw [if_pos negs.1,if_pos negs.2]
    exact lip x y
   ·rw [if_neg (not_lt.mpr poss.1.le),if_neg (not_lt.mpr poss.2.le),sub_self,abs_zero]
    positivity
 | 2=>
  refine ⟨vw _,fun x=> if 0<x then 2*phi x else 0,?_,?_⟩
  ·intro x hx
   dsimp only
   rcases lt_or_gt_of_ne hx with l | r
   ·rw [if_neg (not_lt.mpr l.le)]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y hy
    exact (hi y).trans (max_eq_left (sub_nonpos.mpr (neg hy)))
   ·rw [if_pos r]
    apply (((xz x).const_mul 2).sub_const 1).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds r] with y hy
    exact (hi y).trans (max_eq_right (sub_nonneg.mpr (pos hy)))
  ·intro x y s
   dsimp only
   rcases s with negs | poss
   ·rw [if_neg (not_lt.mpr negs.1.le),if_neg (not_lt.mpr negs.2.le),sub_self,abs_zero]
    positivity
   ·rw [if_pos poss.1,if_pos poss.2]
    exact lip x y
 | k+3=>
  have e:tails 2 (k+3)=fun _=>0:=funext (xv (by omega:(univ:Finset (Fin 2)).card<k+3))
  rw [e]
  exact vr 0
lemma kg {d:ℕ} (lo:2≤d) (hi:d≤7) (k:ℕ):
  yw (tails d k) 14:=by
 rcases lo.eq_or_lt with eq | lt
 ·subst d
  exact Q9 k
 cases k with
 | zero=>
  have e:tails d 0=fun _=>1:=funext (yT _ _ _)
  rw [e]
  exact vr 1
 | succ k=>
  refine ⟨wg _ lo _,fun x=>(d:ℝ)*yK d k x,?_,?_⟩
  ·intro x _
   exact vd lt k (vu (wg _ (by omega)) k) x
  ·intro x y _
   rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
   have c:(d:ℝ)≤7:=by exact_mod_cast hi
   have e:=mul_le_mul c (Xu lt hi k x y) (abs_nonneg _) (by norm_num)
   linarith only [e]
lemma wQ {k d:ℕ} (hd:0<d) (hk:k≤d) (f:ℕ→ℝ) {M:ℝ}
  (pos:0≤M) (bound:∀j∈range k,|f j|≤M):
  |(∑ j∈range k,f j)/(d:ℝ)|≤M:=by
 have dpos:(0:ℝ)<d:=by exact_mod_cast hd
 rw [abs_div,abs_of_pos dpos,div_le_iff₀ dpos]
 calc
  _≤∑ j∈range k,|f j|:=abs_sum_le_sum_abs _ _
  _≤∑ _∈range k,M:=sum_le_sum bound
  _≤_:=by
   rw [sum_const,card_range,nsmul_eq_mul,mul_comm M]
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) pos
lemma kk {d k:ℕ} (lo:2≤d) (hi:d≤7) (hk:k≤d):
  yw (L d k) 14:=by
 have smooth (j:ℕ):=(kg lo hi (j+1)).2
 choose D Der Lip using smooth
 refine ⟨?_,fun x=>(∑ j∈range k,-D j x)/(d:ℝ),?_,?_⟩
 ·exact (continuous_finsetSum _ (fun j _=>
   continuous_const.sub (wg d lo (j+1)))).div_const _
 ·intro x hx
  have step:=HasDerivAt.fun_sum (u:=range k)
   (A:=fun j y=>1 - tails d (j+1) y) (A':=fun j=>-D j x)
   (fun j _=>(Der j x hx).const_sub 1)
  exact step.div_const _
 ·intro x y same
  dsimp only
  rw [←sub_div,←sum_sub_distrib]
  apply wQ (by omega) hk _ (by positivity)
  intro j _
  rw [neg_sub_neg,abs_sub_comm]
  exact Lip j x y same
end ya
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open D7Q (xg yz tab yl vt xX wm)
open D7Norm DM yn
open scoped Topology
namespace ya
lemma z9 {d:ℕ} (hd:2≤d) (k:ℕ)
  {x y:ℝ} (le:x≤y):
  0≤tails d k y - tails d k x∧
  tails d k y - tails d k x≤(d:ℝ)*(cdf normal y - cdf normal x):=by
 let μ:=yd (Fin d)
 let I:=(univ:Finset (Fin d))
 let R:=yc (ι:=Fin d)
 have h:yf μ I R:=yU hd
 have it (z:ℝ):Integrable ((yk I R k z).indicator (1:(Fin d→ℝ)→ℝ)) μ:=
  (integrable_const (1:ℝ)).indicator (yQ k z h.measurable)
 have ct (z:ℝ):=xL (μ:=μ) (I:=I) (fun _=>z) h.measurable
 have cmp:=integral_mono ((it y).sub (it x)) ((ct y).sub (ct x)) (zI I R k le)
 rw [integral_sub' (it y) (it x),integral_sub' (ct y) (ct x),
  integral_indicator_one (yQ _ _ h.measurable),
  integral_indicator_one (yQ _ _ h.measurable),
  xM y h.measurable (fun _ hi=>h.Phi hi y),
  xM x h.measurable (fun _ hi=>h.Phi hi x),
←mul_sub,show I.card=d by simp [I],←cdf_eq_real,←cdf_eq_real] at cmp
 exact ⟨sub_nonneg.mpr (measureReal_mono (wj le k)),cmp⟩
lemma vv {d:ℕ} (lo:2≤d) (hi:d≤7) (k:ℕ):
  xg (tails d k):=by
 have aux (x y:ℝ) (le:x≤y) (bound:cdf normal y - cdf normal x≤1/10^15):
   |tails d k y - tails d k x|≤1/10^14:=by
  obtain ⟨p,h⟩:=z9 lo k le
  rw [abs_of_nonneg p]
  exact h.trans ((mul_le_mul (show (d:ℝ)≤7 by exact_mod_cast hi)
   bound (sub_nonneg.mpr (monotone_cdf normal le)) (by norm_num)).trans (by norm_num))
 constructor
 ·intro x hx
  exact aux x (-8) hx (by linarith only [xX,cdf_nonneg normal x])
 ·intro x hx
  rw [abs_sub_comm]
  exact aux 8 x hx (by linarith only [wm,cdf_le_one normal x])
lemma kj {d k:ℕ} (lo:2≤d) (hi:d≤7) (hk:k≤d):
  xg (L d k):=by
 have aux (x y:ℝ) (bound:∀j,|tails d j y - tails d j x|≤1/10^14):
   |L d k y - L d k x|≤1/10^14:=by
  unfold L
  rw [←sub_div,←sum_sub_distrib]
  apply wQ (by omega) hk _ (by positivity)
  intro j _
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact bound _
 exact ⟨fun x hx=>aux x _ (fun j=>(vv lo hi j).1 x hx),
  fun x hx=>aux x _ (fun j=>(vv lo hi j).2 x hx)⟩
lemma Xp {d:ℕ} (lo:2≤d) (hi:d≤7) (k:ℕ) {A:ℤ→ℤ}
  (nodes:yz A (tails d k) (1/200000000+2/10^9)):
  yl (tab A) (tails d k) 6:=
 vt nodes (kg lo hi k) (vv lo hi k)
lemma Xl {d k:ℕ} (lo:2≤d) (hi:d≤7) (hk:k≤d) {A:ℤ→ℤ}
  (nodes:yz A (L d k) (1/200000000+2/10^9)):
  yl (tab A) (L d k) 6:=
 vt nodes (kk lo hi hk) (kj lo hi hk)
end ya
end
section
open ya
namespace D7Q
def coeffRoot (n:ℕ):ℤ:=Nat.sqrt (n*10^40)
def coeffDen (d j:ℕ):ℤ:=coeffRoot ((d-1)*(j-1)) - 10^20
def certifiedLine (d j:ℕ):Line d j:=
 if d=2∧j=2 then ⟨0,0⟩ else
  ⟨G*coeffRoot (d*j)/coeffDen d j,
   G*(coeffRoot (d-1)+coeffRoot (j-1))/coeffDen d j⟩
def certifiedC (d:ℕ):ℤ:=
 if d=2 then 0 else Nat.sqrt (10^16/(d*(d-2)))
def wU (n u v:ℤ):Bool:=
 decide (0<u∧2≤n∧(n-2)*(u+1)≤G*v∧G*(v+2)≤(n+2)*u)
def ve (d j:ℕ):Bool:=
 let l:=certifiedLine d j
 wU l.A (coeffDen d j) (coeffRoot (d*j)) &&
  wU l.B (coeffDen d j) (coeffRoot (d-1)+coeffRoot (j-1))
def vN (d:ℕ):Bool:=
 let c:=certifiedC d
 let t:=(d:ℤ)*(d-2:ℤ)
 decide (0≤c∧c^2*t≤G^2∧G^2≤(c+1)^2*t)
lemma rY:∀d j:Fin 6,(3≤d.val+2∨3≤j.val+2)→
  ve (d.val+2) (j.val+2)=true:=by decide+kernel
lemma kE:∀d:Fin 5,vN (d.val+3)=true:=by decide+kernel
lemma wp (n:ℕ):
  (coeffRoot n:ℝ)≤10^20*Real.sqrt (n:ℝ)∧
   10^20*Real.sqrt (n:ℝ)≤(coeffRoot n:ℝ)+1:=by
 have lo:(Nat.sqrt (n*10^40):ℝ)^2≤(n:ℝ)*10^40:=by
  exact_mod_cast (Nat.le_sqrt'.mp (le_refl (Nat.sqrt (n*10^40))))
 have hi:(n:ℝ)*10^40≤((Nat.sqrt (n*10^40):ℝ)+1)^2:=by
  exact_mod_cast (Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt (n*10^40)))).le
 have eq:((10:ℝ)^20*Real.sqrt (n:ℝ))^2=n*(10:ℝ)^40:=by
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring
 unfold coeffRoot
 push_cast
 exact ⟨le_of_sq_le_sq (lo.trans_eq eq.symm) (by positivity),
  le_of_sq_le_sq (eq.trans_le hi) (by positivity)⟩
lemma vU {n u v:ℤ} {x y:ℝ} (ok:wU n u v=true)
  (vlow:(v:ℝ)≤10^20*x) (vhigh:10^20*x≤(v:ℝ)+2)
  (ulow:(u:ℝ)≤10^20*y) (uhigh:10^20*y≤(u:ℝ)+1):
  0≤x/y∧val (n-2)≤x/y∧x/y≤val (n+2):=by
 obtain ⟨up,nn,lo,hi⟩:=of_decide_eq_true ok
 have up':(0:ℝ)<u:=by exact_mod_cast up
 have nn':(2:ℝ)≤n:=by exact_mod_cast nn
 have lo':((n:ℝ)-2)*(u+1)≤100000000*v:=by exact_mod_cast lo
 have hi':(100000000:ℝ)*(v+2)≤(n+2)*u:=by exact_mod_cast hi
 have yp:0<y:=by linarith only [up',ulow]
 have hl:=mul_le_mul_of_nonneg_left uhigh (sub_nonneg.mpr nn')
 have hh:=mul_le_mul_of_nonneg_left ulow (show 0≤(n:ℝ)+2 by linarith)
 have bound:val (n-2)≤x/y:=by
  rw [le_div_iff₀ yp]
  unfold val
  push_cast
  linarith only [vlow,lo',hl]
 refine ⟨(xt (by omega)).trans bound,bound,?_⟩
 rw [div_le_iff₀ yp]
 unfold val
 push_cast
 linarith only [vhigh,hi',hh]
lemma kR (d j:ℕ) (d0:2≤d) (d1:d≤7) (j0:2≤j)
  (j1:j≤7) (large:3≤d∨3≤j):(certifiedLine d j).Good:=by
 have ok:ve d j=true:=by
  have h:=rY ⟨d-2,by omega⟩ ⟨j-2,by omega⟩
  simpa only [Nat.sub_add_cancel d0,Nat.sub_add_cancel j0] using h
   (by dsimp only;omega)
 simp only [ve,Bool.and_eq_true] at ok
 have check:=ok
 have d':(2:ℝ)≤d:=by exact_mod_cast d0
 have j':(2:ℝ)≤j:=by exact_mod_cast j0
 have dn:0≤(d:ℝ)-1:=by linarith
 have dp:(0:ℝ)<d:=by linarith
 have jp:(0:ℝ)<j:=by linarith
 let y:=Real.sqrt ((d:ℝ)-1)*Real.sqrt ((j:ℝ)-1) - 1
 have hs:=wp ((d-1)*(j-1))
 rw [Nat.cast_mul,Nat.cast_sub (by omega:1≤d),Nat.cast_sub (by omega:1≤j),
  Nat.cast_one,Real.sqrt_mul dn] at hs
 have ulow:(coeffDen d j:ℝ)≤10^20*y:=by
  unfold coeffDen y
  push_cast
  linarith only [hs.1]
 have uhigh:10^20*y≤(coeffDen d j:ℝ)+1:=by
  unfold coeffDen y
  push_cast
  linarith only [hs.2]
 have ha:=wp (d*j)
 rw [Nat.cast_mul,Real.sqrt_mul dp.le] at ha
 have ar:=vU check.1 ha.1 (by linarith only [ha.2]) ulow uhigh
 have hx:=wp (d-1)
 have hy:=wp (j-1)
 rw [Nat.cast_sub (by omega:1≤d),Nat.cast_one] at hx
 rw [Nat.cast_sub (by omega:1≤j),Nat.cast_one] at hy
 have br:=vU (x:=Real.sqrt ((j:ℝ)-1)+Real.sqrt ((d:ℝ)-1)) check.2
  (by rw [Int.cast_add];linarith only [hx.1,hy.1])
  (by rw [Int.cast_add];linarith only [hx.2,hy.2]) ulow uhigh
 have cancel:ya.corr d j/ya.slope d j=
   (Real.sqrt ((j:ℝ)-1)+Real.sqrt ((d:ℝ)-1))/y:=by
  unfold ya.corr ya.slope y
  exact div_div_div_cancel_right₀ (c:=Real.sqrt (d:ℝ)*Real.sqrt (j:ℝ)) (by positivity) _ _
 unfold Line.Good
 dsimp only
 rw [cancel]
 simp only [ya.slope,inv_div]
 exact ⟨ar.1,ar.2.1,ar.2.2,br.2.1,br.2.2⟩
lemma kQ (d:ℕ) (lo:3≤d) (hi:d≤7):
  xk d (certifiedC d):=by
 have ok:vN d=true:=by
  have h:=kE ⟨d-3,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using h
 obtain ⟨hn,hl,hh⟩:=of_decide_eq_true ok
 have l:(certifiedC d:ℝ)^2*((d:ℝ)*(d-2))≤(100000000:ℝ)^2:=by
  exact_mod_cast hl
 have h:(100000000:ℝ)^2≤((certifiedC d:ℝ)+1)^2*((d:ℝ)*(d-2)):=by
  exact_mod_cast hh
 have dl:(3:ℝ)≤d:=by exact_mod_cast lo
 have dp:0<(d:ℝ)*(d-2):=mul_pos (by linarith) (by linarith)
 have sp:=Real.sqrt_pos.mpr dp
 unfold xk
 rw [Int.cast_natCast]
 constructor
 ·rw [←one_div,le_div_iff₀ sp]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt dp.le]
  unfold val
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [l]
 ·rw [inv_le_iff_one_le_mul₀ sp]
  apply le_of_sq_le_sq _ (mul_nonneg (xt (by omega)) sp.le)
  rw [mul_pow,Real.sq_sqrt dp.le]
  unfold val
  rw [Int.cast_add,Int.cast_one,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h]
end D7Q
end
noncomputable section
open Real D7Norm
open DM (phi_cap phNN)
namespace D7Q
def bigScale:ℤ:=10^42
def sc24:ℤ:=10^24
def initialDensity:ℤ:=398942280401432677939946059934381868475858
def initialRatio:ℤ:=999999998137354852503766443649749005651713
def ratioStep:ℤ:=999999996274709708476979832790763671578367
def bigVal (z:ℤ):ℝ:=(z:ℝ)/10^42
def sVal (z:ℤ):ℝ:=(z:ℝ)/10^24
def dRat:ℕ→ℤ
 | 0=> initialRatio
 | n+1=>(dRat n*ratioStep)/bigScale
def dItr:ℕ→ℤ
 | 0=> initialDensity
 | n+1=>(dItr n*dRat n)/bigScale
def hraw (n:ℕ):=dItr n/10^18
def hnod (n:ℕ):=(n:ℝ)/16384
def ratioExact (n:ℕ):=exp (-((2*(n:ℝ)+1)/536870912))
lemma initial_bound:|bigVal initialDensity - 1/√(2*π)|≤1/10^20:=by
 have rt:0<√(2*π):=by positivity
 rw [abs_le]
 constructor
 ·suffices h:1/√(2*π)≤bigVal initialDensity+1/10^20 by linarith only [h]
  apply (div_le_iff₀ rt).mpr
  apply le_of_sq_le_sq _ (by unfold bigVal initialDensity;positivity)
  rw [mul_pow,sq_sqrt (by positivity:0≤2*π)]
  norm_num [bigVal,initialDensity]
  linarith only [pi_gt_d20]
 ·suffices h:bigVal initialDensity - 1/10^20≤1/√(2*π) by linarith only [h]
  apply (le_div_iff₀ rt).mpr
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity:0≤2*π)]
  norm_num [bigVal,initialDensity]
  linarith only [pi_lt_d20]
lemma ratio_bound:|bigVal initialRatio - exp (-(1/536870912:ℝ))|≤1/10^39:=by
 have lo:=(alternating_bound 6 (1/536870912) (by norm_num)).1 rfl
 have hi:=(alternating_bound 5 (1/536870912) (by norm_num)).2 rfl
 norm_num [poly,Finset.sum_range_succ,Nat.factorial] at lo hi
 norm_num [bigVal,initialRatio,abs_le]
 constructor<;>linarith only [lo,hi]
lemma step_bound:|bigVal ratioStep - exp (-(1/268435456:ℝ))|≤1/10^39:=by
 have lo:=(alternating_bound 6 (1/268435456) (by norm_num)).1 rfl
 have hi:=(alternating_bound 5 (1/268435456) (by norm_num)).2 rfl
 norm_num [poly,Finset.sum_range_succ,Nat.factorial] at lo hi
 norm_num [bigVal,ratioStep,abs_le]
 constructor<;>linarith only [lo,hi]
lemma bigProduct (a b:ℤ):
  |bigVal ((a*b)/bigScale) - bigVal a*bigVal b|≤1/10^42:=by
 have lo:=Int.ediv_mul_le (a*b) (by decide:bigScale≠0)
 have hi:=Int.lt_ediv_add_one_mul_self (a*b) (by decide:0<bigScale)
 have l:=(Int.cast_le (R:=ℝ)).mpr lo
 have r:=(Int.cast_lt (R:=ℝ)).mpr hi
 unfold bigVal bigScale at*
 push_cast at l r ⊢
 exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
lemma product_error {a b:ℤ} {x y u w:ℝ}
  (hx:|x|≤1) (hb:|bigVal b|≤1)
  (ax:|bigVal a - x|≤u) (by':|bigVal b - y|≤w):
  |bigVal ((a*b)/bigScale)-x*y|≤1/10^42+(u+w):=by
 apply (abs_sub_le _ (bigVal a*bigVal b) _).trans
 apply add_le_add (bigProduct a b)
 rw [show bigVal a*bigVal b-x*y=(bigVal a-x)*bigVal b+x*(bigVal b-y) by ring]
 apply (abs_add_le _ _).trans
 rw [abs_mul,abs_mul]
 exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans ax)
  ((mul_le_of_le_one_left (abs_nonneg _) hx).trans by')
lemma ratio_exact_succ (n:ℕ):ratioExact (n+1)=ratioExact n*exp (-(1/268435456:ℝ)):=by
 unfold ratioExact
 rw [←exp_add]
 push_cast
 congr 1
 ring
lemma ratio_safe (n:ℕ):|bigVal (dRat n)|≤1:=by
 have h:0≤dRat n∧dRat n≤bigScale:=by
  induction n with
  | zero=>rw [dRat];decide+kernel
  | succ n ih=>
   rw [dRat]
   have low:0≤dRat n*ratioStep:=mul_nonneg ih.1 (by decide)
   have high:=mul_le_mul ih.2 (show ratioStep≤bigScale by decide)
    (show 0≤ratioStep by decide) (show 0≤bigScale by decide)
   refine ⟨Int.ediv_nonneg low (by decide),?_⟩
   exact (Int.ediv_le_ediv (by decide:0<bigScale) high).trans (by decide)
 have hb:(dRat n:ℝ)≤10^42:=by
  unfold bigScale at h
  exact_mod_cast h.2
 unfold bigVal
 rw [abs_of_nonneg (div_nonneg (by exact_mod_cast h.1) (by positivity))]
 exact (div_le_one (by positivity)).mpr hb
lemma ratio_error (n:ℕ):
  |bigVal (dRat n) - ratioExact n|≤(n+1:ℝ)*2/10^39:=by
 induction n with
 | zero=>
  simp only [dRat,ratioExact,Nat.cast_zero,mul_zero,zero_add]
  exact ratio_bound.trans (by norm_num)
 | succ n ih=>
  rw [dRat,ratio_exact_succ]
  have x:|ratioExact n|≤1:=by
   unfold ratioExact
   rw [abs_of_pos (exp_pos _),exp_le_one_iff]
   exact neg_nonpos.mpr (by positivity)
  have b:|bigVal ratioStep|≤1:=by norm_num [bigVal,ratioStep]
  apply (product_error x b ih step_bound).trans
  push_cast
  linarith
lemma density_succ (n:ℕ):
  phi (hnod (n+1))=phi (hnod n)*ratioExact n:=by
 rw [phi,pdf_bell,pdf_bell,mul_assoc]
 unfold bell hnod ratioExact
 rw [←exp_add]
 push_cast
 congr 2
 ring
lemma density_error (n:ℕ):
  |bigVal (dItr n)-phi (hnod n)|≤
    1/10^20+((n:ℝ)+1)^2*3/10^39:=by
 induction n with
 | zero=>
  simp only [dItr,hnod,Nat.cast_zero,zero_div,phi,pdf_bell,bell,zero_pow,
   ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,neg_zero,exp_zero,mul_one]
  exact initial_bound.trans (by norm_num)
 | succ n ih=>
  rw [dItr,density_succ]
  have x:|phi (hnod n)|≤1:=
   (abs_of_nonneg (show 0≤phi (hnod n) from phNN _)).le.trans
    ((phi_cap _).trans (by norm_num))
  apply (product_error x (ratio_safe n) ih (ratio_error n)).trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) n]
lemma halfRaw_error (n:ℕ) (hn:n≤131072):
  |sVal (hraw n) - phi (hnod n)|≤2/10^20:=by
 have delta:|sVal (hraw n) - bigVal (dItr n)|≤1/10^24:=by
  have lo:=Int.ediv_mul_le (dItr n) (by decide:(10:ℤ)^18≠0)
  have hi:=Int.lt_ediv_add_one_mul_self (dItr n) (by decide:(0:ℤ)<10^18)
  have l:=(Int.cast_le (R:=ℝ)).mpr lo
  have r:=(Int.cast_lt (R:=ℝ)).mpr hi
  unfold sVal hraw bigVal
  push_cast at l r ⊢
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
 have cap:(n:ℝ)≤131072:=by exact_mod_cast hn
 have sq:=pow_le_pow_left₀ (by positivity:0≤(n:ℝ)+1)
  (show (n:ℝ)+1≤131073 by linarith only [cap]) 2
 exact (abs_sub_le _ (bigVal (dItr n)) _).trans
  ((add_le_add delta (density_error n)).trans (by linarith only [sq]))
def nearest (v h:ℤ):=(v*G+h)/(2*h)
lemma x9 (a h:ℤ) (pos:0<h):
  |val (nearest a h) - (a:ℝ)/(2*h)|≤1/200000000:=by
 have hh:0<(h:ℝ):=by exact_mod_cast pos
 have den:(0:ℤ)<2*h:=by omega
 have lo:=Int.ediv_mul_le (a*G+h) den.ne'
 have hi:=Int.lt_ediv_add_one_mul_self (a*G+h) den
 have l:=(Int.cast_le (R:=ℝ)).mpr lo
 have r:=(Int.cast_lt (R:=ℝ)).mpr hi
 change nearest a h*(2*h:ℤ)≤_ at lo
 change ((nearest a h*(2*h:ℤ):ℤ):ℝ)≤_ at l
 change _<(((nearest a h+1)*(2*h):ℤ):ℝ) at r
 unfold G at l r
 push_cast at l r
 rw [abs_le]
 unfold val
 constructor<;>field_simp<;>linarith only [l,r]
def pdfTable (i:ℤ):=nearest (hraw (2*(i-65536).natAbs)) (5*10^23)
lemma Qu:yz pdfTable phi (1/200000000+2/10^15):=by
 intro i lo hi
 let n:=2*(i-65536).natAbs
 have hn:n≤131072:=by unfold n;omega
 have atNode:phi (ym i)=phi (hnod n):=by
  have x:|ym i|=hnod n:=by
   unfold n hnod ym
   push_cast
   rw [Nat.cast_natAbs]
   push_cast
   rw [show (i:ℝ)/8192 - 8=((i:ℝ)-65536)/8192 by ring,abs_div,abs_of_pos (by norm_num:(0:ℝ)<8192)]
   ring
  rw [←x,phi,pdf_bell,pdf_bell]
  unfold bell
  rw [sq_abs]
 rw [atNode]
 have near:|val (pdfTable i) - sVal (hraw n)|≤1/200000000:=by
  unfold sVal
  rw [show (10:ℝ)^24=2*((5*10^23:ℤ):ℝ) by norm_num]
  exact x9 (hraw n) _ (by decide)
 exact (abs_sub_le _ (sVal (hraw n)) _).trans
  (add_le_add near ((halfRaw_error n hn).trans (by norm_num)))
lemma Qv:yl (tab pdfTable) phi 2:=Xo Qu
end D7Q
end
noncomputable section
open Real MeasureTheory Set
namespace D7Q
def sk (w x:ℝ):=w*(w-x)^3/18 - (w-x)^4/24
def sk1 (w x:ℝ):=-w*(w-x)^2/6+(w-x)^3/6
def sk2 (w x:ℝ):=w*(w-x)/3 - (w-x)^2/2
def sk3 (w x:ℝ):=(w-x) - w/3
def we (w x:ℝ):=-w*(w-x)^4/72+(w-x)^5/120
lemma zk (w x:ℝ):
  HasDerivAt (sk w) (sk1 w x) x∧HasDerivAt (sk1 w) (sk2 w x) x∧
  HasDerivAt (sk2 w) (sk3 w x) x∧HasDerivAt (sk3 w) (-1) x∧
  HasDerivAt (we w) (sk w x) x:=by
 have d:=(hasDerivAt_id' x).const_sub w
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold sk sk1
  convert! ((((d.pow 3).const_mul w).div_const 18).sub ((d.pow 4).div_const 24)) using 1
  ring
 ·unfold sk1 sk2
  convert! ((((d.pow 2).const_mul (-w)).div_const 6).add ((d.pow 3).div_const 6)) using 1
  ring
 ·unfold sk2 sk3
  convert! (((d.const_mul w).div_const 3).sub ((d.pow 2).div_const 2)) using 1
  ring
 ·exact d.sub_const (w/3)
 ·unfold we sk
  convert! ((((d.pow 4).const_mul (-w)).div_const 72).add ((d.pow 5).div_const 120)) using 1
  ring
def wb (w:ℝ) (f g h k:ℝ→ℝ) (x:ℝ):=
 sk w x*k x - sk1 w x*h x+sk2 w x*g x - sk3 w x*f x
lemma Qw {f g h k:ℝ→ℝ} {x z:ℝ} (w:ℝ)
  (a:HasDerivAt f (g x) x) (b:HasDerivAt g (h x) x)
  (c:HasDerivAt h (k x) x) (d:HasDerivAt k z x):
  HasDerivAt (wb w f g h k) (f x+sk w x*z) x:=by
 obtain ⟨d0,d1,d2,d3,_⟩:=zk w x
 unfold wb
 convert! ((((d0.mul d).sub (d1.mul c)).add (d2.mul b)).sub (d3.mul a)) using 1
 ring
structure Four (f g h k j:ℝ→ℝ) (a b M:ℝ):Prop where
 cont:Continuous f
 cont1:Continuous g
 cont2:Continuous h
 cont3:Continuous k
 deriv:∀x∈Ioo a b,HasDerivAt f (g x) x∧HasDerivAt g (h x) x∧
  HasDerivAt h (k x) x∧HasDerivAt k (j x) x∧|j x|≤M
variable {f g h k j:ℝ→ℝ} {w m M:ℝ}
lemma zV (pos:0<w) (d:Four f g h k j 0 w M):
  |w/3*(2*f 0+f w)+w^2/6*g 0 - w^4/72*k 0 - (∫ x in (0:ℝ)..w,f x)|≤
   w^5/180*M:=by
 let E (x:ℝ):=wb w f g h k x - ∫ t in (0:ℝ)..x,f t
 have ec:Continuous E:=by
  have a:=d.cont
  have b:=d.cont1
  have c:=d.cont2
  have l:=d.cont3
  apply Continuous.sub
  ·unfold wb sk sk1 sk2 sk3
   fun_prop
  ·exact intervalIntegral.continuous_primitive (fun x y=>a.intervalIntegrable x y) 0
 have ed (x:ℝ) (hx:x∈Ioo 0 w):HasDerivAt E (sk w x*j x) x:=by
  obtain ⟨a,b,c,l,_⟩:=d.deriv _ hx
  have dt:=intervalIntegral.integral_hasDerivAt_right
   (d.cont.intervalIntegrable (μ:=volume) 0 x)
   d.cont.aestronglyMeasurable.stronglyMeasurableAtFilter d.cont.continuousAt
  exact (show f x+sk w x*j x-f x=sk w x*j x by ring) ▸
   ((Qw w a b c l).sub dt)
 obtain ⟨x,hx,q⟩:=exists_ratio_hasDerivAt_eq_ratio_slope E
  (fun x=> sk w x*j x) pos ec.continuousOn ed (we w) (sk w)
  (by unfold we;fun_prop) (fun x _=>(zk w x).2.2.2.2)
 have kp:0< sk w x:=by
  rw [show sk w x=(w-x)^3*(w+3*x)/72 by unfold sk;ring]
  have a:=hx.1
  have b:=sub_pos.mpr hx.2
  positivity
 have ee:E w - E 0=(w^5/180)*j x:=by
  apply mul_right_cancel₀ kp.ne'
  rw [←q]
  unfold we
  ring
 have endpt:w/3*(2*f 0+f w)+w^2/6*g 0 - w^4/72*k 0 -
   (∫ x in (0:ℝ)..w,f x)=E w-E 0:=by
  unfold E wb sk sk1 sk2 sk3
  rw [intervalIntegral.integral_same]
  ring
 rw [endpt,ee,abs_mul,abs_of_pos (by positivity:0<w^5/180)]
 exact mul_le_mul_of_nonneg_left (d.deriv x hx).2.2.2.2 (by positivity)
lemma zU (pos:0<w) (d:Four f g h k j (m-w) (m+w) M):
  |w/3*(f (m-w)+4*f m+f (m+w)) - (∫ x in (m-w)..(m+w),f x)|≤
   M*(2*w)^5/2880:=by
 have inc:Four (fun x=>f (m+x)) (fun x=>g (m+x)) (fun x=>h (m+x))
   (fun x=>k (m+x)) (fun x=>j (m+x)) 0 w M:=by
  refine ⟨d.cont.comp (by fun_prop:Continuous (fun x=> m+x)),
   d.cont1.comp (by fun_prop:Continuous (fun x=> m+x)),
   d.cont2.comp (by fun_prop:Continuous (fun x=> m+x)),
   d.cont3.comp (by fun_prop:Continuous (fun x=> m+x)),?_⟩
  intro x hx
  obtain ⟨a,b,c,e,cap⟩:=d.deriv (m+x)
   ⟨by linarith only [pos,hx.1],by linarith only [hx.2]⟩
  have dx:=(hasDerivAt_id' x).const_add m
  exact ⟨by simpa only [mul_one,Function.comp_def] using a.comp x dx,
   by simpa only [mul_one,Function.comp_def] using b.comp x dx,
   by simpa only [mul_one,Function.comp_def] using c.comp x dx,
   by simpa only [mul_one,Function.comp_def] using e.comp x dx,cap⟩
 have dec:Four (fun x=>f (m-x)) (fun x=>-g (m-x)) (fun x=>h (m-x))
   (fun x=>-k (m-x)) (fun x=>j (m-x)) 0 w M:=by
  refine ⟨d.cont.comp (by fun_prop:Continuous (fun x=> m-x)),
   (d.cont1.comp (by fun_prop:Continuous (fun x=> m-x))).neg,
   d.cont2.comp (by fun_prop:Continuous (fun x=> m-x)),
   (d.cont3.comp (by fun_prop:Continuous (fun x=> m-x))).neg,?_⟩
  intro x hx
  obtain ⟨a,b,c,e,cap⟩:=d.deriv (m-x)
   ⟨by linarith only [hx.2],by linarith only [pos,hx.1]⟩
  have dx:=(hasDerivAt_id' x).const_sub m
  have b':=(b.comp x dx).neg
  have e':=(e.comp x dx).neg
  rw [mul_neg_one,neg_neg] at b' e'
  exact ⟨by simpa only [mul_neg_one,Function.comp_def] using a.comp x dx,
   b',
   by simpa only [mul_neg_one,Function.comp_def] using c.comp x dx,
   e',cap⟩
 have l:=zV pos dec
 have r:=zV pos inc
 rw [intervalIntegral.integral_comp_sub_left,sub_zero] at l
 rw [intervalIntegral.integral_comp_add_left,add_zero] at r
 rw [←intervalIntegral.integral_add_adjacent_intervals (d.cont.intervalIntegrable (m-w) m)
  (d.cont.intervalIntegrable _ _)]
 exact abs_le.mpr ⟨by linarith only [(abs_le.mp l).1,(abs_le.mp r).1],
  by linarith only [(abs_le.mp l).2,(abs_le.mp r).2]⟩
end D7Q
end
noncomputable section
open D7Norm yn Real MeasureTheory Finset ProbabilityTheory
open DM (yN phNN phi_cap xK scale_cap)
namespace D7Q
def dd (x:ℝ):=(x^2-1)*phi x
def ddd (x:ℝ):=(3*x-x^3)*phi x
def dddd (x:ℝ):=(x^4-6*x^2+3)*phi x
lemma k9 (x:ℝ):|dddd x|≤14:=by
 have a:0≤phi x:=phNN x
 have b:phi x≤4/10:=phi_cap x
 have bb:x^2*phi x≤4/5:=by
  rw [phi,pdf_bell,bell,exp_neg,←div_eq_mul_inv,mul_div_left_comm,mul_comm]
  have e:=add_one_le_exp (x^2/2)
  have le:x^2/exp (x^2/2)≤2:=by
   rw [div_le_iff₀ (exp_pos _)]
   linarith only [e]
  exact (mul_le_mul le scale_cap (by positivity) (by norm_num)).trans (by norm_num)
 have cc:x^4*phi x≤16*(4/10):=by
  rw [phi,pdf_bell,bell,exp_neg,←div_eq_mul_inv,mul_div_left_comm,mul_comm]
  have le:x^4/exp (x^2/2)≤16:=by
   rw [div_le_iff₀ (exp_pos _),show x^2/2=x^2/4+x^2/4 by ring,exp_add]
   have sq:x^2/4≤exp (x^2/4):=by linarith only [add_one_le_exp (x^2/4)]
   linarith only [pow_le_pow_left₀ (by positivity:0≤x^2/4) sq 2]
  exact mul_le_mul le scale_cap (by positivity) (by norm_num)
 unfold dddd
 exact abs_le.mpr ⟨by linarith only [mul_nonneg (by positivity:0≤x^4) a,a,bb],
  by linarith only [cc,b,mul_nonneg (sq_nonneg x) a]⟩
lemma vj (a b:ℝ):
  Four phi DM.dPhi dd ddd dddd a b 14:=by
 have co:Continuous phi:=DM.xD
 refine ⟨co,continuous_id.neg.mul co,(by unfold dd;fun_prop),(by unfold ddd;fun_prop),?_⟩
 intro x _
 refine ⟨yN x,xK x,?_,?_,k9 x⟩
 ·have der:=((((hasDerivAt_id' x).pow 2).sub_const 1).mul (yN x))
  change HasDerivAt (fun x=>(x^2-1)*DM.phi x) (ddd x) x
  convert! der using 1
  unfold ddd DM.phi
  simp only [Pi.pow_apply]
  ring
 ·have i:=hasDerivAt_id' x
  have der:=((i.const_mul 3).sub (i.pow 3)).mul (yN x)
  change HasDerivAt (fun x=>(3*x-x^3)*DM.phi x) (dddd x) x
  convert! der using 1
  unfold dddd DM.phi
  simp only [Pi.pow_apply,Pi.sub_apply]
  ring
def rawCell (n:ℕ):=hraw (2*n)+4*hraw (2*n+1)+hraw (2*n+2)
def rawI (a n:ℕ):=∑ i∈range n,rawCell (a+i)
def yh (n:ℕ):=hnod (2*n)
lemma QJ (n:ℕ) (hn:n<65536):
  |sVal (rawCell n)/49152 -
   (yg (yh (n+1))-yg (yh n))|≤1/10^21:=by
 let a:=hnod (2*n)
 let b:=hnod (2*n+1)
 let c:=hnod (2*n+2)
 have ab:b - 1/16384=a:=by unfold a b hnod;push_cast;ring
 have bc:b+1/16384=c:=by unfold b c hnod;push_cast;ring
 have ac:a≤c:=by linarith only [ab,bc]
 have s:=zU (w:=1/16384) (m:=b) (by norm_num) (vj _ _)
 rw [ab,bc,intervalIntegral.integral_of_le ac,←mass ac] at s
 have e0:=abs_le.mp (halfRaw_error (2*n) (by omega))
 have e1:=abs_le.mp (halfRaw_error (2*n+1) (by omega))
 have e2:=abs_le.mp (halfRaw_error (2*n+2) (by omega))
 have eq:sVal (rawCell n)=sVal (hraw (2*n))+
   4*sVal (hraw (2*n+1))+sVal (hraw (2*n+2)):=by
  unfold sVal rawCell
  push_cast
  ring
 rw [eq,yh,show 2*(n+1)=2*n+2 by omega,yh]
 unfold a b c at s
 obtain ⟨l,r⟩:=abs_le.mp s
 exact abs_le.mpr ⟨by linarith only [l,e0.1,e1.1,e2.1],
  by linarith only [r,e0.2,e1.2,e2.2]⟩
lemma zK (a n:ℕ) (h:a+n≤65536):
  |sVal (rawI a n)/49152 -
   (yg (yh (a+n)) - yg (yh a))|≤(n:ℝ)/10^21:=by
 induction n with
 | zero=> simp [rawI,sVal]
 | succ n ih=>
  have e:=abs_le.mp (ih (by omega))
  have c:=abs_le.mp (QJ (a+n) (by omega))
  have eq:sVal (rawI a (n+1))=sVal (rawI a n)+
    sVal (rawCell (a+n)):=by
   rw [rawI,Finset.sum_range_succ]
   simp only [sVal,rawI,Int.cast_add,add_div]
  rw [eq,←Nat.add_assoc,Nat.cast_add,Nat.cast_one]
  exact abs_le.mpr ⟨by linarith only [e.1,c.1],by linarith only [e.2,c.2]⟩
def rawTwo (n:ℕ):ℤ:=
 sc24 - (2*sc24*rawI n (65536-n))/(sc24*6*8192)
lemma QQ (n:ℕ):
  |sVal (rawTwo n) - (1-2*sVal (rawI n (65536-n))/49152)|≤1/10^24:=by
 let a:=2*sc24*rawI n (65536-n)
 let b:=sc24*6*8192
 have l:=(Int.cast_le (R:=ℝ)).mpr (Int.ediv_mul_le a (by decide:b≠0))
 have r:=(Int.cast_lt (R:=ℝ)).mpr (Int.lt_ediv_add_one_mul_self a (by decide:0<b))
 change |sVal (sc24 - a/b) - _|≤_
 unfold a b sVal sc24 at*
 push_cast at l r ⊢
 exact abs_le.mpr ⟨by linarith only [l],by linarith only [r]⟩
lemma zL (n:ℕ) (hn:n≤65536):
  |sVal (rawTwo n) - (2*yg (yh n)-1)|≤4/10^15:=by
 have h:=zK n (65536-n) (by omega)
 rw [Nat.add_sub_of_le hn,show yh 65536=8 by norm_num [yh,hnod],
  yB 8] at h
 have bound:((65536-n:ℕ):ℝ)≤65536:=by exact_mod_cast (show 65536-n≤65536 by omega)
 obtain ⟨l,r⟩:=abs_le.mp h
 obtain ⟨lo,hi⟩:=abs_le.mp (QQ n)
 exact abs_le.mpr ⟨by linarith only [bound,lo,r,cdf_le_one normal 8],
  by linarith only [bound,hi,l,wm]⟩
lemma wE (x:ℝ):yg (-x)=1-yg x:=by
 rw [yB,yB,show normal=gaussianReal 0 1 by rfl,
  zO,xq]
 ring
def cdfTable (i:ℤ):ℤ:=
 let z:=rawTwo (i-65536).natAbs
 nearest (if i<65536 then sc24-z else sc24+z) sc24
lemma kH:yz cdfTable yg (1/200000000+2/10^15):=by
 intro i lo hi
 let n:=(i-65536).natAbs
 have hn:n≤65536:=by unfold n;omega
 obtain ⟨l,r⟩:=abs_le.mp (zL n hn)
 unfold sVal at l r
 by_cases h:i<65536
 ·have loc:ym i=-(yh n):=by
   unfold ym yh hnod n
   push_cast
   rw [Nat.cast_natAbs]
   push_cast
   have neg:(i:ℝ)≤65536:=by exact_mod_cast h.le
   rw [abs_of_nonpos (sub_nonpos.mpr neg)]
   ring
  rw [loc,wE,cdfTable]
  simp only [if_pos h]
  have ne:=x9 (sc24-rawTwo n) sc24 (by decide)
  rw [Int.cast_sub,show (sc24:ℝ)=10^24 by norm_num [sc24]] at ne
  obtain ⟨a,b⟩:=abs_le.mp ne
  change |val (nearest (sc24-rawTwo n) sc24) - _|≤_
  exact abs_le.mpr ⟨by linarith only [a,r],by linarith only [b,l]⟩
 ·have loc:ym i=yh n:=by
   unfold ym yh hnod n
   push_cast
   rw [Nat.cast_natAbs]
   push_cast
   have pos:65536≤(i:ℝ):=by exact_mod_cast (le_of_not_gt h)
   rw [abs_of_nonneg (sub_nonneg.mpr pos)]
   ring
  rw [loc,cdfTable]
  simp only [if_neg h]
  have ne:=x9 (sc24+rawTwo n) sc24 (by decide)
  rw [Int.cast_add,show (sc24:ℝ)=10^24 by norm_num [sc24]] at ne
  obtain ⟨a,b⟩:=abs_le.mp ne
  change |val (nearest (sc24+rawTwo n) sc24) - _|≤_
  exact abs_le.mpr ⟨by linarith only [a,l],by linarith only [b,r]⟩
lemma wS:yl (tab cdfTable) yg 2:=Xm kH
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open wL DM DC
structure Data where
 tailTable:ℕ→ℕ→ℤ→ℤ
 lossTable:ℕ→ℕ→ℤ→ℤ
def Data.row (d:Data) (i:Kind):TableRow i where
 Q:=tab (d.tailTable (i.degree-1) (nodeK i))
 B:=tab (d.lossTable i.degree (nodeK i))
 c:=certifiedC i.degree
def Data.program (d:Data):Program where
 F:=tab cdfTable
 P:=tab pdfTable
 row:=d.row
 line:=certifiedLine
structure wM (d:Data):Prop where
 tails:∀i∈kinds,3≤ i.degree→nodeK i≠0→
  yz (d.tailTable (i.degree-1) (nodeK i))
   (ya.tails (i.degree-1) (nodeK i)) (1/200000000+2/10^9)
 losses:∀i∈kinds,3≤ i.degree→nodeK i≠0→
  yz (d.lossTable i.degree (nodeK i))
   (L i.degree (nodeK i)) (1/200000000+2/10^9)
lemma vg:∀i∈kinds,nodeK i≤ i.degree:=by decide+kernel
lemma QF {d:Data} (h:wM d):d.program.Acc7:=by
 refine ⟨Qv,wS,?_,kR⟩
 intro i hi large nz
 have u:=(kind_dim hi).2
 exact ⟨Xp (by omega) (by omega) _ (h.tails i hi large nz),
  Xl (by omega) u (vg i hi) (h.losses i hi large nz),
  kQ _ large u⟩
def vD (d:Data):Prop:=∀w∈grid,knotBand w.p=true→∃p:Input,xS d.program w p
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DC DM D7Norm yn Real
def bisect (F:ℤ→ℤ) (p:ℤ):ℕ→ℤ→ℤ→ℤ×ℤ
 | 0,a,b=>(a,b)
 | n+1,a,b=>
  if b-a≤1 then (a,b)
  else
   let c:=a+(b-a)/2
   if F c<p then bisect F p n c b else bisect F p n a c
lemma ky (F:ℤ→ℤ) (p:ℤ) (n:ℕ) (a b:ℤ)
  (le:a≤b) (ha:F a<p) (hb:p≤F b):
  let r:=bisect F p n a b
  F r.1<p∧p≤F r.2∧r.2≤b:=by
 induction n generalizing a b with
 | zero=>exact ⟨ha,hb,le_rfl⟩
 | succ n ih=>
  rw [bisect]
  split
  ·exact ⟨ha,hb,le_rfl⟩
  ·dsimp only
   split
   ·next h=>exact ih _ _ (by omega) h hb
   ·next h=>
    have e:=ih a _ (by omega:a≤a+(b-a)/2) ha (le_of_not_gt h)
    exact ⟨e.1,e.2.1,e.2.2.trans (by omega)⟩
lemma v8:yg 1≥8004/10000∧yg (-1)≤1996/10000:=by
 have root:(398/1000:ℝ)≤1/√(2*π):=by
  apply (le_div_iff₀ (sqrt_pos.mpr (by positivity:0<2*π))).mpr
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity:0≤2*π)]
  linarith only [pi_lt_d4]
 have m:=mul_le_mul root kx (by norm_num) (by positivity)
 have r:8004/10000≤yg 1:=by
  rw [yB]
  apply le_trans _ (monotone_cdf normal (by norm_num:(85:ℝ)/100≤1))
  rw [show normal=gaussianReal 0 1 from rfl,xq]
  linarith only [m]
 exact ⟨r,by rw [wE];linarith only [r]⟩
def target (w:Wit) (i:Kind) (center:Bool):ℤ:=
 (w.p:ℤ)*100000+(if center∧i.degree=2 then 0 else (i.offset w:ℤ))
lemma vx (w:Wit) (i:Kind) (c:Bool):
  (target w i c:ℚ)=(if c then yC i w else yq i w)*100000000:=by
 unfold target yC yq Wit.quantile
 cases c<;>by_cases h:i.degree=2<;>
  simp only [h,Bool.false_eq_true,true_and,false_and,if_true,if_false]<;>
  push_cast<;>ring
def endpoints (w:Wit) (i:Kind) (c:Bool):=
 bisect (tab cdfTable) (target w i c+if c then 5 else -5) 28 (-G) G
lemma w6 {w:Wit} (hw:w∈grid) {i:Kind} (hi:i∈kinds) (c:Bool):
  let r:=endpoints w i c
  let p:=target w i c+if c then 5 else -5
  tab cdfTable r.1<p∧p≤tab cdfTable r.2∧r.2≤G:=by
 have low:=(wS (-G)).1
 have high:=(wS G).2
 rw [show val (-G)=-1 by norm_num [val,G]] at low
 rw [show val G=1 by norm_num [val,G]] at high
 have l:=low.trans v8.2
 have h:=v8.1.trans high
 unfold val at l h
 push_cast at l h
 have l':tab cdfTable (-G)≤19960002:=by
  exact_mod_cast (by linarith only [l]:(tab cdfTable (-G):ℝ)≤19960002)
 have h':80039998≤tab cdfTable G:=by
  exact_mod_cast (by linarith only [h]:(80039998:ℝ)≤tab cdfTable G)
 have b:20000000≤target w i c∧target w i c≤68000000:=by
  suffices (20000000:ℚ)≤(target w i c:ℚ)∧(target w i c:ℚ)≤68000000 from by
   exact_mod_cast this
  rw [vx]
  split
  ·constructor<;>linarith [(wn hw hi).1,(wn hw hi).2]
  ·constructor<;>linarith [(x8 hw hi).1,(x8 hw hi).2]
 apply ky _ _ _ _ _ (by decide)<;> split<;>omega
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DC DM
def xInt (w:Wit) (i:Kind):=(endpoints w i false).1
def vInt (w:Wit) (i:Kind):=(endpoints w i true).2
def tInt (w:Wit) (i j:Kind) (z:ℤ):=
 let l:=certifiedLine i.degree j.degree
 loT l.A l.B (xInt w j) z
def commonU (w:Wit) (i:Kind) (z:ℤ):=
 kinds.foldr (fun j u=> min (tInt w i j z) u) (50*G)
def runInput (w:Wit):Input:=⟨vInt w,xInt w,commonU w⟩
lemma commonU_le (w:Wit) (i:Kind) (z:ℤ) {j:Kind} (hj:j∈kinds):
  commonU w i z≤tInt w i j z:=by
 suffices ∀l:List Kind,j∈l→
   l.foldr (fun y u=> min (tInt w i y z) u) (50*G)≤tInt w i j z from this _ hj
 intro l
 induction l with
 | nil=> simp
 | cons k l ih=>
  rw [List.mem_cons,List.foldr_cons]
  rintro (rfl|mem)
  ·exact min_le_left ..
  ·exact (min_le_right ..).trans (ih mem)
def column (d:Data) (w:Wit) (i j:Kind):=
 accum d.program.P (d.program.cost (runInput w) i j) (vInt w i)
def rowTest (C:Wit→Kind→Kind→ℤ) (w:Wit) (vs:List ℕ):Bool:=
 allPaired (fun e (s:ℕ)=>decide (C w e.1 e.2+C w e.2 e.1≤100*(s:ℤ)))
  typePairs vs
def bandTest (C:Wit→Kind→Kind→ℤ) (w:Wit) (vs:List ℕ):Bool:=
 if knotBand w.p then rowTest C w vs else true
def gridTest (d:Data):Bool:=allPaired (bandTest (column d)) grid sampled
lemma kL {C:Wit→Kind→Kind→ℤ} (pass:allPaired (bandTest C) grid sampled=true) {i j:Kind}
  {w:Wit} {s:ℕ} (hs:Cell w (i,j) s) (hb:knotBand w.p=true):
  C w i j+C w j i≤100*(s:ℤ):=by
 obtain ⟨r,c,vs,hw,hvs,he,hs⟩:=hs
 have h:List.Forall₂ (fun a b=>bandTest C a b=true) grid sampled:=
  wD pass (fun _ _ _ t=>t)
 have line:bandTest C w vs=true:=wC (P:=fun a b=>bandTest C a b=true) h r hw hvs
 rw [bandTest,if_pos hb] at line
 unfold rowTest at line
 have e:List.Forall₂ (fun (a:Kind×Kind) (b:ℕ)=>
   C w a.1 a.2+C w a.2 a.1≤100*(b:ℤ)) typePairs vs:=
  wD line (fun _ _ _ t=>of_decide_eq_true t)
 exact wC (P:=fun (a:Kind×Kind) (b:ℕ)=>
  C w a.1 a.2+C w a.2 a.1≤100*(b:ℤ)) e c he hs
set_option maxRecDepth 6000 in
lemma ry {d:Data} (pass:gridTest d=true):vD d:=by
 intro w hw hb
 refine ⟨runInput w,?_,?_,?_,?_,?_⟩
 ·intro i hi
  simp only [runInput,Data.program,xInt]
  have H:=(w6 hw hi false).1
  have e:tab cdfTable (endpoints w i false).1+5≤target w i false:=by
   simp only [Bool.false_eq_true,if_false] at H
   omega
  rw [show yq i w*100000000=(target w i false:ℚ) by rw [vx];rfl]
  exact_mod_cast e
 ·intro i hi
  simp only [runInput,Data.program,vInt]
  have H:=(w6 hw hi true).2.1
  rw [show yC i w*100000000=(target w i true:ℚ) by rw [vx];rfl]
  simp only [if_true] at H
  exact_mod_cast H
 ·intro i hi
  exact (w6 hw hi true).2.2
 ·intro i _ _ _ j hj n _
  simp only [runInput,Data.program,Program.t]
  exact commonU_le w i (node (vInt w i) n) hj
 ·intro i j s cell
  exact kL (C:=column d) pass cell hb
end D7Q
end
section
namespace D7Q
def yL (d:ℕ) (q:ℕ→ℕ→ℤ) (E:ℝ):Prop:=
 ∀k,1≤k→k≤d→∀n,n≤65536→
  |sVal (q k n) - ya.tails d k (yh n)|≤E
end D7Q
end
noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
namespace ya
variable {ι Ω:Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ:Measure Ω} {I:Finset ι} {R:ι→Ω→ℝ}
lemma yf.neg (h:yf μ I R):yf μ I (-R) where
 measurable i hi:=(h.measurable i hi).neg
 joint:=h.joint.map (-ContinuousLinearMap.id ℝ (ι→ℝ))
 marginal i hi:=by
  change μ.map ((fun z:ℝ=>-z) ∘ R i)=_
  rw [←Measure.map_map (g:=fun z:ℝ=>-z) measurable_id.neg (h.measurable i hi),h.marginal i hi,
   gaussianReal_map_neg,neg_zero]
 corr i hi j hj ne:=by
  rw [Pi.neg_apply,Pi.neg_apply,covariance_neg_left,covariance_neg_right,
   neg_neg,h.corr i hi j hj ne]
omit [Fintype ι] in
lemma yf.ne_const (h:yf μ I R) {i:ι} (hi:i∈I) (x:ℝ):
  ∀ᵐ ω ∂μ,R i ω≠x:=by
 have:NullSingletonClass (gaussianReal 0 1):=nullSingletonClass_gaussianReal one_ne_zero
 rw [ae_iff]
 simp only [ne_eq,not_not]
 change μ (R i ⁻¹' {x})=0
 rw [←Measure.map_apply (h.measurable i hi) (measurableSet_singleton x),
  h.marginal i hi,measure_singleton]
lemma kf {d k:ℕ} (hd:2≤d) (hk:k≤d) (x:ℝ):
  tails d k (-x)=1 - tails d (d-k+1) x:=by
 have h:=yU hd
 have card:(univ:Finset (Fin d)).card=d:=by simp
 have ties:∀ᵐ ω ∂yd (Fin d),∀i:Fin d,yc i ω≠x:=
  ae_all_iff.mpr fun i=>h.ne_const (mem_univ i) x
 rw [←wh d hd h.neg card k (-x),←wh d hd h card (d-k+1) x]
 unfold Q
 rw [←probReal_univ (μ:=yd (Fin d)),←measureReal_compl (yQ _ _ h.measurable)]
 apply measureReal_congr
 filter_upwards [ties] with ω ht
 apply propext
 change (k:ℝ)≤count univ (-yc) (fun _=>-x) ω↔¬((d-k+1:ℕ):ℝ)≤count univ yc (fun _=>x) ω
 simp only [yx,Nat.cast_le]
 have eq:(univ.filter fun i:Fin d=>(-yc) i ω≤-x)=
   (univ.filter fun i:Fin d=>¬yc i ω≤x):=by
  apply filter_congr
  intro i _
  simp only [Pi.neg_apply,neg_le_neg_iff,not_le]
  exact ⟨fun le=>lt_of_le_of_ne le (ht i).symm,fun lt=>lt.le⟩
 rw [eq]
 have card':=card_filter_add_card_filter_not (s:=univ) (fun i:Fin d=>yc i ω≤x)
 omega
end ya
open ya yn
namespace D7Q
lemma kw:yL 2
  (fun k=> if k=1 then fun _=> sc24 else rawTwo) (4/10^15):=by
 intro k lo hi n hn
 have pos:0≤yh n:=by unfold yh hnod;positivity
 have mono:=monotone_cdf normal pos
 have half:=wE 0
 rw [neg_zero,yB] at half
 have bounds:=(yU (by decide:2≤2)).base_pair (by simp) (yh n)
 rw [←cdf_eq_real,show gaussianReal 0 1=normal by rfl,←yB] at bounds
 rw [←yB (yh n)] at mono
 have a:1≤2*yg (yh n):=by linarith
 rcases (show k=1∨k=2 by omega) with rfl | rfl
 ·rw [tails,bounds.1,min_eq_left a]
  norm_num [sVal,sc24]
 ·rw [tails,bounds.2,max_eq_right (by linarith only [a])]
  exact zL n hn
end D7Q
open D7Q
namespace ya
lemma z8 {d k:ℕ} (lo:2≤d) (hi:d≤7) (hk:1≤k) (hk':k≤d)
  {x:ℝ} (hx:8≤x):|1 - tails d k x|≤7/10^15:=by
 have ref:=kf (k:=d-k+1) lo (by omega) x
 rw [show d-(d-k+1)+1=k by omega] at ref
 rw [←ref,abs_of_nonneg (show 0≤tails d (d-k+1) (-x) from measureReal_nonneg)]
 have lim:=((yU lo).small_left (d-k)).const_sub (tails d (d-k+1) (-x))
 rw [sub_zero] at lim
 apply le_of_tendsto lim
 filter_upwards [eventually_le_atBot (-x)] with y hy
 have h:=(z9 lo (d-k+1) hy).2
 have bound:cdf normal (-x) - cdf normal y≤1/10^15:=by
  have xle:=monotone_cdf normal (neg_le_neg hx)
  linarith only [xle,cdf_nonneg normal y,xX]
 exact h.trans ((mul_le_mul (show (d:ℝ)≤7 by exact_mod_cast hi)
  bound (sub_nonneg.mpr (monotone_cdf normal hy)) (by norm_num)).trans (by norm_num))
end ya
end
noncomputable section
open Finset ya
namespace D7Q
def refR (d:ℕ) (q:ℕ→ℕ→ℤ) (k:ℕ) (i:ℤ):ℤ:=
 let n:=(i-65536).natAbs
 if i<65536 then sc24 - q (d-k+1) n else q k n
def reflectQ (d:ℕ) (q:ℕ→ℕ→ℤ) (k:ℕ) (i:ℤ):ℤ:=
 if k=0 then G else if d<k then 0 else
  nearest (refR d q k i) (5*10^23)
def reflectL (d:ℕ) (q:ℕ→ℕ→ℤ) (k:ℕ) (i:ℤ):ℤ:=
 nearest (∑ j∈range k,(sc24 - refR d q (j+1) i)) (5*10^23*d)
variable {d k:ℕ} {q:ℕ→ℕ→ℤ}
lemma zW (a:ℤ):sVal (sc24-a)=1-sVal a:=by
 unfold sVal sc24
 push_cast
 ring
lemma zN {E:ℝ} (hd:2≤d) (nodes:yL d q E)
  (lo:1≤k) (hi:k≤d) {i:ℤ} (hl:0≤ i) (hr:i≤131072):
  |sVal (refR d q k i) - tails d k (ym i)|≤E:=by
 let n:=(i-65536).natAbs
 have hn:n≤65536:=by unfold n;omega
 by_cases h:i<65536
 ·have loc:ym i=-(yh n):=by
   unfold ym yh hnod n
   push_cast
   rw [Nat.cast_natAbs]
   push_cast
   have neg:(i:ℝ)≤65536:=by exact_mod_cast h.le
   rw [abs_of_nonpos (sub_nonpos.mpr neg)]
   ring
  rw [loc,kf hd hi]
  simp only [refR,if_pos h,zW,sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  exact nodes _ (by omega) (by omega) n hn
 ·have loc:ym i=yh n:=by
   unfold ym yh hnod n
   push_cast
   rw [Nat.cast_natAbs]
   push_cast
   have pos:65536≤(i:ℝ):=by exact_mod_cast (le_of_not_gt h)
   rw [abs_of_nonneg (sub_nonneg.mpr pos)]
   ring
  rw [loc]
  simp only [refR,if_neg h]
  exact nodes k lo hi n hn
lemma QU (hd:2≤d) (nodes:yL d q (2/10^9)) (k:ℕ):
  yz (reflectQ d q k) (tails d k) (1/200000000+2/10^9):=by
 intro i hl hr
 unfold reflectQ
 by_cases h0:k=0
 ·subst k
  rw [if_pos rfl,tails,yT]
  norm_num [G,val]
 rw [if_neg h0]
 by_cases h:d<k
 ·rw [if_pos h,tails,xv (by simpa)]
  norm_num [val]
 rw [if_neg h]
 have ne:=x9 (refR d q k i) (5*10^23) (by decide)
 rw [show 2*(((5*10^23:ℤ):ℝ))=10^24 by norm_num] at ne
 exact (abs_sub_le _ (sVal (refR d q k i)) _).trans
  (add_le_add ne (zN hd nodes (by omega) (by omega) hl hr))
lemma QT (hd:2≤d) (nodes:yL d q (2/10^9)) (hk:k≤d):
  yz (reflectL d q k) (L d k) (1/200000000+2/10^9):=by
 intro i hl hr
 let r:=fun j=>refR d q (j+1) i
 let a:=∑ j∈range k,(sc24 - r j)
 have dp:0<d:=by omega
 have ne:=x9 a (5*10^23*d) (by positivity)
 have eq:(a:ℝ)/(2*((5*10^23*(d:ℤ):ℤ):ℝ))=
   (∑ j∈range k,(1 - sVal (r j)))/(d:ℝ):=by
  rw [show 2*((5*10^23*(d:ℤ):ℤ):ℝ)=10^24*d by push_cast;ring,←div_div]
  congr 1
  unfold a
  rw [Int.cast_sum,sum_div]
  exact sum_congr rfl fun j _=>zW _
 rw [eq] at ne
 refine (abs_sub_le _ _ _).trans (add_le_add ne ?_)
 unfold L
 rw [←sub_div,←sum_sub_distrib]
 apply wQ dp hk _ (by positivity)
 intro j hj
 rw [sub_sub_sub_cancel_left,abs_sub_comm]
 exact zN hd nodes (by omega) (mem_range.mp hj |>.trans_le hk) hl hr
end D7Q
end
noncomputable section
open Real MeasureTheory Set
namespace D7Q
private lemma yZ {f g:ℝ→ℝ} (c:Continuous f)
  (der:∀x∈Ioo (0:ℝ) 3,HasDerivAt f (g x) x)
  {a b:ℝ} (l:0≤a) (lt:a<b) (r:b≤3) (fa:f a=0) (fb:f b=0):
  ∃t,0<t∧t<3∧a<t∧t<b∧g t=0:=by
 obtain ⟨t,h,z⟩:=exists_hasDerivAt_eq_zero lt c.continuousOn (fa.trans fb.symm)
  (fun x hx=>der x ⟨l.trans_lt hx.1,hx.2.trans_le r⟩)
 exact ⟨t,l.trans_lt h.1,h.2.trans_le r,h.1,h.2,z⟩
private lemma rz {f g h k j:ℝ→ℝ}
  (cf:Continuous f) (cg:Continuous g) (ch:Continuous h) (ck:Continuous k)
  (df:∀x∈Ioo (0:ℝ) 3,HasDerivAt f (g x) x)
  (dg:∀x∈Ioo (0:ℝ) 3,HasDerivAt g (h x) x)
  (dh:∀x∈Ioo (0:ℝ) 3,HasDerivAt h (k x) x)
  (dk:∀x∈Ioo (0:ℝ) 3,HasDerivAt k (j x) x)
  (a b c:ℝ) (la:0<a) (ab:a<b) (bc:b<c) (cr:c<3)
  (z:f 0=0) (za:f a=0) (zb:f b=0) (zc:f c=0) (r:f 3=0):
  ∃x∈Ioo (0:ℝ) 3,j x=0:=by
 obtain ⟨p,p0,_,_,p1,P⟩:=yZ cf df le_rfl la (ab.trans (bc.trans cr)).le z za
 obtain ⟨q,q0,q3,q1,q2,Q⟩:=yZ cf df la.le ab (bc.trans cr).le za zb
 obtain ⟨s,s0,s3,s2,s4,S⟩:=yZ cf df (la.trans ab).le bc cr.le zb zc
 obtain ⟨t,_,t3,t4,_,T⟩:=yZ cf df (la.trans (ab.trans bc)).le cr le_rfl zc r
 obtain ⟨u,u0,_,_,u1,U⟩:=yZ cg dg p0.le (p1.trans q1) q3.le P Q
 obtain ⟨v,v0,v3,v1,v2,V⟩:=yZ cg dg q0.le (q2.trans s2) s3.le Q S
 obtain ⟨w,_,w3,w2,_,W⟩:=yZ cg dg s0.le (s4.trans t4) t3.le S T
 obtain ⟨e,e0,_,_,e1,E⟩:=yZ ch dh u0.le (u1.trans v1) v3.le U V
 obtain ⟨y,_,y3,y1,_,Y⟩:=yZ ch dh v0.le (v2.trans w2) w3.le V W
 obtain ⟨x,x0,x3,_,_,X⟩:=yZ ck dk e0.le (e1.trans y1) y3.le E Y
 exact ⟨x,⟨x0,x3⟩,X⟩
def yu (a b c d t:ℝ):=
 (-(t-1)*(t-2)*(t-3)*a+3*t*(t-2)*(t-3)*b -
  3*t*(t-1)*(t-3)*c+t*(t-1)*(t-2)*d)/6
def yt (t:ℝ):=t*(t-1)*(t-2)*(t-3)
def cp (a b c d r x:ℝ):=yu a b c d x+r*yt x
def cp1 (a b c d r x:ℝ):=
 (-11*a+18*b-9*c+2*d)/6+(2*a-5*b+4*c-d)*x+
 (-a+3*b-3*c+d)/2*x^2+r*(4*x^3-18*x^2+22*x-6)
def cp2 (a b c d r x:ℝ):=
 2*a-5*b+4*c-d+(-a+3*b-3*c+d)*x+r*(12*x^2-36*x+22)
def cp3 (a b c d r x:ℝ):=-a+3*b-3*c+d+r*(24*x-36)
lemma wr (a b c d r x:ℝ):
  HasDerivAt (cp a b c d r) (cp1 a b c d r x) x∧
  HasDerivAt (cp1 a b c d r) (cp2 a b c d r x) x∧
  HasDerivAt (cp2 a b c d r) (cp3 a b c d r x) x∧
  HasDerivAt (cp3 a b c d r) (24*r) x:=by
 have i:=hasDerivAt_id' x
 have j:=i.sub_const 1
 have k:=i.sub_const 2
 have l:=i.sub_const 3
 refine ⟨?_,?_,?_,?_⟩
 ·have h0:=((j.neg.mul k).mul l).mul_const a
  have h1:=(((i.const_mul 3).mul k).mul l).mul_const b
  have h2:=(((i.const_mul 3).mul j).mul l).mul_const c
  have h3:=((i.mul j).mul k).mul_const d
  have h4:=(((i.mul j).mul k).mul l).const_mul r
  unfold cp yu yt cp1
  convert! (((((h0.add h1).sub h2).add h3).div_const 6).add h4) using 1
  simp only [Pi.neg_apply,Pi.mul_apply]
  ring
 ·have h1:=(i.const_mul (2*a-5*b+4*c-d)).const_add ((-11*a+18*b-9*c+2*d)/6)
  have h2:=(i.pow 2).const_mul ((-a+3*b-3*c+d)/2)
  have h3:=(((((i.pow 3).const_mul 4).sub ((i.pow 2).const_mul 18)).add
   (i.const_mul 22)).sub_const 6).const_mul r
  unfold cp1 cp2
  convert! ((h1.add h2).add h3) using 1
  ring
 ·have h1:=(i.const_mul (-a+3*b-3*c+d)).const_add (2*a-5*b+4*c-d)
  have h2:=((((i.pow 2).const_mul 12).sub (i.const_mul 36)).add_const 22).const_mul r
  unfold cp2 cp3
  convert! h1.add h2 using 1
  ring
 ·unfold cp3
  convert! (((i.const_mul 24).sub_const 36).const_mul r).const_add (-a+3*b-3*c+d) using 1
  ring
private lemma k6 {f g h k j:ℝ→ℝ} {M t:ℝ}
  (s:Four f g h k j 0 3 M) (lo:0≤t) (hi:t≤3)
  (nz:yt t≠0):
  ∃x∈Ioo (0:ℝ) 3,j x=24*((f t-yu (f 0) (f 1) (f 2) (f 3) t)/yt t):=by
 let a:=f 0
 let b:=f 1
 let c:=f 2
 let d:=f 3
 let r:=(f t-yu a b c d t)/yt t
 let F (x:ℝ):=f x - cp a b c d r x
 have z0:F 0=0:=by unfold F a cp yu yt;ring
 have z1:F 1=0:=by unfold F b cp yu yt;ring
 have z2:F 2=0:=by unfold F c cp yu yt;ring
 have z3:F 3=0:=by unfold F d cp yu yt;ring
 have zt:F t=0:=by unfold F cp r;rw [div_mul_cancel₀ _ nz];ring
 have run:=rz (f:=F)
  (g:=fun x=>g x-cp1 a b c d r x) (h:=fun x=>h x-cp2 a b c d r x)
  (k:=fun x=>k x-cp3 a b c d r x) (j:=fun x=>j x-24*r)
  (s.cont.sub (by unfold cp yu yt;fun_prop))
  (s.cont1.sub (by unfold cp1;fun_prop))
  (s.cont2.sub (by unfold cp2;fun_prop))
  (s.cont3.sub (by unfold cp3;fun_prop))
  (fun x hx=>(s.deriv x hx).1.sub (wr a b c d r x).1)
  (fun x hx=>(s.deriv x hx).2.1.sub (wr a b c d r x).2.1)
  (fun x hx=>(s.deriv x hx).2.2.1.sub (wr a b c d r x).2.2.1)
  (fun x hx=>(s.deriv x hx).2.2.2.1.sub (wr a b c d r x).2.2.2)
 have e:∃x∈Ioo (0:ℝ) 3,j x-24*r=0:=by
  have lt:0<t:=lo.lt_of_ne (by rintro rfl;simp [yt] at nz)
  have rt:t<3:=hi.lt_of_ne (by rintro rfl;norm_num [yt] at nz)
  rcases lt_trichotomy t 1 with p|eq|p
  ·exact run t 1 2 lt p (by norm_num) (by norm_num) z0 zt z1 z2 z3
  ·subst t;norm_num [yt] at nz
  rcases lt_trichotomy t 2 with q|eq|q
  ·exact run 1 t 2 (by norm_num) p q (by norm_num) z0 z1 zt z2 z3
  ·subst t;norm_num [yt] at nz
  ·exact run 1 2 t (by norm_num) (by norm_num) q rt z0 z1 z2 zt z3
 obtain ⟨x,hx,eq⟩:=e
 exact ⟨x,hx,sub_eq_zero.mp eq⟩
lemma kF {t:ℝ} (lo:0≤t) (hi:t≤3):|yt t|≤9:=by
 have a:0≤t*(3-t):=mul_nonneg lo (sub_nonneg.mpr hi)
 have b:t*(3-t)≤3:=by linarith only [sq_nonneg (t-3/2)]
 have c:|(t-1)*(t-2)|≤3:=by
  rw [abs_le]
  constructor<;>linarith only [a,b]
 rw [show yt t=-((t*(3-t))*((t-1)*(t-2))) by unfold yt;ring,
  abs_neg,abs_mul,abs_of_nonneg a]
 exact (mul_le_mul b c (abs_nonneg _) (by norm_num)).trans (by norm_num)
lemma k3 {f g h k j:ℝ→ℝ} {M t:ℝ}
  (s:Four f g h k j 0 3 M) (lo:0≤t) (hi:t≤3):
  |yu (f 0) (f 1) (f 2) (f 3) t - f t|≤(9/24)*M:=by
 have m:=(abs_nonneg _).trans (s.deriv 1 ⟨by norm_num,by norm_num⟩).2.2.2.2
 by_cases nz:yt t=0
 ·simp only [yt,mul_eq_zero,sub_eq_zero] at nz
  rcases nz with ((rfl|rfl)|rfl)|rfl<;>
   norm_num [yu]<;>ring_nf<;>positivity
 obtain ⟨x,hx,eq⟩:=k6 s lo hi nz
 have e:yu (f 0) (f 1) (f 2) (f 3) t - f t=-yt t*j x/24:=by
  rw [eq]
  field_simp
  ring
 rw [e,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<24)]
 linarith only [mul_le_mul (kF lo hi) (s.deriv x hx).2.2.2.2
  (abs_nonneg _) (by norm_num)]
lemma k4 {t:ℝ} (lo:0≤t) (hi:t≤3):
  |-(t-1)*(t-2)*(t-3)|+|3*t*(t-2)*(t-3)|+
   |-(3*t*(t-1)*(t-3))|+|t*(t-1)*(t-2)|≤12:=by
 have first {s:ℝ} (l:0≤ s) (u:s≤1):3*s*(s-1)*(s-3)≤3:=by
  have a:s*(1-s)≤1/4:=by linarith only [sq_nonneg (s-1/2)]
  have b:=mul_le_mul a (show 3-s≤3 by linarith only [l])
   (by linarith only [u]) (by norm_num)
  linarith only [b]
 rw [abs_neg (3*t*(t-1)*(t-3)),abs_mul,abs_mul,abs_neg]
 simp only [abs_mul,abs_of_nonneg lo,abs_of_nonneg (by norm_num:(0:ℝ)≤3),
  abs_of_nonpos (sub_nonpos.mpr hi)]
 rcases le_total t 1 with l|l
 ·rw [abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonpos (show t-2≤0 by linarith)]
  linarith only [first lo l]
 rcases le_total t 2 with r|r
 ·rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr r)]
  linarith only [sq_nonneg (t-3/2)]
 ·rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr r)]
  linarith only [first (sub_nonneg.mpr hi) (by linarith only [r])]
lemma k5 {t a b c d A B C D ε:ℝ} (lo:0≤t) (hi:t≤3)
  (e0:|a-A|≤ε) (e1:|b-B|≤ε) (e2:|c-C|≤ε) (e3:|d-D|≤ε):
  |yu a b c d t-yu A B C D t|≤2*ε:=by
 let v:=-(t-1)*(t-2)*(t-3)
 let w:=3*t*(t-2)*(t-3)
 let y:=-(3*t*(t-1)*(t-3))
 let z:=t*(t-1)*(t-2)
 have e:yu a b c d t-yu A B C D t=
   (v*(a-A)+w*(b-B)+y*(c-C)+z*(d-D))/6:=by unfold yu v w y z;ring
 rw [e,abs_div,abs_of_pos (by norm_num:(0:ℝ)<6)]
 apply (div_le_iff₀ (by norm_num:(0:ℝ)<6)).mpr
 apply le_trans (b:=|v*(a-A)|+|w*(b-B)|+|y*(c-C)|+|z*(d-D)|)
 ·exact (abs_add_le _ _).trans (add_le_add
   ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
 simp only [abs_mul]
 have total:|v|+|w|+|y|+|z|≤12:=k4 lo hi
 linarith only [mul_le_mul_of_nonneg_right total ((abs_nonneg _).trans e0),
  mul_le_mul_of_nonneg_left e0 (abs_nonneg v),mul_le_mul_of_nonneg_left e1 (abs_nonneg w),
  mul_le_mul_of_nonneg_left e2 (abs_nonneg y),mul_le_mul_of_nonneg_left e3 (abs_nonneg z)]
lemma Four.rescale {f g h k j:ℝ→ℝ} {M a:ℝ}
  (s:Four f g h k j a (a+3/8192) M):
  ∃g' h' k' j',Four (fun x=>f (a+x/8192)) g' h' k' j' 0 3 (M/8192^4):=by
 let z (x:ℝ):=a+x/8192
 have c:Continuous z:=by unfold z;fun_prop
 refine ⟨fun x=>g (z x)/8192,fun x=>h (z x)/8192^2,
  fun x=>k (z x)/8192^3,fun x=>j (z x)/8192^4,
  s.cont.comp c,(s.cont1.comp c).div_const _,(s.cont2.comp c).div_const _,
  (s.cont3.comp c).div_const _,?_⟩
 intro x hx
 have dz:HasDerivAt z (1/8192) x:=((hasDerivAt_id' x).div_const 8192).const_add a
 have ax:z x∈Ioo a (a+3/8192):=by
  unfold z
  exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
 obtain ⟨d0,d1,d2,d3,limit⟩:=s.deriv _ ax
 refine ⟨?_,?_,?_,?_,?_⟩
 ·convert! d0.comp x dz using 1
  ring
 ·convert! (d1.comp x dz).div_const 8192 using 1
  ring
 ·convert! (d2.comp x dz).div_const (8192^2) using 1
  ring
 ·convert! (d3.comp x dz).div_const (8192^3) using 1
  ring
 ·rw [abs_div,abs_of_pos (by positivity:(0:ℝ)<8192^4)]
  exact div_le_div_of_nonneg_right limit (by positivity)
end D7Q
end
noncomputable section
open ya
namespace D7Q
def scaledRoot (d:ℕ):ℤ:=Nat.sqrt (10^48*d/(4*(d-2)))
def cubicArg (d j:ℕ):ℤ:=(j:ℤ)*scaledRoot d
lemma Q3 (d:ℕ) (lo:3≤d) (hi:d≤7):
  0≤ scaledRoot d∧
  (2*scaledRoot d)^2*((d:ℤ)*(d-2))≤(d*10^24:ℤ)^2∧
  (d*10^24:ℤ)^2≤(2*(scaledRoot d+1))^2*((d:ℤ)*(d-2)):=by
 interval_cases d<;>decide+kernel
lemma kY {d j:ℕ} (lo:3≤d) (hi:d≤7) (hj:j≤131072):
  0≤cubicArg d j∧sVal (cubicArg d j)/8192≤ye d (hnod j) (hnod j)∧
   ye d (hnod j) (hnod j)≤ sVal (cubicArg d j)/8192+16/10^24:=by
 obtain ⟨h,l,r⟩:=Q3 d lo hi
 refine ⟨mul_nonneg (by positivity) h,?_⟩
 let x:=(scaledRoot d:ℝ)
 let s:=Real.sqrt ((d:ℝ)*(d-2))
 have dp:(3:ℝ)≤d:=by exact_mod_cast lo
 have hp:0<(d:ℝ)*((d:ℝ)-2):=by nlinarith
 have sp:0< s:=Real.sqrt_pos.mpr hp
 have sx:s^2=(d:ℝ)*(d-2):=Real.sq_sqrt hp.le
 have xp:0≤x:=by unfold x;exact_mod_cast h
 have low:(2*x*s)^2≤((d:ℝ)*10^24)^2:=by
  rw [mul_pow,sx]
  unfold x
  exact_mod_cast l
 have high:((d:ℝ)*10^24)^2≤(2*(x+1)*s)^2:=by
  rw [mul_pow (2*(x+1)) s,sx]
  unfold x
  exact_mod_cast r
 have a:=le_of_sq_le_sq low (by positivity)
 have b:=le_of_sq_le_sq high (by positivity)
 have e:sVal (cubicArg d j)=(j:ℝ)*x/10^24:=by simp [sVal,cubicArg,x]
 have f:ye d (hnod j) (hnod j)=((j:ℝ)*d)/(16384*s):=by
  change s⁻¹*(((d:ℝ)-1)*((j:ℝ)/16384)+(j:ℝ)/16384)=_
  ring
 rw [e,f,le_div_iff₀ (by positivity:(0:ℝ)<16384*s),
  div_le_iff₀ (by positivity:(0:ℝ)<16384*s)]
 have jc:(j:ℝ)≤131072:=by exact_mod_cast hj
 constructor
 ·linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]
 ·linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) j),
   mul_le_mul_of_nonneg_right jc sp.le]
end D7Q
end
noncomputable section
open D7Q D7Norm ProbabilityTheory Real
open DM (phNN phi_cap dPhi y8 scale_cap)
namespace ya
def vm (a b:ℕ→ℝ):ℕ→ℝ
 | 0=>a 0*b 0
 | 1=>a 1*b 0+a 0*b 1
 | 2=>a 2*b 0+2*a 1*b 1+a 0*b 2
 | 3=>a 3*b 0+3*a 2*b 1+3*a 1*b 2+a 0*b 3
 | 4=>a 4*b 0+4*a 3*b 1+6*a 2*b 2+4*a 1*b 3+a 0*b 4
 | _=>0
def xA:ℕ→ℝ
 | 0=>7/10
 | 1=>7/10
 | 2=>14/10
 | 3=>42/10
 | 4=>168/10
 | _=>0
def vf (b:ℕ→ℝ) (j:ℕ):=
 if j=0 then (1:ℝ) else (7/4)^j*(2*b j)
def wl (d:ℕ) (b:ℕ→ℝ):ℕ→ℝ
 | 0=>1
 | j+1=>(d:ℝ)*vm xA (vf b) j
def wa:ℕ→ℝ
 | 0=>1
 | 1=>2
 | 2=>2
 | 3=>3
 | 4=>9
 | 5=>34
 | _=>0
def bnd:ℕ→ℕ→ℝ
 | 0 | 1 | 2=>wa
 | d+3=>wl (d+3) (bnd (d+2))
lemma kA:bnd 2=wa:=by rw [bnd]
lemma kz {d:ℕ} (hd:3≤d):bnd d=wl d (bnd (d-1)):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hd
 rw [Nat.add_comm,bnd]
 rfl
lemma kB (d:ℕ):bnd d 0=1:=by
 match d with
 | 0 | 1 | 2=> simp [bnd,wa]
 | d+3=>rw [bnd,wl]
def yo (d k:ℕ) (x:ℝ):=
 if d=2 then (if k=2 then 2*phi x else 0)
 else if k=0 then 0 else (d:ℝ)*yK d (k-1) x
lemma wF {d:ℕ} (hd:3≤d) (k:ℕ) (x:ℝ):
  yo d (k+1) x=(d:ℝ)*gaussianPDFReal 0 1 x*
   (tails (d-1) k (ye d x x) - tails (d-1) (k+1) (ye d x x)):=by
 rw [yo,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel,yK,mul_assoc]
lemma QB (x:ℝ) (pos:0<x):|ddd x|≤42/10:=by
 have a:0≤phi x:=phNN x
 have s:0≤x^2*phi x:=mul_nonneg (sq_nonneg _) a
 have b:x^2*phi x≤4/5:=by
  rw [phi,pdf_bell,bell,exp_neg,←div_eq_mul_inv,mul_div_left_comm,mul_comm]
  have le:x^2/exp (x^2/2)≤2:=by
   rw [div_le_iff₀ (exp_pos _)]
   linarith only [add_one_le_exp (x^2/2)]
  exact (mul_le_mul le scale_cap (by positivity) (by norm_num)).trans (by norm_num)
 have c:x^4*phi x≤16*(4/10):=by
  rw [phi,pdf_bell,bell,exp_neg,←div_eq_mul_inv,mul_div_left_comm,mul_comm]
  have le:x^4/exp (x^2/2)≤16:=by
   rw [div_le_iff₀ (exp_pos _),show x^2/2=x^2/4+x^2/4 by ring,exp_add]
   have sq:x^2/4≤exp (x^2/4):=by linarith only [add_one_le_exp (x^2/4)]
   linarith only [pow_le_pow_left₀ (by positivity:0≤x^2/4) sq 2]
  exact mul_le_mul le scale_cap (by positivity) (by norm_num)
 have m:-(1/4)≤-x*phi x:=(y8 x).1
 unfold ddd
 apply abs_le.mpr
 constructor
 ·linarith only [b,c,mul_nonneg pos.le a,
   mul_nonneg (sq_nonneg (x^2-x)) a]
 ·linarith only [m,mul_nonneg (pow_nonneg pos.le 3) a]
end ya
end
noncomputable section
open ya MeasureTheory Finset
namespace D7Q
def cubicIndex (v:ℤ):ℕ:=(min 65533 (v/sc24 - 1)).toNat
def cubN (q:ℕ→ℤ) (i:ℕ) (u:ℤ):=
 let a:=u
 let b:=u-sc24
 let c:=u-2*sc24
 let e:=u-3*sc24
 (-b)*c*e*q i+3*a*c*e*q (i+1) - 3*a*b*e*q (i+2)+a*b*c*q (i+3)
def cubicRaw (q:ℕ→ℤ) (i:ℕ) (u:ℤ):=
 cubN q i u/(6*sc24^3)
def resE (q:ℕ→ℤ) (v:ℤ):ℤ:=
 if 65536*sc24≤v then sc24
 else cubicRaw q (cubicIndex v) (v-cubicIndex v*sc24)
lemma kZ {v:ℤ} (lo:0≤v) (hi:v<65536*sc24):
  cubicIndex v≤65533∧0≤v-(cubicIndex v:ℤ)*sc24∧
  v-(cubicIndex v:ℤ)*sc24≤3*sc24:=by
 have l:=Int.ediv_mul_le v (by decide:sc24≠0)
 have r:=Int.lt_ediv_add_one_mul_self v (by decide:0< sc24)
 unfold cubicIndex sc24 at*
 omega
lemma k1 (q:ℕ→ℤ) (i:ℕ) (u:ℤ):
  |sVal (cubicRaw q i u) - yu (sVal (q i)) (sVal (q (i+1)))
   (sVal (q (i+2))) (sVal (q (i+3))) (sVal u)|≤1/10^24:=by
 let a:=cubN q i u
 let b:=6*sc24^3
 have eq:yu (sVal (q i)) (sVal (q (i+1))) (sVal (q (i+2)))
   (sVal (q (i+3))) (sVal u)=(a:ℝ)/(b:ℝ)/10^24:=by
  unfold yu sVal a b cubN sc24
  push_cast
  ring
 rw [eq]
 have l:=(Int.cast_le (R:=ℝ)).mpr (Int.ediv_mul_le a (by decide:b≠0))
 have r:=(Int.cast_lt (R:=ℝ)).mpr (Int.lt_ediv_add_one_mul_self a (by decide:0<b))
 change |sVal (a/b)-_|≤_
 unfold b sVal sc24 at*
 push_cast at l r ⊢
 exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
lemma w9 (i:ℕ):0≤yh i:=by unfold yh hnod;positivity
lemma k2 {q:ℕ→ℤ} {F:ℝ→ℝ} {ε M:ℝ}
  (nodes:∀n,n≤65536→|sVal (q n) - F (yh n)|≤ε)
  (smooth:∀a,0≤a→∃g h k j,Four F g h k j a (a+3/8192) M)
  {i:ℕ} (small:i≤65533) {u:ℤ} (lo:0≤u) (hi:u≤3*sc24):
  |sVal (cubicRaw q i u) - F (yh i+sVal u/8192)|≤
   1/10^24+2*ε+9/24*M/8192^4:=by
 have l:0≤ sVal u:=by unfold sVal;positivity
 have r:sVal u≤3:=by
  have h:=(Int.cast_le (R:=ℝ)).mpr hi
  unfold sc24 at h
  push_cast at h
  unfold sVal
  linarith only [h]
 obtain ⟨g,h,k,j,s⟩:=smooth _ (w9 i)
 obtain ⟨g',h',k',j',d⟩:=s.rescale
 have err:=k3 d l r
 have mesh (m:ℕ):yh i+(m:ℝ)/8192=yh (i+m):=by
  unfold yh hnod
  push_cast
  ring
 simp only [zero_div,add_zero] at err
 have m1:=mesh 1
 have m2:=mesh 2
 have m3:=mesh 3
 push_cast at m1 m2 m3
 rw [m1,m2,m3] at err
 have perturb:=k5 l r (nodes i (by omega)) (nodes (i+1) (by omega))
  (nodes (i+2) (by omega)) (nodes (i+3) (by omega))
 exact (abs_sub_le _ _ _).trans ((add_le_add (k1 q i u)
  ((abs_sub_le _ _ _).trans (add_le_add perturb err))).trans (by linarith))
lemma QZ {q:ℕ→ℤ} {F:ℝ→ℝ} {ε M:ℝ}
  (nodes:∀n,n≤65536→|sVal (q n) - F (yh n)|≤ε)
  (smooth:∀a,0≤a→∃g h k j,Four F g h k j a (a+3/8192) M)
  (tail:∀x,8≤x→|1 - F x|≤7/10^15)
  (inc:∀x y,x≤y→0≤F y - F x∧F y - F x≤3*(y-x))
  {v:ℤ} {x:ℝ} (lo:0≤v) (left:sVal v/8192≤x)
  (right:x≤ sVal v/8192+16/10^24):
  |sVal (resE q v) - F x|≤
   max (7/10^15) (2*ε+9/24*M/8192^4+100/10^24):=by
 unfold resE
 split
 ·rename_i high
  apply le_trans _ (le_max_left _ _)
  have h:=(Int.cast_le (R:=ℝ)).mpr high
  unfold sc24 at h
  push_cast at h
  unfold sVal at left
  rw [show sVal sc24=1 by norm_num [sVal,sc24]]
  exact tail x (by linarith only [left,h])
 ·rename_i low
  apply le_trans _ (le_max_right _ _)
  obtain ⟨c,l,r⟩:=kZ lo (lt_of_not_ge low)
  have e:=k2 nodes smooth c l r
  have z:yh (cubicIndex v)+sVal (v-cubicIndex v*sc24)/8192=
    sVal v/8192:=by
   unfold yh hnod sVal sc24
   push_cast
   ring
  rw [z] at e
  obtain ⟨u,w⟩:=inc _ _ left
  exact abs_le.mpr ⟨by linarith only [w,right,(abs_le.mp e).1],
   by linarith only [u,(abs_le.mp e).2]⟩
def prevEval (d:ℕ) (q:ℕ→ℕ→ℤ) (k j:ℕ):ℤ:=
 if k=0 then sc24 else if d≤k then 0 else resE (q k) (cubicArg d j)
def recV (d:ℕ) (q:ℕ→ℕ→ℤ) (k j:ℕ):ℤ:=
 (d:ℤ)*hraw j*(prevEval d q (k-1) j - prevEval d q k j)
def recC (d:ℕ) (q:ℕ→ℕ→ℤ) (k n:ℕ):ℤ:=
 recV d q k (2*n)+4*recV d q k (2*n+1)+recV d q k (2*n+2)
def nextLevel (d:ℕ) (q:ℕ→ℕ→ℤ) (k a:ℕ):ℤ:=
 sc24 - (∑ i∈range (65536-a),recC d q k (a+i))/(sc24*6*8192)
def rGrid:ℕ→ℕ→ℕ→ℤ
 | 0 | 1=>fun _ _=>0
 | 2=>fun k=> if k=1 then fun _=> sc24 else rawTwo
 | d+3=>nextLevel (d+3) (rGrid (d+2))
end D7Q
end
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace D7Q
open ya
variable {ι:Type} [DecidableEq ι]
open DC DM
def computed:Data where
 tailTable d:=reflectQ d (rGrid d)
 lossTable d:=reflectL d (rGrid d)
def calculation:Bool:=gridTest computed
def vE:Prop:=
 ∀d:ℕ,2≤d→d≤7→yL d (rGrid d) (2/10^9)
lemma kU (h:vE):wM computed:=by
 constructor
 ·intro i hi large _
  have u:=(kind_dim hi).2
  exact QU (by omega:2≤ i.degree-1) (h (i.degree-1) (by omega) (by omega)) _
 ·intro i hi large _
  exact QT (by omega:2≤ i.degree) (h i.degree (by omega) (kind_dim hi).2)
   (vg i hi)
end D7Q
end
noncomputable section
open D7Q D7Norm ProbabilityTheory Real
open DM (phNN phi_cap dPhi y8 scale_cap)
namespace ya
def y2 (d:ℕ) (ε:ℝ):ℝ:=
 max (7/10^15) (2*ε+9/24*bnd d 4/8192^4+100/10^24)
def yJ:ℕ→ℝ
 | 0 | 1 | 2=>4/10^15
 | d+3=>1/10^14+8*bnd (d+3) 5/(2880*8192^4)+
   102/100*((d+3:ℕ):ℝ)*y2 (d+2) (yJ (d+2))
lemma QN:yJ 2=4/10^15:=by rw [yJ]
lemma QM {d:ℕ} (h:2≤d):
  yJ (d+1)=1/10^14+8*bnd (d+1) 5/(2880*8192^4)+
   102/100*((d+1:ℕ):ℝ)*y2 d (yJ d):=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
 rw [Nat.add_comm 2 d]
 exact yJ.eq_4 d
set_option maxHeartbeats 2000000 in
lemma QL {d:ℕ} (lo:2≤d) (hi:d≤7):
  0≤yJ d∧yJ d≤2/10^9:=by
 interval_cases d<;>norm_num [yJ,y2,bnd,wl,xA,vm,
  vf,wa,max_def]
lemma QK {d:ℕ} (lo:2≤d) (hi:d≤7):
  yJ d≤2/10^9:=(QL lo hi).2
end ya
end
noncomputable section
open ya yn MeasureTheory ProbabilityTheory Finset
namespace D7Q
variable {d:ℕ} {q:ℕ→ℕ→ℤ} {ε:ℝ}
def xU (d:ℕ):Prop:=
 ∀k:ℕ,∀a,0≤a→∃g h r j,
  Four (tails d k) g h r j a (a+3/8192) (bnd d 4)
def wO (d:ℕ):Prop:=
 ∀k:ℕ,∀a,0≤a→∀b,∃g h r j,
  Four (yo d k) g h r j a b (bnd d 5)
lemma w7 (d:ℕ) (ε:ℝ):0≤y2 d ε:=
 (by norm_num:(0:ℝ)≤7/10^15).trans (le_max_left _ _)
lemma rO (n:ℕ):0≤ sVal (hraw n):=by
 have nn:0≤dItr n∧0≤dRat n:=by
  induction n with
  | zero=>rw [dItr,dRat];decide+kernel
  | succ n ih=>
   rw [dItr,dRat]
   exact ⟨Int.ediv_nonneg (mul_nonneg ih.1 ih.2) (by decide),
    Int.ediv_nonneg (mul_nonneg ih.2 (by decide)) (by decide)⟩
 have h:0≤hraw n:=Int.ediv_nonneg nn.1 (by decide)
 unfold sVal
 positivity
lemma rd {a n:ℕ} (h:a+n≤65536):
  sVal (rawI a n)/49152≤51/100:=by
 have half:=wE 0
 rw [neg_zero,yB] at half
 have mono:=monotone_cdf normal (w9 a)
 have e:=(abs_le.mp (zK a n h)).2
 rw [yB,yB] at e
 have count:(n:ℝ)≤65536:=by exact_mod_cast (show n≤65536 by omega)
 linarith only [half,mono,e,count,cdf_le_one normal (yh (a+n))]
lemma zH (lo:2≤d) (hi:d+1≤7) (sm:xU d)
  (nodes:yL d q ε) (k:ℕ) {j:ℕ} (hj:j≤131072):
  |sVal (prevEval (d+1) q k j) -
   tails d k (ye (d+1:ℕ) (hnod j) (hnod j))|≤y2 d ε:=by
 unfold prevEval
 split
 ·rename_i eq
  subst k
  rw [tails,yT,show sVal sc24=1 by norm_num [sVal,sc24],
   sub_self,abs_zero]
  exact w7 d ε
 ·rename_i nonzero
  split
  ·rename_i big
   have strictUpperBound:(univ:Finset (Fin d)).card<k:=by simpa using big
   rw [tails,xv strictUpperBound,show sVal 0=0 by norm_num [sVal],sub_self,abs_zero]
   exact w7 d ε
  ·rename_i small
   have ka:1≤k:=by omega
   have kb:k≤d:=by omega
   obtain ⟨p,a,b⟩:=kY (show 3≤d+1 by omega) hi hj
   refine QZ (nodes _ ka kb) (sm k)
    (fun _ hx=>z8 lo (by omega) ka kb hx) ?_ p a b
   intro x y xy
   obtain ⟨l,r⟩:=vn lo k xy
   refine ⟨l,r.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr xy))⟩
   have hd:(d:ℝ)≤6:=by exact_mod_cast (show d≤6 by omega)
   linarith only [hd]
def yy (z:ℤ):=(z:ℝ)/(10^24)^2
lemma vo (lo:2≤d) (hi:d+1≤7) (sm:xU d)
  (nodes:yL d q ε) (k:ℕ) {j:ℕ} (hj:j≤131072):
  |yy (recV (d+1) q (k+1) j) - yo (d+1) (k+1) (hnod j)|≤
   (2*((d+1:ℕ):ℝ)*y2 d ε)*sVal (hraw j)+14/10^20:=by
 let y:=ye (d+1:ℕ) (hnod j) (hnod j)
 let D:=((d+1:ℕ):ℝ)
 let X:=sVal (hraw j)
 let M:=tails d k y-tails d (k+1) y
 let W:=sVal (prevEval (d+1) q k j)-sVal (prevEval (d+1) q (k+1) j)
 have m:|M|≤1:=(abs_of_nonneg (xQ d k y).1).le.trans
  (xQ d k y).2
 have wt:|W-M|≤2*y2 d ε:=by
  have a:=zH lo hi sm nodes k hj
  have b:=zH lo hi sm nodes (k+1) hj
  unfold W M y
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp b).2],
   by linarith only [(abs_le.mp a).2,(abs_le.mp b).1]⟩
 have calc1:yy (recV (d+1) q (k+1) j)=D*X*W:=by
  unfold D X W yy sVal recV
  push_cast
  ring
 have calc2:yo (d+1) (k+1) (hnod j)=D*phi (hnod j)*M:=by
  rw [wF (by omega),Nat.add_sub_cancel]
 have d0:0≤D:=by unfold D;positivity
 have d7:D≤7:=by unfold D;exact_mod_cast hi
 have x0:0≤X:=rO j
 rw [calc1,calc2,show D*X*W-D*phi (hnod j)*M=
  (D*X)*(W-M)+D*(X-phi (hnod j))*M by ring]
 apply (abs_add_le _ _).trans
 apply add_le_add
 ·rw [abs_mul,abs_of_nonneg (mul_nonneg d0 x0)]
  exact (mul_le_mul_of_nonneg_left wt (mul_nonneg d0 x0)).trans_eq (by unfold D X;ring)
 ·rw [abs_mul,abs_mul,abs_of_nonneg d0]
  exact ((mul_le_of_le_one_right (by positivity) m).trans
   (mul_le_mul d7 (halfRaw_error j hj) (abs_nonneg _) (by norm_num))).trans (by norm_num)
def xm (d:ℕ):=
 14/10^20/8192+bnd d 5*(1/8192)^5/2880
lemma QR (lo:2≤d) (hi:d+1≤7) (sm:xU d)
  (sd:wO (d+1)) (nodes:yL d q ε) (k:ℕ)
  {n:ℕ} (hn:n<65536):
  |yy (recC (d+1) q (k+1) n)/49152 -
   (tails (d+1) (k+1) (yh (n+1)) - tails (d+1) (k+1) (yh n))|≤
   (2*((d+1:ℕ):ℝ)*y2 d ε)*(sVal (rawCell n)/49152)+xm (d+1):=by
 let a:=hnod (2*n)
 let b:=hnod (2*n+1)
 let c:=hnod (2*n+2)
 have ab:b - 1/16384=a:=by unfold a b hnod;push_cast;ring
 have bc:b+1/16384=c:=by unfold b c hnod;push_cast;ring
 have l:0≤b-1/16384:=by rw [ab];exact w9 n
 obtain ⟨g,h,r,j,s⟩:=sd (k+1) _ l (b+1/16384)
 have bound:=zU (w:=1/16384) (m:=b) (by norm_num) s
 have high:3≤d+1:=by omega
 have eq:(∫ x in a..c,yo (d+1) (k+1) x)=
   tails (d+1) (k+1) c - tails (d+1) (k+1) a:=by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (s.cont.intervalIntegrable _ _)
  intro x _
  rw [wF high]
  exact kc high k x
 rw [ab,bc,eq] at bound
 have e0:=abs_le.mp (vo lo hi sm nodes k (j:=2*n) (by omega))
 have e1:=abs_le.mp (vo lo hi sm nodes k (j:=2*n+1) (by omega))
 have e2:=abs_le.mp (vo lo hi sm nodes k (j:=2*n+2) (by omega))
 have eval:yy (recC (d+1) q (k+1) n)=
   yy (recV (d+1) q (k+1) (2*n))+
   4*yy (recV (d+1) q (k+1) (2*n+1))+
   yy (recV (d+1) q (k+1) (2*n+2)):=by
  unfold yy recC
  push_cast
  ring
 have mass:sVal (rawCell n)=sVal (hraw (2*n))+
   4*sVal (hraw (2*n+1))+sVal (hraw (2*n+2)):=by
  unfold sVal rawCell
  push_cast
  ring
 rw [eval,mass,yh,show 2*(n+1)=2*n+2 by omega,yh]
 unfold a b c at bound
 unfold xm
 obtain ⟨p,q'⟩:=abs_le.mp bound
 exact abs_le.mpr ⟨by linarith only [p,e0.1,e1.1,e2.1],
  by linarith only [q',e0.2,e1.2,e2.2]⟩
lemma QS (lo:2≤d) (hi:d+1≤7) (sm:xU d)
  (sd:wO (d+1)) (nodes:yL d q ε) (k:ℕ)
  (a n:ℕ) (h:a+n≤65536):
  |yy (∑ i∈range n,recC (d+1) q (k+1) (a+i))/49152 -
   (tails (d+1) (k+1) (yh (a+n)) - tails (d+1) (k+1) (yh a))|≤
   (2*((d+1:ℕ):ℝ)*y2 d ε)*(sVal (rawI a n)/49152)+
   (n:ℝ)*xm (d+1):=by
 induction n with
 | zero=> simp [yy,sVal,rawI]
 | succ n ih=>
  have e:=abs_le.mp (ih (by omega))
  have c:=abs_le.mp (QR lo hi sm sd nodes k (n:=a+n) (by omega))
  have eq:sVal (rawI a (n+1))=sVal (rawI a n)+
    sVal (rawCell (a+n)):=by
   rw [rawI,Finset.sum_range_succ]
   simp only [sVal,rawI,Int.cast_add,add_div]
  have split (u v:ℤ):yy (u+v)=yy u+yy v:=by
   simp only [yy,Int.cast_add,add_div]
  rw [eq,←Nat.add_assoc,show ((n+1:ℕ):ℝ)=(n:ℝ)+1 by simp,Finset.sum_range_succ,split]
  exact abs_le.mpr ⟨by linarith only [e.1,c.1],by linarith only [e.2,c.2]⟩
lemma Qg (u:ℤ):
  |sVal (sc24-u/(sc24*6*8192)) - (1-yy u/49152)|≤1/10^24:=by
 let b:=sc24*6*8192
 have l:=(Int.cast_le (R:=ℝ)).mpr (Int.ediv_mul_le u (by decide:b≠0))
 have r:=(Int.cast_lt (R:=ℝ)).mpr (Int.lt_ediv_add_one_mul_self u (by decide:0<b))
 unfold b sVal yy sc24 at*
 push_cast at l r ⊢
 exact abs_le.mpr ⟨by linarith only [l],by linarith only [r]⟩
lemma Xi (lo:2≤d) (hi:d+1≤7) (sm:xU d) (sd:wO (d+1))
  (nodes:yL d q (yJ d)):yL (d+1) (nextLevel (d+1) q) (yJ (d+1)):=by
 intro k ka kb a ha
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 have total:=QS lo hi sm sd nodes k a (65536-a) (by omega)
 rw [Nat.add_sub_of_le ha,show yh 65536=8 by norm_num [yh,hnod]] at total
 have floor:=Qg (∑ i∈range (65536-a),recC (d+1) q (k+1) (a+i))
 have tail:=z8 (d:=d+1) (by omega) hi ka kb (x:=8) le_rfl
 have mn:0≤(2*((d+1:ℕ):ℝ)*y2 d (yJ d)):=
  mul_nonneg (by positivity) (w7 _ _)
 have weight:=mul_le_mul_of_nonneg_left (rd (a:=a) (n:=65536-a) (by omega)) mn
 have cells:((65536-a:ℕ):ℝ)*xm (d+1)≤65536*xm (d+1):=by
  obtain ⟨g,h,r,j,s⟩:=sd k 0 le_rfl 1
  have p:=(abs_nonneg _).trans (s.deriv (1/2) ⟨by norm_num,by norm_num⟩).2.2.2.2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536-a≤65536 by omega))
   (by unfold xm;positivity)
 have remainder:7/10^15+1/10^24+65536*xm (d+1)≤
   1/10^14+8*bnd (d+1) 5/(2880*8192^4):=by
  unfold xm
  linarith
 rw [QM lo,nextLevel]
 obtain ⟨tl,tr⟩:=abs_le.mp total
 obtain ⟨fl,fr⟩:=abs_le.mp floor
 obtain ⟨l,r⟩:=abs_le.mp tail
 exact abs_le.mpr ⟨by linarith only [tr,fl,l,weight,cells,remainder],
  by linarith only [tl,fr,r,weight,cells,remainder]⟩
end D7Q
end
noncomputable section
open D7Q D7Norm ProbabilityTheory Real
open DM (phNN phi_cap dPhi y8 scale_cap)
namespace ya
def D4 (f:ℝ→ℝ) (B:ℕ→ℝ):Prop:=
 ∃g h j k:ℝ→ℝ,Continuous f∧Continuous g∧Continuous h∧Continuous j∧
  ∀x:ℝ,0<x→
   HasDerivAt f (g x) x∧HasDerivAt g (h x) x∧HasDerivAt h (j x) x∧
   HasDerivAt j (k x) x∧|f x|≤B 0∧|g x|≤B 1∧|h x|≤B 2∧
    |j x|≤B 3∧|k x|≤B 4
variable {f g:ℝ→ℝ} {A B:ℕ→ℝ}
private lemma am {a b a' b':ℝ} (ha:|a|≤a') (hb:|b|≤b'):
  |a*b|≤a'*b':=by
 rw [abs_mul]
 exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
private lemma aa {a b a' b':ℝ} (ha:|a|≤a') (hb:|b|≤b'):
  |a+b|≤a'+b':=(abs_add_le _ _).trans (add_le_add ha hb)
private lemma ac (c:ℝ) (h:0≤c):|c|≤c:=(abs_of_nonneg h).le
set_option maxHeartbeats 800000 in
lemma D4.mul (hf:D4 f A) (hg:D4 g B):
  D4 (fun x=>f x*g x) (vm A B):=by
 obtain ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,p⟩:=hf
 obtain ⟨g1,g2,g3,g4,cg,cg1,cg2,cg3,q⟩:=hg
 refine ⟨fun x=>f1 x*g x+f x*g1 x,
  fun x=>f2 x*g x+2*f1 x*g1 x+f x*g2 x,
  fun x=>f3 x*g x+3*f2 x*g1 x+3*f1 x*g2 x+f x*g3 x,
  fun x=>f4 x*g x+4*f3 x*g1 x+6*f2 x*g2 x+4*f1 x*g3 x+f x*g4 x,
  by fun_prop,by fun_prop,by fun_prop,by fun_prop,?_⟩
 intro x hx
 obtain ⟨df,df1,df2,df3,a0,a1,a2,a3,a4⟩:=p x hx
 obtain ⟨dg,dg1,dg2,dg3,b0,b1,b2,b3,b4⟩:=q x hx
 dsimp only
 refine ⟨df.mul dg,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·convert! ((df1.mul dg).add (df.mul dg1)) using 1
  ring
 ·convert! (((df2.mul dg).add ((df1.const_mul 2).mul dg1)).add (df.mul dg2)) using 1
  ring
 ·convert! ((((df3.mul dg).add ((df2.const_mul 3).mul dg1)).add
   ((df1.const_mul 3).mul dg2)).add (df.mul dg3)) using 1
  ring
 ·exact am a0 b0
 ·exact aa (am a1 b0) (am a0 b1)
 ·exact aa (aa (am a2 b0) (am (am (ac 2 (by norm_num)) a1) b1)) (am a0 b2)
 ·exact aa (aa (aa (am a3 b0) (am (am (ac 3 (by norm_num)) a2) b1))
   (am (am (ac 3 (by norm_num)) a1) b2)) (am a0 b3)
 ·exact aa (aa (aa (aa (am a4 b0) (am (am (ac 4 (by norm_num)) a3) b1))
   (am (am (ac 6 (by norm_num)) a2) b2))
   (am (am (ac 4 (by norm_num)) a1) b3)) (am a0 b4)
lemma D4.smul (hf:D4 f A) {c:ℝ} (hc:0≤c):
  D4 (fun x=>c*f x) (fun n=>c*A n):=by
 obtain ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,p⟩:=hf
 refine ⟨fun x=>c*f1 x,fun x=>c*f2 x,fun x=>c*f3 x,fun x=>c*f4 x,
  by fun_prop,by fun_prop,by fun_prop,by fun_prop,?_⟩
 intro x hx
 obtain ⟨df,df1,df2,df3,a0,a1,a2,a3,a4⟩:=p x hx
 exact ⟨df.const_mul c,df1.const_mul c,df2.const_mul c,df3.const_mul c,
  am (ac c hc) a0,am (ac c hc) a1,am (ac c hc) a2,am (ac c hc) a3,am (ac c hc) a4⟩
private lemma ww {a b M:ℝ} (ha:|a|≤M) (hb:|b|≤M):
  |a-b|≤2*M:=(abs_sub _ _).trans (by linarith)
lemma D4.lower (hf:D4 f A) (hg:D4 g A) (sharp:∀x,|f x - g x|≤1)
  {c:ℝ} (hc:0<c) (cap:c≤7/4):
  D4 (fun x=>f (c*x) - g (c*x)) (vf A):=by
 obtain ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,p⟩:=hf
 obtain ⟨g1,g2,g3,g4,cg,cg1,cg2,cg3,q⟩:=hg
 refine ⟨fun x=>c^1*(f1 (c*x)-g1 (c*x)),fun x=>c^2*(f2 (c*x)-g2 (c*x)),
  fun x=>c^3*(f3 (c*x)-g3 (c*x)),fun x=>c^4*(f4 (c*x)-g4 (c*x)),
  by fun_prop,by fun_prop,by fun_prop,by fun_prop,?_⟩
 intro x hx
 obtain ⟨df,df1,df2,df3,_,a1,a2,a3,a4⟩:=p (c*x) (mul_pos hc hx)
 obtain ⟨dg,dg1,dg2,dg3,_,b1,b2,b3,b4⟩:=q (c*x) (mul_pos hc hx)
 have dc:HasDerivAt (fun z=>c*z) c x:=by simpa using (hasDerivAt_id' x).const_mul c
 have cp (n:ℕ):|c^n|≤(7/4)^n:=
  (ac _ (pow_nonneg hc.le n)).trans (pow_le_pow_left₀ hc.le cap n)
 refine ⟨?_,?_,?_,?_,sharp _,am (cp 1) (ww a1 b1),am (cp 2) (ww a2 b2),
  am (cp 3) (ww a3 b3),am (cp 4) (ww a4 b4)⟩
 ·convert! ((df.sub dg).comp x dc) using 1
  ring
 ·convert! (((df1.sub dg1).comp x dc).const_mul (c^1)) using 1
  ring
 ·convert! (((df2.sub dg2).comp x dc).const_mul (c^2)) using 1
  ring
 ·convert! (((df3.sub dg3).comp x dc).const_mul (c^3)) using 1
  ring
lemma D4.prim (hf:D4 f (fun j=>B (j+1))) (cg:Continuous g)
  (der:∀x:ℝ,0<x→HasDerivAt g (f x) x)
  (cap:∀x,|g x|≤B 0):D4 g B:=by
 obtain ⟨f1,f2,f3,_,cf,cf1,cf2,_,p⟩:=hf
 refine ⟨f,f1,f2,f3,cg,cf,cf1,cf2,?_⟩
 intro x hx
 obtain ⟨df,df1,df2,_,a0,a1,a2,a3,_⟩:=p x hx
 exact ⟨der x hx,df,df1,df2,cap x,a0,a1,a2,a3⟩
lemma D4.zero_of (hf:D4 f A):D4 (fun _=>0) A:=by
 obtain ⟨_,_,_,_,_,_,_,_,p⟩:=hf
 refine ⟨fun _=>0,fun _=>0,fun _=>0,fun _=>0,
  continuous_const,continuous_const,continuous_const,continuous_const,?_⟩
 intro x hx
 obtain ⟨_,_,_,_,a0,a1,a2,a3,a4⟩:=p x hx
 have z:=hasDerivAt_const x (0:ℝ)
 simp only [abs_zero]
 exact ⟨z,z,z,z,(abs_nonneg _).trans a0,(abs_nonneg _).trans a1,
  (abs_nonneg _).trans a2,(abs_nonneg _).trans a3,(abs_nonneg _).trans a4⟩
lemma D4.mono (hf:D4 f A) (le:∀j,j≤4→A j≤B j):D4 f B:=by
 obtain ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,p⟩:=hf
 refine ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,?_⟩
 intro x hx
 obtain ⟨d0,d1,d2,d3,a0,a1,a2,a3,a4⟩:=p x hx
 exact ⟨d0,d1,d2,d3,a0.trans (le 0 (by decide)),a1.trans (le 1 (by decide)),
  a2.trans (le 2 (by decide)),a3.trans (le 3 (by decide)),a4.trans (le 4 (by decide))⟩
lemma D4.four (hf:D4 f A) {a:ℝ} (ha:0≤a) (b:ℝ):
  ∃g h j l,Four f g h j l a b (A 4):=by
 obtain ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,p⟩:=hf
 refine ⟨f1,f2,f3,f4,cf,cf1,cf2,cf3,?_⟩
 intro x hx
 obtain ⟨d0,d1,d2,d3,_,_,_,_,a4⟩:=p x (ha.trans_lt hx.1)
 exact ⟨d0,d1,d2,d3,a4⟩
end ya
end
noncomputable section
open yn Finset MeasureTheory Filter
open D7Q D7Norm ProbabilityTheory Real
open DM (phNN phi_cap dPhi y8 scale_cap)
namespace ya
lemma v6:D4 phi xA:=by
 have co:=vj 0 1
 refine ⟨dPhi,dd,ddd,dddd,co.cont,co.cont1,co.cont2,co.cont3,?_⟩
 intro x hx
 obtain ⟨d0,d1,d2,d3,r4⟩:=(vj 0 (x+1)).deriv x ⟨hx,by linarith⟩
 refine ⟨d0,d1,d2,d3,?_,?_,zE x,QB x hx,?_⟩
 ·rw [abs_of_nonneg (show 0≤phi x from phNN x)]
  exact (phi_cap x).trans (by norm_num [xA])
 ·exact (abs_le.mpr (y8 x)).trans (by norm_num [xA])
 ·exact r4.trans (by norm_num [xA])
lemma Xs {d:ℕ} (hd:2≤d) (k:ℕ) (x:ℝ) (hx:0<x):
  HasDerivAt (tails d k) (yo d k x) x:=by
 by_cases k0:k=0
 ·subst k
  have z:tails d 0=fun _=>1:=funext (yT _ _ _)
  rw [z,show yo d 0 x=0 by simp [yo]]
  exact hasDerivAt_const x (1:ℝ)
 rcases hd.eq_or_lt with eq | h
 ·subst d
  have hc:=yU (by decide:2≤2)
  have size:(univ:Finset (Fin 2)).card=2:=by simp
  have z:cdf normal 0=1/2:=by rw [xq];simp
  have pos {y:ℝ} (hy:0<y):1≤2*cdf normal y:=by
   linarith only [monotone_cdf normal hy.le,z]
  match k with
  | 0=>contradiction
  | 1=>
   rw [show yo 2 1 x=0 by simp [yo]]
   apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with y hy
   have e:tails 2 1 y=min 1 (2*cdf normal y):=by
    rw [cdf_eq_real]
    exact (hc.base_pair size y).1
   exact e.trans (min_eq_left (pos hy))
  | 2=>
   rw [show yo 2 2 x=2*phi x by simp [yo]]
   apply (((xz x).const_mul 2).sub_const 1).congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with y hy
   have e:tails 2 2 y=max 0 (2*cdf normal y-1):=by
    rw [cdf_eq_real]
    exact (hc.base_pair size y).2
   exact e.trans (max_eq_right (sub_nonneg.mpr (pos hy)))
  | k+3=>
   have e:tails 2 (k+3)=fun _=>0:=
    funext (xv (by omega:(univ:Finset (Fin 2)).card<k+3))
   rw [e,show yo 2 (k+3) x=0 by simp [yo]]
   exact hasDerivAt_const x (0:ℝ)
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero k0
 rw [wF h]
 exact kc h j x
lemma Xr (k:ℕ):D4 (yo 2 k) (fun j=>bnd 2 (j+1)):=by
 have two:D4 (fun x=>2*phi x) (fun j=>bnd 2 (j+1)):=by
  apply (v6.smul (by norm_num:(0:ℝ)≤2)).mono
  intro j hj
  interval_cases j<;>norm_num [kA,wa,xA]
 by_cases hk:k=2
 ·simpa only [hk,show yo 2 2=fun x=>2*phi x by funext;simp [yo]] using two
 rw [show yo 2 k=fun _=>0 by funext;simp [yo,hk]]
 exact two.zero_of
lemma kd {d:ℕ} (hd:2≤d) (k:ℕ)
  (h:D4 (yo d k) (fun j=>bnd d (j+1))):D4 (tails d k) (bnd d):=by
 refine D4.prim h (wg _ hd k) (Xs hd k) ?_
 intro x
 rw [abs_of_nonneg (show 0≤tails d k x from measureReal_nonneg),kB]
 exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
lemma Xt {d:ℕ} (hd:3≤d)
  (ih:∀k,D4 (tails (d-1) k) (bnd (d-1))) (k:ℕ):
  D4 (yo d (k+1)) (fun j=>bnd d (j+1)):=by
 let c:=(d:ℝ)/sqrt (d*((d:ℝ)-2))
 have d3:(3:ℝ)≤d:=by exact_mod_cast hd
 have den:0<(d:ℝ) - 2:=by linarith
 have pos:0<c:=by
  have dp:0<(d:ℝ):=by linarith
  unfold c
  positivity
 have eq (z:ℝ):ye d z z=c*z:=by unfold ye c;ring
 have cap:c≤7/4:=by
  simpa only [eq,mul_one,mul_zero,sub_zero,abs_of_pos pos,abs_one]
   using zS hd 0 1
 have mass (x:ℝ):|tails (d-1) k x - tails (d-1) (k+1) x|≤1:=by
  change |xd (d-1) k x|≤1
  rw [abs_of_nonneg (xQ _ _ _).1]
  exact (xQ _ _ _).2
 have e:yo d (k+1)=fun x=>(d:ℝ)*
   (phi x*(tails (d-1) k (c*x) - tails (d-1) (k+1) (c*x))):=by
  funext x
  rw [wF hd,eq,mul_assoc]
 rw [e,kz hd]
 exact (v6.mul ((ih k).lower (ih (k+1)) mass pos cap)).smul (Nat.cast_nonneg _)
lemma z6 {d:ℕ} (hd:2≤d):∀k,D4 (yo d k) (fun j=>bnd d (j+1)):=by
 induction d,hd using Nat.le_induction with
 | base=>exact Xr
 | succ d hd ih=>
  have step (k:ℕ):=Xt (show 3≤d+1 by omega)
   (fun j=>kd hd j (ih j)) k
  intro k
  cases k with
  | zero=>
   rw [show yo (d+1) 0=fun _=>0 by funext;simp [yo]]
   exact (step 0).zero_of
  | succ k=>exact step k
lemma Xw {d:ℕ} (hd:2≤d) (k:ℕ) {a:ℝ} (ha:0≤a) (b:ℝ):
  ∃g h j l,Four (tails d k) g h j l a b (bnd d 4):=
 (kd hd k (z6 hd k)).four ha b
lemma Xq {d:ℕ} (hd:2≤d) (k:ℕ) {a:ℝ} (ha:0≤a) (b:ℝ):
  ∃g h j l,Four (yo d k) g h j l a b (bnd d 5):=
 (z6 hd k).four ha b
end ya
end
section
open ya
namespace D7Q
lemma QO (d:ℕ) (lo:2≤d) (hi:d≤7):
  yL d (rGrid d) (yJ d):=by
 induction d,lo using Nat.le_induction with
 | base=>
  rw [QN,rGrid]
  exact kw
 | succ d hd ih=>
  have eq:rGrid (d+1)=nextLevel (d+1) (rGrid d):=by
   obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hd
   rw [Nat.add_comm 2 m]
   rfl
  rw [eq]
  exact Xi hd hi (fun k a ha=>Xw hd k ha _)
   (fun k a ha b=>Xq (by omega:2≤d+1) k ha b) (ih (by omega))
lemma QP {d:ℕ} (lo:2≤d) (hi:d≤7):
  yL d (rGrid d) (2/10^9):=
 fun k ka kb a ha=>(QO d lo hi k ka kb a ha).trans (QK lo hi)
end D7Q
end
section
namespace D7Q
lemma QI:vE:=
 fun _ lo hi=>QP lo hi
lemma kq:wM computed:=kU QI
lemma kt:computed.program.Acc7:=QF kq
end D7Q
end
section
namespace PeakFacets
abbrev km:=ℚ×ℚ×ℚ×ℚ
def zf:List km:=[(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]
def ko (p q f g:ℚ):Prop:=
 ∀v∈zf,let (a,b,c,d):=v;10000*q+10*b*f≤10*a*p+10*c*g+d
open DC
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma XB:
  (grid.all fun w=>zf.all fun v=>
   let (a,b,c,d):=v
   decide (10000*w.alpha+10*b*w.beta≤10*a*w.quantile+10*c*w.gamma+d))=true:=by
 decide+kernel
lemma rN (w:Wit) (hw:w∈grid):
  ko w.quantile w.alpha w.beta w.gamma:=by
 intro v hv
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp XB w hw) v hv)
end PeakFacets
open DC DM D7Q
namespace Slice
noncomputable def y9 (w:Wit) (i:Kind):ℝ:=
 if i.degree=2 then 0
 else (2*(i.level:ℝ)+1-(i.degree:ℝ))*(i.offset w:ℝ)/100000000/(i.degree:ℝ)
lemma zR (w:Wit) (i:Kind) (hi:i∈kinds):
  (i.shiftTerm w:ℝ)=y9 w i:=by
 by_cases h:i.degree=2
 ·simp [y9,Kind.shiftTerm,Kind.shift,h]
 ·have h':=lt_of_le_of_ne (kind_dim hi).1 (Ne.symm h)
  simp only [y9,Kind.shiftTerm,Kind.shift,Kind.d,if_neg h,if_pos h']
  push_cast
  ring
set_option maxHeartbeats 1500000 in
lemma rm (w:Wit) (hw:w∈grid)
  {v:Kind→ℝ} {U:Kind→ℝ→ℝ}
  (pair:∀i j t,Cell w (i,j) t→
   yv w i j (v i) (U i)+yv w j i (v j) (U j)≤
    (t:ℝ)/100000000+152/1000000)
  (i j:Kind) (hi:i∈kinds) (hj:j∈kinds):
  yv w i j (v i) (U i)+yv w j i (v j) (U j)+
    y9 w i+y9 w j≤
   (w.alpha:ℝ)*yX i j+(w.beta:ℝ)*xa i j+
    (w.gamma:ℝ)*xb i j+153/1000000:=by
 have ordered (a b:Kind) (ha:a∈kinds) (hb:b∈kinds) (ab:(a,b)∈typePairs):
   yv w a b (v a) (U a)+yv w b a (v b) (U b)+
     y9 w a+y9 w b≤
    (w.alpha:ℝ)*yX a b+(w.beta:ℝ)*xa a b+
     (w.gamma:ℝ)*xb a b+153/1000000:=by
  obtain ⟨t,ht⟩:=kK w hw _ ab
  have bound:=(Rat.cast_le (K:=ℝ)).mpr (kJ ht)
  dsimp only [wx] at bound
  push_cast at bound
  rw [zR w a ha,zR w b hb] at bound
  linarith only [bound,pair a b t ht]
 rcases r0 hi hj with h|h
 ·exact ordered i j hi hj h
 ·have z:=ordered j i hj hi h
  rw [show yX j i=yX i j by unfold yX;ring,
   show xa j i=xa i j by unfold xa;ring,
   show xb j i=xb i j by unfold xb yX;ring] at z
  linarith only [z]
end Slice
noncomputable section
open Finset MeasureTheory ProbabilityTheory xT yn
open ya DC D7Q
namespace DM
variable {I:Type} [Fintype I] [DecidableEq I]
lemma zX (r:I) {z:ℝ} (hz:1<z) (x:I→ℝ):
  yE (fun t=>Real.sqrt (yF univ r z t)) x=yS z r x:=by
 have self:Real.sqrt (yF univ r z r)=Real.sqrt (z-1)/Real.sqrt z:=by
  rw [yF,if_pos rfl,Real.sqrt_div (by linarith:0≤z-1)]
 have others:∀b∈(univ:Finset I).erase r,Real.sqrt (yF univ r z b)*x b=
   (1/(Real.sqrt z*Real.sqrt ((Fintype.card I:ℝ)-1)))*x b:=by
  intro b hb
  rw [yF,if_neg (mem_erase.mp hb).1,card_univ,Real.sqrt_div zero_le_one,
   Real.sqrt_one,Real.sqrt_mul (by linarith:0≤z)]
 simp only [yE,yS,yb]
 rw [←add_sum_erase univ _ (mem_univ r),self,sum_congr rfl others,←mul_sum,
←add_sum_erase univ x (mem_univ r),add_sub_cancel_left]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma Xe (r:I) {z:ℝ} (hd:2≤Fintype.card I) (hz:1<z) (a b:ℝ):
  (yd I).real {x | center x≤a∧b<yS z r x}=
   xO (Fintype.card I) z a b:=by
 have dim:2≤(univ:Finset I).card:=by rw [card_univ];exact hd
 let u:=fun t:I=>Real.sqrt (xj univ t)
 let v:=fun t:I=>Real.sqrt (yF univ r z t)
 have hu:∑ t,(u t)^2=1:=by
  rw [←kN _ dim]
  exact sum_congr rfl fun t _=>Real.sq_sqrt (by unfold xj;positivity)
 have hv:∑ t,(v t)^2=1:=by
  rw [←Xa (mem_univ r) dim hz]
  exact sum_congr rfl fun t _=>Real.sq_sqrt (Xb _ _ _ dim hz)
 have dot:∑ t,u t*v t=corr (Fintype.card I) z:=by
  have h:=Xc (mem_univ r) dim hz
  rw [card_univ,Real.sqrt_mul (by positivity:0≤(Fintype.card I:ℝ)),add_comm] at h
  exact h
 have cu (x:I→ℝ):yE u x=center x:=by
  simp only [u,yE,xj,card_univ,one_div,Real.sqrt_inv,←mul_sum,center,yb]
 rw [←Qp hu hv dot a b]
 simp only [cu,v,zX r hz]
variable {w:Wit} {v:Kind→ℝ} {U:Kind→ℝ→ℝ}
lemma Qk (hw:w∈grid) (env:xu w v U)
  (i:Kind) (j:I→Kind) (hi:i∈kinds) (hj:∀r,j r∈kinds)
  (size:Fintype.card I=i.degree):
  (∫ x,xf (fun r=>((j r).degree:ℝ)) (fun r=>cut (yq (j r) w))
   (nodeK i) (cut (yC i w)) x ∂yd I)≤
  ∑ r,yv w i (j r) (v i) (U i):=by
 have jm (r:I):2≤(j r).degree:=(kind_dim (hj r)).1
 have jr (r:I):2≤((j r).degree:ℝ):=by exact_mod_cast jm r
 rcases (kind_dim hi).1.eq_or_lt with two|large
 ·have hd:=two.symm
  by_cases hk:nodeK i=0
  ·rw [hk,Xx]
   refine sum_le_sum fun r _=>?_
   rw [Xe r (by omega) (by linarith [jr r]),size]
   exact Ql hw env i (j r) hi (hj r) hd hk (jm r)
  ·have hfull:∀l∈kinds,l.degree=2→nodeK l≠0→nodeK l=l.degree:=by
    decide+kernel
   have eq:nodeK i=(univ:Finset I).card:=by rw [card_univ,size,hfull i hi hd hk]
   simp only [xf,bracket,eq,max_eq_left (xZ _ _ _ _),sub_self,ite_self,
    integral_zero]
   refine sum_nonneg fun r _=>?_
   norm_num [yv,y7,hd,hk,yI]
 ·rw [Xd _ _ _ _ (by omega) jr]
  exact Qj env i j hi hj size large jm (vg i hi)
lemma vO {p:ℚ} (hp:1/5≤p∧p≤68/100) (x:ℝ):
  cdf (gaussianReal 0 1) x≤(p:ℝ)↔x≤cut p:=by
 rw [←x5 (by linarith:0<p) (by linarith:p<1)]
 exact wL.Qm.le_iff_le
set_option maxHeartbeats 1000000 in
lemma rL (hw:w∈grid) (env:xu w v U)
  (i:Kind) (j:I→Kind) (hi:i∈kinds) (hj:∀r,j r∈kinds)
  (size:Fintype.card I=i.degree):
  (∫ x:I→ℝ,
   if cdf (gaussianReal 0 1) (∑ r,x r/Real.sqrt (i.degree:ℝ))≤(yC i w:ℝ)
   then (i.degree:ℝ) - max (nodeK i:ℝ) (∑ r,let z:=((j r).degree:ℝ)
    if cdf (gaussianReal 0 1) (∑ t,Real.sqrt
     (if t=r then (z-1)/z else 1/(z*((i.degree:ℝ)-1)))*x t)≤
     (yq (j r) w:ℝ) then 1 else 0)
   else 0 ∂Measure.pi (fun _=>gaussianReal 0 1))≤
  ∑ r,yv w i (j r) (v i) (U i):=by
 refine le_of_eq_of_le ?_ (Qk hw env i j hi hj size)
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro x
 have c:(∑ r,x r/Real.sqrt (i.degree:ℝ))=center x:=by
  rw [←sum_div,center,yb,size,div_eq_mul_inv,mul_comm]
 have n (r:I):
   (∑ t,Real.sqrt (if t=r then (((j r).degree:ℝ)-1)/(j r).degree else
    1/(((j r).degree:ℝ)*((i.degree:ℝ)-1)))*x t)=yS (j r).degree r x:=by
  have hz:1<((j r).degree:ℝ):=by
   exact_mod_cast (show 1<(j r).degree from (kind_dim (hj r)).1)
  simpa only [yE,yF,card_univ,size] using zX r hz x
 have jcut (r:I):=vO (D7Q.x8 hw (hj r))
 simp only [xf,bracket,ya.count,card_univ,size,c,n,
  vO (wn hw hi),jcut]
end DM
end
open Finset MeasureTheory ProbabilityTheory DC
open DM D7Q
namespace Slice
abbrev T:=ℕ×ℕ×ℕ
def xE:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
def pack (i:T):Kind:=⟨i.1,i.2.1,decide (i.2.2=1)⟩
lemma packed {i:T} (hi:i∈xE):pack i∈kinds:=by
 change pack i∈xE.map pack
 exact List.mem_map.mpr ⟨i,hi,rfl⟩
def amount (i:T):ℕ:=
 if i.2.2=1 then 0 else match i.1,i.2.1 with
 | 2,0=>140 | 3,0 | 4,0=>50 | 4,1 | 5,1=>40 | 6,2=>30 | _,_=>0
def rW (i:T):ℕ:=
 if i.2.2=1∧5≤ i.1 then i.1-3 else if i.2.1=0 then 0 else i.2.1+1
lemma wH:∀i∈xE,
  (pack i).flagged=i.2.2∧(pack i).amplitude=amount i∧nodeK (pack i)=rW i:=by
 decide+kernel
def x7 (n:ℕ) (i:T):ℚ:=
 ((amount i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
lemma vc (w:Wit) (i:T) (hi:i∈xE):
  x7 w.p i=((pack i).offset w:ℚ)/100000000:=by
 rw [x7,Kind.offset,(wH i hi).2.1,ramp]
 push_cast
 ring
lemma kP (w:Wit) (i:T) (hi:i∈xE):
  yC (pack i) w=w.quantile+(if i.1=2 then 0 else x7 w.p i):=by
 rw [yC,yq,←vc w i hi]
 change (if i.1=2 then _ else _)=_
 split<;> simp only [add_zero]
lemma rX (w:Wit) (i:T) (hi:i∈xE):
  yq (pack i) w=w.quantile+x7 w.p i:=by
 rw [yq,←vc w i hi]
noncomputable def tall (i:T):ℝ:=if 6≤ i.1 then 1 else 0
lemma zh (i:T):((pack i).high:ℝ)=tall i:=by
 by_cases he:6≤ i.1<;> simp [Kind.high,pack,tall,he]
lemma zl (i:T):((pack i).low:ℝ)=1-tall i:=by
 unfold Kind.low pack tall
 dsimp only
 split_ifs<;>norm_num<;>omega
noncomputable def vI (n:ℕ) (i:T):ℝ:=
 if i.1=2 then 0 else (2*(i.2.1:ℝ)+1-i.1)*x7 n i/(i.1:ℝ)
lemma vH (w:Wit) (i:T) (hi:i∈xE):
  y9 w (pack i)=vI w.p i:=by
 rw [y9,vI,vc w i hi]
 change (if i.1=2 then _ else _)=_
 split
 ·rfl
 ·push_cast
  simp only [pack]
  ring
lemma rS (n:ℕ) (lo:200≤n) (hi:n≤680)
  (test:n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680]):∃w∈grid,w.p=n:=by
 apply List.mem_map.mp
 rw [wX.2.2.1,wz]
 rcases test with h|h|h
 ·exact List.mem_append_left _ (List.mem_map.mpr
   ⟨(n-200)/2,List.mem_range.mpr (by omega),by omega⟩)
 ·exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
   ⟨(n-280)/6,List.mem_range.mpr (by omega),by omega⟩))
 ·exact List.mem_append_right _ (List.mem_append_right _ h)
set_option maxHeartbeats 2500000 in
lemma Qd (table:vC):OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1.H3:=by
 intro n lower upper lo hi test
 obtain ⟨w,hw,rfl⟩:=rS n lo hi test
 intro p a u s h
 have hb:knotBand w.p=true:=by rw [knotBand,decide_eq_true_eq]; exact ⟨lower,upper⟩
 obtain ⟨v,U,env,estimate⟩:=table w hw hb
 obtain ⟨hp,hq,hf,hg,h2⟩:=rM w hw
 refine ⟨w.alpha,w.beta,w.gamma,⟨hp,hq,hf,hg,?_,h2,PeakFacets.rN w hw⟩,
  fun i j=>yv w (pack i) (pack j) (v (pack i)) (U (pack i)),?_,?_⟩
 ·have ha:=List.all_eq_true.mp Q8 w hw
  simp only [decide_eq_true_eq] at ha
  have hb:10000*(w.p:ℚ)+w.a+w.b+w.z≤10000000:=by exact_mod_cast ha
  change w.quantile+w.alpha+w.beta+w.gamma≤2
  unfold Wit.quantile Wit.alpha Wit.beta Wit.gamma
  linarith only [hb]
 ·intro i hi j hj
  have e:=rm w hw (v:=v) (U:=U) estimate (pack i) (pack j) (packed hi) (packed hj)
  rw [vH w i hi,vH w j hj] at e
  unfold xb xa yX Kind.d at e
  push_cast at e
  rw [zh,zh,zl,zl,(wH i hi).1,(wH j hj).1] at e
  exact e
 ·intro i hi I _ _ size j hj
  have bound:=rL hw env (pack i) (fun r=>pack (j r))
   (packed hi) (fun r=>packed (hj r)) size
  simp only [kP w i hi,(wH i hi).2.2,fun r=>rX w (j r) (hj r)] at bound
  exact bound
end Slice
namespace Slice
open DM D7Q
lemma model_of_calculation (pass:calculation=true):OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1.H3:=by
 have checks:vD computed:=ry pass
 have cert:vB:=⟨computed.program,kt,checks⟩
 exact Qd (rg cert)
end Slice
end

namespace DC
end DC

section
namespace SP7
abbrev bit (n:Nat):Nat:=1<<<n
abbrev low (n:Nat):Nat:=bit n - 1
def units (w n:Nat):=low (w*n)/low w
def stage (w r m z:Nat):=z^^^((z^^^(z>>>(w*r))) &&& m)
def gather (w:Nat) (u src:Nat):Nat→Nat→Nat
 | 0,_=> src
 | k+1,d=>
  let m:=((d>>>k) &&& u)*low w
  let move:=d &&& m
  let d':=(d^^^move) ||| (move<<<(w*bit k))
  stage w (bit k) m (gather w u src k d')
def ln7 (w z i:Nat):=(z>>>(w*i)) &&& low w
lemma low_eq (w:Nat):low w=2^w-1:=by simp [low,bit,Nat.shiftLeft_eq]
lemma lane_mod (w z i:Nat):ln7 w z i=z/2^(w*i) % 2^w:=by
 rw [ln7,low_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
lemma lane_zero (w z:Nat):ln7 w z 0=z % 2^w:=by simp [lane_mod]
lemma lane_succ (w z i:Nat):ln7 w z (i+1)=ln7 w (z/2^w) i:=by
 rw [lane_mod,lane_mod,Nat.div_div_eq_div_mul,←Nat.pow_add,Nat.mul_add,Nat.mul_one,Nat.add_comm w]
lemma lane_low (w z i:Nat):ln7 w z i &&& low w=ln7 w z i:=by
 rw [ln7,Nat.and_assoc,Nat.and_self]
lemma lane_and (w x y i:Nat):
  ln7 w (x &&& y) i=ln7 w x i &&& ln7 w y i:=by
 unfold ln7
 rw [Nat.shiftRight_and_distrib]
 rw [Nat.and_assoc,Nat.and_assoc,Nat.and_comm (low w) (_ &&& low w),Nat.and_assoc _ (low w),Nat.and_self]
lemma lane_xor (w x y i:Nat):
  ln7 w (x^^^y) i=ln7 w x i^^^ln7 w y i:=by
 rw [ln7,Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right]
 rfl
lemma lane_shr (w z i r:Nat):
  ln7 w (z>>>(w*r)) i=ln7 w z (r+i):=by
 rw [ln7,ln7,Nat.mul_add,Nat.shiftRight_add]
lemma stage_lane {w m:Nat} (r z i:Nat)
  (h:ln7 w m i=0∨ln7 w m i=low w):
  ln7 w (stage w r m z) i=ln7 w z i∨
  ln7 w (stage w r m z) i=ln7 w z (r+i):=by
 simp only [stage,lane_xor,lane_and,lane_shr]
 rcases h with h|h
 ·left;rw [h,Nat.and_zero,Nat.xor_zero]
 ·right
  rw [h,Nat.and_xor_distrib_right,lane_low,lane_low,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
lemma base_gt (w:Nat) (hw:0<w):1<2^w:=by
 cases w with
 | zero=>contradiction
 | succ w=>
  rw [Nat.pow_succ]
  have h:=Nat.two_pow_pos w
  omega
lemma units_succ (w n:Nat) (hw:0<w):
  units w (n+1)=1+2^w*units w n:=by
 have p:=base_gt w hw
 have q:0<low w:=by rw [low_eq];omega
 suffices ∀m:Nat,low (w*m)=units w m*low w∧
   units w (m+1)=1+2^w*units w m from (this n).2
 intro m
 have step (j:Nat) (e:low (w*j)=units w j*low w):
   low (w*(j+1))=(1+2^w*units w j)*low w:=by
  rw [Nat.add_mul,Nat.mul_assoc,←e,Nat.one_mul,Nat.mul_add,Nat.mul_one,
   low_eq,low_eq,low_eq,Nat.add_comm (w*j),Nat.pow_add,Nat.mul_sub_left_distrib,Nat.mul_one]
  have h:=Nat.mul_le_mul_left (2^w) (show 1≤2^(w*j) from Nat.two_pow_pos _)
  rw [Nat.mul_one] at h
  omega
 have aux (j:Nat) (e:low (w*j)=units w j*low w):
   units w (j+1)=1+2^w*units w j:=by
  exact (congrArg (fun z=>z/low w) (step j e)).trans (Nat.mul_div_cancel _ q)
 induction m with
 | zero=>
  have e:low (w*0)=units w 0*low w:=by simp [units,low_eq]
  exact ⟨e,aux _ e⟩
 | succ m ih=>
  have e:low (w*(m+1))=units w (m+1)*low w:=by
   rw [ih.2];exact step m ih.1
  exact ⟨e,aux _ e⟩
lemma sparse_step (w n x:Nat) (hw:0<w):
  let a:=x &&& units w (n+1)
  let b:=(x>>>w) &&& units w n
  (a % 2^w=0∨a % 2^w=1)∧a/2^w=b:=by
 have e:=units_succ w n hw
 have p:=base_gt w hw
 have u:units w (n+1)/2^w=units w n:=by
  rw [e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt p,Nat.zero_add]
 have t:units w (n+1) % 2^w=1:=by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]
 constructor
 ·change (x &&& units w (n+1)) % 2^w=0∨(x &&& units w (n+1)) % 2^w=1
  have h:=lane_and w x (units w (n+1)) 0
  rw [lane_zero,lane_zero,lane_zero,t] at h
  rw [h]
  have l:(x % 2^w) &&& 1≤1:=Nat.and_le_right
  omega
 ·change (x &&& units w (n+1))/2^w=_
  rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
   Nat.shiftRight_eq_div_pow (units w _),u]
lemma mask_lane (w n x i:Nat) (hw:0<w):
  let m:=(x &&& units w n)*low w
  ln7 w m i=0∨ln7 w m i=low w:=by
 induction n generalizing x i with
 | zero=>
  left
  simp [lane_mod,units,low_eq]
 | succ n ih=>
  let a:=x &&& units w (n+1)
  let b:=(x>>>w) &&& units w n
  have h:(a % 2^w=0∨a % 2^w=1)∧a/2^w=b:=sparse_step w n x hw
  have e:a*low w=a % 2^w*low w+2^w*(b*low w):=by
   rw [←h.2,←Nat.mul_assoc,←Nat.add_mul,Nat.mod_add_div]
  have pa:a % 2^w*low w<2^w:=by
   have:0<2^w:=Nat.two_pow_pos _
   rcases h.1 with j|j<;>rw [j,low_eq]<;> simp<;>omega
  change ln7 w (a*low w) i=0∨ln7 w (a*low w) i=low w
  cases i with
  | zero=>
   rw [lane_zero,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pa]
   rcases h.1 with j|j<;> simp [j]
  | succ i=>
   rw [lane_succ,e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt pa,Nat.zero_add]
   exact ih _ _
lemma gather_origin {w:Nat} (hw:0<w) (n src k d i:Nat):
  ∃j,ln7 w (gather w (units w n) src k d) i=ln7 w src j:=by
 induction k generalizing d i with
 | zero=>exact ⟨i,rfl⟩
 | succ k ih=>
  let m:=((d>>>k) &&& units w n)*low w
  let move:=d &&& m
  let d':=(d^^^move) ||| (move<<<(w*bit k))
  let z:=gather w (units w n) src k d'
  change ∃j,ln7 w (stage w (bit k) m z) i=ln7 w src j
  rcases stage_lane (bit k) z i (mask_lane w n (d>>>k) i hw) with h|h
  ·rw [h];exact ih _ i
  ·rw [h];exact ih _ (bit k+i)
def Tagged (w b src count:Nat) (value:Nat→Nat):Prop:=
 ∀j,(ln7 w src j=0∧count≤j)∨
  (j<count∧ln7 w src j>>>b=j+1∧ln7 w src j &&& low b=value j)
lemma units_lane {w c:Nat} (hw:0<w) (hc:c<2^w) (n i:Nat):
  ln7 w (units w n*c) i=if i<n then c else 0:=by
 induction n generalizing i with
 | zero=> simp [lane_mod,units,low_eq]
 | succ n ih=>
  rw [units_succ _ _ hw,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  cases i with
  | zero=>
   rw [lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
   simp
  | succ i=>
   rw [lane_succ,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hc,Nat.zero_add,ih]
   simp
lemma low_shr (w b:Nat):low w>>>b=low (w-b):=by
 apply Nat.eq_of_testBit_eq
 intro j
 rw [low_eq,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
  low_eq,Nat.testBit_two_pow_sub_one]
 by_cases h:b+j<w
 ·simp [h,show j<w-b by omega]
 ·simp [h,show ¬ j<w-b by omega]
lemma lane_shr_mask (w b i x:Nat):
  ln7 w (x>>>b) i &&& low (w-b)=ln7 w x i>>>b:=by
 have h:low w &&& low (w-b)=low (w-b):=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [low_eq,low_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases h:j<w-b
  ·simp [h,show j<w by omega]
  ·simp [h]
 rw [ln7,ln7,Nat.shiftRight_and_distrib,low_shr,Nat.and_assoc,h,
←Nat.shiftRight_add,←Nat.shiftRight_add,Nat.add_comm b]
def tags (w b n z:Nat):=(z>>>b) &&& (units w n*low (w-b))
lemma tags_lane {w:Nat} (hw:0<w) (b n z i:Nat) (hi:i<n):
  ln7 w (tags w b n z) i=ln7 w z i>>>b:=by
 have l:low (w-b)<2^w:=by
  rw [low_eq]
  have h:=Nat.pow_le_pow_right (n:=2) (by decide) (Nat.sub_le w b)
  have p:=Nat.two_pow_pos w
  omega
 rw [tags,lane_and,units_lane hw l,if_pos hi,lane_shr_mask]
def labels (w n:Nat):=(n*bit (w*n) - units w n)/low w
lemma bit_pow (n:Nat):bit n=2^n:=by simp [bit,Nat.shiftLeft_eq]
lemma units_pair (w n:Nat) (hw:0<w):
  units w (n+1)=units w n+bit (w*n):=by
 induction n with
 | zero=> simp [units_succ _ _ hw,show units w 0=0 by simp [units,low_eq]]
 | succ n ih=>
  rw [units_succ w (n+1) hw,ih,Nat.mul_add,←Nat.add_assoc,←units_succ _ _ hw,
   Nat.mul_add w n,Nat.mul_one,Nat.add_comm (w*n),bit_pow,bit_pow,Nat.pow_add,ih,bit_pow]
lemma labels_pair (w n:Nat) (hw:0<w):
  labels w (n+1)=labels w n+bit (w*n)*(n+1):=by
 have h:0<low w:=by rw [low_eq];have:=base_gt w hw;omega
 have u (j:Nat):units w j≤j*bit (w*j):=by
  induction j with
  | zero=> simp [units,low_eq]
  | succ j ih=>
   rw [units_pair _ _ hw]
   apply Nat.le_trans (Nat.add_le_add_right ih _)
   rw [←Nat.succ_mul]
   apply Nat.mul_le_mul_left
   rw [bit_pow,bit_pow]
   exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (Nat.le_succ j))
 have aux:(n+1)*bit (w*(n+1)) - units w (n+1)=
   n*bit (w*n) - units w n+low w*(bit (w*n)*(n+1)):=by
  rw [units_pair _ _ hw,Nat.mul_add w n,Nat.mul_one,bit_pow,bit_pow,Nat.pow_add,low_eq]
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm (2^w),
    Nat.mul_comm (2^(w*n)) (n+1),Nat.mul_assoc (n+1)]
  have a:=u n
  rw [bit_pow] at a
  have l:(n+1)*(2^(w*n)*2^w)=(n+1)*(2^(w*n))+((n+1)*(2^(w*n)*2^w) - (n+1)*(2^(w*n))):=by
   have hh:(n+1)*(2^(w*n))≤(n+1)*(2^(w*n)*2^w):=by
    apply Nat.mul_le_mul_left
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
   omega
  rw [Nat.succ_mul (n:=n) (m:=2^(w*n))] at l ⊢
  omega
 rw [labels,aux,Nat.add_mul_div_left _ _ h]
 rfl
lemma lane_insert {w n x y:Nat} (hi:x<2^(w*n)) (hb:y<2^w)
  (i:Nat):ln7 w (x+bit (w*n)*y) i=
    if i<n then ln7 w x i else if i=n then y else 0:=by
 rw [lane_mod,lane_mod,bit_pow]
 rcases Nat.lt_trichotomy i n with h|h|h
 ·have p:=Nat.two_pow_pos (w*i)
  have e:2^(w*n)=2^(w*i)*(2^w*2^(w*(n-(i+1)))):=by
   rw [←Nat.pow_add,←Nat.pow_add,Nat.add_comm w,Nat.add_comm (w*(n-(i+1))),
←Nat.add_assoc,←Nat.mul_succ,←Nat.mul_add,Nat.add_sub_of_le h]
  rw [if_pos h,e,Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul_div_left _ _ p,
   Nat.add_mul_mod_self_left]
 ·subst i
  rw [if_neg (Nat.lt_irrefl _),if_pos rfl,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
   Nat.div_eq_of_lt hi,Nat.zero_add,Nat.mod_eq_of_lt hb]
 ·have l:x+2^(w*n)*y<2^(w*i):=by
   apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w h))
   rw [Nat.mul_succ,Nat.pow_add]
   apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hb)
   rw [Nat.mul_succ,Nat.add_comm x]
   exact Nat.add_lt_add_left hi _
  rw [if_neg (by omega),if_neg (by omega),Nat.div_eq_of_lt l,Nat.zero_mod]
lemma labels_valid (w n:Nat) (hw:0<w) (hn:n<2^w):
  labels w n<2^(w*n)∧∀i,ln7 w (labels w n) i=if i<n then i+1 else 0:=by
 induction n with
 | zero=> simp [labels,lane_mod]
 | succ n ih=>
  obtain ⟨h,e⟩:=ih (by omega)
  rw [labels_pair _ _ hw]
  constructor
  ·rw [bit_pow,Nat.mul_succ w n,Nat.pow_add]
   apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hn)
   rw [Nat.mul_succ,Nat.add_comm (labels w n)]
   exact Nat.add_lt_add_left h _
  ·intro i
   rw [lane_insert h hn,e]
   split<;> split<;> simp_all<;>omega
lemma gather_source {w:Nat} (hw:0<w) (n k d i:Nat):
  ∃j,∀src,ln7 w (gather w (units w n) src k d) i=ln7 w src j:=by
 induction k generalizing d i with
 | zero=>exact ⟨i,fun _=>rfl⟩
 | succ k ih=>
  let m:=((d>>>k) &&& units w n)*low w
  let move:=d &&& m
  let d':=(d^^^move) ||| (move<<<(w*bit k))
  let z:=fun src=>gather w (units w n) src k d'
  change ∃j,∀src,ln7 w (stage w (bit k) m (z src)) i=ln7 w src j
  have h:ln7 w m i=0∨ln7 w m i=low w:=mask_lane w n (d>>>k) i hw
  rcases h with h|h
  ·obtain ⟨j,hj⟩:=ih d' i
   refine ⟨j,fun src=>?_⟩
   rw [stage,lane_xor,lane_and,h,Nat.and_zero,Nat.xor_zero]
   exact hj src
  ·obtain ⟨j,hj⟩:=ih d' (bit k+i)
   refine ⟨j,fun src=>?_⟩
   rw [stage,lane_xor,lane_and,h,lane_xor,Nat.and_xor_distrib_right,
    lane_low,lane_low,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,lane_shr]
   exact hj src
lemma lanes_prefix (w x n i:Nat) (hi:i<n):
  ln7 w (x &&& low (w*n)) i=ln7 w x i:=by
 rw [lane_and]
 have l:ln7 w (low (w*n)) i=low w:=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [ln7,low_eq,low_eq,Nat.testBit_and,Nat.testBit_shiftRight,
   Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases ha:j<w
  ·have e:=Nat.mul_le_mul_left w hi
   rw [Nat.mul_succ] at e
   simp [ha,show w*i+j<w*n by omega]
  ·simp [ha]
 rw [l,lane_low]
lemma gather_universal {w n:Nat} (hw:0<w) (hn:n<2^w)
  {k d size addresses:Nat}
  (check:gather w (units w n) (labels w n) k d &&& low (w*size)=addresses)
  (i:Nat) (hi:i< size) (t:Nat) (addr:ln7 w addresses i=t+1):
  t<n∧∀src,ln7 w (gather w (units w n) src k d) i=ln7 w src t:=by
 obtain ⟨j,hj⟩:=gather_source hw n k d i
 rw [←check,lanes_prefix _ _ _ _ hi,hj,(labels_valid w n hw hn).2] at addr
 split at addr
 ·have ej:j=t:=Nat.succ.inj addr
  subst j
  exact ⟨by assumption,hj⟩
 ·omega
def start (w n:Nat):=labels w n - units w n
lemma labels_units (w n:Nat) (hw:0<w):
  units w n≤labels w n∧start w (n+1)=start w n+bit (w*n)*n:=by
 have aux (i:Nat):units w i≤labels w i:=by
  induction i with
  | zero=> simp [units,low_eq]
  | succ i ih=>
   rw [units_pair _ _ hw,labels_pair _ _ hw,Nat.mul_succ]
   omega
 refine ⟨aux n,?_⟩
 have h:=aux n
 rw [start,start,labels_pair _ _ hw,units_pair _ _ hw,Nat.mul_succ]
 omega
def affine (w n a b:Nat):=units w n*a+start w n*b
lemma affine_pair (w n a b:Nat) (hw:0<w):
  affine w (n+1) a b=affine w n a b+bit (w*n)*(a+n*b):=by
 rw [affine,affine,units_pair _ _ hw,(labels_units _ _ hw).2,
  Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_add]
 omega
lemma affine_lane {w n a b:Nat} (hw:0<w) (hn:a+n*b<2^w):
  affine w n a b<2^(w*n)∧∀i,i<n→ln7 w (affine w n a b) i=a+i*b:=by
 induction n with
 | zero=> simp [affine,start,labels,units,low_eq]
 | succ n ih=>
  rw [Nat.succ_mul] at hn
  have hb:a+n*b<2^w:=by omega
  obtain ⟨h,e⟩:=ih hb
  rw [affine_pair _ _ _ _ hw]
  constructor
  ·rw [bit_pow,Nat.mul_succ w n,Nat.pow_add]
   apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hb)
   rw [Nat.mul_succ,Nat.add_comm (affine w n a b)]
   exact Nat.add_lt_add_left h _
  ·intro i hi
   rw [lane_insert h hb]
   by_cases j:i<n
   ·rw [if_pos j,e i j]
   ·have:i=n:=by omega
    subst i
    rw [if_neg j,if_pos rfl]
lemma mul_lane {w:Nat} (c x i:Nat)
  (h:∀j,j≤ i→ln7 w x j*c<2^w):
  ln7 w (x*c) i=ln7 w x i*c:=by
 induction i generalizing x with
 | zero=>
  rw [lane_zero,lane_zero]
  have h0:=h 0 (Nat.le_refl _)
  rw [lane_zero] at h0
  rw [←Nat.mod_mul_mod,Nat.mod_eq_of_lt h0]
 | succ i ih=>
  have h0:=h 0 (Nat.zero_le _)
  rw [lane_zero] at h0
  have eq:x*c/2^w=x/2^w*c:=by
   have r:x*c=x % 2^w*c+2^w*(x/2^w*c):=by
    rw [←Nat.mul_assoc,←Nat.add_mul,Nat.mod_add_div]
   rw [r,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h0,Nat.zero_add]
  rw [lane_succ,eq,lane_succ]
  apply ih
  intro j hj
  rw [←lane_succ]
  exact h _ (Nat.succ_le_succ hj)
lemma add_lane {w:Nat} (x y i:Nat)
  (h:∀j,j≤ i→ln7 w x j+ln7 w y j<2^w):
  ln7 w (x+y) i=ln7 w x i+ln7 w y i:=by
 induction i generalizing x y with
 | zero=>
  have h0:=h 0 (Nat.le_refl _)
  rw [lane_zero,lane_zero] at h0
  rw [lane_zero,lane_zero,lane_zero,Nat.add_mod,Nat.mod_eq_of_lt h0]
 | succ i ih=>
  have h0:=h 0 (Nat.zero_le _)
  rw [lane_zero,lane_zero] at h0
  have eq:(x+y)/2^w=x/2^w+y/2^w:=by
   have r:x+y=x % 2^w+y % 2^w+2^w*(x/2^w+y/2^w):=by
    rw [Nat.mul_add]
    have:=Nat.mod_add_div x (2^w)
    have:=Nat.mod_add_div y (2^w)
    omega
   rw [r,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h0,Nat.zero_add]
  rw [lane_succ,eq,lane_succ,lane_succ]
  apply ih
  intro j hj
  rw [←lane_succ,←lane_succ]
  exact h _ (Nat.succ_le_succ hj)
def bulkDiv (w n k d x:Nat):=
 let recip:=((bit k+d - 1)/d)
 ((x*recip)>>>k) &&& (units w n*low (w-k))
lemma bulkDiv_lane {w n k d x i:Nat} (hw:0<w) (hi:i<n)
  (h:∀j,j≤ i→ln7 w x j*((bit k+d - 1)/d)<2^w):
  ln7 w (bulkDiv w n k d x) i=ln7 w x i*((bit k+d - 1)/d)/2^k:=by
 rw [show bulkDiv w n k d x=tags w k n (x*((bit k+d - 1)/d)) from rfl,
   tags_lane hw _ _ _ _ hi,mul_lane _ _ _ h,Nat.shiftRight_eq_div_pow]
def wordMul (w n:Nat):Nat→Nat→Nat→Nat
 | 0,_,_=>0
 | k+1,x,y=>
  let m:=(y &&& units w n)*low w
  (x &&& m)+wordMul w n k x (tags w 1 n y)*2
lemma mask_eval {w n:Nat} (hw:0<w) (y i:Nat) (hi:i<n):
  ln7 w ((y &&& units w n)*low w) i=(ln7 w y i % 2)*low w:=by
 have h (j:Nat) (hj:j≤ i):
   ln7 w (y &&& units w n) j=ln7 w y j % 2:=by
  have l:=units_lane (w:=w) (c:=1) hw (base_gt w hw) n j
  rw [Nat.mul_one,if_pos (by omega)] at l
  rw [lane_and,l,←Nat.and_two_pow_sub_one_eq_mod (ln7 w y j) 1]
 rw [mul_lane,h i (Nat.le_refl i)]
 intro j hj
 rw [h j hj,low_eq]
 have ht:=Nat.mod_lt (ln7 w y j) (show 0<2 by decide)
 have hp:=Nat.two_pow_pos w
 rcases (show ln7 w y j % 2=0∨ln7 w y j % 2=1 by omega) with e|e<;>
  rw [e]<;> simp<;>omega
lemma clipped {w n:Nat} (hw:0<w) (x y i:Nat) (hi:i<n):
  ln7 w (x &&& ((y &&& units w n)*low w)) i=ln7 w x i*(ln7 w y i % 2):=by
 rw [lane_and,mask_eval hw y i hi]
 have ht:=Nat.mod_lt (ln7 w y i) (show 0<2 by decide)
 rcases (show ln7 w y i % 2=0∨ln7 w y i % 2=1 by omega) with e|e
 ·rw [e,Nat.zero_mul,Nat.and_zero,Nat.mul_zero]
 ·rw [e,Nat.one_mul,lane_low,Nat.mul_one]
lemma mul_halve (a b:Nat):
  a*(b%2)+(a*(b/2))*2=a*b:=by
 rw [Nat.mul_assoc,←Nat.mul_add,Nat.mul_comm (b/2),Nat.mod_add_div]
lemma wordMul_lane {w n:Nat} (hw:0<w) (k x y:Nat)
  (small:∀j,j<n→ln7 w y j<2^k)
  (bound:∀j,j<n→ln7 w x j*ln7 w y j<2^w)
  (i:Nat) (hi:i<n):
  ln7 w (wordMul w n k x y) i=ln7 w x i*ln7 w y i:=by
 induction k generalizing y i with
 | zero=>
  have e:=small i hi
  rw [Nat.pow_zero] at e
  rw [show ln7 w y i=0 by omega]
  simp [wordMul,lane_mod]
 | succ k ih=>
  have e (j:Nat) (hj:j<n):
    ln7 w (tags w 1 n y) j=ln7 w y j/2:=by
   rw [tags_lane hw _ _ _ _ hj,Nat.shiftRight_eq_div_pow,Nat.pow_one]
  have l (j:Nat) (hj:j<n):ln7 w (tags w 1 n y) j<2^k:=by
   have p:=small j hj
   rw [Nat.pow_succ] at p
   rw [e j hj]
   omega
  have u (j:Nat) (hj:j<n):
    ln7 w x j*ln7 w (tags w 1 n y) j*2<2^w:=by
   rw [e j hj]
   have z:=mul_halve (ln7 w x j) (ln7 w y j)
   have p:=bound j hj
   omega
  have b (j:Nat) (hj:j<n):
    ln7 w x j*ln7 w (tags w 1 n y) j<2^w:=by
   have:=u j hj
   omega
  have r (j:Nat) (hj:j<n):
    ln7 w (wordMul w n k x (tags w 1 n y)*2) j=
    (ln7 w x j*(ln7 w y j/2))*2:=by
   rw [mul_lane,ih _ l b j hj,e j hj]
   intro a ha
   rw [ih _ l b a (by omega)]
   exact u a (by omega)
  rw [wordMul,add_lane,clipped hw x y i hi,r i hi,mul_halve]
  intro a ha
  rw [clipped hw x y a (by omega),r a (by omega),mul_halve]
  exact bound a (by omega)
def sumWords (w n x:Nat):=(x &&& low (w*n)) % low w
def reduceWords (w x:Nat):Nat→Nat
 | 0=>0
 | n+1=>reduceWords w x n+ln7 w x n
lemma prefix_succ (w x n:Nat):
  x &&& low (w*(n+1))=(x &&& low (w*n))+2^(w*n)*ln7 w x n:=by
 rw [low_eq,low_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,
   lane_mod,Nat.mul_succ,Nat.pow_add]
 exact Nat.mod_mul
lemma sumWords_mod {w:Nat} (hw:0<w) (n x:Nat):
  sumWords w n x=reduceWords w x n % low w:=by
 induction n with
 | zero=> simp [sumWords,reduceWords,low_eq]
 | succ n ih=>
  have e:2^(w*n)=1+low w*units w n:=by
   have h:=units_succ w n hw
   rw [units_pair _ _ hw,bit_pow] at h
   rw [low_eq,Nat.sub_mul,Nat.one_mul]
   have p:=Nat.two_pow_pos (w*n)
   omega
  rw [sumWords,prefix_succ,e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←Nat.add_assoc,
   Nat.add_mul_mod_self_left,reduceWords]
  unfold sumWords at ih
  rw [Nat.add_mod,ih,←Nat.add_mod]
lemma sumWords_eq {w:Nat} (hw:0<w) (n x:Nat)
  (bound:reduceWords w x n<low w):
  sumWords w n x=reduceWords w x n:=by
 rw [sumWords_mod hw,Nat.mod_eq_of_lt bound]
lemma sub_lane_aux {w:Nat} (x y i:Nat) (le:y≤x)
  (h:∀j,j≤ i→ln7 w y j≤ln7 w x j):
  ln7 w (x-y) i=ln7 w x i - ln7 w y i:=by
 induction i generalizing x y with
 | _=>
  have h0:=h 0 (Nat.zero_le _)
  rw [lane_zero,lane_zero] at h0
  have p:=Nat.two_pow_pos w
  have q:=Nat.mod_lt x p
  have r:x - y=(x % 2^w - y % 2^w)+2^w*(x/2^w - y/2^w):=by
   rw [Nat.mul_sub]
   have h₁:=Nat.mod_add_div x (2^w)
   have h₂:=Nat.mod_add_div y (2^w)
   have h₃:=Nat.mul_le_mul_left (2^w) (Nat.div_le_div_right (c:=2^w) le)
   omega
  have b:x % 2^w - y % 2^w<2^w:=by omega
  first
  |rw [lane_zero,lane_zero,lane_zero,r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  |rw [lane_succ,lane_succ,lane_succ,r,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt b,Nat.zero_add]
   rename_i _ ih
   apply ih _ _ (Nat.div_le_div_right le)
   intro j hj
   rw [←lane_succ,←lane_succ]
   exact h _ (Nat.succ_le_succ hj)
def subtract (w n x y:Nat):=x+bit (w*n) - (y &&& low (w*n))
lemma sub_lane {w n x y i:Nat}
  (h:∀j,j<n→ln7 w y j≤ln7 w x j) (hi:i<n):
  ln7 w (subtract w n x y) i=ln7 w x i - ln7 w y i:=by
 have base:y &&& low (w*n)≤x+bit (w*n):=by
  rw [low_eq,Nat.and_two_pow_sub_one_eq_mod,bit_pow]
  have:=Nat.mod_lt y (Nat.two_pow_pos (w*n))
  omega
 have eq (j:Nat) (hj:j<n):ln7 w (x+bit (w*n)) j=ln7 w x j:=by
  rw [←lanes_prefix _ _ n _ hj,low_eq,Nat.and_two_pow_sub_one_eq_mod,bit_pow,
   Nat.add_mod_right,←Nat.and_two_pow_sub_one_eq_mod,←low_eq,lanes_prefix _ _ _ _ hj]
 rw [subtract,sub_lane_aux _ _ _ base,eq _ hi,lanes_prefix _ _ _ _ hi]
 intro j hj
 rw [eq _ (by omega),lanes_prefix _ _ _ _ (by omega)]
 exact h j (by omega)
def coarse (n x:Nat):=tags 81 53 n (x*90071992)
def residual (n x:Nat):=subtract 81 n x (coarse n x*100000000)
def divG (n x:Nat):=coarse n x+bulkDiv 81 n 55 100000000 (residual n x)
lemma coarse_lane {n x:Nat}
  (h:∀j,j<n→ln7 81 x j≤12000000000000000)
  (i:Nat) (hi:i<n):
  ln7 81 (coarse n x) i=ln7 81 x i*90071992/2^53:=by
 rw [coarse,tags_lane (by decide) _ _ _ _ hi,mul_lane,Nat.shiftRight_eq_div_pow]
 intro j hj
 have:=h j (by omega)
 omega
lemma residual_lane {n x:Nat}
  (h:∀j,j<n→ln7 81 x j≤12000000000000000)
  (i:Nat) (hi:i<n):
  ln7 81 (residual n x) i=
   ln7 81 x i - ln7 81 x i*90071992/2^53*100000000:=by
 have e (j:Nat) (hj:j<n):
   ln7 81 (coarse n x*100000000) j=ln7 81 x j*90071992/2^53*100000000:=by
  rw [mul_lane,coarse_lane h j hj]
  intro k hk
  rw [coarse_lane h k (by omega)]
  have:=h k (by omega)
  omega
 rw [residual,sub_lane _ hi,e i hi]
 intro k hk
 rw [e k hk]
 omega
lemma fine_div (x:Nat) (hx:x≤12000000000000000):
  x*90071992/2^53+
   (x - x*90071992/2^53*100000000)*360287971/2^55=x/100000000:=by
 let t:=x*90071992/2^53
 have h:t*100000000≤x:=by unfold t;omega
 have r:x - t*100000000≤220000000:=by unfold t;omega
 have exactSmall (z:Nat) (hz:z≤220000000):
   z*360287971/2^55=z/100000000:=by omega
 rw [exactSmall _ r]
 omega
lemma divG_lane {n x:Nat}
  (h:∀j,j<n→ln7 81 x j≤12000000000000000)
  (i:Nat) (hi:i<n):
  ln7 81 (divG n x) i=ln7 81 x i/100000000:=by
 have u (j:Nat) (hj:j<n):
   ln7 81 (bulkDiv 81 n 55 100000000 (residual n x)) j=
    (ln7 81 x j - ln7 81 x j*90071992/2^53*100000000)*360287971/2^55:=by
  have e:(bit 55+100000000 - 1)/100000000=360287971:=by decide
  rw [bulkDiv_lane (by decide) hj,e,residual_lane h j hj]
  intro k hk
  rw [residual_lane h k (by omega),e]
  have:=h k (by omega)
  omega
 rw [divG,add_lane,coarse_lane h i hi,u i hi,fine_div _ (h i hi)]
 intro j hj
 rw [coarse_lane h j (by omega),u j (by omega),fine_div _ (h j (by omega))]
 have:=h j (by omega)
 omega
def fill (n c:Nat):=units 81 n*c
lemma fln {n c:Nat} (hc:c<2^81) (i:Nat) (hi:i<n):
  ln7 81 (fill n c) i=c:=by
 rw [fill,units_lane (by decide) hc,if_pos hi]
def geBits (n x y:Nat):=
 tags 81 80 n (subtract 81 n (x+fill n (2^80)) y)
lemma geBits_lane {n x y:Nat}
  (hx:∀j,j<n→ln7 81 x j<2^80)
  (hy:∀j,j<n→ln7 81 y j<2^80) (i:Nat) (hi:i<n):
  ln7 81 (geBits n x y) i=if ln7 81 y i≤ln7 81 x i then 1 else 0:=by
 have a (j:Nat) (hj:j<n):
   ln7 81 (x+fill n (2^80)) j=ln7 81 x j+2^80:=by
  rw [add_lane,fln (by decide) j hj]
  intro k hk
  rw [fln (by decide) k (by omega)]
  have:=hx k (by omega)
  omega
 have h (j:Nat) (hj:j<n):ln7 81 y j≤ln7 81 (x+fill n (2^80)) j:=by
  rw [a j hj]
  have:=hy j hj
  omega
 rw [geBits,tags_lane (by decide) _ _ _ _ hi,sub_lane h hi,a i hi,Nat.shiftRight_eq_div_pow]
 have:=hx i hi
 have:=hy i hi
 split<;>omega
def blend (bits x y:Nat):=y^^^((y^^^x) &&& (bits*low 81))
lemma blend_lane {n s:Nat} (hs:∀j,j<n→ln7 81 s j≤1)
  (x y i:Nat) (hi:i<n):
  ln7 81 (blend s x y) i=if ln7 81 s i=1 then ln7 81 x i else ln7 81 y i:=by
 have b (j:Nat) (hj:j≤ i):ln7 81 s j*low 81<2^81:=by
  have h:=hs j (by omega)
  rw [low_eq]
  omega
 rw [blend,lane_xor,lane_and,mul_lane _ _ _ b]
 split
 ·next p=>
  rw [p,Nat.one_mul,lane_xor,Nat.and_xor_distrib_right,lane_low,lane_low,
←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
 ·next p=>
  have h:=hs i hi
  rw [show ln7 81 s i=0 by omega,Nat.zero_mul,Nat.and_zero,Nat.xor_zero]
def absDiff (n a b:Nat):=
 let inc:=geBits n b a
 subtract 81 n (blend inc b a) (blend inc a b)
def gap (a b:Nat):=if a≤b then b-a else a-b
lemma geBits_small {n x y:Nat}
  (hx:∀j,j<n→ln7 81 x j<2^80)
  (hy:∀j,j<n→ln7 81 y j<2^80) (i:Nat) (hi:i<n):
  ln7 81 (geBits n x y) i≤1:=by
 rw [geBits_lane hx hy i hi]
 split<;>decide
lemma absDiff_lane {n a b:Nat}
  (ha:∀j,j<n→ln7 81 a j<2^80)
  (hb:∀j,j<n→ln7 81 b j<2^80) (i:Nat) (hi:i<n):
  ln7 81 (absDiff n a b) i=gap (ln7 81 a i) (ln7 81 b i):=by
 have small:=geBits_small hb ha
 rw [absDiff,sub_lane _ hi,blend_lane small _ _ i hi,blend_lane small _ _ i hi,
   geBits_lane hb ha i hi,gap]
 ·split<;> simp
 ·intro j hj
  rw [blend_lane small _ _ j hj,blend_lane small _ _ j hj,geBits_lane hb ha j hj]
  split<;> simp<;>omega
def signedAdd (n base pos magnitude:Nat):=
 subtract 81 n (base+blend pos magnitude 0) (blend pos 0 magnitude)
lemma signedAdd_lane {n base pos magnitude:Nat}
  (hs:∀j,j<n→ln7 81 pos j≤1)
  (hp:∀j,j<n→ln7 81 base j+ln7 81 magnitude j<2^81)
  (hm:∀j,j<n→ln7 81 pos j≠1→ln7 81 magnitude j≤ln7 81 base j)
  (i:Nat) (hi:i<n):
  (ln7 81 (signedAdd n base pos magnitude) i:Int)=
   (ln7 81 base i:Int)+
    (if ln7 81 pos i=1 then (ln7 81 magnitude i:Int) else -(ln7 81 magnitude i:Int)):=by
 have zero (j:Nat):ln7 81 0 j=0:=by simp [lane_mod]
 have e (j:Nat) (hj:j<n):
   ln7 81 (base+blend pos magnitude 0) j=
   ln7 81 base j+(if ln7 81 pos j=1 then ln7 81 magnitude j else 0):=by
  rw [add_lane,blend_lane hs _ _ j hj,zero]
  intro k hk
  rw [blend_lane hs _ _ k (by omega),zero]
  have:=hp k (by omega)
  split<;>omega
 have l (j:Nat) (hj:j<n):
   ln7 81 (blend pos 0 magnitude) j≤ln7 81 (base+blend pos magnitude 0) j:=by
  rw [e j hj,blend_lane hs _ _ j hj,zero]
  split
  ·omega
  ·next h=> simpa using hm j hj h
 rw [signedAdd,sub_lane l hi,e i hi,blend_lane hs _ _ i hi,zero]
 have:=hm i hi
 split<;>omega
lemma signed_divG_lane {n base pos x:Nat}
  (hs:∀j,j<n→ln7 81 pos j≤1)
  (hx:∀j,j<n→ln7 81 x j≤12000000000000000)
  (hp:∀j,j<n→ln7 81 base j+ln7 81 x j/100000000<2^81)
  (hm:∀j,j<n→ln7 81 pos j≠1→ln7 81 x j/100000000≤ln7 81 base j)
  (i:Nat) (hi:i<n):
  (ln7 81 (signedAdd n base pos (divG n x)) i:Int)=
   (ln7 81 base i:Int)+
    (if ln7 81 pos i=1 then (ln7 81 x i:Int) else -(ln7 81 x i:Int)).tdiv 100000000:=by
 have a (j:Nat) (hj:j<n):ln7 81 base j+ln7 81 (divG n x) j<2^81:=by
  rw [divG_lane hx j hj];exact hp j hj
 have b (j:Nat) (hj:j<n):ln7 81 pos j≠1→ln7 81 (divG n x) j≤ln7 81 base j:=by
  rw [divG_lane hx j hj];exact hm j hj
 rw [signedAdd_lane hs a b i hi,divG_lane hx i hi,Int.natCast_ediv]
 split
 ·rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  rfl
 ·rw [Int.neg_tdiv,Int.tdiv_eq_ediv_of_nonneg (by omega)]
  rfl
def interp (n a b r:Nat):=
 let pos:=geBits n b a
 let numer:=wordMul 81 n 27 (absDiff n a b) r
 signedAdd n a pos (divG n numer)
lemma interp_lane {n a b r:Nat}
  (ha:∀j,j<n→ln7 81 a j≤110000000)
  (hb:∀j,j<n→ln7 81 b j≤110000000)
  (hr:∀j,j<n→ln7 81 r j≤100000000) (i:Nat) (hi:i<n):
  (ln7 81 (interp n a b r) i:Int)=
   (ln7 81 a i:Int)+
   (((ln7 81 b i:Int) - ln7 81 a i)*ln7 81 r i).tdiv 100000000:=by
 have aa (j:Nat) (hj:j<n):ln7 81 a j<2^80:=by have:=ha j hj;omega
 have bb (j:Nat) (hj:j<n):ln7 81 b j<2^80:=by have:=hb j hj;omega
 have bound (j:Nat) (hj:j<n):gap (ln7 81 a j) (ln7 81 b j)≤110000000:=by
  have:=ha j hj;have:=hb j hj;unfold gap;split<;>omega
 have wide (j:Nat) (hj:j<n):ln7 81 r j<2^27:=by have:=hr j hj;omega
 let x:=wordMul 81 n 27 (absDiff n a b) r
 have exact_x (j:Nat) (hj:j<n):
   ln7 81 x j=gap (ln7 81 a j) (ln7 81 b j)*ln7 81 r j:=by
  rw [show x=_ from rfl,wordMul_lane (by decide) _ _ _ wide _ j hj,absDiff_lane aa bb j hj]
  intro k hk
  rw [absDiff_lane aa bb k hk]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (bound k hk) (hr k hk)) (by decide)
 have hx (j:Nat) (hj:j<n):ln7 81 x j≤12000000000000000:=by
  rw [exact_x j hj]
  exact Nat.le_trans (Nat.mul_le_mul (bound j hj) (hr j hj)) (by decide)
 have hp (j:Nat) (hj:j<n):ln7 81 a j+ln7 81 x j/100000000<2^81:=by
  have:=ha j hj;have:=hx j hj;omega
 have hm (j:Nat) (hj:j<n):
   ln7 81 (geBits n b a) j≠1→ln7 81 x j/100000000≤ln7 81 a j:=by
  rw [geBits_lane bb aa j hj,exact_x j hj,gap]
  split
  ·simp
  ·intro _
   apply Nat.div_le_of_le_mul
   rw [Nat.mul_comm]
   exact Nat.mul_le_mul (hr j hj) (Nat.sub_le _ _)
 change (ln7 81 (signedAdd n a (geBits n b a) (divG n x)) i:Int)=_
 rw [signed_divG_lane (geBits_small bb aa) hx hp hm i hi,
   geBits_lane bb aa i hi,exact_x i hi,gap]
 split
 ·next h=> simp [Int.natCast_sub h]
 ·next h=>
  have e:(ln7 81 b i:Int) - ln7 81 a i=-((ln7 81 a i:Int) - ln7 81 b i):=by omega
  simp only [e,Int.neg_mul,Int.natCast_mul,Int.natCast_sub (Nat.le_of_not_ge h)]
  simp
def raised (n a b:Nat):=
 divG n (wordMul 81 n 27 a b+fill n 99999999)
lemma raised_lane {n a b:Nat}
  (ha:∀j,j<n→ln7 81 a j≤100000000)
  (hb:∀j,j<n→ln7 81 b j≤110000000) (i:Nat) (hi:i<n):
  (ln7 81 (raised n a b) i:Int)=
   ((ln7 81 a i:Int)*ln7 81 b i+100000000 - 1).tdiv 100000000:=by
 have small (j:Nat) (hj:j<n):ln7 81 b j<2^27:=by have:=hb j hj;omega
 have bound (j:Nat) (hj:j<n):
   ln7 81 a j*ln7 81 b j<2^81:=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (ha j hj) (hb j hj)) (by decide)
 have e (j:Nat) (hj:j<n):
   ln7 81 (wordMul 81 n 27 a b+fill n 99999999) j=
   ln7 81 a j*ln7 81 b j+99999999:=by
  rw [add_lane,wordMul_lane (by decide) _ _ _ small bound j hj,fln (by decide) j hj]
  intro k hk
  have h:k<n:=by omega
  rw [wordMul_lane (by decide) _ _ _ small bound k h,fln (by decide) k h]
  have:=Nat.mul_le_mul (ha k h) (hb k h)
  omega
 have hx (j:Nat) (hj:j<n):
   ln7 81 (wordMul 81 n 27 a b+fill n 99999999) j≤12000000000000000:=by
  rw [e j hj]
  have:=Nat.mul_le_mul (ha j hj) (hb j hj)
  omega
 rw [raised,divG_lane hx i hi,e i hi,Int.natCast_ediv,Int.natCast_add,Int.natCast_mul]
 have p:=Int.natCast_nonneg (ln7 81 a i*ln7 81 b i)
 rw [Int.natCast_mul] at p
 rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
 omega
def checkBound (n bound x:Nat):Bool:=
 decide (tags 81 80 n x=0) && decide (geBits n (fill n bound) x=units 81 n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma cb_le {n bound x:Nat} (hb:bound<2^80)
  (ok:checkBound n bound x=true)
  (i:Nat) (hi:i<n):ln7 81 x i≤bound:=by
 obtain ⟨t,p⟩:=Bool.and_eq_true_iff.mp ok
 have t:=of_decide_eq_true t
 have p:=of_decide_eq_true p
 have small (j:Nat) (hj:j<n):ln7 81 x j<2^80:=by
  have h:=tags_lane (by decide:0<81) 80 n x j hj
  rw [t,show ln7 81 0 j=0 by simp [lane_mod],Nat.shiftRight_eq_div_pow] at h
  omega
 have f (j:Nat) (hj:j<n):ln7 81 (fill n bound) j<2^80:=by
  rw [fln (by omega) j hj];exact hb
 have l:=geBits_lane f small i hi
 have u:=units_lane (w:=81) (c:=1) (by decide) (by decide) n i
 rw [Nat.mul_one,if_pos hi] at u
 rw [p,u,fln (by omega) i hi] at l
 split at l<;>omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma sumWords_bounded {n x bound:Nat} (b:n*bound<low 81)
  (h:∀j,j<n→ln7 81 x j≤bound):
  sumWords 81 n x=reduceWords 81 x n:=by
 have s (m:Nat) (hm:m≤n):reduceWords 81 x m≤ m*bound:=by
  induction m with
  | zero=> simp [reduceWords]
  | succ m ih=>
   rw [reduceWords,Nat.succ_mul]
   exact Nat.add_le_add (ih (by omega)) (h m hm)
 exact sumWords_eq (by decide) _ _ (Nat.lt_of_le_of_lt (s n (Nat.le_refl _)) b)
end SP7
end
section
namespace D7Q
structure MSt where
 v:Nat
 r:Nat
 s:Nat
 deriving DecidableEq
def firstState:MSt:=
 ⟨398942280401432677939946059934381868475858,999999998137354852503766443649749005651713,0⟩
def moveMesh (p:MSt):MSt:=
 let a:=p.v*p.r/10^42
 let b:=p.r*999999996274709708476979832790763671578367/10^42
 let v:=a*b/10^42
 let r:=b*999999996274709708476979832790763671578367/10^42
 ⟨v,r,p.s+(p.v/10^18+4*(a/10^18)+v/10^18)⟩
def march (step:MSt→MSt):Nat→MSt→MSt
 | 0,p=>p
 | n+1,p=> march step n (step p)
lemma march_zero (step:MSt→MSt) (p:MSt):march step 0 p=p:=rfl
lemma march_succ (step:MSt→MSt) (n:Nat) (p:MSt):
  march step (n+1) p=march step n (step p):=rfl
def meshBatch:=march moveMesh
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def markCodes:List (Nat×Nat×Nat):=eval% Id.run do
 let mut m:=firstState
 let mut out:=[(m.v,m.r,m.s)]
 for _ in [0:32] do
  m:=meshBatch 2048 m
  out:=(m.v,m.r,m.s)::out
 return out.reverse
def mark (n:Nat):MSt:=
 let (x,y,z):=markCodes.getD n (firstState.v,firstState.r,firstState.s)
 ⟨x,y,z⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 96000000 in
lemma markBatch (j:Fin 32):meshBatch 2048 (mark j.val)=mark (j.val+1):=by
 fin_cases j<;>as_aux_lemma=>decide +kernel
def encoded (p:MSt):Nat:=
 let q:=(24575999999999969422734389023 - p.s)/24576
 let lo:=(q*100000000+10^24)/(2*10^24)
 let hi:=((2*10^24-q)*100000000+10^24)/(2*10^24)
 let pdf:=((p.v/10^18)*100000000+5*10^23)/10^24
 pdf+2^27*(lo+2^27*hi)
def aggregate (step:MSt→MSt) (f:MSt→Nat→Nat):Nat→MSt→Nat
 | 0,_=>0
 | n+1,p=>f p (aggregate step f n (step p))
lemma aggregate_step (step:MSt→MSt) (f:MSt→Nat→Nat)
  (n:Nat) (p:MSt):
  aggregate step f (n+1) p=f p (aggregate step f n (step p)):=rfl
def joinWord (code:MSt→Nat) (p:MSt) (higher:Nat):=
 code p % 2^81+(higher<<<81)
def slots (step:MSt→MSt) (code:MSt→Nat):=
 aggregate step (joinWord code)
def blob (k:Nat):=slots moveMesh encoded 2048 (mark k)
lemma mask82 (x:Nat):Nat.land x 4835703278458516698824703=x%2^82:=
 Nat.and_two_pow_sub_one_eq_mod x 82
def slot (table:Nat→Nat) (k:Nat):=
 Nat.land (Nat.shiftRight (table (Nat.div k 2048)) (Nat.mul 81 (Nat.mod k 2048))) 2417851639229258349412351
lemma slotE (table:Nat→Nat) (k:Nat):slot table k=(
 (table (k/2048)>>>(81*(k%2048))) % (2^81)):=Nat.and_two_pow_sub_one_eq_mod _ 81
def getC (table:Nat→Nat) (j:Nat):Int:=
 let x:=if j<65536 then 65536-j else j-65536
 let b:=if x=65536 then encoded (mark 32) else slot table x
 Int.ofNat ((b>>>(if j<65536 then 27 else 54)) % 2^27)
def getP (table:Nat→Nat) (j:Nat):Int:=
 let x:=if j<65536 then 65536-j else j-65536
 let b:=if x=65536 then encoded (mark 32) else slot table x
 Int.ofNat (b % 2^27)
def interp (f:Nat→Int) (x:Int):Int:=
 if 800000000≤x then f 131072
 else if x≤-800000000 then f 0
 else
  let y:=8192*(x+800000000).toNat
  let j:=y/100000000
  let a:=f j
  a+((f (j+1) - a)*(Int.ofNat (y%100000000))).tdiv 100000000
def ipSign (a:Int):Int:=if a<0 then -1 else 1
def term0 (table:Nat→Nat) (A B x v:Int) (n:Nat):Int:=
 let z:=v - (2*(Int.ofNat n)+1)*500000
 let t:=((A-2*ipSign x)*x - (B+2*ipSign z)*z).tdiv 100000000 - 1
 let p:=interp (getP table) z+2
 let c:=100000000 - interp (getC table) t+2
 (p*(max 0 c)+100000000 - 1).tdiv 100000000
def addThese (f:Nat→Int):Nat→Int→Int
 | 0,x=>x
 | n+1,x=>addThese f n (x+f n)
def blobs (k:Nat):Nat:=
 (if k<16 then (if k<8 then (if k<4 then (if k<2 then (if k<1 then blob 0 else blob 1) else (if k<3 then blob 2 else blob 3)) else (if k<6 then (if k<5 then blob 4 else blob 5) else (if k<7 then blob 6 else blob 7))) else (if k<12 then (if k<10 then (if k<9 then blob 8 else blob 9) else (if k<11 then blob 10 else blob 11)) else (if k<14 then (if k<13 then blob 12 else blob 13) else (if k<15 then blob 14 else blob 15)))) else (if k<24 then (if k<20 then (if k<18 then (if k<17 then blob 16 else blob 17) else (if k<19 then blob 18 else blob 19)) else (if k<22 then (if k<21 then blob 20 else blob 21) else (if k<23 then blob 22 else blob 23))) else (if k<28 then (if k<26 then (if k<25 then blob 24 else blob 25) else (if k<27 then blob 26 else blob 27)) else (if k<30 then (if k<29 then blob 28 else blob 29) else (if k<31 then blob 30 else blob 31)))))
end D7Q
end
section
namespace SP7
namespace D33
open D7Q (slot getP getC)
def join (k a b:Nat):=(a &&& low (81*k)) ||| (b<<<(81*k))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma lane_bits (z i j:Nat):
  (ln7 81 z i).testBit j=(z.testBit (81*i+j) && decide (j<81)):=by
 rw [ln7,Nat.testBit_and,Nat.testBit_shiftRight,low_eq,Nat.testBit_two_pow_sub_one]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma jn1 (k a b i:Nat) (hi:i<k):
  ln7 81 (join k a b) i=ln7 81 a i:=by
 apply Nat.eq_of_testBit_eq
 intro j
 rw [lane_bits,lane_bits,join,Nat.testBit_or,Nat.testBit_and,low_eq,
  Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft]
 by_cases p:j<81
 ·simp [p,show 81*i+j<81*k by omega,show ¬ 81*i+j≥81*k by omega]
 ·simp [p]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma jn2 (k a b i:Nat) (hi:k≤ i):
  ln7 81 (join k a b) i=ln7 81 b (i-k):=by
 apply Nat.eq_of_testBit_eq
 intro j
 rw [lane_bits,lane_bits,join,Nat.testBit_or,Nat.testBit_and,low_eq,
  Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft]
 simp [show ¬ 81*i+j<81*k by omega,show 81*i+j≥81*k by omega,
  show 81*i+j-81*k=81*(i-k)+j by omega]
def blocks (table:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>join (2048*n) (blocks table n) (table n)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma blocks_lane (table:Nat→Nat) (n i:Nat) (hi:i<2048*n):
  ln7 81 (blocks table n) i=slot table i:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw [blocks]
  by_cases h:i<2048*n
  ·rw [jn1 _ _ _ _ h,ih h]
  ·rw [jn2 _ _ _ _ (by omega),ln7,low_eq,Nat.and_two_pow_sub_one_eq_mod,D7Q.slotE,
    show i/2048=n by omega,show i%2048=i-2048*n by omega]
def full (table:Nat→Nat):=blocks table 32
end D33
namespace Fast
open D7Q (getP getC slot mark encoded)
open SP7.D33 (join jn1 jn2 full blocks_lane)
def reflectDelta:=fill 8192 16383 - start 81 8192*2
def reflectCert:=subtract 81 8192 (fill 8192 16384) (start 81 8192) &&& low (81*8192)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma start_lane (i:Nat) (hi:i<8192):
  ln7 81 (start 81 8192) i=i:=by
 have h:=(affine_lane (w:=81) (n:=8192) (a:=0) (b:=1)
  (by decide) (by decide)).2 i hi
 simpa only [affine,Nat.mul_zero,Nat.zero_add,Nat.mul_one] using h
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma reversed_label (i:Nat) (hi:i<8192):
  ln7 81 reflectCert i=16383-i+1:=by
 rw [reflectCert,lanes_prefix _ _ _ _ hi,sub_lane _ hi,start_lane i hi,
  fln (by decide) i hi]
 ·omega
 ·intro j hj
  rw [start_lane j hj,fln (by decide) j hj];omega
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma reflect_check:
  (gather 81 (units 81 16384) (labels 81 16384) 14 reflectDelta &&&
   low (81*8192))=reflectCert:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma shl_lane {i n:Nat} (h:n≤ i) (x:Nat):
  ln7 81 (x<<<(81*n)) i=ln7 81 x (i-n):=by
 apply Nat.eq_of_testBit_eq
 intro j
 rw [D33.lane_bits,D33.lane_bits,Nat.testBit_shiftLeft]
 simp [show 81*i+j≥81*n by omega,show 81*i+j-81*n=81*(i-n)+j by omega]
def rev (s:Nat):=gather 81 (units 81 16384) (s<<<(81*8192)) 14 reflectDelta
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma rev_lane (s i:Nat) (hi:i<8192):
  ln7 81 (rev s) i=ln7 81 s (8191-i):=by
 have r:=(gather_universal (by decide) (by decide) reflect_check i hi _
  (reversed_label i hi)).2
 rw [rev,r,shl_lane (by omega),show 16383-i-8192=8191-i by omega]
def edge:=encoded (mark 32)
def symmetric (s:Nat):=join 65536
 (rev ((s>>>81) &&& low (81*8192))<<<(81*57344)) (join 65536 s edge)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma symmetric_lane (b:Nat→Nat) (j:Nat) (lo:57344≤j) (hj:j≤131072):
  ln7 81 (symmetric (full b)) j=
   let x:=if j<65536 then 65536-j else j-65536
   if x=65536 then encoded (mark 32) else slot b x:=by
 have e:ln7 81 edge 0=encoded (mark 32):=by
  rw [lane_zero,Nat.mod_eq_of_lt (by decide)]
  rfl
 rw [symmetric]
 by_cases l:j<65536
 ·have u:=lane_shr 81 (full b) (8191-(j-57344)) 1
  rw [Nat.mul_one,show 1+(8191-(j-57344))=65536-j by omega] at u
  rw [jn1 _ _ _ _ l,shl_lane lo,rev_lane _ _ (by omega),
   lanes_prefix _ _ _ _ (by omega),u,full,blocks_lane _ _ _ (by omega)]
  simp [l,show 65536-j≠65536 by omega]
 ·rw [jn2 _ _ _ _ (by omega)]
  by_cases p:j=131072
  ·subst j
   rw [jn2 _ _ _ _ (by decide),show 131072-65536-65536=0 by decide,e];rfl
  rw [jn1 _ _ _ _ (by omega),full,blocks_lane _ _ _ (by omega)]
  simp [l,show j-65536≠65536 by omega]
def packedP (s:Nat):=symmetric s &&& fill 131073 (low 27)
def packedLo (s:Nat):=tags 81 27 131073 (symmetric s) &&& fill 131073 (low 27)
def packedHi (s:Nat):=tags 81 54 131073 (symmetric s) &&& fill 131073 (low 27)
def packedC (s:Nat):=join 65536 (packedLo s) (packedHi s>>>(81*65536))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma packedP_lane (b:Nat→Nat) (j:Nat) (lo:57344≤j) (hj:j≤131072):
  (ln7 81 (packedP (full b)) j:Int)=getP b j:=by
 rw [packedP,lane_and,symmetric_lane b j lo hj,fln (by decide) j (by omega),
  low_eq,Nat.and_two_pow_sub_one_eq_mod]
 rfl
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma packedC_lane (b:Nat→Nat) (j:Nat) (lo:57344≤j) (hj:j≤131072):
  (ln7 81 (packedC (full b)) j:Int)=getC b j:=by
 rw [packedC]
 by_cases h:j<65536
 ·rw [jn1 _ _ _ _ h,packedLo,lane_and,tags_lane (by decide) _ _ _ _ (by omega),
   symmetric_lane b j lo hj,fln (by decide) j (by omega),low_eq,
   Nat.and_two_pow_sub_one_eq_mod]
  simp only [getC,if_pos h]
  rfl
 ·rw [jn2 _ _ _ _ (by omega),lane_shr,Nat.add_sub_of_le (show 65536≤j by omega),
   packedHi,lane_and,tags_lane (by decide) _ _ _ _ (by omega),symmetric_lane b j lo hj,
   fln (by decide) j (by omega),low_eq,Nat.and_two_pow_sub_one_eq_mod]
  simp only [getC,if_neg h]
  rfl
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma flipP (b:Nat→Nat) (j:Nat) (hj:j≤131072):
  getP b (131072-j)=getP b j:=by
 have h:(if 131072-j<65536 then 65536-(131072-j) else 131072-j-65536)=
   (if j<65536 then 65536-j else j-65536):=by
  split<;> split<;>omega
 simp only [getP,h]
end Fast
end SP7
end
section
open D7Q
namespace SP7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def cachedData:List Nat:=eval% (List.range 32).map (blobs)
def cached (n:Nat):=if n<32 then cachedData.getD n 0 else blobs n
set_option maxRecDepth 20000 in
set_option maxHeartbeats 300000000 in
lemma cached_eq:cached=blobs:=by
 have ok:∀j:Fin 32,cachedData.getD j.val 0=blobs j.val:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 funext n
 unfold cached
 split
 ·next h=>exact ok ⟨n,h⟩
 ·rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cache_slot (j:Nat):slot cached j=slot blobs j:=by rw [cached_eq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cache_agrees (k:Nat) (hk:k<32):cached k=blob k:=by
 rw [cached_eq]
 match k with
 | 0=>rfl
 | 1=>rfl
 | 2=>rfl
 | 3=>rfl
 | 4=>rfl
 | 5=>rfl
 | 6=>rfl
 | 7=>rfl
 | 8=>rfl
 | 9=>rfl
 | 10=>rfl
 | 11=>rfl
 | 12=>rfl
 | 13=>rfl
 | 14=>rfl
 | 15=>rfl
 | 16=>rfl
 | 17=>rfl
 | 18=>rfl
 | 19=>rfl
 | 20=>rfl
 | 21=>rfl
 | 22=>rfl
 | 23=>rfl
 | 24=>rfl
 | 25=>rfl
 | 26=>rfl
 | 27=>rfl
 | 28=>rfl
 | 29=>rfl
 | 30=>rfl
 | 31=>rfl
 | _+32=>omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cached_term0 (a b x v:Int):
  term0 cached a b x v=term0 blobs a b x v:=by rw [cached_eq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cached_sum (a b x v:Int) (count:Nat) (seed:Int):
  addThese (term0 cached a b x v) count seed=
  addThese (term0 blobs a b x v) count seed:=by rw [cached_eq]
namespace PB
open SP7.Fast
open D7Q (ipSign)
def quotient (y:Nat):=
 let c:=tags 81 46 700 (y*703687)
 c+divG 700 (subtract 81 700 y (c*100000000))
set_option maxHeartbeats 1500000 in
lemma quotient_lane (y:Nat) (h:∀j,j<700→ln7 81 y j≤2000000000000000000)
  (i:Nat) (hi:i<700):
  ln7 81 (quotient y) i=ln7 81 y i/100000000:=by
 let c:=tags 81 46 700 (y*703687)
 let r:=subtract 81 700 y (c*100000000)
 have cval (j:Nat) (hj:j<700):
   ln7 81 c j=ln7 81 y j*703687/2^46:=by
  unfold c
  rw [tags_lane (by decide) _ _ _ _ hj,mul_lane,Nat.shiftRight_eq_div_pow]
  intro m hm
  have:=h m (by omega)
  omega
 have pval (j:Nat) (hj:j<700):
   ln7 81 (c*100000000) j=ln7 81 y j*703687/2^46*100000000:=by
  rw [mul_lane,cval j hj]
  intro m hm
  rw [cval m (by omega)]
  have:=h m (by omega)
  omega
 have rval (j:Nat) (hj:j<700):
   ln7 81 r j=ln7 81 y j - ln7 81 y j*703687/2^46*100000000:=by
  unfold r
  rw [sub_lane _ hj,pval j hj]
  intro m hm
  rw [pval m hm]
  omega
 have rb (j:Nat) (hj:j<700):ln7 81 r j≤12000000000000000:=by
  rw [rval j hj]
  have:=h j hj
  omega
 change ln7 81 (c+divG 700 r) i=_
 rw [add_lane,cval i hi,divG_lane rb i hi,rval i hi]
 ·omega
 ·intro j hj
  rw [cval j (by omega),divG_lane rb j (by omega),rval j (by omega)]
  have:=h j (by omega)
  omega
structure Params where
 A:Int
 B:Int
 x:Int
 v:Int
 count:Nat
def z (p:Params) (i:Nat):Int:=p.v - (2*(i:Int)+1)*500000
def rawT (p:Params) (i:Nat):Int:=
 (p.A-2*ipSign p.x)*p.x - (p.B+2*ipSign (z p i))*z p i
def t (p:Params) (i:Nat):Int:=(rawT p i).tdiv 100000000 - 1
def bias:Int:=1000000000000000000
def intercept (p:Params) (u:Int):=
 bias+(p.A-2*ipSign p.x)*p.x - u*(p.v-500000)
def line (p:Params) (u:Int):=
 affine 81 700 (intercept p u).toNat (u.toNat*1000000)
def lineOk (p:Params) (u:Int):Bool:=
 decide (0≤u∧0≤ intercept p u∧
  intercept p u+700*(u*1000000)≤1900000000000000000)
set_option maxHeartbeats 1500000 in
lemma line_lane {p:Params} {u:Int} (ok:lineOk p u=true)
  (i:Nat) (hi:i<700):
  (ln7 81 (line p u) i:Int)=
   bias+(p.A-2*ipSign p.x)*p.x - u*z p i∧
  ln7 81 (line p u) i≤1900000000000000000:=by
 obtain ⟨hu,h0,h1⟩:=of_decide_eq_true ok
 have cap:(intercept p u).toNat+700*(u.toNat*1000000)≤1900000000000000000:=by omega
 rw [line,(affine_lane (by decide) (Nat.lt_of_le_of_lt cap (by decide))).2 i hi]
 constructor
 ·rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg hu,
   Int.toNat_of_nonneg h0]
  unfold intercept z
  grind
 ·exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) _) cap
def raw (p:Params):=
 let a:=line p (p.B-2)
 let b:=line p (p.B+2)
 blend (geBits 700 b a) a b
def linesOK (p:Params):=lineOk p (p.B-2) && lineOk p (p.B+2)
set_option maxHeartbeats 1500000 in
lemma raw_lane {p:Params} (ok:linesOK p=true) (i:Nat) (hi:i<700):
  (ln7 81 (raw p) i:Int)=bias+rawT p i∧
  ln7 81 (raw p) i≤1900000000000000000:=by
 obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
 have u (j:Nat) (hj:j<700):ln7 81 (line p (p.B-2)) j<2^80:=by
  have:=(line_lane a j hj).2
  omega
 have v (j:Nat) (hj:j<700):ln7 81 (line p (p.B+2)) j<2^80:=by
  have:=(line_lane b j hj).2
  omega
 rw [raw,blend_lane (geBits_small v u) _ _ i hi,geBits_lane v u i hi]
 obtain ⟨e,f⟩:=line_lane a i hi
 obtain ⟨g,h⟩:=line_lane b i hi
 have mx:(p.B-2)*z p i=p.B*z p i - 2*z p i:=Int.sub_mul ..
 have my:(p.B+2)*z p i=p.B*z p i+2*z p i:=Int.add_mul ..
 unfold rawT
 by_cases l:z p i<0
 ·rw [show ipSign (z p i)=-1 from if_pos l,
   show p.B+2*(-1)=p.B - 2 by omega]
  split<;> simp<;>omega
 ·rw [show ipSign (z p i)=1 from if_neg l,Int.mul_one]
  split<;> simp<;>omega
def adjusted (p:Params):=
 raw p+blend (geBits 700 (raw p) (fill 700 1000000000000000000))
  0 (fill 700 99999999)
set_option maxHeartbeats 1500000 in
lemma adjusted_lane {p:Params} (ok:linesOK p=true) (i:Nat) (hi:i<700):
  ln7 81 (adjusted p) i=ln7 81 (raw p) i+
   (if 1000000000000000000≤ln7 81 (raw p) i then 0 else 99999999)∧
  ln7 81 (adjusted p) i≤2000000000000000000:=by
 have bs (j:Nat) (hj:j<700):ln7 81 (fill 700 1000000000000000000) j<2^80:=by
  rw [fln (by decide) j hj];decide
 have rs (j:Nat) (hj:j<700):ln7 81 (raw p) j<2^80:=by
  have:=(raw_lane ok j hj).2;omega
 have be (j:Nat) (hj:j<700):
   ln7 81 (blend (geBits 700 (raw p) (fill 700 1000000000000000000))
    0 (fill 700 99999999)) j=
   (if 1000000000000000000≤ln7 81 (raw p) j then 0 else 99999999):=by
  rw [blend_lane (geBits_small rs bs) _ _ j hj,geBits_lane rs bs j hj,
   fln (by decide) j hj,fln (by decide) j hj,show ln7 81 0 j=0 by simp [lane_mod]]
  split<;> simp
 have l (j:Nat) (hj:j<700):=(raw_lane ok j hj).2
 constructor
 ·rw [adjusted,add_lane,be i hi]
  intro j hj
  rw [be j (by omega)]
  have:=l j (by omega)
  split<;>omega
 ·rw [adjusted,add_lane,be i hi]
  ·have:=l i hi;split<;>omega
  intro j hj
  rw [be j (by omega)]
  have:=l j (by omega)
  split<;>omega
set_option maxHeartbeats 1500000 in
lemma threshold_lane {p:Params} (ok:linesOK p=true) (i:Nat) (hi:i<700):
  (ln7 81 (quotient (adjusted p)) i:Int)=t p i+10000000001∧
  ln7 81 (quotient (adjusted p)) i≤20000000000:=by
 have y (j:Nat) (hj:j<700):=(adjusted_lane ok j hj).2
 rw [quotient_lane _ y i hi]
 refine ⟨?_,by have:=y i hi;omega⟩
 have e:=(raw_lane ok i hi).1
 unfold bias at e
 rw [(adjusted_lane ok i hi).1,t]
 split
 ·rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega
 ·have neg:rawT p i=-(-rawT p i):=by omega
  rw [neg,Int.neg_tdiv,Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega
def thresholdsOK (p:Params):=
 linesOK p && decide (geBits 700 (quotient (adjusted p)) (fill 700 9200000001)=units 81 700)
def cLoc (p:Params):=subtract 81 700 (quotient (adjusted p)) (fill 700 9200000001)*8192
set_option maxHeartbeats 1500000 in
lemma cLoc_lane {p:Params} (ok:thresholdsOK p=true) (i:Nat) (hi:i<700):
  (ln7 81 (cLoc p) i:Int)=(t p i+800000000)*8192∧
   ln7 81 (cLoc p) i≤12000000000000000:=by
 obtain ⟨l,g⟩:=Bool.and_eq_true_iff.mp ok
 have cap (j:Nat) (hj:j<700):=(threshold_lane l j hj).2
 have big (j:Nat) (hj:j<700):ln7 81 (quotient (adjusted p)) j<2^80:=by
  have:=cap j hj;omega
 have sm (j:Nat) (hj:j<700):ln7 81 (fill 700 9200000001) j<2^80:=by
  rw [fln (by decide) j hj];decide
 have lb (j:Nat) (hj:j<700):ln7 81 (fill 700 9200000001) j≤
   ln7 81 (quotient (adjusted p)) j:=by
  have e:=geBits_lane big sm j hj
  have u:=units_lane (w:=81) (c:=1) (by decide) (by decide) 700 j
  rw [Nat.mul_one,if_pos hj] at u
  rw [of_decide_eq_true g,u] at e
  split at e<;>omega
 have lo:=lb i hi
 rw [fln (by decide) i hi] at lo
 have e:=(threshold_lane l i hi).1
 have a:=cap i hi
 have prod:ln7 81 (cLoc p) i=(ln7 81 (quotient (adjusted p)) i - 9200000001)*8192:=by
  rw [cLoc,mul_lane,sub_lane lb hi,fln (by decide) i hi]
  intro j hj
  rw [sub_lane lb (by omega)]
  have:=cap j (by omega);omega
 rw [prod]
 omega
def centerOK (p:Params):=decide (-100000000≤p.v∧p.v≤100000000)
def pLoc (p:Params):=subtract 81 700
 (fill 700 ((p.v+799500000).toNat*8192)) (affine 81 700 0 8192000000)
set_option maxHeartbeats 1500000 in
lemma pLoc_lane {p:Params} (ok:centerOK p=true) (i:Nat) (hi:i<700):
  (ln7 81 (pLoc p) i:Int)=(z p i+800000000)*8192∧
   ln7 81 (pLoc p) i<131072*100000000:=by
 obtain ⟨a,b⟩:=of_decide_eq_true ok
 have h:=(affine_lane (w:=81) (n:=700) (a:=0) (b:=8192000000)
  (by decide) (by decide)).2
 have cap:(p.v+799500000).toNat*8192<2^81:=by omega
 have lo (j:Nat) (hj:j<700):ln7 81 (affine 81 700 0 8192000000) j≤
   ln7 81 (fill 700 ((p.v+799500000).toNat*8192)) j:=by
  rw [h j hj,fln cap j hj]
  omega
 rw [pLoc,sub_lane lo hi,h i hi,fln cap i hi,z]
 omega
def idx (x:Nat):=divG 700 x
def fract (x:Nat):=subtract 81 700 x (idx x*100000000)
def Fits (x:Nat):=∀j,j<700→ln7 81 x j≤12000000000000000
set_option maxHeartbeats 1500000 in
lemma fitsC {p:Params} (ok:thresholdsOK p=true):Fits (cLoc p):=
 fun j hj=>(cLoc_lane ok j hj).2
set_option maxHeartbeats 1500000 in
lemma fitsP {p:Params} (ok:centerOK p=true):Fits (pLoc p):=by
 intro j hj
 have:=(pLoc_lane ok j hj).2
 omega
set_option maxHeartbeats 1500000 in
lemma idx_lane {x:Nat} (h:Fits x) (i:Nat) (hi:i<700):
  ln7 81 (idx x) i=ln7 81 x i/100000000:=divG_lane h i hi
set_option maxHeartbeats 1500000 in
lemma fract_lane {x:Nat} (h:Fits x) (i:Nat) (hi:i<700):
  ln7 81 (fract x) i=ln7 81 x i % 100000000:=by
 have e (j:Nat) (hj:j<700):
   ln7 81 (idx x*100000000) j=ln7 81 x j/100000000*100000000:=by
  rw [mul_lane,idx_lane h j hj]
  intro k hk
  rw [idx_lane h k (by omega)]
  have:=h k (by omega);omega
 rw [fract,sub_lane _ hi,e i hi]
 ·omega
 intro j hj
 rw [e j hj]
 omega
end PB
end SP7
namespace SP7
namespace PB
open SP7.Fast
open D7Q (getP getC)
open SP7.D33 (join jn1 jn2 full)
def pIdx (p:Params):=subtract 81 700 (fill 700 131071) (idx (pLoc p))
def cIdx (p:Params):=idx (cLoc p)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma pIdx_lane {p:Params} (h:centerOK p=true) (i:Nat) (hi:i<700):
  ln7 81 (pIdx p) i=131071 - ln7 81 (pLoc p) i/100000000:=by
 rw [pIdx,sub_lane _ hi,fln (by decide) i hi,idx_lane (fitsP h) i hi]
 intro j hj
 rw [fln (by decide) j hj,idx_lane (fitsP h) j hj]
 have:=(pLoc_lane h j hj).2
 omega
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma units_mono {a b:Nat} (h:a≤b):units 81 a≤units 81 b:=by
 unfold units
 apply Nat.div_le_div_right
 rw [low_eq,low_eq]
 exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)) _
def activeOK (p:Params):=
 decide (p.count≤700) &&
 decide (geBits 700 (cIdx p) (fill 700 131072)=units 81 700 - units 81 p.count)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma active_lane {p:Params} (ok:thresholdsOK p=true) (a:activeOK p=true)
  (i:Nat) (hi:i<700):
  ln7 81 (cIdx p) i<131072↔i<p.count:=by
 obtain ⟨hb,e⟩:=Bool.and_eq_true_iff.mp a
 have hc:p.count≤700:=of_decide_eq_true hb
 have ub (j:Nat) (hj:j<700):ln7 81 (cIdx p) j<2^80:=by
  rw [cIdx,idx_lane (fitsC ok) j hj]
  have:=fitsC ok j hj
  omega
 have sm (j:Nat) (hj:j<700):ln7 81 (fill 700 131072) j<2^80:=by
  rw [fln (by decide) j hj];decide
 have u (j m:Nat):ln7 81 (units 81 m) j=if j< m then 1 else 0:=by
  have h:=units_lane (w:=81) (c:=1) (by decide) (by decide) m j
  simpa using h
 have diff:=units_mono hc
 have l (j:Nat) (hj:j≤ i):ln7 81 (units 81 p.count) j≤ln7 81 (units 81 700) j:=by
  rw [u,u,if_pos (show j<700 by omega)]
  split<;>omega
 have eq:=geBits_lane ub sm i hi
 rw [of_decide_eq_true e,fln (by decide) i hi,
   sub_lane_aux _ _ _ diff l,u,u,if_pos hi] at eq
 split at eq<;> split at eq<;>omega
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma smallP (s j:Nat) (_:j≤131072):ln7 81 (packedP s) j<2^27:=by
 rw [packedP,lane_and,fln (by decide) j (by omega),low_eq,Nat.and_two_pow_sub_one_eq_mod]
 exact Nat.mod_lt _ (by decide)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma smallC (s j:Nat) (hj:j≤131072):ln7 81 (packedC s) j<2^27:=by
 rw [packedC]
 by_cases h:j<65536
 ·rw [jn1 _ _ _ _ h,packedLo,lane_and,fln (by decide) _ (by omega),low_eq,
   Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)
 ·rw [jn2 _ _ _ _ (by omega),lane_shr,Nat.add_sub_of_le (show 65536≤j by omega),
   packedHi,lane_and,fln (by decide) _ (by omega),low_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)
def endpointsOK (n a b:Nat):=
 checkBound n 110000000 a && checkBound n 110000000 b
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma interpolated {x:Int} {loc n a b:Nat} (i:Nat) (hi:i<n) (count:n≤700)
  (f:Nat→Int) (ok:endpointsOK n a b=true) (bound:Fits loc)
  (locate:(ln7 81 loc i:Int)=(x+800000000)*8192)
  (lt:ln7 81 loc i<131072*100000000)
  (pair:(ln7 81 a i:Int)=f (ln7 81 loc i/100000000)∧
   (ln7 81 b i:Int)=f (ln7 81 loc i/100000000+1)):
  (ln7 81 (interp n a b (fract loc)) i:Int)=D7Q.interp f x:=by
 obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp ok
 have rem (j:Nat) (hj:j<n):ln7 81 (fract loc) j≤100000000:=by
  rw [fract_lane bound j (by omega)]
  omega
 rw [interp_lane (cb_le (by decide) ha) (cb_le (by decide) hb) rem i hi,
  fract_lane bound i (by omega),pair.1,pair.2,D7Q.interp,if_neg (by omega)]
 by_cases lo:x≤-800000000
 ·rw [if_pos lo,show ln7 81 loc i=0 by omega]
  simp
 rw [if_neg lo]
 dsimp only
 rw [show 8192*(x+800000000).toNat=ln7 81 loc i by omega]
 rfl
end PB
end SP7
end
section
namespace SP7.VX
def scaled (n:Nat):=fill 700 n
def allGe (a b:Nat):=decide (geBits 700 a b=units 81 700)
def clip (a b:Nat):=subtract 81 700 a (blend (geBits 700 a b) b a)
def coordOK (x:Nat):=checkBound 700 10000000000 x
def shift (m:Nat):=if m=1 then 0 else if m=4 then 2 else 3
def pointOK (m u t:Nat):=
 decide (m=1∨m=4∨m=8) && coordOK u && coordOK t && allGe t u
def point (m u t l:Nat):=
 if l=0 then u else if l=m then t else
  u+tags 81 (shift m) 700 (subtract 81 700 t u*l)
def offset (d:Nat):=scaled (800000000*d)
def sumUA (d u a:Nat):=u*(d-1)+a
def positive (d u a:Nat):=geBits 700 (sumUA d u a) (offset d)
def numerator (d c u a:Nat):=
 let g:=absDiff 700 (offset d) (sumUA d u a)
 blend (positive d u a) (g*c) (g*(c+1))
def argOK (d c u a:Nat):=
 decide (3≤d∧d≤7∧c≤60000000) && coordOK u && coordOK a &&
 checkBound 700 2000000000000000000 (numerator d c u a) &&
 checkBound 700 799999999 (blend (positive d u a) 0 (PB.quotient (numerator d c u a)))
def arg (d c u a:Nat):=
 signedAdd 700 (scaled 799999999) (positive d u a) (PB.quotient (numerator d c u a))
def sampleOK (x:Nat):=checkBound 700 101000000 x
def pieceOK (q fa fb:Nat):=sampleOK q && sampleOK fa && sampleOK fb
def piece (q fa fb:Nat):=
 divG 700 (wordMul 81 700 27 (clip q (scaled 6)) (clip fb (fa+scaled 4)))
def piecesOK (qs fs:Nat→Nat):Nat→Bool
 | 0=>true
 | n+1=>piecesOK qs fs n && pieceOK (qs n) (fs n) (fs (n+1))
def corrOK (m:Nat) (qs fs:Nat→Nat):=decide (m≤8) && piecesOK qs fs m
def corr:Nat→(Nat→Nat)→(Nat→Nat)→Nat
 | 0,_,_=>0
 | n+1,qs,fs=>corr n qs fs+piece (qs n) (fs n) (fs (n+1))
def termsOK (p f b x:Nat):=
 checkBound 700 100000000 p && sampleOK f && sampleOK b && checkBound 700 1000000000 x
def cost (f b x:Nat):=clip (scaled 100000008) (f+b+x)
def terms (p f b x:Nat):=raised 700 p (cost f b x)
def value (z i:Nat):Int:=ln7 81 z i
def coord (z i:Nat):=value z i - 800000000
set_option maxHeartbeats 900000 in
lemma scaled_eq {c:ℕ} (hc:c<2^81) (i:ℕ) (hi:i<700):
  ln7 81 (scaled c) i=c:=fln hc i hi
set_option maxHeartbeats 900000 in
lemma coord_cap {x:ℕ} (ok:coordOK x=true) (i:ℕ) (hi:i<700):
  ln7 81 x i≤10000000000:=cb_le (by decide) ok i hi
set_option maxHeartbeats 900000 in
lemma sample_cap {x:ℕ} (ok:sampleOK x=true) (i:ℕ) (hi:i<700):
  ln7 81 x i≤101000000:=cb_le (by decide) ok i hi
def short (x:ℕ):=∀i,i<700→ln7 81 x i<2^80
set_option maxHeartbeats 900000 in
lemma coord_short {x:ℕ} (ok:coordOK x=true):short x:=
 fun i hi=>lt_of_le_of_lt (coord_cap ok i hi) (by decide)
set_option maxHeartbeats 900000 in
lemma sample_short {x:ℕ} (ok:sampleOK x=true):short x:=
 fun i hi=>lt_of_le_of_lt (sample_cap ok i hi) (by decide)
set_option maxHeartbeats 900000 in
lemma scaled_short {c:ℕ} (hc:c<2^80):short (scaled c):=by
 intro i hi
 rw [scaled_eq (by omega) i hi]
 exact hc
set_option maxHeartbeats 900000 in
lemma clip_lane {a b:ℕ} (ha:short a) (hb:short b) (i:ℕ) (hi:i<700):
  ln7 81 (clip a b) i=ln7 81 a i - ln7 81 b i:=by
 have h (j:ℕ) (hj:j<700):
   ln7 81 (blend (geBits 700 a b) b a) j=min (ln7 81 a j) (ln7 81 b j):=by
  rw [blend_lane (geBits_small ha hb) b a j hj,geBits_lane ha hb j hj]
  split<;> simp<;>omega
 have le (j:ℕ) (hj:j<700):
   ln7 81 (blend (geBits 700 a b) b a) j≤ln7 81 a j:=by
  rw [h j hj]
  exact min_le_left _ _
 rw [clip,sub_lane le hi,h i hi]
 omega
set_option maxHeartbeats 900000 in
lemma allGe_le {a b:ℕ} (ha:short a) (hb:short b) (ok:allGe a b=true)
  (i:ℕ) (hi:i<700):ln7 81 b i≤ln7 81 a i:=by
 have bits:=geBits_lane ha hb i hi
 have unit:=units_lane (w:=81) (c:=1) (by decide) (by decide) 700 i
 rw [Nat.mul_one,if_pos hi] at unit
 rw [of_decide_eq_true ok,unit] at bits
 split at bits<;>omega
set_option maxHeartbeats 900000 in
lemma point_eq {m u t:ℕ} (ok:pointOK m u t=true) (l:ℕ) (hl:l≤ m)
  (i:ℕ) (hi:i<700):
  coord (point m u t l) i=D7Q.point m (coord u i) (coord t i) l:=by
 simp only [pointOK,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨⟨⟨hm,hu⟩,ht⟩,he⟩:=ok
 have le:=allGe_le (coord_short ht) (coord_short hu) he
 have pos:coord u i≤coord t i:=by
  unfold coord value
  have:=le i hi
  omega
 have hsh:2^shift m=m:=by rcases hm with rfl|rfl|rfl<;>decide
 by_cases h0:l=0
 ·rw [h0,point,if_pos rfl,D7Q.point_start]
 by_cases h1:l=m
 ·rw [point,if_neg h0,if_pos h1,h1,D7Q.point_stop (by omega) pos]
 have mul (j:ℕ) (hj:j<700):
   ln7 81 (subtract 81 700 t u*l) j=(ln7 81 t j - ln7 81 u j)*l:=by
  rw [mul_lane,sub_lane le hj]
  intro k hk
  rw [sub_lane le (by omega)]
  have hmul:=Nat.mul_le_mul
   (le_trans (Nat.sub_le (ln7 81 t k) (ln7 81 u k)) (coord_cap ht k (by omega)))
   (show l≤8 by omega)
  omega
 have a (j:ℕ) (hj:j<700):
   ln7 81 (tags 81 (shift m) 700 (subtract 81 700 t u*l)) j=
   (ln7 81 t j - ln7 81 u j)*l/m:=by
  rw [tags_lane (by decide) _ _ _ _ hj,mul j hj,Nat.shiftRight_eq_div_pow,hsh]
 have add (j:ℕ) (hj:j≤ i):
   ln7 81 u j+ln7 81 (tags 81 (shift m) 700 (subtract 81 700 t u*l)) j<2^81:=by
  rw [a j (by omega)]
  have hmul:=Nat.mul_le_mul
   (le_trans (Nat.sub_le (ln7 81 t j) (ln7 81 u j)) (coord_cap ht j (by omega)))
   (show l≤8 by omega)
  have hd:=Nat.div_le_self ((ln7 81 t j - ln7 81 u j)*l) m
  have:=coord_cap hu j (by omega)
  omega
 rw [point,if_neg h0,if_neg h1,D7Q.point_eq pos]
 unfold coord value
 rw [add_lane _ _ _ add,a i hi,Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,
  Int.natCast_sub (le i hi),mul_comm _ (l:ℤ),sub_sub_sub_cancel_right]
 omega
set_option maxHeartbeats 900000 in
lemma piece_lane {q fa fb:ℕ} (ok:pieceOK q fa fb=true)
  (i:ℕ) (hi:i<700):
  ln7 81 (piece q fa fb) i=
   (ln7 81 q i - 6)*(ln7 81 fb i - (ln7 81 fa i+4))/100000000∧
   ln7 81 (piece q fa fb) i≤110000000:=by
 simp only [pieceOK,Bool.and_eq_true] at ok
 obtain ⟨⟨hq,ha⟩,hb⟩:=ok
 have la (j:ℕ) (hj:j<700):
   ln7 81 (fa+scaled 4) j=ln7 81 fa j+4:=by
  rw [add_lane,scaled_eq (by decide) j hj]
  intro k hk
  rw [scaled_eq (by decide) k (by omega)]
  have:=sample_cap ha k (by omega)
  omega
 have sha:short (fa+scaled 4):=by
  intro j hj
  rw [la j hj]
  have:=sample_cap ha j hj
  omega
 have q6 (j:ℕ) (hj:j<700):
   ln7 81 (clip q (scaled 6)) j=ln7 81 q j - 6:=by
  rw [clip_lane (sample_short hq) (scaled_short (by decide)) j hj,
   scaled_eq (by decide) j hj]
 have diff (j:ℕ) (hj:j<700):
   ln7 81 (clip fb (fa+scaled 4)) j=ln7 81 fb j - (ln7 81 fa j+4):=by
  rw [clip_lane (sample_short hb) sha j hj,la j hj]
 have prod (j:ℕ) (hj:j<700):
   ln7 81 (clip q (scaled 6)) j*ln7 81 (clip fb (fa+scaled 4)) j≤10201000000000000:=by
  rw [q6 j hj,diff j hj]
  exact Nat.mul_le_mul (le_trans (Nat.sub_le _ _) (sample_cap hq j hj))
   (le_trans (Nat.sub_le _ _) (sample_cap hb j hj))
 have small (j:ℕ) (hj:j<700):
   ln7 81 (clip fb (fa+scaled 4)) j<2^27:=by
  rw [diff j hj]
  have:=sample_cap hb j hj
  omega
 have mul:=wordMul_lane (by decide:0<81) 27 _ _ small
  (fun j hj=>lt_of_le_of_lt (prod j hj) (by decide))
 have cap (j:ℕ) (hj:j<700):
   ln7 81 (wordMul 81 700 27 (clip q (scaled 6)) (clip fb (fa+scaled 4))) j≤
    12000000000000000:=by
  rw [mul j hj]
  exact le_trans (prod j hj) (by decide)
 rw [piece,divG_lane cap i hi,mul i hi]
 have:=prod i hi
 exact ⟨by rw [q6 i hi,diff i hi],by omega⟩
set_option maxHeartbeats 900000 in
lemma piece_eq {q fa fb:ℕ} (ok:pieceOK q fa fb=true)
  (i:ℕ) (hi:i<700):
  value (piece q fa fb) i=
   D7Q.product (max 0 (value q i - 6)) (max 0 (value fb i - value fa i - 4)):=by
 unfold value D7Q.product D7Q.G
 have eq:((ln7 81 q i - 6:ℕ):ℤ)=max 0 ((ln7 81 q i:ℤ) - 6):=by omega
 have e':((ln7 81 fb i - (ln7 81 fa i+4):ℕ):ℤ)=
   max 0 ((ln7 81 fb i:ℤ) - ln7 81 fa i - 4):=by omega
 rw [(piece_lane ok i hi).1,Int.natCast_ediv,Int.natCast_mul,eq,e',
  Int.tdiv_eq_ediv_of_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))]
 rfl
set_option maxHeartbeats 900000 in
lemma corr_cap {m:ℕ} {qs fs:ℕ→ℕ} (ok:corrOK m qs fs=true)
  (i:ℕ) (hi:i<700):ln7 81 (corr m qs fs) i≤110000000*m:=by
 induction m generalizing i with
 | zero=> simp [corr,lane_mod]
 | succ n ih=>
  simp only [corrOK,piecesOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have prev:corrOK n qs fs=true:=Bool.and_eq_true_iff.mpr
   ⟨decide_eq_true (by omega),ok.2.1⟩
  have ub:110000000*n≤880000000:=by omega
  rw [corr,add_lane]
  ·have:=ih prev i hi
   have:=(piece_lane ok.2.2 i hi).2
   omega
  ·intro j hj
   have:=ih prev j (by omega)
   have:=(piece_lane ok.2.2 j (by omega)).2
   omega
set_option maxHeartbeats 900000 in
lemma corr_eq {m:ℕ} {qs fs:ℕ→ℕ} (ok:corrOK m qs fs=true)
  (i:ℕ) (hi:i<700) {F Q:ℤ→ℤ} {d c u t:ℤ}
  (hq:∀l,l< m→value (qs l) i=Q (D7Q.argument d c u
    (D7Q.point m u t l)))
  (hf:∀l,l≤ m→value (fs l) i=F (D7Q.point m u t l)):
  value (corr m qs fs) i=D7Q.corr m F Q d c u t:=by
 suffices aux:∀n,n≤ m→corrOK n qs fs=true→
   value (corr n qs fs) i=∑ l∈Finset.range n,D7Q.piece F Q d c u
    (D7Q.point m u t l) (D7Q.point m u t (l+1)) from
  aux m le_rfl ok
 intro n hn good
 induction n with
 | zero=> simp [corr,value,lane_mod]
 | succ n ih=>
  simp only [corrOK,piecesOK,Bool.and_eq_true,decide_eq_true_eq] at good
  have prev:corrOK n qs fs=true:=Bool.and_eq_true_iff.mpr
   ⟨decide_eq_true (by omega),good.2.1⟩
  have add (j:ℕ) (hj:j≤ i):
    ln7 81 (corr n qs fs) j+ln7 81 (piece (qs n) (fs n) (fs (n+1))) j<2^81:=by
   have:=corr_cap prev j (by omega)
   have:=(piece_lane good.2.2 j (by omega)).2
   omega
  rw [Finset.sum_range_succ,←ih (by omega) prev,corr,value,add_lane _ _ _ add,
   Int.natCast_add]
  change value _ _+value _ _=_
  rw [piece_eq good.2.2 i hi,hq _ hn,hf _ hn,hf _ (by omega)]
  rfl
set_option maxHeartbeats 900000 in
lemma cost_lane {p f b x:ℕ} (ok:termsOK p f b x=true) (i:ℕ) (hi:i<700):
  value (cost f b x) i=
   max 0 (D7Q.G - value f i+2 - value b i+6 - value x i)∧
  ln7 81 (cost f b x) i≤110000000:=by
 simp only [termsOK,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨_,hf⟩,hb⟩,hx⟩:=ok
 have sum (j:ℕ) (hj:j<700):
   ln7 81 (f+b) j=ln7 81 f j+ln7 81 b j:=by
  rw [add_lane]
  intro k hk
  have:=sample_cap hf k (by omega)
  have:=sample_cap hb k (by omega)
  omega
 have add (j:ℕ) (hj:j<700):
   ln7 81 (f+b) j+ln7 81 x j<2^80:=by
  rw [sum j hj]
  have:=sample_cap hf j hj
  have:=sample_cap hb j hj
  have:=cb_le (by decide) hx j hj
  omega
 have last (j:ℕ) (hj:j<700):
   ln7 81 (f+b+x) j=ln7 81 (f+b) j+ln7 81 x j:=by
  rw [add_lane]
  intro k hk
  exact lt_trans (add k (by omega)) (by decide)
 have sh:short (f+b+x):=by
  intro j hj
  rw [last j hj]
  exact add j hj
 unfold value D7Q.G
 rw [cost,clip_lane (scaled_short (by decide)) sh i hi,scaled_eq (by decide) i hi,
  last i hi,sum i hi]
 omega
set_option maxHeartbeats 900000 in
lemma terms_eq {p f b x:ℕ} (ok:termsOK p f b x=true) (i:ℕ) (hi:i<700):
  value (terms p f b x) i=
   D7Q.raised (value p i)
    (max 0 (D7Q.G - value f i+2 - value b i+6 - value x i)):=by
 have hp:checkBound 700 100000000 p=true:=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
 rw [←(cost_lane ok i hi).1,terms,value,
  raised_lane (cb_le (by decide) hp) (fun j hj=>(cost_lane ok j hj).2) i hi]
 rfl
set_option maxHeartbeats 1500000 in
lemma sumUA_lane {d u a:ℕ} (hd:d≤7) (hu:coordOK u=true) (ha:coordOK a=true)
  (i:ℕ) (hi:i<700):
  ln7 81 (sumUA d u a) i=ln7 81 u i*(d-1)+ln7 81 a i∧
  ln7 81 (sumUA d u a) i≤70000000000:=by
 have h (j:ℕ) (hj:j<700):
   ln7 81 u j*(d-1)≤60000000000:=
  Nat.mul_le_mul (coord_cap hu j hj) (show d-1≤6 by omega)
 have mul (j:ℕ) (hj:j<700):
   ln7 81 (u*(d-1)) j=ln7 81 u j*(d-1):=by
  rw [mul_lane]
  intro k hk
  exact lt_of_le_of_lt (h k (by omega)) (by decide)
 rw [sumUA,add_lane,mul i hi]
 ·have:=h i hi
  have:=coord_cap ha i hi
  omega
 ·intro j hj
  rw [mul j (by omega)]
  have:=h j (by omega)
  have:=coord_cap ha j (by omega)
  omega
set_option maxHeartbeats 1500000 in
lemma offset_lane {d:ℕ} (hd:d≤7) (i:ℕ) (hi:i<700):
  ln7 81 (offset d) i=800000000*d:=scaled_eq (by omega) i hi
set_option maxHeartbeats 1500000 in
lemma offset_short {d:ℕ} (hd:d≤7):short (offset d):=
 scaled_short (by omega)
set_option maxHeartbeats 1500000 in
lemma sumUA_short {d u a:ℕ} (hd:d≤7) (hu:coordOK u=true) (ha:coordOK a=true):
  short (sumUA d u a):=
 fun j hj=>lt_of_le_of_lt (sumUA_lane hd hu ha j hj).2 (by decide)
set_option maxHeartbeats 1500000 in
lemma amount_eq {d u a:ℕ} (lo:3≤d) (hi:d≤7) (hu:coordOK u=true)
  (ha:coordOK a=true) (i:ℕ) (h:i<700):
  (ln7 81 (sumUA d u a) i:ℤ) - ln7 81 (offset d) i=((d:ℤ)-1)*coord u i+coord a i:=by
 unfold coord value
 rw [(sumUA_lane hi hu ha i h).1,offset_lane hi i h,
  Int.natCast_add,Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_mul]
 push_cast
 ring
set_option maxHeartbeats 1500000 in
lemma positive_small {d u a:ℕ} (hi:d≤7) (hu:coordOK u=true) (ha:coordOK a=true):
  ∀i,i<700→ln7 81 (positive d u a) i≤1:=
 geBits_small (sumUA_short hi hu ha) (offset_short hi)
set_option maxHeartbeats 1500000 in
lemma num_eq {d c u a:ℕ} (lo:3≤d) (hi:d≤7) (hc:c≤60000000)
  (hu:coordOK u=true) (ha:coordOK a=true) (i:ℕ) (h:i<700):
  let v:=((d:ℤ)-1)*coord u i+coord a i
  (if ln7 81 (positive d u a) i=1 then (ln7 81 (numerator d c u a) i:ℤ)
   else -(ln7 81 (numerator d c u a) i:ℤ))=
  v*(c - (if v<0 then -1 else 0)):=by
 let g:=absDiff 700 (offset d) (sumUA d u a)
 have gap_eq (j:ℕ) (hj:j<700):
   ln7 81 g j=gap (ln7 81 (offset d) j) (ln7 81 (sumUA d u a) j):=
  absDiff_lane (offset_short hi) (sumUA_short hi hu ha) j hj
 have cap (j:ℕ) (hj:j<700):ln7 81 g j≤70000000000:=by
  rw [gap_eq j hj,offset_lane hi j hj,gap]
  have:=(sumUA_lane hi hu ha j hj).2
  split<;>omega
 have mul (k:ℕ) (hk:k≤60000001):
   ln7 81 (g*k) i=ln7 81 g i*k:=by
  rw [mul_lane]
  intro j hj
  exact lt_of_le_of_lt (Nat.mul_le_mul (cap j (by omega)) hk) (by decide)
 have z:ln7 81 (numerator d c u a) i=
   if ln7 81 (positive d u a) i=1 then ln7 81 g i*c else ln7 81 g i*(c+1):=by
  change ln7 81 (blend (positive d u a) (g*c) (g*(c+1))) i=_
  rw [blend_lane (positive_small hi hu ha) _ _ _ h,mul c (by omega),mul (c+1) (by omega)]
 have p:ln7 81 (positive d u a) i=
   if ln7 81 (offset d) i≤ln7 81 (sumUA d u a) i then 1 else 0:=
  geBits_lane (sumUA_short hi hu ha) (offset_short hi) i h
 dsimp only
 rw [z,p,gap_eq i h,gap,←amount_eq lo hi hu ha i h]
 split
 ·next pos=>
  simp only [if_true,Int.natCast_mul,Int.natCast_sub pos,if_neg
   (show ¬ (ln7 81 (sumUA d u a) i:ℤ) - ln7 81 (offset d) i<0 by omega),sub_zero]
 ·next neg=>
  simp only [show (0:ℕ)≠1 by decide,if_false,Int.natCast_mul,Int.natCast_add,
   Int.natCast_sub (le_of_not_ge neg),if_pos
   (show (ln7 81 (sumUA d u a) i:ℤ) - ln7 81 (offset d) i<0 by omega)]
  push_cast
  ring
set_option maxHeartbeats 1500000 in
lemma arg_eq {d c u a:ℕ} (ok:argOK d c u a=true) (i:ℕ) (hi:i<700):
  coord (arg d c u a) i=D7Q.argument d c (coord u i) (coord a i):=by
 simp only [argOK,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨⟨⟨⟨⟨dl,dh,hc⟩,hu⟩,ha⟩,hn⟩,hb⟩:=ok
 have hs:=positive_small dh hu ha
 let r:=numerator d c u a
 have cap:∀j,j<700→ln7 81 r j≤2000000000000000000:=
  cb_le (by decide) hn
 have hp (j:ℕ) (hj:j<700):
   ln7 81 (scaled 799999999) j+ln7 81 (PB.quotient r) j<2^81:=by
  rw [scaled_eq (by decide) j hj,PB.quotient_lane r cap j hj]
  have:=cap j hj
  omega
 have hm (j:ℕ) (hj:j<700) (off:ln7 81 (positive d u a) j≠1):
   ln7 81 (PB.quotient r) j≤ln7 81 (scaled 799999999) j:=by
  have h:=cb_le (by decide) hb j hj
  rw [blend_lane hs _ _ j hj,if_neg off] at h
  rw [scaled_eq (by decide) j hj]
  exact h
 have z:=signedAdd_lane hs hp hm i hi
 rw [scaled_eq (by decide) i hi,PB.quotient_lane r cap i hi,Int.natCast_ediv] at z
 rw [coord,value,arg]
 unfold D7Q.argument D7Q.lower D7Q.G
 dsimp only
 rw [z,←num_eq dl dh hc hu ha i hi]
 unfold r
 simp only [Nat.cast_ofNat]
 split
 ·rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega
 ·rw [Int.neg_tdiv,Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega
end SP7.VX
end
section
namespace D7Q.Common
def line:Nat→Nat→Int×Int
 | 3,2=>(591359135,582842712)
 | 3,3=>(300000000,282842712)
 | 3,4=>(238987659,217060133)
 | 3,5=>(211820492,186729540)
 | 3,6=>(196211650,168816503)
 | 3,7=>(185973486,156799674)
 | 4,2=>(386370330,373205080)
 | 4,3=>(238987659,217060133)
 | 4,4=>(200000000,173205080)
 | 4,5=>(181491539,151456854)
 | 4,6=>(170518896,138118405)
 | 4,7=>(163184982,128954791)
 | 5,2=>(316227766,300000000)
 | 5,3=>(211820492,186729540)
 | 5,4=>(181491539,151456854)
 | 5,5=>(166666666,133333333)
 | 5,6=>(157748015,122001788)
 | 5,7=>(151734057,114119342)
 | 6,2=>(280251707,261803398)
 | 6,3=>(196211650,168816503)
 | 6,4=>(170518896,138118405)
 | 6,5=>(157748015,122001788)
 | 6,6=>(150000000,111803398)
 | 6,7=>(144749032,104653152)
 | 7,2=>(258136175,237979589)
 | 7,3=>(185973486,156799674)
 | 7,4=>(163184982,128954791)
 | 7,5=>(151734057,114119342)
 | 7,6=>(144749032,104653152)
 | 7,7=>(140000000,97979589)
 | _,_=>(0,0)
def threshold (d j:Nat) (x z:Int):Int:=
 let l:=line d j
 ((l.1-2*ipSign x)*x - (l.2+2*ipSign z)*z).tdiv 100000000 - 1
def last (d:Nat) (x z:Int):=min (threshold d 7 x z) 5000000000
def six (d:Nat) (x z:Int):=
 min (threshold d 2 x z) (min (threshold d 3 x z)
  (min (threshold d 4 x z) (min (threshold d 5 x z)
  (min (threshold d 6 x z) (last d x z)))))
def minimum (d:Nat) (x z:Int):=
 if z≤x∧10*z≤7*x then last d x z else six d x z
end D7Q.Common
end
section
namespace SP7.VT
open SP7.Fast
open D7Q.Common (line six last threshold)
open VX (coord value)
def par (d j:Nat) (v x:Int):PB.Params:=
 ⟨(line d j).1,(line d j).2,x,v,0⟩
def level (p:PB.Params):Nat:=
 subtract 81 700 (PB.quotient (PB.adjusted p)) (fill 700 9200000001)
def Safe (x:Nat):=∀j,j<700→ln7 81 x j<2^80
set_option maxHeartbeats 2000000 in
lemma level_spec {p:PB.Params} (ok:PB.thresholdsOK p=true):
  Safe (level p)∧∀i,i<700→coord (level p) i=PB.t p i:=by
 obtain ⟨l,g⟩:=Bool.and_eq_true_iff.mp ok
 have big:Safe (PB.quotient (PB.adjusted p)):=by
  intro j hj
  have:=(PB.threshold_lane l j hj).2
  omega
 have sm:Safe (fill 700 9200000001):=by
  intro j hj
  rw [fln (by decide) j hj];decide
 have lb (j:Nat) (hj:j<700):ln7 81 (fill 700 9200000001) j≤
   ln7 81 (PB.quotient (PB.adjusted p)) j:=by
  have e:=geBits_lane big sm j hj
  have u:=units_lane (w:=81) (c:=1) (by decide) (by decide) 700 j
  rw [Nat.mul_one,if_pos hj] at u
  rw [of_decide_eq_true g,u] at e
  split at e<;>omega
 constructor
 ·intro i hi
  rw [level,sub_lane lb hi]
  have:=big i hi
  omega
 ·intro i hi
  rw [coord,value,level,sub_lane lb hi,fln (by decide) i hi]
  have b:=lb i hi
  rw [fln (by decide) i hi] at b
  have:=(PB.threshold_lane l i hi).1
  omega
def smaller (a b:Nat):=blend (geBits 700 a b) b a
set_option maxHeartbeats 2000000 in
lemma smaller_lane {a b:Nat} (sa:Safe a) (sb:Safe b) (i:Nat) (hi:i<700):
  ln7 81 (smaller a b) i=min (ln7 81 a i) (ln7 81 b i):=by
 rw [smaller,blend_lane (geBits_small sa sb) _ _ i hi,geBits_lane sa sb i hi]
 split<;> simp<;>omega
def Fits (a:Nat) (f:Nat→Int):=
 Safe a∧∀i,i<700→coord a i=f i
set_option maxHeartbeats 2000000 in
lemma smaller_fits {a b:Nat} {f g:Nat→Int} (ha:Fits a f) (hb:Fits b g):
  Fits (smaller a b) (fun i=> min (f i) (g i)):=by
 constructor
 ·intro i hi
  rw [smaller_lane ha.1 hb.1 i hi]
  have:=ha.1 i hi
  omega
 ·intro i hi
  dsimp only
  rw [←ha.2 i hi,←hb.2 i hi]
  unfold coord value
  rw [smaller_lane ha.1 hb.1 i hi]
  omega
def cap:=fill 700 5800000000
set_option maxHeartbeats 2000000 in
lemma cap_ok:Fits cap (fun _=>5000000000):=by
 constructor
 ·intro i hi
  rw [cap,fln (by decide) i hi];decide
 ·intro i hi
  dsimp only
  rw [coord,value,cap,fln (by decide) i hi];decide
def z (v:Int) (i:Nat):=v - (2*(Int.ofNat i)+1)*500000
set_option maxHeartbeats 2000000 in
lemma cut_fits {d j:Nat} {v x:Int} (ok:PB.thresholdsOK (par d j v x)=true):
  Fits (level (par d j v x)) (fun i=>threshold d j x (z v i)):=level_spec ok
def lower (d:Nat) (v x:Int):=
 let t:=fun j=>level (par d j v x)
 smaller (t 2) (smaller (t 3) (smaller (t 4)
  (smaller (t 5) (smaller (t 6) (smaller (t 7) cap)))))
def lowerOK (d:Nat) (v x:Int):=
 let t:=fun j=>PB.thresholdsOK (par d j v x)
 t 2 && t 3 && t 4 && t 5 && t 6 && t 7
set_option maxHeartbeats 2000000 in
lemma lower_spec {d:Nat} {v x:Int} (ok:lowerOK d v x=true):
  Fits (lower d v x) (fun i=> six d x (z v i)):=by
 simp only [lowerOK,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩:=ok
 exact smaller_fits (cut_fits a) (smaller_fits (cut_fits b) (smaller_fits (cut_fits c)
  (smaller_fits (cut_fits e) (smaller_fits (cut_fits f) (smaller_fits (cut_fits g) cap_ok)))))
end SP7.VT
end
section
namespace SP7
namespace VG
open D7Q (getP getC slot mark encoded)
open SP7.D33 (join jn1 jn2 full blocks_lane)
def reflectDelta:=fill 65536 131071 - start 81 65536*2
def reflectCert:=subtract 81 65536 (fill 65536 131072) (start 81 65536) &&& low (81*65536)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma start_lane (i:Nat) (hi:i<65536):
  ln7 81 (start 81 65536) i=i:=by
 have h:=(affine_lane (w:=81) (n:=65536) (a:=0) (b:=1)
  (by decide) (by decide)).2 i hi
 simpa only [affine,Nat.mul_zero,Nat.zero_add,Nat.mul_one] using h
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma reversed_label (i:Nat) (hi:i<65536):
  ln7 81 reflectCert i=131071-i+1:=by
 rw [reflectCert,lanes_prefix _ _ _ _ hi,sub_lane _ hi,start_lane i hi,
  fln (by decide) i hi]
 ·omega
 ·intro j hj
  rw [start_lane j hj,fln (by decide) j hj];omega
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma reflect_check:
  (gather 81 (units 81 131072) (labels 81 131072) 17 reflectDelta &&&
   low (81*65536))=reflectCert:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma shl_lane {i n:Nat} (h:n≤ i) (x:Nat):
  ln7 81 (x<<<(81*n)) i=ln7 81 x (i-n):=by
 apply Nat.eq_of_testBit_eq
 intro j
 rw [D33.lane_bits,D33.lane_bits,Nat.testBit_shiftLeft]
 simp [show 81*i+j≥81*n by omega,show 81*i+j-81*n=81*(i-n)+j by omega]
def rev (s:Nat):=gather 81 (units 81 131072) (s<<<(81*65536)) 17 reflectDelta
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma rev_lane (s i:Nat) (hi:i<65536):
  ln7 81 (rev s) i=ln7 81 s (65535-i):=by
 have r:=(gather_universal (by decide) (by decide) reflect_check i hi _
  (reversed_label i hi)).2
 rw [rev,r,shl_lane (by omega),show 131071-i-65536=65535-i by omega]
def edge:=encoded (mark 32)
def symmetric (s:Nat):=join 65536
 (rev (join 65535 (s>>>81) edge)) (join 65536 s edge)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma symmetric_lane (b:Nat→Nat) (j:Nat) (hj:j≤131072):
  ln7 81 (symmetric (full b)) j=
   let x:=if j<65536 then 65536-j else j-65536
   if x=65536 then encoded (mark 32) else slot b x:=by
 have e:ln7 81 edge 0=encoded (mark 32):=by
  rw [lane_zero,Nat.mod_eq_of_lt (by decide)]
  rfl
 rw [symmetric]
 by_cases l:j<65536
 ·rw [jn1 _ _ _ _ l,rev_lane _ _ l]
  by_cases z:j=0
  ·subst j
   rw [jn2 _ _ _ _ (by decide),show 65535-0-65535=0 by decide,e]
   rfl
  have u:=lane_shr 81 (full b) (65535-j) 1
  rw [Nat.mul_one,show 1+(65535-j)=65536-j by omega] at u
  rw [jn1 _ _ _ _ (by omega),u,full,blocks_lane _ _ _ (by omega)]
  simp [l,show 65536-j≠65536 by omega]
 ·rw [jn2 _ _ _ _ (by omega)]
  by_cases p:j=131072
  ·subst j
   rw [jn2 _ _ _ _ (by decide),show 131072-65536-65536=0 by decide,e];rfl
  rw [jn1 _ _ _ _ (by omega),full,blocks_lane _ _ _ (by omega)]
  simp [l,show j-65536≠65536 by omega]
def cdf (s:Nat):=join 65536
 (tags 81 27 131073 (symmetric s) &&& fill 131073 (low 27))
 ((tags 81 54 131073 (symmetric s) &&& fill 131073 (low 27))>>>(81*65536))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
lemma cdf_spec (b:Nat→Nat) (j:Nat) (hj:j≤131072):
  ln7 81 (cdf (full b)) j<2^27∧(ln7 81 (cdf (full b)) j:Int)=getC b j:=by
 rw [cdf]
 by_cases h:j<65536
 ·rw [jn1 _ _ _ _ h,lane_and,tags_lane (by decide) _ _ _ _ (by omega),
   symmetric_lane b j hj,fln (by decide) j (by omega),low_eq,
   Nat.and_two_pow_sub_one_eq_mod]
  simp only [getC,if_pos h]
  exact ⟨Nat.mod_lt _ (by decide),rfl⟩
 ·rw [jn2 _ _ _ _ (by omega),lane_shr,Nat.add_sub_of_le (show 65536≤j by omega),
   lane_and,tags_lane (by decide) _ _ _ _ (by omega),symmetric_lane b j hj,
   fln (by decide) j (by omega),low_eq,Nat.and_two_pow_sub_one_eq_mod]
  simp only [getC,if_neg h]
  exact ⟨Nat.mod_lt _ (by decide),rfl⟩
end VG
end SP7
end
section
namespace SP7.VG
open SP7.D33 (join jn1 jn2 full)
def neighbors (x:Nat):=x+(x>>>81)*2^27
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma units_mono {a b:Nat} (h:a≤b):units 81 a≤units 81 b:=by
 unfold units
 apply Nat.div_le_div_right
 rw [low_eq,low_eq]
 exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)) _
def activeOK (count target:Nat):=
 decide (count≤700) &&
 decide (geBits 700 target (fill 700 131072)=units 81 700 - units 81 count)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma active_lane {target count:Nat}
  (ub:∀j,j<700→ln7 81 target j<2^80)
  (a:activeOK count target=true) (i:Nat) (hi:i<700):
  ln7 81 target i<131072↔i<count:=by
 obtain ⟨hb,e⟩:=Bool.and_eq_true_iff.mp a
 have hc:count≤700:=of_decide_eq_true hb
 have sm (j:Nat) (hj:j<700):ln7 81 (fill 700 131072) j<2^80:=by
  rw [fln (by decide) j hj];decide
 have u (j m:Nat):ln7 81 (units 81 m) j=if j< m then 1 else 0:=by
  have h:=units_lane (w:=81) (c:=1) (by decide) (by decide) m j
  simpa using h
 have diff:=units_mono hc
 have l (j:Nat) (hj:j≤ i):ln7 81 (units 81 count) j≤ln7 81 (units 81 700) j:=by
  rw [u,u,if_pos (show j<700 by omega)]
  split<;>omega
 have eq:=geBits_lane ub sm i hi
 rw [of_decide_eq_true e,fln (by decide) i hi,
   sub_lane_aux _ _ _ diff l,u,u,if_pos hi] at eq
 split at eq<;> split at eq<;>omega
open SP7.D33 (join jn1 jn2 full)
def loc (x:Nat):=x*8192
def target (x:Nat):=PB.idx (loc x)
def count (x:Nat):=
 700 - sumWords 81 700 (geBits 700 (target x) (fill 700 131072))
end SP7.VG
end
section
namespace D7Q.Stp
def width:Nat:=512
def read (bits i k:Nat):Int:=
 Int.ofNat ((bits>>>(164*i+82*k)) % 2^82) - 1000000000000000000000000
def rounded (a:Int):Int:=
 1000000000000000000000000 - a/49152000000000000000000000000
def check (f g:Nat→Int) (lo bits:Nat) (a b:Int):
  Nat→Int→Int→Bool
 | 0,x,y=>x==a && y==b
 | m+1,x,y=>
   let u:=x+f (lo+m)
   let v:=y+g (lo+m)
   (read bits m 0==rounded u && read bits m 1==rounded v) &&
    check f g lo bits a b m u v
structure Data where
 first:Nat→Int
 second:Nat→Int
 code:Nat→Nat
def Data.test (d:Data) (f g:Nat→Int) (r:Nat):Bool:=
 check f g (width*r) (d.code r) (d.first r) (d.second r) width
  (d.first (r+1)) (d.second (r+1))
def Data.get (d:Data) (k n:Nat):Int:=
 if n<65536 then read (d.code (n/width)) (n % width) k
 else 1000000000000000000000000
end D7Q.Stp
end
section
namespace D7Q
def cell3Edge (q:Nat→Int) (i:Nat) (u:Int):Int:=
 let b:=u - 1000000000000000000000000
 let c:=u - 2000000000000000000000000
 let e:=u - 3000000000000000000000000
 ((-b)*c*e*q i+3*u*c*e*q (i+1) - 3*u*b*e*q (i+2)+u*b*c*q (i+3))/
  6000000000000000000000000000000000000000000000000000000000000000000000000
def cell3Inside (q:Nat→Int) (i b:Nat):Int:=
 let u:=Nat.add 1000000000000000000000000 b
 let c:=Nat.sub 1000000000000000000000000 b
 let e:=Nat.sub 2000000000000000000000000 b
 let pos:=Nat.mul (Nat.mul (Nat.mul 3 u) e) (Nat.add (Nat.mul c (q (Nat.add i 1)).toNat) (Nat.mul b (q (Nat.add i 2)).toNat))
 let neg:=Nat.mul (Nat.mul b c) (Nat.add (Nat.mul e (q i).toNat) (Nat.mul u (q (Nat.add i 3)).toNat))
 Int.subNatNat pos neg/6000000000000000000000000000000000000000000000000000000000000000000000000
lemma cell3InsideE (q:Nat→Int) (i b:Nat):cell3Inside q i b=(
 let u:=1000000000000000000000000+b
 let c:=1000000000000000000000000 - b
 let e:=2000000000000000000000000 - b
 let pos:=3*u*e*(c*(q (i+1)).toNat+b*(q (i+2)).toNat)
 let neg:=b*c*(e*(q i).toNat+u*(q (i+3)).toNat)
 Int.subNatNat pos neg/6000000000000000000000000000000000000000000000000000000000000000000000000):=rfl
def cell3Q (q:Nat→Int) (j:Nat):Int:=
 bif Nat.ble 75675 j then 1000000000000000000000000 else
 let v:=Nat.mul j 866025403784438646763723
 bif Nat.ble (Nat.succ j) 2 then cell3Edge q 0 v
 else bif Nat.beq j 75674 then cell3Edge q 65533 (Nat.sub v 65533000000000000000000000000)
 else cell3Inside q (Nat.sub (Nat.div v 1000000000000000000000000) 1) (Nat.mod v 1000000000000000000000000)
lemma cell3QE (q:Nat→Int) (j:Nat):cell3Q q j=(
 if 75675≤j then 1000000000000000000000000 else
 let v:=j*866025403784438646763723
 if j<2 then cell3Edge q 0 v
 else if j=75674 then cell3Edge q 65533 (v - 65533000000000000000000000000:Nat)
 else cell3Inside q (v/1000000000000000000000000 - 1) (v%1000000000000000000000000)):=by
 unfold cell3Q
 simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.succ_le_iff] <;> rfl
def cell3Prod (q p:Nat→Int) (k j:Nat):Int:=
 let t:=cell3Q q j
 p j*(if k=2 then 1000000000000000000000000 - t else t)
def valAt (f:Nat→Int):Nat→Int
 | 0=>f 0
 | i+1=>f (i+1)
lemma valAt_eq (f:Nat→Int):valAt f=f:=by funext i;cases i<;>rfl
def cell3 (q p:Nat→Int) (k n:Nat):Int:=
 if k=1 then 0 else
 if k=2∧37838≤n then 0 else
 3*(valAt (cell3Prod (valAt q) p k) (2*n)+4*valAt (cell3Prod (valAt q) p k) (2*n+1)+valAt (cell3Prod (valAt q) p k) (2*n+2))
namespace RawCache
def laneQ (p:MSt):=10^24 - (24575999999999969422734389023 - p.s)/24576
def laneE (p:MSt):=p.v/10^18
def laneO (p:MSt):=(p.v*p.r/10^42)/10^18
def original (f:MSt→Nat) (k:Nat):=
 slots moveMesh f 2048 (mark k)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def cacheQData:List Nat:=eval% (List.range 32).map (original laneQ)
def cacheQ (n:Nat):=if n<32 then cacheQData.getD n 0 else original laneQ n
set_option maxRecDepth 20000 in
set_option maxHeartbeats 300000000 in
lemma cacheQ_eq:cacheQ=original laneQ:=by
 have ok:∀j:Fin 32,cacheQData.getD j.val 0=original laneQ j.val:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 funext n
 unfold cacheQ
 split
 ·next h=>exact ok ⟨n,h⟩
 ·rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def cacheEData:List Nat:=eval% (List.range 32).map (original laneE)
def cacheE (n:Nat):=if n<32 then cacheEData.getD n 0 else original laneE n
set_option maxRecDepth 20000 in
set_option maxHeartbeats 300000000 in
lemma cacheE_eq:cacheE=original laneE:=by
 have ok:∀j:Fin 32,cacheEData.getD j.val 0=original laneE j.val:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 funext n
 unfold cacheE
 split
 ·next h=>exact ok ⟨n,h⟩
 ·rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def cacheOData:List Nat:=eval% (List.range 32).map (original laneO)
def cacheO (n:Nat):=if n<32 then cacheOData.getD n 0 else original laneO n
set_option maxRecDepth 20000 in
set_option maxHeartbeats 300000000 in
lemma cacheO_eq:cacheO=original laneO:=by
 have ok:∀j:Fin 32,cacheOData.getD j.val 0=original laneO j.val:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 funext n
 unfold cacheO
 split
 ·next h=>exact ok ⟨n,h⟩
 ·rfl
end RawCache
open RawCache
def smallQ2Nat (n:Nat):Nat:=
 if n<65536 then slot cacheQ n else 10^24
def smallPNat (n:Nat):Nat:=
 let i:=Nat.div n 2
 let f:=bif Nat.beq (Nat.mod n 2) 0 then laneE else laneO
 bif Nat.ble (Nat.succ i) 65536 then slot (bif Nat.beq (Nat.mod n 2) 0 then cacheE else cacheO) i
 else f (meshBatch (i-65536) (mark 32))
lemma smallPNatE (n:Nat):smallPNat n=(
 let i:=n/2
 let f:=if n%2=0 then laneE else laneO
 if i<65536 then slot (if n%2=0 then cacheE else cacheO) i
 else f (meshBatch (i-65536) (mark 32))):=by
 unfold smallPNat
 simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.succ_le_iff] <;> rfl
def smallQ2 (n:Nat):Int:=Int.ofNat (smallQ2Nat n)
def smallP (n:Nat):Int:=Int.ofNat (smallPNat n)
end D7Q
end
section
namespace D7Q.Stp
def proposeBlocks (f g:Nat→Int) (encode:Int→Int→Nat) (bits:Nat):
  List (Int×Int×Nat):=Id.run do
 let mut x:Int:=0
 let mut y:Int:=0
 let mut out:=[(x,y,0)]
 for r in [0:128] do
  let mut z:=0
  for l in [0:512] do
   let i:=65535 - (512*r+l)
   x:=x+f i
   y:=y+g i
   z:=(z<<<bits)+encode x y
  out:=(x,y,z)::out
 return out
def stripePair (x y:Int):=
 (rounded x+10^24).toNat+((rounded y+10^24).toNat<<<82)
def lookWord (f:Nat→Nat):Nat→Nat
 | 0=>f 0
 | j+1=>f (j+1)
lemma lookWord_eq (f:Nat→Nat):lookWord f=f:=by funext i;cases i<;>rfl
def readProposal (p:List (Int×Int×Nat)):Data:=
 ⟨fun i=>(p.getD i (0,0,0)).1,fun i=>(p.getD i (0,0,0)).2.1,
  lookWord (fun i=>(p.getD i (0,0,0)).2.2)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries3:=eval% proposeBlocks (cell3 smallQ2 smallP 2) (cell3 smallQ2 smallP 3) stripePair 164
def grid3:Stp.Data:=readProposal entries3
def run3 (i:Nat):=
 grid3.test (cell3 smallQ2 smallP 2) (cell3 smallQ2 smallP 3) i
end D7Q.Stp
end
section
namespace D7Q
def hRt (d:Nat):Nat:=
 if d=4 then 707106781186547524400844
 else if d=5 then 645497224367902814196544
 else if d=6 then 612372435695794524549321
 else 591607978309961604256732
def higherInside (q:Nat→Int) (i b:Nat):Int:=
 let u:=1000000000000000000000000+b
 let c:=1000000000000000000000000 - b
 let e:=2000000000000000000000000 - b
 let pos:=Int.ofNat (3*u*e)*(Int.ofNat c*q (i+1)+Int.ofNat b*q (i+2))
 let neg:=Int.ofNat (b*c)*(Int.ofNat e*q i+Int.ofNat u*q (i+3))
 (pos - neg)/6000000000000000000000000000000000000000000000000000000000000000000000000
def higherQ (q:Nat→Int) (v:Nat):Int:=
 if 65536000000000000000000000000≤v then 1000000000000000000000000
 else if v<1000000000000000000000000 then cell3Edge q 0 v
 else if 65535000000000000000000000000≤v then
  cell3Edge q 65533 (v - 65533000000000000000000000000:Nat)
 else higherInside q (v/1000000000000000000000000 - 1) (v%1000000000000000000000000)
def higherPrev (q:Nat→Nat→Int) (d k v:Nat):Int:=
 if k≤1 then 1000000000000000000000000
 else if d≤k then 0
 else higherQ (q k) v
def higherProd (q:Nat→Nat→Int) (p:Nat→Int) (d k j:Nat):Int:=
 let v:=j*hRt d
 p j*(higherPrev q d (k-1) v - higherPrev q d k v)
def fastProd (q:Nat→Nat→Int) (p:Nat→Int) (d k:Nat):Nat→Int:=
 valAt fun j=>
 let f:=valAt (fun m=>higherPrev (fun t=>valAt (q t)) d m (j*hRt d))
 p j*(f (k-1) - f k)
lemma fastProd_eq (q:Nat→Nat→Int) (p:Nat→Int) (d k:Nat):
 fastProd q p d k=higherProd q p d k:=by
 simp only [fastProd,valAt_eq]
 rfl
def hCel (q:Nat→Nat→Int) (p:Nat→Int) (d k n:Nat):Int:=
 if k=1 then 0 else
 if k<d∧65536000000000000000000000000≤2*n*hRt d then 0 else
 Int.ofNat d*(fastProd q p d k (2*n)+4*fastProd q p d k (2*n+1)+
  fastProd q p d k (2*n+2))
end D7Q
end
section
namespace D7Q.Stp
def layer3 (k:Nat):Nat→Int:=
 if k=1 then fun _=>1000000000000000000000000 else grid3.get (k-2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries4k2:=eval% proposeBlocks (hCel layer3 smallP 4 2) (hCel layer3 smallP 4 3) stripePair 164
def grid4k2:Stp.Data:=readProposal entries4k2
def run4k2 (r:Nat):=grid4k2.test
  (hCel layer3 smallP 4 2) (hCel layer3 smallP 4 3) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries4k4:=eval% proposeBlocks (hCel layer3 smallP 4 4) (hCel layer3 smallP 4 1) stripePair 164
def grid4k4:Stp.Data:=readProposal entries4k4
def run4k4 (r:Nat):=grid4k4.test
  (hCel layer3 smallP 4 4) (hCel layer3 smallP 4 1) r
def layer4 (k:Nat):Nat→Int:=
 if k=1 then fun _=>1000000000000000000000000
 else if k≤3 then grid4k2.get (k-2)
 else if k≤5 then grid4k4.get (k-4)
 else fun _=>0
end D7Q.Stp
end
section
namespace D7Q.Across
abbrev Table:=Nat→Nat→Int
def unit:Int:=1000000000000000000000000
def refQ (q:Table) (d k i:Nat):Int:=
 if i<65536 then unit - q (d-k+1) (65536-i) else q k (i-65536)
def massQ (q:Table) (d k i:Nat):Int:=
 (refQ q d k i*100000000+500000000000000000000000)/unit
def loSum (q:Table) (d n:Nat):Nat→Int
 | 0=>0
 | k+1=>loSum q d n k+q (d-k) n
def hiSum (q:Table) (n:Nat):Nat→Int
 | 0=>0
 | k+1=>hiSum q n k+(unit-q (k+1) n)
def lossSum (q:Table) (d i k:Nat):Int:=
 if i<65536 then loSum q d (65536-i) k else hiSum q (i-65536) k
lemma lossStep (q:Table) (d i k:Nat) (hk:k+1≤ d):
 lossSum q d i (k+1)=lossSum q d i k+(unit - refQ q d (k+1) i):=by
 simp only [lossSum,loSum,hiSum,refQ]
 split
 ·rw [show d-(k+1)+1=d-k by omega];omega
 ·rfl
def lossNode (q:Table) (d k i:Nat):Int:=
 let h:=500000000000000000000000*Int.ofNat d
 (lossSum q d i k*100000000+h)/(2*h)
def F:=interp (getC SP7.cached)
def P:=interp (getP SP7.cached)
def atPoint (m:Nat) (u t:Int) (r:Nat):=
 u+((Int.ofNat r)*(t-u)).tdiv (Int.ofNat m)
def arg (d c u x:Int):=
 let a:=(d-1)*u+x
 (a*(c-(if a<0 then -1 else 0))).tdiv 100000000 - 1
def corrSum (m:Nat) (q:Int→Int) (d c u t:Int):Nat→Int→Int→Int
 | 0,_,s=> s
 | n+1,fb,s=>
  let a:=atPoint m u t n
  let fa:=F a
  let w:=max 0 (fb-fa-4)
  let v:=if w=0 then 0 else ((max 0 (q (arg d c u a)-6))*w).tdiv 100000000
  corrSum m q d c u t n fa (s+v)
def contribution (q b:Int→Int) (d j m:Nat) (c v x y:Int) (n:Nat):Int:=
 let z:=v - (2*(Int.ofNat n)+1)*500000
 let u:=Common.minimum d x z
 let t:=Common.threshold d j y z
 let base:=100000000 - F u+2 - b u+6
 let cost:=base - corrSum m q d c u t m (F (atPoint m u t m)) 0
 ((P z+2)*max 0 cost+100000000 - 1).tdiv 100000000
def layer2 (k:Nat):Nat→Int:=
 if k=1 then fun _=>unit else smallQ2
end D7Q.Across
end
section
namespace D7Q.Stp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries5k2:=eval% proposeBlocks (hCel layer4 smallP 5 2) (hCel layer4 smallP 5 3) stripePair 164
def grid5k2:Stp.Data:=readProposal entries5k2
def run5k2 (r:Nat):=grid5k2.test
  (hCel layer4 smallP 5 2) (hCel layer4 smallP 5 3) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries5k4:=eval% proposeBlocks (hCel layer4 smallP 5 4) (hCel layer4 smallP 5 5) stripePair 164
def grid5k4:Stp.Data:=readProposal entries5k4
def run5k4 (r:Nat):=grid5k4.test
  (hCel layer4 smallP 5 4) (hCel layer4 smallP 5 5) r
def layer5 (k:Nat):Nat→Int:=
 if k=1 then fun _=>1000000000000000000000000
 else if k≤3 then grid5k2.get (k-2)
 else if k≤5 then grid5k4.get (k-4)
 else fun _=>0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries6k2:=eval% proposeBlocks (hCel layer5 smallP 6 2) (hCel layer5 smallP 6 3) stripePair 164
def grid6k2:Stp.Data:=readProposal entries6k2
def run6k2 (r:Nat):=grid6k2.test
  (hCel layer5 smallP 6 2) (hCel layer5 smallP 6 3) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries6k4:=eval% proposeBlocks (hCel layer5 smallP 6 4) (hCel layer5 smallP 6 5) stripePair 164
def grid6k4:Stp.Data:=readProposal entries6k4
def run6k4 (r:Nat):=grid6k4.test
  (hCel layer5 smallP 6 4) (hCel layer5 smallP 6 5) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries6k6:=eval% proposeBlocks (hCel layer5 smallP 6 6) (hCel layer5 smallP 6 1) stripePair 164
def grid6k6:Stp.Data:=readProposal entries6k6
def run6k6 (r:Nat):=grid6k6.test
  (hCel layer5 smallP 6 6) (hCel layer5 smallP 6 1) r
def layer6 (k:Nat):Nat→Int:=
 if k=1 then fun _=>1000000000000000000000000
 else if k≤3 then grid6k2.get (k-2)
 else if k≤5 then grid6k4.get (k-4)
 else if k≤7 then grid6k6.get (k-6)
 else fun _=>0
end D7Q.Stp
end
section
namespace D7Q.Grp
def groupValue (d:Nat) (p q:Nat→Int) (positive:Bool) (j:Nat):Int:=
 let t:=higherQ q (j*hRt d)
 Int.ofNat d*p j*(if positive then 1000000000000000000000000 - t else t)
def groupCell (d:Nat) (p q:Nat→Int) (positive:Bool) (n:Nat):Int:=
 groupValue d p q positive (2*n)+4*groupValue d p q positive (2*n+1)+
  groupValue d p q positive (2*n+2)
def nearest7 (x:Int):=
 (x*100000000+3500000000000000000000000)/7000000000000000000000000
def value7 (positive:Bool) (a:Int):=
 let t:=a/49152000000000000000000000000
 nearest7 (if positive then t else 4000000000000000000000000 - t)
def check7 (positive:Bool) (a:Int):=
 let t:=a/49152000000000000000000000000
 nearest7 (if positive then t-2 else 4000000000000000000000000 - t+3)==value7 positive a
open Stp
def word7 (d:Stp.Data) (k i:Nat):=
 (Nat.shiftRight (d.code (Nat.div i 512)) (Nat.add (Nat.mul 164 (Nat.mod i 512)) (Nat.mul 82 k)))
lemma word7E (d:Stp.Data) (k i:Nat):word7 d k i=(
 (d.code (i/512))>>>(164*(i%512)+82*k)):=rfl
def lane7 (d:Stp.Data) (k i t:Nat):=
 bif Nat.ble (Nat.succ (Nat.mod i 512)) 509 then Nat.land (Nat.shiftRight (word7 d k i) (Nat.mul 164 t)) 4835703278458516698824703
 else bif Nat.ble (Nat.succ (Nat.add i t)) 65536 then Nat.land (word7 d k (Nat.add i t)) 4835703278458516698824703
 else 2000000000000000000000000
lemma lane7E (d:Stp.Data) (k i t:Nat):lane7 d k i t=(
 if i%512<509 then (word7 d k i>>>(164*t)) % 2^82
 else if i+t<65536 then word7 d k (i+t) % 2^82
 else 2000000000000000000000000):=by
 unfold lane7
 simp only [D7Q.mask82,Bool.cond_eq_ite,Nat.ble_eq,Nat.succ_le_iff] <;> rfl
def cubic7 (d:Stp.Data) (k i b:Nat):Nat:=
 let u:=Nat.add 1000000000000000000000000 b
 let c:=Nat.sub 1000000000000000000000000 b
 let e:=Nat.sub 2000000000000000000000000 b
 let a:=Nat.mul (Nat.mul (Nat.mul 3 u) e) (Nat.add (Nat.mul c (lane7 d k i 1)) (Nat.mul b (lane7 d k i 2)))
 let z:=Nat.mul (Nat.mul b c) (Nat.add (Nat.mul e (lane7 d k i 0)) (Nat.mul u (lane7 d k i 3)))
 Nat.div (Nat.sub (Nat.add a 24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) z) 6000000000000000000000000000000000000000000000000000000000000000000000000
lemma cubic7E (d:Stp.Data) (k i b:Nat):cubic7 d k i b=(
 let u:=1000000000000000000000000+b
 let c:=1000000000000000000000000-b
 let e:=2000000000000000000000000-b
 let a:=3*u*e*(c*lane7 d k i 1+b*lane7 d k i 2)
 let z:=b*c*(e*lane7 d k i 0+u*lane7 d k i 3)
 (a+24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - z)/6000000000000000000000000000000000000000000000000000000000000000000000000):=rfl
def eval7 (d:Stp.Data) (k j:Nat):Nat:=
 let v:=Nat.mul j 591607978309961604256732
 cubic7 d k (Nat.sub (Nat.div v 1000000000000000000000000) 1) (Nat.mod v 1000000000000000000000000)
lemma eval7E (d:Stp.Data) (k j:Nat):eval7 d k j=(
 let v:=j*591607978309961604256732
 cubic7 d k (v/1000000000000000000000000-1) (v%1000000000000000000000000)):=rfl
def mass7 (n:Nat):=
 let p:=lookWord smallPNat
 let x:=Nat.mul 2 n
 Nat.add (Nat.add (p x) (Nat.mul 4 (p (Nat.add x 1)))) (p (Nat.add x 2))
lemma mass7E (n:Nat):mass7 n=(
 lookWord smallPNat (2*n)+4*lookWord smallPNat (2*n+1)+lookWord smallPNat (2*n+2)):=rfl
def sum7 (d:Stp.Data) (k n:Nat):=
 let p:=lookWord smallPNat
 let f:=lookWord (eval7 d k)
 let x:=Nat.mul 2 n
 let y:=Nat.add x 1
 let z:=Nat.add x 2
 Nat.add (Nat.add (Nat.mul (p x) (f x)) (Nat.mul (Nat.mul 4 (p y)) (f y))) (Nat.mul (p z) (f z))
lemma sum7E (d:Stp.Data) (k n:Nat):sum7 d k n=(
 lookWord smallPNat (2*n)*lookWord (eval7 d k) (2*n)+
  4*lookWord smallPNat (2*n+1)*lookWord (eval7 d k) (2*n+1)+
  lookWord smallPNat (2*n+2)*lookWord (eval7 d k) (2*n+2)):=rfl
def cell7 (d:Stp.Data) (k:Nat) (p:Bool) (n:Nat):Int:=
 if n=0 then groupCell 7 smallP (d.get k) p n
 else if 55389≤n then (if p then 0 else Int.ofNat (7000000000000000000000000*mass7 n))
 else if 55387≤n then groupCell 7 smallP (d.get k) p n
 else if p then Int.subNatNat (42000000000000000000000000*mass7 n) (7*sum7 d k n)
    else Int.subNatNat (7*sum7 d k n) (35000000000000000000000000*mass7 n)
def field7 (bits i:Nat) (p:Bool):=
 Int.ofNat (Nat.land (Nat.shiftRight bits (Nat.add (Nat.mul 54 i) (if p then 0 else 27))) 134217727)
noncomputable def checkBlock7 (f g:Nat→Int) (lo bits:Nat) (a b:Int):
  Nat→Int→Int→Bool:=
 Nat.rec (fun x y=>x==a && y==b) (fun m go x y=>
  let u:=x+f (Nat.add lo m)
  let v:=y+g (Nat.add lo m)
  ((field7 bits m true==value7 true u && check7 true u) &&
   (field7 bits m false==value7 false v && check7 false v)) &&
   go u v)
lemma checkZ (f g:Nat→Int) (lo bits:Nat) (a b x y:Int):
 checkBlock7 f g lo bits a b 0 x y=(x==a && y==b):=rfl
lemma checkS (f g:Nat→Int) (lo bits:Nat) (a b:Int) (m:Nat) (x y:Int):
 checkBlock7 f g lo bits a b (m+1) x y=(
  let u:=x+f (lo+m)
  let v:=y+g (lo+m)
  ((field7 bits m true==value7 true u && check7 true u) &&
   (field7 bits m false==value7 false v && check7 false v)) &&
   checkBlock7 f g lo bits a b m u v):=rfl
noncomputable def runBlock7 (d:Stp.Data) (f g:Nat→Int) (r:Nat):Bool:=
 checkBlock7 f g (width*r) (d.code r) (d.first r) (d.second r) width
  (d.first (r+1)) (d.second (r+1))
def node7 (d:Stp.Data) (n:Nat) (p:Bool):Int:=
 if n<65536 then field7 (d.code (n/width)) (n % width) p
 else value7 p 0
open Stp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def entries7:=eval% proposeBlocks (cell7 grid6k4 0 true) (cell7 grid6k2 1 false) (fun x y=>(value7 true x).toNat+((value7 false y).toNat<<<27)) 54
def grid7:Stp.Data:=readProposal entries7
noncomputable def run7 (r:Nat):Bool:=
 runBlock7 grid7 (cell7 grid6k4 0 true) (cell7 grid6k2 1 false) r
def loss7 (i:Nat):Int:=
 if i<65536 then node7 grid7 (65536-i) false else node7 grid7 (i-65536) true
end D7Q.Grp
end
section
namespace SP7.Banks
open D33 (join jn1 jn2)
def mask (d:Nat):=(d &&& units 81 131072)*low 81
def pick (d x y:Nat):=x^^^((x^^^y) &&& mask d)
def swap (x:Nat) (p:Nat×Nat):=
 let a:=start 81 131072>>>p.1
 let b:=start 81 131072>>>p.2
 let r:=bit p.2-bit p.1
 pick (b^^^(b &&& a)) (pick (a^^^(a &&& b)) x (x>>>(81*r))) (join r x x)
def rot:List (Nat×Nat):=[(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(7,13),(8,14),(9,15),(10,16),(11,12),(12,13),(13,14),(14,15),(15,16)]
def slim (x i:Nat):=
 let m:=(((start 81 131072>>>i) &&& fill 131072 4095)+fill 131072 2944)>>>12
 pick m x (x>>>(81*(896*bit i)))
def pack (x tail:Nat):=join 131072 ((List.range 6).foldl slim (rot.foldl swap x>>>(81*896))) tail
def bank (src i:Nat):Nat→Nat→Nat
 | 0,_=>src
 | k+1,d=>
  let u:=d>>>(20+i)
  let m:=d &&& mask u
  let r:=1152*bit i
  let z:=bank src (i+1) k ((d^^^m) ||| (m<<<(81*r)))
  pick u (join r z 0) (z>>>(81*r))
def spread (src:Nat):Nat→Nat→Nat
 | 0,d=>bank src 0 6 d
 | k+1,d=>
  let u:=d>>>k
  let m:=d &&& mask u
  let r:=bit k
  let z:=spread src k ((d^^^m) ||| (m<<<(81*r)))
  pick u z (z>>>(81*r))
def route (y n t:Nat):=
 let a:=(y>>>6) &&& fill n (low 11)
 let b:=(y &&& fill n (low 6))<<<20
 spread (join 73728 t 0) 11 ((a-affine 81 n 896 1) ||| b)
def Good (x z:Nat):Prop:=∀i,ln7 81 z i=0∨∃j,ln7 81 z i=ln7 81 x j
variable {x a b:Nat}
lemma sel (d:Nat) (ha:Good x a) (hb:Good x b):Good x (pick d a b):=by
 intro i
 rw [pick,lane_xor,lane_and,lane_xor,mask]
 rcases mask_lane 81 131072 d i (by decide) with h|h
 ·rw [h,Nat.and_zero,Nat.xor_zero];exact ha i
 ·rw [h,Nat.and_xor_distrib_right,lane_low,lane_low,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact hb i
lemma shr (r:Nat) (h:Good x a):Good x (a>>>(81*r)):=by
 intro i
 rw [lane_shr]
 exact h _
lemma cat (r:Nat) (ha:Good x a) (hb:Good x b):Good x (join r a b):=by
 intro i
 rcases Nat.lt_or_ge i r with h|h
 ·rw [jn1 _ _ _ _ h];exact ha i
 ·rw [jn2 _ _ _ _ h];exact hb _
lemma zero:Good x 0:=by intro i;left;simp [ln7]
lemma turn (l:List (Nat×Nat)) (h:Good x a):Good x (l.foldl swap a):=by
 induction l generalizing a with
 | nil=>exact h
 | cons p l ih=>exact ih (sel _ (sel _ h (shr _ h)) (cat _ h h))
lemma bank_ok (h:Good x a) (i k d:Nat):Good x (bank a i k d):=by
 induction k generalizing i d with
 | zero=>exact h
 | succ k ih=>exact sel _ (cat _ (ih _ _) zero) (shr _ (ih _ _))
lemma spread_ok (h:Good x a) (k d:Nat):Good x (spread a k d):=by
 induction k generalizing d with
 | zero=>exact bank_ok h _ _ _
 | succ k ih=>exact sel _ (ih _) (shr _ (ih _))
lemma slim_ok (l:List Nat) (h:Good x a):Good x (l.foldl slim a):=by
 induction l generalizing a with
 | nil=>exact h
 | cons _ _ ih=>exact ih (sel _ h (shr _ h))
lemma pick_ok (x tail y n i:Nat):
  ln7 81 (route y n (pack x tail)) i=0∨∃j,ln7 81 (route y n (pack x tail)) i=ln7 81 x j:=by
 have h:Good x (join 73728 (pack x tail) 0):=by
  intro j
  rcases Nat.lt_or_ge j 73728 with e|e
  ·rw [jn1 _ _ _ _ e,pack,jn1 _ _ _ _ (show j<131072 by omega)]
   exact slim_ok _ (shr _ (turn rot (fun k=>Or.inr ⟨k,rfl⟩))) j
  ·rw [jn2 _ _ _ _ e];exact zero _
 exact spread_ok h _ _ i
end SP7.Banks
namespace SP7.VG.Fast
open SP7.D33 (join jn1 jn2)
def source (t:Nat):=
 (neighbors t+labels 81 131072*2^54) &&& low (81*131072)
def packT (t:Nat):=Banks.pack (source t) (t>>>(81*131072))
open Banks (route)
def routeValid (y n t:Nat):Bool:=
 decide (tags 81 54 n (route y n t)=(y &&& low (81*n))+units 81 n)
def data (y n t:Nat):=route y n t &&& fill n (low 54)
def lo (y n t:Nat):=data y n t &&& fill n (low 27)
def hi (y n t:Nat):=tags 81 27 n (data y n t)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma tagged {x:Nat} (small:∀j,j≤131072→ln7 81 x j<2^27):
  Tagged 81 54 (source x) 131072
   (fun j=>ln7 81 x j+ln7 81 x (j+1)*2^27):=by
 have e (j:Nat) (hj:j<131072):
   ln7 81 ((x>>>81)*2^27) j=ln7 81 x (j+1)*2^27:=by
  have s (k:Nat):ln7 81 (x>>>81) k=ln7 81 x (k+1):=by
   have h:=lane_shr 81 x k 1
   rwa [Nat.mul_one,Nat.add_comm 1] at h
  rw [mul_lane,s]
  intro k hk
  rw [s]
  have:=small (k+1) (by omega)
  omega
 have h (j:Nat) (hj:j<131072):
   ln7 81 (neighbors x) j=ln7 81 x j+ln7 81 x (j+1)*2^27:=by
  rw [neighbors,add_lane,e _ hj]
  intro k hk
  rw [e _ (by omega)]
  have:=small k (by omega)
  have:=small (k+1) (by omega)
  omega
 have s (j:Nat) (hj:j<131072):
   ln7 81 (neighbors x) j<2^54:=by
  rw [h j hj]
  have:=small j (by omega)
  have:=small (j+1) (by omega)
  omega
 have t (j:Nat) (hj:j<131072):
   ln7 81 (labels 81 131072*2^54) j=(j+1)*2^54:=by
  have l:=(labels_valid 81 131072 (by decide) (by decide)).2
  rw [mul_lane,l,if_pos hj]
  intro k hk
  rw [l,if_pos (by omega)]
  omega
 intro j
 by_cases hj:j<131072
 ·right
  refine ⟨hj,?_⟩
  have r:ln7 81 (source x) j=ln7 81 (neighbors x) j+(j+1)*2^54:=by
   rw [source,lanes_prefix _ _ _ _ hj,add_lane,t _ hj]
   intro k hk
   rw [t _ (by omega)]
   have:=s k (by omega)
   omega
  rw [r,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by decide),
   Nat.div_eq_of_lt (s _ hj),Nat.zero_add,low_eq,Nat.and_two_pow_sub_one_eq_mod,
   Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (s _ hj),h j hj]
  exact ⟨rfl,rfl⟩
 ·left
  refine ⟨?_,by omega⟩
  have z:ln7 81 (low (81*131072)) j=0:=by
   rw [ln7,low_shr,Nat.sub_eq_zero_of_le (by omega:81*131072≤81*j)]
   simp [low,bit]
  rw [source,lane_and,z,Nat.and_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma pair {y n x:Nat} (ok:routeValid y n (packT x)=true)
  (bound:∀j,j<n→ln7 81 y j<2^80)
  (small:∀j,j≤131072→ln7 81 x j<2^27)
  (i:Nat) (hne:i<n):
  ln7 81 y i<131072∧
  ln7 81 (lo y n (packT x)) i=ln7 81 x (ln7 81 y i)∧
  ln7 81 (hi y n (packT x)) i=ln7 81 x (ln7 81 y i+1):=by
 have u (j:Nat) (hj:j<n):ln7 81 (units 81 n) j=1:=by
  have h:=units_lane (w:=81) (c:=1) (by decide) (by decide) n j
  simpa [hj] using h
 have e:ln7 81 ((y &&& low (81*n))+units 81 n) i=ln7 81 y i+1:=by
  rw [add_lane,lanes_prefix _ _ _ _ hne,u i hne]
  intro j hj
  rw [lanes_prefix _ _ _ _ (by omega),u j (by omega)]
  have:=bound j (by omega)
  omega
 rw [←of_decide_eq_true ok,tags_lane (by decide) _ _ _ _ hne] at e
 rcases Banks.pick_ok (source x) (x>>>(81*131072)) y n i with hj|⟨j,hj⟩
 ·simp [packT,hj] at e
 rw [packT,hj] at e
 rcases tagged small j with ⟨zero,_⟩|⟨b,bj,eq⟩
 ·simp [zero] at e
 rw [bj] at e
 have addr:=Nat.succ.inj e
 rw [addr] at b eq hj
 have f:ln7 81 (data y n (packT x)) i=
   ln7 81 x (ln7 81 y i)+ln7 81 x (ln7 81 y i+1)*2^27:=by
  rw [data,lane_and,fln (by decide) i hne,packT,hj,eq]
 have l:=small (ln7 81 y i) (by omega)
 refine ⟨b,?_,?_⟩
 ·rw [lo,lane_and,fln (by decide) i hne,low_eq,
   Nat.and_two_pow_sub_one_eq_mod,f,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]
 ·rw [hi,tags_lane (by decide) _ _ _ _ hne,f,Nat.shiftRight_eq_div_pow,
   Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt l,Nat.zero_add]
end SP7.VG.Fast
namespace SP7
namespace PB
open SP7.Fast
open D7Q (getP getC)
open SP7.D33 (join jn1 jn2 full)
open VG.Fast (packT routeValid)
set_option maxRecDepth 24000 in
def pTab:Nat:=eval% packT (packedP (full cached))
set_option maxRecDepth 24000 in
def cTab:Nat:=eval% packT (packedC (full cached))
set_option maxRecDepth 24000 in
lemma pTab_eq:pTab=packT (packedP (full cached)):=by decide +kernel
set_option maxRecDepth 24000 in
lemma cTab_eq:cTab=packT (packedC (full cached)):=by decide +kernel
def routed (n y t:Nat):=routeValid y n t && decide (geBits n y (fill n 57344)=units 81 n)
set_option maxHeartbeats 2000000 in
lemma both {n y x:Nat} (ok:routed n y (packT x)=true)
  (bound:∀j,j<n→ln7 81 y j<2^80)
  (small:∀j,j≤131072→ln7 81 x j<2^27)
  (i:Nat) (hi:i<n):
  (57344≤ln7 81 y i∧ln7 81 y i<131072)∧
  ln7 81 (VG.Fast.lo y n (packT x)) i=ln7 81 x (ln7 81 y i)∧
  ln7 81 (VG.Fast.hi y n (packT x)) i=ln7 81 x (ln7 81 y i+1):=by
 obtain ⟨r,h⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨ub,e⟩:=VG.Fast.pair r bound small i hi
 refine ⟨⟨?_,ub⟩,e⟩
 have sm (j:Nat) (hj:j<n):ln7 81 (fill n 57344) j<2^80:=by
  rw [fln (by decide) _ hj];decide
 have u:=units_lane (w:=81) (c:=1) (by decide) (by decide) n i
 have t:=geBits_lane bound sm i hi
 rw [of_decide_eq_true h,fln (by decide) _ hi] at t
 simp only [Nat.mul_one,if_pos hi] at u
 split at t<;>omega
def pLeft (p:Params) (_s:Nat):=VG.Fast.hi (pIdx p) 700 pTab
def pRight (p:Params) (_s:Nat):=VG.Fast.lo (pIdx p) 700 pTab
def cLeft (p:Params) (_s:Nat):=VG.Fast.lo (cIdx p) p.count cTab
def cRight (p:Params) (_s:Nat):=VG.Fast.hi (cIdx p) p.count cTab
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma p_pair {p:Params} (h:centerOK p=true)
  (ok:routed 700 (pIdx p) pTab=true) (i:Nat) (hi:i<700):
  (ln7 81 (pLeft p (full cached)) i:Int)=getP cached (ln7 81 (pLoc p) i/100000000)∧
  (ln7 81 (pRight p (full cached)) i:Int)=getP cached (ln7 81 (pLoc p) i/100000000+1):=by
 have bound (j:Nat) (hj:j<700):ln7 81 (pIdx p) j<2^80:=by
  rw [pIdx_lane h j hj];omega
 rw [pTab_eq] at ok
 obtain ⟨bounds,r,l⟩:=both ok bound (smallP (full cached)) i hi
 rw [pIdx_lane h i hi] at bounds
 have z:=(pLoc_lane h i hi).2
 rw [pLeft,pRight,pTab_eq,l,r,pIdx_lane h i hi,Nat.add_comm _ 1,packedP_lane cached _ (by omega) (by omega),packedP_lane cached _ (by omega) (by omega)]
 let x:=ln7 81 (pLoc p) i/100000000
 have hi':x<131072:=by unfold x;omega
 rw [show 1+(131071-x)=131072-x by omega,show 131071-x=131072-(x+1) by omega,
  flipP cached x (by omega),flipP cached (x+1) (by omega)]
 exact ⟨rfl,rfl⟩
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma c_pair {p:Params} (h:thresholdsOK p=true)
  (n:p.count≤700) (ok:routed p.count (cIdx p) cTab=true) (i:Nat) (hi:i<p.count):
  (ln7 81 (cLeft p (full cached)) i:Int)=getC cached (ln7 81 (cLoc p) i/100000000)∧
  (ln7 81 (cRight p (full cached)) i:Int)=getC cached (ln7 81 (cLoc p) i/100000000+1):=by
 have bound (j:Nat) (hj:j<p.count):ln7 81 (cIdx p) j<2^80:=by
  rw [cIdx,idx_lane (fitsC h) j (by omega)]
  have:=fitsC h j (by omega)
  omega
 rw [cTab_eq] at ok
 obtain ⟨small,l,r⟩:=both ok bound (smallC (full cached)) i hi
 rw [cLeft,cRight,cTab_eq,l,r,packedC_lane cached _ (by omega) (by omega),packedC_lane cached _ (by omega) (by omega),cIdx,idx_lane (fitsC h) i (by omega)]
 exact ⟨rfl,rfl⟩
def pValid (p:Params) (s:Nat):=
 centerOK p && routed 700 (pIdx p) pTab && endpointsOK 700 (pLeft p s) (pRight p s)
def cValid (p:Params) (s:Nat):=
 thresholdsOK p && activeOK p && routed p.count (cIdx p) cTab &&
  endpointsOK p.count (cLeft p s) (cRight p s)
def packDensity (p:Params) (s:Nat):=
 interp 700 (pLeft p s) (pRight p s) (fract (pLoc p))
def packDist (p:Params) (s:Nat):=
 join p.count (interp p.count (cLeft p s) (cRight p s) (fract (cLoc p)))
  (fill (700-p.count) (getC (fun _=>0) 131072).toNat)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma density_eq {p:Params} (ok:pValid p (full cached)=true)
  (i:Nat) (hi:i<700):(ln7 81 (packDensity p (full cached)) i:Int)=
   D7Q.interp (getP cached) (z p i):=by
 obtain ⟨⟨h,r⟩,e⟩:=(show (centerOK p=true∧routed 700 (pIdx p) pTab=true)∧
   endpointsOK 700 (pLeft p (full cached)) (pRight p (full cached))=true by
  simpa only [pValid,Bool.and_eq_true] using ok)
 exact interpolated i hi (Nat.le_refl _) (getP cached) e (fitsP h)
  (pLoc_lane h i hi).1 (pLoc_lane h i hi).2 (p_pair h r i hi)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
lemma dist_eq {p:Params} (ok:cValid p (full cached)=true)
  (i:Nat) (hi:i<700):(ln7 81 (packDist p (full cached)) i:Int)=
   D7Q.interp (getC cached) (t p i):=by
 simp only [cValid,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨h,c⟩,r⟩,e⟩:=ok
 have n:p.count≤700:=of_decide_eq_true (Bool.and_eq_true_iff.mp c).1
 have a:=active_lane h c i hi
 rw [cIdx,idx_lane (fitsC h) i hi] at a
 rw [packDist]
 by_cases l:i<p.count
 ·rw [jn1 _ _ _ _ l]
  exact interpolated i l n (getC cached) e (fitsC h) (cLoc_lane h i hi).1
   (by omega) (c_pair h n r i l)
 ·have q:=(cLoc_lane h i hi).1
  rw [jn2 _ _ _ _ (by omega),fln (by decide) _ (by omega),
   D7Q.interp,if_pos (by omega)]
  rfl
end PB
end SP7
namespace SP7
namespace PB
open SP7.Fast
open D7Q (term0 addThese blobs)
open SP7.D33 (full)
def density (p:Params) (s:Nat):=packDensity p s+fill 700 2
def cost (p:Params) (s:Nat):=
 let f:=packDist p s
 let cap:=fill 700 100000002
 subtract 81 700 cap (blend (geBits 700 cap f) f cap)
def terms (p:Params) (s:Nat):=raised 700 (density p s) (cost p s)
def guards (p:Params) (s:Nat):Bool:=
 pValid p s && cValid p s &&
 checkBound 700 110000000 (packDensity p s) &&
 checkBound 700 110000000 (packDist p s) &&
 checkBound 700 100000000 (density p s) &&
 checkBound 700 110000000 (cost p s) &&
 checkBound 700 110000000 (terms p s)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
lemma cost_lane {p:Params}
  (ok:cValid p (full cached)=true)
  (fit:checkBound 700 110000000 (packDist p (full cached))=true)
  (i:Nat) (hi:i<700):
  (ln7 81 (cost p (full cached)) i:Int)=
   max 0 (100000000 - D7Q.interp
    (D7Q.getC cached) (t p i)+2):=by
 let f:=packDist p (full cached)
 let cap:=fill 700 100000002
 have fsmall (j:Nat) (hj:j<700):ln7 81 f j<2^80:=by
  have:ln7 81 f j≤110000000:=cb_le (by decide) fit j hj
  omega
 have equal (j:Nat) (hj:j<700):ln7 81 cap j=100000002:=
  fln (by decide) j hj
 have csmall (j:Nat) (hj:j<700):ln7 81 cap j<2^80:=by
  rw [equal j hj];decide
 have u (j:Nat) (hj:j<700):
   ln7 81 (blend (geBits 700 cap f) f cap) j=min (ln7 81 f j) 100000002:=by
  rw [blend_lane (geBits_small csmall fsmall) _ _ j hj,geBits_lane csmall fsmall j hj,
    equal j hj]
  split<;> simp<;>omega
 have lb (j:Nat) (hj:j<700):
   ln7 81 (blend (geBits 700 cap f) f cap) j≤ln7 81 cap j:=by
  rw [u j hj,equal j hj];omega
 rw [cost,sub_lane lb hi,equal i hi,u i hi]
 have:=dist_eq ok i hi
 unfold f
 omega
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
lemma terms_lane {p:Params} (ok:guards p (full cached)=true)
  (i:Nat) (hi:i<700):
  (ln7 81 (terms p (full cached)) i:Int)=term0 cached p.A p.B p.x p.v i:=by
 simp only [guards,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨⟨⟨⟨op,oc⟩,od⟩,of'⟩,ow⟩,ov⟩,_⟩:=ok
 have e (j:Nat) (hj:j≤ i):
   ln7 81 (packDensity p (full cached)) j+ln7 81 (fill 700 2) j<2^81:=by
  rw [fln (by decide) j (by omega)]
  have:=cb_le (by decide) od j (by omega)
  omega
 rw [terms,raised_lane (cb_le (by decide) ow) (cb_le (by decide) ov) i hi,
  density,add_lane _ _ _ e,fln (by decide) i hi,Int.natCast_add,
  density_eq op i hi,cost_lane oc of' i hi]
 rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
lemma sum_from_lanes {n x:Nat} {f:Nat→Int} (hn:n≤700)
  (bound:∀j,j<n→ln7 81 x j≤110000000)
  (ev:∀j,j<n→(ln7 81 x j:Int)=f j):
  addThese f n 0=(sumWords 81 n x:Int):=by
 have e (m:Nat) (hm:m≤n) (a:Int):
   addThese f m a=a+(reduceWords 81 x m:Int):=by
  induction m generalizing a with
  | zero=> simp [addThese,reduceWords]
  | succ m ih=>
   rw [addThese,ih (by omega),reduceWords,Int.natCast_add,ev m hm]
   omega
 rw [e n (Nat.le_refl _),sumWords_bounded (by rw [low_eq];omega) bound,Int.zero_add]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
lemma total_eq (p:Params) (ok:guards p (full cached)=true):
  addThese (term0 cached p.A p.B p.x p.v) 700 0=
   (sumWords 81 700 (terms p (full cached)):Int):=
 sum_from_lanes (Nat.le_refl _) (cb_le (by decide) (Bool.and_eq_true_iff.mp ok).2)
  (terms_lane ok)
def passes (p:Params) (s total:Nat):=
 guards p s && decide (sumWords 81 700 (terms p s)=total)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
lemma total_of_pass (p:Params) (total:Nat) (ok:passes p (full cached) total=true):
  addThese (term0 blobs p.A p.B p.x p.v) 700 0=(total:Int):=by
 obtain ⟨g,h⟩:=Bool.and_eq_true_iff.mp ok
 rw [←cached_eq,total_eq p g,of_decide_eq_true h]
end PB
end SP7
namespace SP7.VT7
open D7Q
open D33 (join)
def layer (d:Nat):Across.Table:=
 if d=2 then Across.layer2 else if d=3 then Stp.layer3
 else if d=4 then Stp.layer4 else if d=5 then Stp.layer5 else Stp.layer6
def Q (d k:Nat):=Across.massQ (layer (d-1)) (d-1) k
def B (d k:Nat):=
 if d=7 then Grp.loss7 else Across.lossNode (layer d) d k
def merge (f:Nat→Nat):Nat→Nat→Nat
 | 0,j=>f j
 | h+1,j=>join (512*2^h) (merge f h j) (merge f h (j+2^h))
def mq (f:Nat→Nat) (z:Nat):=join 131072 (merge f 8 0) z &&& fill 131073 (low 27)
def mb (f:Nat→Nat) (z:Nat):=tags 81 27 131073 (join 131072 (merge f 8 0) z)
structure Pld where
 words:Nat→Nat
 last:Nat
 qt:Nat
 bt:Nat
 hq:qt=VG.Fast.packT (mq words last)
 hb:bt=VG.Fast.packT (mb words last)
def valid (q b:Int) (v:Nat):=
 (Int.ofNat (v &&& low 27)==q) && (Int.ofNat (v>>>27)==b) && decide (v<2^54)
open Stp (grid3 grid4k2 grid4k4 grid5k2 grid5k4 grid6k2 grid6k4 grid6k6)
def U:Nat:=1000000000000000000000000
def T:Nat:=100000000
def H:Nat:=500000000000000000000000
def fetch (x:Stp.Data) (k n:Nat):Nat:=
 bif Nat.ble (Nat.succ n) 65536 then Nat.land (Nat.shiftRight (x.code (Nat.div n 512)) (Nat.add (Nat.mul 164 (Nat.mod n 512)) (Nat.mul 82 k))) 4835703278458516698824703 else 2*U
lemma fetchE (x:Stp.Data) (k n:Nat):fetch x k n=(
 if n<65536 then (x.code (n/512)>>>(164*(n%512)+82*k)) % 2^82 else 2*U):=by
 unfold fetch
 simp only [D7Q.mask82,Bool.cond_eq_ite,Nat.ble_eq,Nat.succ_le_iff] <;> rfl
def nl2 (k n:Nat):Nat:=if k=1 then 2*U else smallQ2Nat n+U
def nl3 (k:Nat):Nat→Nat:=
 if k=1 then fun _=>2*U else fetch grid3 (k-2)
def nl4 (k:Nat):Nat→Nat:=
 if k=1 then fun _=>2*U
 else if k≤3 then fetch grid4k2 (k-2)
 else if k≤5 then fetch grid4k4 (k-4)
 else fun _=>U
def nl5 (k:Nat):Nat→Nat:=
 if k=1 then fun _=>2*U
 else if k≤3 then fetch grid5k2 (k-2)
 else if k≤5 then fetch grid5k4 (k-4)
 else fun _=>U
def nl6 (k:Nat):Nat→Nat:=
 if k=1 then fun _=>2*U
 else if k≤3 then fetch grid6k2 (k-2)
 else if k≤5 then fetch grid6k4 (k-4)
 else if k≤7 then fetch grid6k6 (k-6)
 else fun _=>U
def nl (d:Nat):Nat→Nat→Nat:=
 if d=2 then nl2 else if d=3 then nl3 else if d=4 then nl4 else if d=5 then nl5 else nl6
noncomputable def sumL (d n:Nat):Nat→Nat:=Nat.rec 0 (fun k r=>Nat.add r (nl d (Nat.sub d k) n))
noncomputable def sumH (d n:Nat):Nat→Nat:=Nat.rec 0 (fun k r=>Nat.add r (nl d (Nat.succ k) n))
def cq (d k i a:Nat):Bool:=
 bif Nat.ble (Nat.succ i) 65536 then Nat.beq (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.mul (nl (Nat.sub d 1) (Nat.add (Nat.sub (Nat.sub d 1) k) 1) (Nat.sub 65536 i)) T) H) 1) U) a) 200000000
 else Nat.beq (Nat.div (Nat.add (Nat.mul (nl (Nat.sub d 1) k (Nat.sub i 65536)) T) H) U) (Nat.add a T)
lemma cqE (d k i a:Nat):cq d k i a=(
 if i<65536 then (nl (d-1) (d-1-k+1) (65536-i)*T+H-1)/U+a==2*T
 else (nl (d-1) k (i-65536)*T+H)/U==a+T):=by
 apply Bool.eq_iff_iff.mpr
 unfold cq
 simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.succ_le_iff,ite_eq_iff,beq_iff_eq] <;> rfl
noncomputable def cb (d k i c:Nat):Bool:=
 bif Nat.beq d 7 then Int.ofNat c==Grp.loss7 i
 else bif Nat.ble (Nat.succ i) 65536 then Nat.beq (Nat.div (Nat.add (Nat.add (Nat.mul (sumL d (Nat.sub 65536 i) k) T) (H*d)) ((d-k)*U*T)) (Nat.mul d U)) (Nat.add c T)
 else Nat.beq (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (sumH d (Nat.sub i 65536) k) T) (H*d-1)) (2*(d-k)*U*T)) (Nat.mul d U)) c) 200000000
lemma cbE (d k i c:Nat):cb d k i c=(
 if d=7 then Int.ofNat c==Grp.loss7 i
 else if i<65536 then (sumL d (65536-i) k*T+H*d+(d-k)*U*T)/(d*U)==c+T
 else (sumH d (i-65536) k*T+(H*d-1)+2*(d-k)*U*T)/(d*U)+c==2*T):=by
 apply Bool.eq_iff_iff.mpr
 unfold cb
 simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.succ_le_iff,ite_eq_iff,beq_iff_eq] <;> rfl
noncomputable def block (d k start bits:Nat):Nat→Bool:=
 Nat.rec true (fun n acc=>
  let v:=Nat.land (Nat.shiftRight bits (Nat.mul 81 n)) 2417851639229258349412351
  cq d k (Nat.add start n) (Nat.land v 134217727) && cb d k (Nat.add start n) (Nat.shiftRight v 27) && Nat.ble (Nat.succ v) 18014398509481984 && acc)
lemma blockE (d k start bits n:Nat):block d k start bits (n+1)=(
   let v:=Nat.land (Nat.shiftRight bits (Nat.mul 81 n)) 2417851639229258349412351
   (cq d k (Nat.add start n) (Nat.land v 134217727) && cb d k (Nat.add start n) (Nat.shiftRight v 27) && Nat.ble (Nat.succ v) 18014398509481984) &&
    block d k start bits n):=rfl
noncomputable def test (x:Pld) (d k j:Nat):=
 decide (3≤d∧d≤7∧k≤d) && block d k (512*j) (x.words j) 512
def finish (x:Pld) (d k:Nat):=
 valid (Q d k 131072) (B d k 131072) x.last
def packed (x:Pld):=join 131072 (merge x.words 8 0) x.last
def qTable (x:Pld):=x.qt
def bTable (x:Pld):=x.bt
lemma qeq (x:Pld):qTable x=VG.Fast.packT (packed x &&& fill 131073 (low 27)):=x.hq
lemma beq' (x:Pld):bTable x=VG.Fast.packT (tags 81 27 131073 (packed x)):=x.hb
end SP7.VT7
end
section
namespace SP7.VCalc
open VT7
open VX (coord value)
structure Input where
 d:Nat
 j:Nat
 m:Nat
 c:Nat
 v:Int
 x:Int
 y:Int
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def cdf:Nat:=eval% VG.Fast.packT (VG.cdf (D33.full cached))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma cdf_eq:cdf=VG.Fast.packT (VG.cdf (D33.full cached)):=by decide +kernel
def u (a:Input):=VT.lower a.d a.v a.x
def t (a:Input):=VT.level (VT.par a.d a.j a.v a.y)
def p (a:Input) (l:Nat):=VX.point a.m (u a) (t a) l
def arg (a:Input) (l:Nat):=VX.arg a.d a.c (u a) (p a l)
end SP7.VCalc
end
section
namespace SP7.VG.Fast
open SP7.D33 (join jn1 jn2)
def left (x t:Nat):=lo (target x) (count x) t
def right (x t:Nat):=hi (target x) (count x) t
def valid (x t:Nat):Bool:=
 checkBound 700 1000000000000 x &&
 activeOK (count x) (target x) &&
 routeValid (target x) (count x) t &&
 PB.endpointsOK (count x) (left x t) (right x t)
def value (x t:Nat):=
 join (count x) (interp (count x) (left x t) (right x t) (PB.fract (loc x)))
  (fill (700-count x) (ln7 81 t 131072))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma value_eq {x table:Nat} (f:Nat→Int)
  (h:∃z,table=packT z∧∀j,j≤131072→ln7 81 z j<2^27∧(ln7 81 z j:Int)=f j)
  (ok:valid x table=true) (i:Nat) (hi:i<700):
  (ln7 81 (value x table) i:Int)=
   D7Q.interp f ((ln7 81 x i:Int)-800000000):=by
 obtain ⟨t,rfl,ht⟩:=h
 simp only [valid,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨b,c⟩,r⟩,e⟩:=ok
 have bound:=cb_le (by decide:1000000000000<(2:Nat)^80) b
 have n:count x≤700:=of_decide_eq_true (Bool.and_eq_true_iff.mp c).1
 have ll (j:Nat) (hj:j<700):ln7 81 (loc x) j=ln7 81 x j*8192:=by
  rw [loc,mul_lane]
  intro k hk
  have:=bound k (by omega)
  omega
 have fits:PB.Fits (loc x):=by
  intro j hj
  rw [ll j hj]
  have:=bound j hj
  omega
 have ub (j:Nat) (hj:j<700):ln7 81 (target x) j<2^80:=by
  rw [target,PB.idx_lane fits j hj]
  have:=fits j hj
  omega
 have atI:=active_lane ub c i hi
 rw [target,PB.idx_lane fits i hi] at atI
 have p:=ll i hi
 rw [value]
 by_cases a:i<count x
 ·rw [jn1 _ _ _ _ a]
  obtain ⟨j,u,v⟩:=pair r (fun k h=>ub k (by omega)) (fun j hj=>(ht j hj).1) i a
  apply PB.interpolated i a n f e fits (by omega) (by omega)
  rw [left,right,u,v,(ht _ (Nat.le_of_lt j)).2,(ht _ j).2,target,PB.idx_lane fits i hi]
  exact ⟨rfl,rfl⟩
 ·have sm:=(ht _ (Nat.le_refl 131072)).1
  have hl:ln7 81 (packT t) 131072=ln7 81 t 131072:=by
   rw [packT,Banks.pack,jn2 _ _ _ _ (by decide),Nat.sub_self,lane_shr,Nat.add_zero]
  rw [jn2 _ _ _ _ (by omega),hl,fln (by omega) _ (by omega),
   D7Q.interp,if_pos (by omega)]
  exact (ht _ (Nat.le_refl _)).2
end SP7.VG.Fast
end
section
namespace SP7.VT
open SP7.Fast
open VG.Fast (routeValid lo hi packT)
open PB (pIdx centerOK pLoc endpointsOK)
open VX (value)
open D7Q (getP)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def den:Nat:=eval% packT (packedP (D33.full cached))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma den_ok:den=packT (packedP (D33.full cached)):=by decide +kernel
def dp (p:PB.Params):=interp 700 (hi (pIdx p) 700 den) (lo (pIdx p) 700 den) (PB.fract (pLoc p))
def pdf (v:Int):=dp (par 3 3 v 0)+fill 700 2
def pdfOK (v:Int):=
 let p:=par 3 3 v 0
 let y:=pIdx p
 centerOK p && routeValid y 700 den &&
  endpointsOK 700 (hi y 700 den) (lo y 700 den) && checkBound 700 110000000 (dp p)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma pdf_eq {v:Int} (ok:pdfOK v=true) (i:Nat) (h:i<700):
  value (pdf v) i=D7Q.interp (getP cached) (z v i)+2:=by
 let p:=par 3 3 v 0
 simp only [pdfOK,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨a,r⟩,e⟩,d⟩:=ok
 have c (j:Nat) (hj:j≤ i):ln7 81 (dp p) j+ln7 81 (fill 700 2) j<2^81:=by
  rw [fln (by decide) j (by omega)]
  have:=cb_le (by decide) d j (by omega)
  unfold p
  omega
 rw [value,pdf,add_lane _ _ _ c,fln (by decide) i h,Int.natCast_add]
 congr 1
 apply PB.interpolated i h (Nat.le_refl _) (getP cached) e (PB.fitsP a)
  (PB.pLoc_lane a i h).1 (PB.pLoc_lane a i h).2
 have bound (j:Nat) (hj:j<700):ln7 81 (pIdx p) j<2^80:=by
  rw [PB.pIdx_lane a j hj];omega
 rw [den_ok] at r ⊢
 obtain ⟨_,u,w⟩:=VG.Fast.pair r bound (PB.smallP (D33.full cached)) i h
 have t:=(PB.pLoc_lane a i h).1
 have hv:=of_decide_eq_true a
 unfold PB.z at t
 rw [w,u,PB.pIdx_lane a i h,Nat.add_comm _ 1,packedP_lane cached _ (by omega) (by omega),
  packedP_lane cached _ (by omega) (by omega)]
 let x:=ln7 81 (pLoc p) i/100000000
 have lt:x<131072:=by unfold x p;omega
 rw [show 1+(131071-x)=131072-x by omega,show 131071-x=131072-(x+1) by omega,
  flipP cached x (by omega),flipP cached (x+1) (by omega)]
 exact ⟨rfl,rfl⟩
end SP7.VT
end
section
namespace SP7.VFast
open VCalc (Input u t arg p cdf)
open VT7
def q (b:Pld) (a:Input) (l:Nat):=VG.Fast.value (arg a l) (qTable b)
def f (a:Input) (l:Nat):=VG.Fast.value (p a l) cdf
def bval (b:Pld) (a:Input):=VG.Fast.value (u a) (bTable b)
def cval (b:Pld) (a:Input):=VX.corr a.m (q b a) (f a)
def terms (b:Pld) (a:Input):=
 VX.terms (VT.pdf a.v) (VG.Fast.value (u a) cdf) (bval b a) (cval b a)
def region (a:Input):=
 VT.lowerOK a.d a.v a.x && PB.thresholdsOK (VT.par a.d a.j a.v a.y) &&
  VX.pointOK a.m (u a) (t a)
def nodes (b:Pld) (a:Input):Nat→Bool
 | 0=>VG.Fast.valid (p a 0) cdf
 | l+1=>nodes b a l && VG.Fast.valid (p a (l+1)) cdf &&
  VX.argOK a.d a.c (u a) (p a l) && VG.Fast.valid (arg a l) (qTable b)
def ready (b:Pld) (a:Input):=
 region a && VT.pdfOK a.v && VG.Fast.valid (u a) cdf && VG.Fast.valid (u a) (bTable b) &&
  nodes b a a.m && VX.corrOK a.m (q b a) (f a) &&
  VX.termsOK (VT.pdf a.v) (VG.Fast.value (u a) cdf) (bval b a) (cval b a) &&
  checkBound 700 110000000 (terms b a)
def passes (b:Pld) (a:Input) (n:Nat):=
 ready b a && decide (sumWords 81 700 (terms b a)=n)
end SP7.VFast
end
section
namespace SP7.VT7
open D33 (join jn1 jn2)
def Represents (s:Nat) (f:Nat→Int):=
 ∃z,s=VG.Fast.packT z∧∀j,j≤131072→ln7 81 z j<2^27∧(ln7 81 z j:Int)=f j
def Acc7 (x:Pld) (d k:Nat):=
 Represents (qTable x) (Q d k)∧Represents (bTable x) (B d k)
set_option maxHeartbeats 1600000 in
lemma merge_lane (f:Nat→Nat) (h r i:Nat) (hi:i<512*2^h):
  ln7 81 (merge f h r) i=ln7 81 (f (r+i/512)) (i%512):=by
 induction h generalizing r i with
 | zero=>
  rw [Nat.pow_zero,Nat.mul_one] at hi
  rw [merge,Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mod_eq_of_lt hi]
 | succ h ih=>
  rw [merge]
  rw [Nat.pow_succ,←Nat.mul_assoc] at hi
  by_cases e:i<512*2^h
  ·rw [jn1 _ _ _ _ e,ih _ _ e]
  ·rw [jn2 _ _ _ _ (by omega),ih _ _ (by omega)]
   rw [show r+2^h+(i-512*2^h)/512=r+i/512 by omega,
    show (i-512*2^h)%512=i%512 by omega]
open D7Q
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
lemma fe (x:Stp.Data) (k n:Nat):(fetch x k n:Int)=x.get k n+1000000000000000000000000:=by
 rw [fetchE]
 unfold Stp.Data.get
 split <;> simp [Stp.read,Stp.width,U,Int.ofNat_eq_natCast]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma ne (d k n:Nat):(nl d k n:Int)=layer d k n+1000000000000000000000000:=by
 simp only [nl,layer]
 split_ifs <;> simp only [nl2,nl3,nl4,nl5,nl6,Across.layer2,Stp.layer3,Stp.layer4,Stp.layer5,Stp.layer6] <;>
 split_ifs <;> first | exact fe .. | try simp [U,Across.unit,smallQ2,Int.ofNat_eq_natCast]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma sl (d n k:Nat):(sumL d n k:Int)=Across.loSum (layer d) d n k+(k:Int)*1000000000000000000000000:=by
 induction k with
 |zero=>rfl
 |succ k ih=>
   change ((sumL d n k+nl d (d-k) n:Nat):Int)=_
   rw [Across.loSum,Int.natCast_add,ih,ne];omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma sh (d n k:Nat):(sumH d n k:Int)=2*(k:Int)*1000000000000000000000000-Across.hiSum (layer d) n k:=by
 induction k with
 |zero=>rfl
 |succ k ih=>
   change ((sumH d n k+nl d (k+1) n:Nat):Int)=_
   rw [Across.hiSum,Int.natCast_add,ih,ne];unfold Across.unit;omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma cq_ok (d k i a:Nat) (h:cq d k i a=true):Int.ofNat a=Q d k i:=by
 rw [Int.ofNat_eq_natCast]
 rw [cqE] at h
 unfold Q Across.massQ Across.refQ Across.unit
 split
 ·next l=>
   rw [if_pos l] at h
   have e:=eq_of_beq h
   have u:=ne (d-1) (d-1-k+1) (65536-i)
   simp only [U,T,H] at e
   omega
 ·next l=>
   rw [if_neg l] at h
   have e:=eq_of_beq h
   have u:=ne (d-1) k (i-65536)
   simp only [U,T,H] at e
   omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma cbl (d k c s:Nat) (z:Int) (hd:3≤d∧d≤7∧k≤d)
 (u:(s:Int)=z+(k:Int)*1000000000000000000000000)
 (e:(s*T+H*d+(d-k)*U*T)/(d*U)=c+T):
 Int.ofNat c=(z*100000000+500000000000000000000000*Int.ofNat d)/(2*(500000000000000000000000*Int.ofNat d)):=by
 obtain ⟨lo,hi,hk⟩:=hd
 interval_cases d <;> norm_num [U,T,H,Int.ofNat_eq_natCast] at e ⊢ <;> omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma cbh (d k c s:Nat) (z:Int) (hd:3≤d∧d≤7∧k≤d)
 (u:(s:Int)=2*(k:Int)*1000000000000000000000000-z)
 (e:(s*T+(H*d-1)+2*(d-k)*U*T)/(d*U)+c=2*T):
 Int.ofNat c=(z*100000000+500000000000000000000000*Int.ofNat d)/(2*(500000000000000000000000*Int.ofNat d)):=by
 obtain ⟨lo,hi,hk⟩:=hd
 interval_cases d <;> norm_num [U,T,H,Int.ofNat_eq_natCast] at e ⊢ <;> omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma cb_ok (d k i c:Nat) (hd:3≤d∧d≤7∧k≤d) (h:cb d k i c=true):Int.ofNat c=B d k i:=by
 rw [cbE] at h
 unfold B
 split
 ·next l=>rw [if_pos l] at h;exact eq_of_beq h
 ·next no=>
   rw [if_neg no] at h
   unfold Across.lossNode Across.lossSum
   split
   ·next l=>
     rw [if_pos l] at h
     have e:=eq_of_beq h
     have u:=sl d (65536-i) k
     exact cbl _ _ _ _ _ hd u e
   ·next l=>
     rw [if_neg l] at h
     have e:=eq_of_beq h
     have u:=sh d (i-65536) k
     exact cbh _ _ _ _ _ hd u e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma block_ok (d k start bits m:Nat) (hd:3≤d∧d≤7∧k≤d) (ok:block d k start bits m=true)
 (i:Nat) (hi:i< m):valid (Q d k (start+i)) (B d k (start+i)) (ln7 81 bits i)=true:=by
 induction m with
 |zero=>omega
 |succ m ih=>
  rw [blockE,Bool.and_eq_true] at ok
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
  ·have t:=ok.1
   simp only [Bool.and_eq_true] at t
   simp only [valid,Bool.and_eq_true,beq_iff_eq]
   exact ⟨⟨cq_ok _ _ _ _ t.1.1,cb_ok _ _ _ _ hd t.1.2⟩,decide_eq_true (Nat.ble_eq.mp t.2)⟩
  ·exact ih ok.2 lt
set_option maxHeartbeats 1600000 in
lemma value_ok (x:Pld) (d k:Nat) (tests:∀r,r<256→test x d k r=true)
  (last:finish x d k=true) (j:Nat) (hj:j≤131072):
  valid (Q d k j) (B d k j) (ln7 81 (packed x) j)=true:=by
 rw [packed]
 rcases Nat.eq_or_lt_of_le hj with rfl | lt
 ·have c:x.last<2^54:=of_decide_eq_true (Bool.and_eq_true_iff.mp last).2
  rw [jn2 _ _ _ _ (by decide),Nat.sub_self,lane_zero,Nat.mod_eq_of_lt (by omega)]
  exact last
 ·rw [jn1 _ _ _ _ lt,merge_lane _ _ _ _ (by change j<131072;exact lt),Nat.zero_add]
  have et:=Bool.and_eq_true_iff.mp (tests (j/512) (by omega))
  have h:=block_ok _ _ _ _ _ (of_decide_eq_true et.1) et.2 (j%512) (by omega)
  rw [Nat.div_add_mod] at h
  exact h
set_option maxHeartbeats 1600000 in
lemma sound (x:Pld) (d k:Nat) (tests:∀r,r<256→test x d k r=true)
  (last:finish x d k=true):Acc7 x d k:=by
 constructor
 ·refine ⟨_,qeq x,?_⟩
  intro j hj
  have h:=value_ok x d k tests last j hj
  rw [lane_and,fln (by decide) j (by omega)]
  exact ⟨by rw [low_eq,Nat.and_two_pow_sub_one_eq_mod];exact Nat.mod_lt _ (by decide),
   eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1⟩
 ·refine ⟨_,beq' x,?_⟩
  intro j hj
  have h:=value_ok x d k tests last j hj
  have c:ln7 81 (packed x) j<2^54:=of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [tags_lane (by decide) _ _ _ _ (by omega)]
  exact ⟨by rw [Nat.shiftRight_eq_div_pow];omega,
   eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2⟩
end SP7.VT7
end
section
namespace D7Q
private lemma oneQ (v:ℤ):resE (fun _=> sc24) v=sc24:=by
 unfold resE
 split
 ·rfl
 ·have h (i:ℕ) (u:ℤ):
    cubN (fun _=> sc24) i u=sc24*(6*sc24^3):=by
   unfold cubN
   ring
  rw [cubicRaw,h,Int.mul_ediv_cancel _ (by decide)]
private lemma prev_one_gen {d:ℕ} (hd:2≤d) {q:ℕ→ℕ→ℤ}
  (hq:q 1=fun _=> sc24) (j:ℕ):
  prevEval d q 1 j=sc24:=by
 simp only [prevEval,hq,show (1:ℕ)≠0 by decide,show ¬d≤1 by omega,if_false,oneQ]
private lemma rec_one_gen {d:ℕ} (hd:2≤d) {q:ℕ→ℕ→ℤ}
  (hq:q 1=fun _=> sc24) (j:ℕ):
  recV d q 1 j=0:=by
 rw [recV,prev_one_gen hd hq]
 simp only [show 1 - 1=(0:ℕ) by rfl,show prevEval d q 0 j=sc24 by rfl,
  sub_self,mul_zero]
lemma rawGrid_one (d:ℕ) (hd:2≤d) (a:ℕ):rGrid d 1 a=sc24:=by
 match d with
 | 2=>rfl
 | d+3=>
  have h:rGrid (d+2) 1=fun _=> sc24:=funext (rawGrid_one (d+2) (by omega))
  rw [rGrid,nextLevel]
  simp only [recC,rec_one_gen (show 2≤d+3 by omega) h,mul_zero,
   add_zero,Finset.sum_const_zero,Int.zero_ediv,sub_zero]
private lemma higherInside_eq (q:ℕ→ℤ) (i b:ℕ) (hb:b<1000000000000000000000000):
  higherInside q i b=cubicRaw q i (sc24+b):=by
 unfold higherInside cubicRaw cubN sc24
 have h₁:=hb.le
 have h₂:b≤2000000000000000000000000:=by omega
 dsimp only
 simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Int.natCast_sub h₁,Int.natCast_sub h₂,
  Nat.cast_ofNat]
 congr 1
 ring
private lemma edge_eq {q:ℕ→ℤ} (i:ℕ) (u:ℤ):
  cell3Edge q i u=cubicRaw q i u:=by
 unfold cell3Edge cubicRaw cubN sc24
 norm_num
lemma higherQ_eq (q:ℕ→ℤ) (v:ℕ):higherQ q v=resE q v:=by
 rw [higherQ,resE]
 by_cases h:65536000000000000000000000000≤v
 ·rw [if_pos h,if_pos (by unfold sc24;omega)]
  rfl
 have hneg:¬65536*sc24≤(v:ℤ):=by
  unfold sc24
  omega
 rw [if_neg h,if_neg hneg]
 by_cases l:v<1000000000000000000000000
 ·rw [if_pos l,edge_eq]
  congr 1<;>unfold cubicIndex sc24<;>omega
 rw [if_neg l]
 by_cases e:65535000000000000000000000000≤v
 ·rw [if_pos e,edge_eq]
  congr 1<;>unfold cubicIndex sc24<;>omega
 rw [if_neg e,higherInside_eq _ _ _ (Nat.mod_lt _ (by decide))]
 congr 1<;>unfold cubicIndex sc24<;>omega
lemma higherRoot_eq (d:ℕ) (lo:4≤d) (hi:d≤7):
  (hRt d:ℤ)=scaledRoot d:=by
 interval_cases d<;>decide +kernel
private lemma higherPrev_eq {q:ℕ→ℕ→ℤ} (d:ℕ) (lo:4≤d) (hi:d≤7)
  (hq:∀k,1≤k→k<d→q k=rGrid (d-1) k) (k j:ℕ):
  higherPrev q d k (j*hRt d)=prevEval d (rGrid (d-1)) k j:=by
 by_cases h:k≤1
 ·rw [higherPrev,if_pos h]
  interval_cases k
  ·rfl
  ·rw [prev_one_gen (by omega) (funext (rawGrid_one _ (by omega)))]
   rfl
 rw [higherPrev,if_neg h,prevEval,if_neg (show k≠0 by omega)]
 by_cases hi':d≤k
 ·rw [if_pos hi',if_pos hi']
 rw [if_neg hi',if_neg hi',hq _ (by omega) (by omega),higherQ_eq,
  Nat.cast_mul,higherRoot_eq d lo hi,cubicArg]
private lemma higherProd_eq {q:ℕ→ℕ→ℤ} (d:ℕ) (lo:4≤d) (hi:d≤7)
  (hq:∀k,1≤k→k<d→q k=rGrid (d-1) k) (k j:ℕ):
  (d:ℤ)*higherProd q hraw d k j=recV d (rGrid (d-1)) k j:=by
 unfold higherProd recV
 dsimp only
 rw [higherPrev_eq d lo hi hq,higherPrev_eq d lo hi hq,mul_assoc]
private lemma vanish {q:ℕ→ℕ→ℤ} (d k j:ℕ) (hk:k<d)
  (hj:65536000000000000000000000000≤j*hRt d):
  higherProd q hraw d k j=0:=by
 have h (m:ℕ) (hm:m<d):
   higherPrev q d m (j*hRt d)=1000000000000000000000000:=by
  rw [higherPrev,if_neg (not_le.mpr hm),higherQ,if_pos hj]
  simp
 rw [higherProd]
 rw [h _ (by omega),h _ hk,sub_self,mul_zero]
lemma higherCell_eq {q:ℕ→ℕ→ℤ} {p:ℕ→ℤ} (hp:p=hraw)
  (d:ℕ) (lo:4≤d) (hi:d≤7)
  (hq:∀k,1≤k→k<d→q k=rGrid (d-1) k)
  (k:ℕ) (hl:1≤k) (hu:k≤d):
  hCel q p d k=recC d (rGrid (d-1)) k:=by
 subst p
 funext n
 by_cases h1:k=1
 ·subst k
  rw [hCel,if_pos rfl]
  simp only [recC,rec_one_gen (show 2≤d by omega)
   (funext (rawGrid_one (d-1) (by omega))),mul_zero,add_zero]
 rw [hCel,fastProd_eq,if_neg h1,recC,←higherProd_eq d lo hi hq,
←higherProd_eq d lo hi hq,←higherProd_eq d lo hi hq,Int.ofNat_eq_natCast]
 split
 ·next hn=>
  obtain ⟨hk,hn⟩:=hn
  have h (j:ℕ) (hj:2*n≤j):higherProd q hraw d k j=0:=
   vanish d k j hk (hn.trans (Nat.mul_le_mul_right _ hj))
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]
  ring
 ·ring
end D7Q
end
section
open Finset
namespace D7Q
def suffixBuild (f:ℕ→ℤ):ℕ→ℤ→Array ℤ→Array ℤ
 | 0,total,a=>a.push total
 | n+1,total,a=> suffixBuild f n (total+f n) (a.push total)
def memoSuffixArray (f:ℕ→ℤ):Array ℤ:=
 suffixBuild f 65536 0 #[]
def suffixRead (a:Array ℤ) (n:ℕ):ℤ:=a[65536-n]?.getD 0
def memoSuffix (f:ℕ→ℤ):ℕ→ℤ:=suffixRead (memoSuffixArray f)
def sSpec (f:ℕ→ℤ) (n:ℕ):=∑ i∈range (65536-n),f (n+i)
lemma suffixSpec_step (f:ℕ→ℤ) (n:ℕ) (h:n<65536):
  sSpec f n=sSpec f (n+1)+f n:=by
 unfold sSpec
 rw [show 65536-n=65536-(n+1)+1 by omega,Finset.sum_range_succ']
 simp only [Nat.add_zero]
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 rw [show n+(i+1)=n+1+i by omega]
lemma suffixBuild_spec (f:ℕ→ℤ) (n:ℕ) (a:Array ℤ)
  (hs:n+a.size=65536)
  (ha:∀i,n< i→i≤65536→a[65536-i]?=some (sSpec f i)):
  ∀i,i≤65536→
   (suffixBuild f n (sSpec f n) a)[65536-i]?=some (sSpec f i):=by
 induction n generalizing a with
 | zero=>
  intro i h
  rw [suffixBuild,Array.getElem?_push]
  by_cases hi:i=0
  ·subst i
   rw [if_pos (by omega)]
  ·rw [if_neg (by omega)]
   exact ha i (by omega) h
 | succ n ih=>
  rw [suffixBuild,←suffixSpec_step f n (by omega)]
  apply ih _ (by rw [Array.size_push];omega)
  intro i hi h
  rw [Array.getElem?_push]
  by_cases eq:i=n+1
  ·subst i
   rw [if_pos (by omega)]
  ·rw [if_neg (by omega)]
   exact ha i (by omega) h
lemma memoSuffix_eq (f:ℕ→ℤ) (n:ℕ):
  memoSuffix f n=∑ i∈range (65536-n),f (n+i):=by
 have h:=suffixBuild_spec f 65536 #[] (by simp) (fun _ l r=>by omega)
 rw [show sSpec f 65536=0 by simp [sSpec]] at h
 unfold memoSuffix suffixRead memoSuffixArray
 by_cases hn:n≤65536
 ·rw [h n hn]
  rfl
 ·rw [show 65536-n=65536-65536 by omega,h 65536 le_rfl]
  simp [sSpec]
def densityBuffer:ℕ→ℤ→ℤ→Array ℤ→Array ℤ
 | 0,_,_,a=>a
 | n+1,v,r,a=>
  densityBuffer n (v*r/bigScale) (r*ratioStep/bigScale) (a.push (v/10^18))
def memoHalf:=densityBuffer 131073 initialDensity initialRatio (Array.mkEmpty 131073)
lemma densityBuffer_valid (n k:ℕ) (a:Array ℤ) (len:a.size=k)
  (old:∀j,j<k→a[j]?.getD 0=hraw j):
  ∀j,j<k+n→
   (densityBuffer n (dItr k) (dRat k) a)[j]?.getD 0=hraw j:=by
 induction n generalizing k a with
 | zero=>exact old
 | succ n ih=>
  let b:=a.push (hraw k)
  have size:b.size=k+1:=by simp [b,len]
  have more:∀j,j<k+1→b[j]?.getD 0=hraw j:=by
   intro j hj
   unfold b
   rw [Array.getElem?_push,len]
   split
   ·next e=>rw [e];rfl
   ·exact old j (by omega)
  rw [densityBuffer,show k+n.succ=k+1+n by omega]
  exact ih (k+1) b size more
lemma memoHalf_eq {j:ℕ} (h:j≤131072):memoHalf[j]?.getD 0=hraw j:=by
 exact densityBuffer_valid 131073 0 (Array.mkEmpty 131073) rfl (by simp) j (by omega)
def cachedHalfRaw (j:ℕ):ℤ:=
 if j≤131072 then memoHalf[j]?.getD 0 else hraw j
lemma cachedHalfRaw_eq:cachedHalfRaw=hraw:=by
 funext j
 unfold cachedHalfRaw
 split
 ·exact memoHalf_eq ‹_›
 ·rfl
def memoP:Array ℤ:=Array.ofFn fun i:Fin 131073=>
 nearest (cachedHalfRaw (2*((i.val:ℤ)-65536).natAbs)) (5*10^23)
lemma memoP_eq {j:ℕ} (h:j≤131072):memoP[j]?.getD 0=pdfTable j:=by
 rw [memoP,Array.getElem?_ofFn,dif_pos (show j<131073 by omega),cachedHalfRaw_eq]
 rfl
def cachedCell (n:ℕ):ℤ:=
 cachedHalfRaw (2*n)+4*cachedHalfRaw (2*n+1)+cachedHalfRaw (2*n+2)
def twoSums:Array ℤ:=memoSuffixArray cachedCell
def twoEntry (n:ℕ):ℤ:=
 sc24 - (2*sc24*suffixRead twoSums n)/(sc24*6*8192)
lemma twoEntry_eq (n:ℕ):twoEntry n=rawTwo n:=by
 have h:suffixRead twoSums n=rawI n (65536-n):=by
  change memoSuffix cachedCell n=_
  rw [memoSuffix_eq,show cachedCell=rawCell by
   funext j
   rw [cachedCell,cachedHalfRaw_eq]
   rfl]
  rfl
 rw [twoEntry,h]
 rfl
lemma memo_read {j n:ℕ} (h:j<n) (f:ℕ→ℤ):
  (Array.ofFn fun x:Fin n=>f x)[j]?.getD 0=f j:=by
 rw [Array.getElem?_ofFn,dif_pos h]
 rfl
def memoTwo:Array ℤ:=Array.ofFn fun n:Fin 65537=>twoEntry n
lemma memoTwo_eq {n:ℕ} (h:n≤65536):memoTwo[n]?.getD 0=rawTwo n:=by
 exact (memo_read (show n<65537 by omega) twoEntry).trans (twoEntry_eq n)
def cachedRawTwo (n:ℕ):ℤ:=
 if n≤65536 then memoTwo[n]?.getD 0 else twoEntry n
lemma cachedRawTwo_eq:cachedRawTwo=rawTwo:=by
 funext n
 unfold cachedRawTwo
 split
 ·exact memoTwo_eq ‹_›
 ·exact twoEntry_eq n
def memoFEntry (i:ℕ):ℤ:=
 let z:=cachedRawTwo ((i:ℤ)-65536).natAbs
 nearest (if (i:ℤ)<65536 then sc24-z else sc24+z) sc24
def memoF:Array ℤ:=Array.ofFn fun i:Fin 131073=> memoFEntry i
lemma memoF_eq {j:ℕ} (h:j≤131072):memoF[j]?.getD 0=cdfTable j:=by
 have e:memoFEntry j=cdfTable j:=by rw [memoFEntry,cachedRawTwo_eq];rfl
 exact (memo_read (show j<131073 by omega) memoFEntry).trans e
end D7Q
end
section
open Finset
namespace D7Q
structure AtNode (n:ℕ) (p:MSt):Prop where
 value:(p.v:ℤ)=dItr (2*n)
 ratio:(p.r:ℤ)=dRat (2*n)
 total:(p.s:ℤ)=rawI 0 n
lemma first_node:AtNode 0 firstState:=by
 constructor
 ·rfl
 ·rfl
 ·simp [firstState,rawI]
lemma move_node {n:ℕ} {p:MSt} (h:AtNode n p):AtNode (n+1) (moveMesh p):=by
 have e:2*(n+1)=2*n+2:=by omega
 have s:rawI 0 (n+1)=rawI 0 n+rawCell n:=by
  simp [rawI,Finset.sum_range_succ]
 have one (m:ℕ):dItr (m+1)=dItr m*dRat m/bigScale:=
  dItr.eq_2 m
 have two (m:ℕ):dRat (m+1)=dRat m*ratioStep/bigScale:=
  dRat.eq_2 m
 constructor
 ·rw [e,one (2*n+1),one (2*n),two (2*n),←h.value,←h.ratio]
  rfl
 ·rw [e,two (2*n+1),two (2*n),←h.ratio]
  rfl
 ·rw [s,rawCell,hraw,hraw,hraw,one (2*n+1),one (2*n),two (2*n),
←h.value,←h.ratio,←h.total]
  rfl
lemma general_batch {α:Type} (step:α→α) (atIndex:ℕ→α→Prop) (eval:ℕ→α→α)
  (base:∀p,eval 0 p=p)
  (stepEq:∀n p,eval (n+1) p=eval n (step p))
  (advance:∀ {n p},atIndex n p→atIndex (n+1) (step p))
  {n:ℕ} {p:α} (h:atIndex n p) (a:ℕ):atIndex (n+a) (eval a p):=by
 induction a generalizing n p with
 | zero=>rw [base];exact h
 | succ a ih=>
  rw [stepEq,Nat.add_succ,←Nat.succ_add]
  exact ih (advance h)
lemma batch_node {n:ℕ} {p:MSt} (h:AtNode n p) (a:ℕ):
  AtNode (n+a) (meshBatch a p):=
 general_batch moveMesh AtNode meshBatch (march_zero moveMesh) (march_succ moveMesh) move_node h a
lemma certify_node {n:ℕ} {p:MSt} (h:AtNode n p) (a:ℕ)
  {q:MSt} (eq:meshBatch a p=q):AtNode (n+a) q:=
 Eq.mp (congrArg (AtNode (n+a)) eq) (batch_node h a)
lemma mark_step (k:ℕ) (bound:k<32):
  meshBatch 2048 (mark k)=mark (k+1):=by
 exact markBatch ⟨k,bound⟩
lemma mark_ok (k:ℕ) (h:k≤32):AtNode (k*2048) (mark k):=by
 induction k with
 | zero=>exact first_node
 | succ k ih=>
  rw [Nat.succ_mul]
  exact certify_node (ih (by omega)) 2048 (mark_step k h)
def position (n:ℕ):MSt:=
 let k:=min (n/2048) 32
 meshBatch (n-k*2048) (mark k)
lemma position_node (n:ℕ):AtNode n (position n):=by
 let k:=min (n/2048) 32
 have h:k*2048≤n:=by unfold k;omega
 have e:=batch_node (mark_ok k (by unfold k;omega)) (n-k*2048)
 rw [Nat.add_sub_of_le h] at e
 exact e
lemma position_v (n:ℕ):((position n).v:ℤ)=dItr (2*n):=(position_node n).value
lemma position_r (n:ℕ):((position n).r:ℤ)=dRat (2*n):=(position_node n).ratio
lemma position_s (n:ℕ):((position n).s:ℤ)=rawI 0 n:=(position_node n).total
lemma full_integral:rawI 0 65536=24575999999999969422734389023:=by
 rw [←position_s]
 decide +kernel
end D7Q
end
section
open Finset
namespace D7Q
def fastHalfNat (n:ℕ):ℕ:=
 let p:=position (n/2)
 let v:=if n%2=0 then p.v else p.v*p.r/10^42
 v/10^18
def fastHalfRaw (n:ℕ):ℤ:=fastHalfNat n
lemma fastHalfRaw_eq:fastHalfRaw=hraw:=by
 funext n
 simp only [fastHalfRaw,fastHalfNat,hraw,Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat]
 by_cases h:n%2=0
 ·rw [if_pos h,position_v,show 2*(n/2)=n by omega]
 ·have step (j:ℕ):dItr j*dRat j/10^42=dItr (j+1):=by
   exact (dItr.eq_2 j).symm
  simp only [if_neg h,Int.natCast_ediv,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,position_v,
   position_r,step,show 2*(n/2)+1=n by omega]
def fastSuffix (m n:ℕ):ℕ:=
 if n< m then (position m).s - (position n).s else 0
lemma fastSuffix_eq (m n:ℕ):
  (fastSuffix m n:ℤ)=rawI n (m-n):=by
 unfold fastSuffix
 split
 ·next hn=>
  have add:rawI 0 m=rawI 0 n+rawI n (m-n):=by
   have h:=sum_range_add rawCell n (m-n)
   rw [Nat.add_sub_of_le hn.le] at h
   simpa [rawI] using h
  have pos:0≤rawI n (m-n):=by
   unfold rawI
   apply sum_nonneg
   intro i _
   rw [rawCell,←fastHalfRaw_eq]
   unfold fastHalfRaw
   positivity
  have le:(position n).s≤(position m).s:=by
   apply Int.ofNat_le.mp
   rw [position_s,position_s,add]
   exact le_add_of_nonneg_right pos
  rw [Int.natCast_sub le,position_s,position_s,add,add_sub_cancel_left]
 ·next hn=> simp [rawI,Nat.sub_eq_zero_of_le (le_of_not_gt hn)]
def fastRawTwo (n:ℕ):ℤ:=
 sc24 - ((fastSuffix 65536 n/24576:ℕ):ℤ)
lemma fastRawTwo_eq:fastRawTwo=rawTwo:=by
 funext n
 have eq (a:ℤ):
   2*sc24*a/(sc24*6*8192)=a/24576:=by
  rw [mul_comm (2*sc24) a,show sc24*6*8192=24576*(2*sc24) by ring]
  exact Int.mul_ediv_mul_of_pos_left _ _ (by decide)
 simp only [fastRawTwo,Int.natCast_ediv,fastSuffix_eq,rawTwo,eq,Nat.cast_ofNat]
def fastCdfTable (i:ℤ):ℤ:=
 let z:=fastRawTwo (i-65536).natAbs
 nearest (if i<65536 then sc24-z else sc24+z) sc24
lemma fastCdfTable_eq:fastCdfTable=cdfTable:=by
 funext i
 rw [fastCdfTable,fastRawTwo_eq]
 rfl
def fastPdfTable (i:ℤ):ℤ:=
 let v:=(position (i-65536).natAbs).v/10^18
 (((v*100000000+5*10^23)/10^24:ℕ):ℤ)
lemma fastPdfTable_eq:fastPdfTable=pdfTable:=by
 funext i
 simp only [fastPdfTable,pdfTable,nearest,Int.natCast_ediv,Nat.cast_add,Nat.cast_mul,
  Nat.cast_pow,Nat.cast_ofNat,position_v,hraw]
 rfl
def fastTab (A:ℤ→ℤ) (x:ℤ):ℤ:=
 if 8*G≤x then A 131072
 else if x≤-8*G then A 0
 else
  let y:=8192*(x+800000000).toNat
  let j:=y/100000000
  let a:=A j
  a+((A (j+1:ℕ) - a)*((y%100000000:ℕ):ℤ)).tdiv 100000000
lemma fastTab_eq:fastTab=tab:=by
 funext A x
 unfold fastTab tab
 by_cases hi:8*G≤x
 ·simp only [hi,if_true]
 by_cases lo:x≤-8*G
 ·simp only [hi,lo,if_true,if_false]
 have xp:0≤x+800000000:=by unfold G at lo;omega
 have yp:0≤8192*(x+8*G):=by unfold G at lo ⊢;omega
 simp only [hi,lo,if_false,Int.natCast_ediv,Int.natCast_mod,Nat.cast_add,Nat.cast_one,
  Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg xp,Int.tdiv_eq_ediv_of_nonneg yp,
  Int.emod_def]
 rw [mul_comm (100000000:ℤ) ((8192*(x+800000000))/100000000)]
 rfl
def fetch (k word:Nat):=(word>>>(81*k)) % 2^81
lemma fetch_first (x z:Nat):fetch 0 (x % 2^81+(z<<<81))=x % 2^81:=by
 unfold fetch
 rw [Nat.shiftLeft_eq,Nat.mul_zero,Nat.shiftRight_zero,
  Nat.add_mul_mod_self_right,Nat.mod_mod]
lemma fetch_next (x z k:Nat):fetch (k+1) (x % 2^81+(z<<<81))=fetch k z:=by
 unfold fetch
 rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_succ 81 k,Nat.add_comm (81*k),
  Nat.pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by decide),
  Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.zero_add,←Nat.shiftRight_eq_div_pow]
lemma takeWord (step:MSt→MSt) (code:MSt→Nat)
  (p:MSt) (n k:Nat) (hk:k<n):
  fetch k (slots step code n p)=code (march step k p) % 2^81:=by
 induction k generalizing n p with
 | zero=>
  cases n with
  | zero=>omega
  | succ n=>
   exact (congrArg (fetch 0) (aggregate_step step (joinWord code) n p)).trans
    ((fetch_first (code p) (slots step code n (step p))).trans
     (congrArg (fun u=>code u % 2^81) (march_zero step p).symm))
 | succ k ih=>
  cases n with
  | zero=>omega
  | succ n=>
   exact (congrArg (fetch (k+1)) (aggregate_step step (joinWord code) n p)).trans
    ((fetch_next (code p) (slots step code n (step p)) k).trans
     ((ih (step p) n (by omega)).trans
      (congrArg (fun u=>code u % 2^81) (march_succ step k p).symm)))
lemma fields (p a b:Nat) (hp:p<2^27) (ha:a<2^27) (hb:b<2^27):
  let u:=p+2^27*(a+2^27*b)
  u<2^81∧u % 2^27=p∧(u>>>27)%2^27=a∧(u>>>54)%2^27=b:=by
 dsimp only
 rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
  show 2^54=(2:Nat)^27*2^27 by decide,←Nat.div_div_eq_div_mul,
  Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hp,Nat.zero_add,
  Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add,
  Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
  Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
 exact ⟨by omega,rfl,rfl,rfl⟩
def laneP (p:MSt):=((p.v/10^18)*100000000+5*10^23)/10^24
def tailUnits (p:MSt):=(24575999999999969422734389023 - p.s)/24576
def laneLo (p:MSt):=(tailUnits p*100000000+10^24)/(2*10^24)
def laneHi (p:MSt):=((2*10^24-tailUnits p)*100000000+10^24)/(2*10^24)
lemma halfCap (n:ℕ) (hn:n≤65536):(position n).v/10^18≤10^24:=by
 have a:=(abs_le.mp (halfRaw_error (2*n) (by omega))).2
 have b:=DM.phi_cap (hnod (2*n))
 have c:(hraw (2*n):ℝ)≤10^24:=by
  have bound:sVal (hraw (2*n))≤2/10^20+4/10:=
   (sub_le_iff_le_add.mp a).trans (add_le_add le_rfl b)
  unfold sVal at bound
  linarith only [bound]
 have d:hraw (2*n)≤(10:ℤ)^24:=by exact_mod_cast c
 rw [hraw,←position_v] at d
 exact_mod_cast d
lemma tailCap (p:MSt):tailUnits p≤10^24:=by
 unfold tailUnits
 omega
lemma encoded_ok (n:ℕ) (hn:n≤65536):
  let p:=position n
  encoded p<2^81∧encoded p % 2^27=laneP p∧
   (encoded p>>>27)%2^27=laneLo p∧(encoded p>>>54)%2^27=laneHi p:=by
 have h:=halfCap n hn
 have q:=tailCap (position n)
 exact fields (laneP (position n)) (laneLo (position n)) (laneHi (position n))
  (by unfold laneP;omega) (by unfold laneLo;omega) (by unfold laneHi;omega)
lemma blob_index {k:ℕ} (hk:k<32):blobs k=blob k:=by
 have gen (f:ℕ→ℕ) (i:ℕ) (h:i<32):
   (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then f 0 else f 1) else (if i<3 then f 2 else f 3)) else (if i<6 then (if i<5 then f 4 else f 5) else (if i<7 then f 6 else f 7))) else (if i<12 then (if i<10 then (if i<9 then f 8 else f 9) else (if i<11 then f 10 else f 11)) else (if i<14 then (if i<13 then f 12 else f 13) else (if i<15 then f 14 else f 15)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then f 16 else f 17) else (if i<19 then f 18 else f 19)) else (if i<22 then (if i<21 then f 20 else f 21) else (if i<23 then f 22 else f 23))) else (if i<28 then (if i<26 then (if i<25 then f 24 else f 25) else (if i<27 then f 26 else f 27)) else (if i<30 then (if i<29 then f 28 else f 29) else (if i<31 then f 30 else f 31)))))=f i:=by
  interval_cases i<;>rfl
 exact gen blob k hk
lemma stateAt (x:ℕ) (h:x≤65536):
  (if x=65536 then encoded (mark 32) else slot blobs x)=encoded (position x):=by
 split
 ·next e=>
  subst x
  have m:position 65536=mark 32:=march_zero moveMesh _
  rw [m]
 ·next e=>
  have k:x/2048<32:=by omega
  have t:=takeWord moveMesh encoded (mark (x/2048)) 2048 (x%2048) (by omega)
  have r:position x=march moveMesh (x%2048) (mark (x/2048)):=by
   dsimp only [position]
   rw [min_eq_left k.le,show x-(x/2048)*2048=x%2048 by omega]
   rfl
  rw [D7Q.slotE,blob_index k]
  exact t.trans ((congrArg (fun u=>encoded u % 2^81) r.symm).trans
   (Nat.mod_eq_of_lt (encoded_ok x h).1))
lemma tailUnits_ok (n:ℕ) (hn:n≤65536):
  fastRawTwo n=sc24 - (tailUnits (position n):ℤ):=by
 have h:(position 65536).s=24575999999999969422734389023:=by
  apply Int.ofNat_inj.mp
  rw [position_s,full_integral]
  rfl
 have e:fastSuffix 65536 n=24575999999999969422734389023 - (position n).s:=by
  unfold fastSuffix
  split
  ·rw [h]
  ·next he=>rw [show n=65536 by omega,h,Nat.sub_self]
 rw [fastRawTwo,e]
 rfl
lemma cdfWord (j:ℕ) (hj:j≤131072):getC blobs j=cdfTable j:=by
 let x:=((j:ℤ)-65536).natAbs
 have hb:x≤65536:=by unfold x;omega
 have hx:(if j<65536 then 65536-j else j-65536)=x:=by
  unfold x;split<;>omega
 have hh:=tailCap (position x)
 rw [←fastCdfTable_eq]
 dsimp only [getC,fastCdfTable]
 rw [hx,stateAt x hb,tailUnits_ok x hb]
 by_cases h:j<65536
 ·have hj':(j:ℤ)<65536:=by omega
  simp only [if_pos h,if_pos hj',(encoded_ok x hb).2.2.1,sub_sub_cancel]
  change (laneLo (position x):ℤ)=_
  simp only [laneLo,Int.natCast_ediv,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
   nearest,sc24,G]
 ·have hj':¬ (j:ℤ)<65536:=by omega
  simp only [if_neg h,if_neg hj',(encoded_ok x hb).2.2.2]
  have le:tailUnits (position x)≤2*10^24:=by omega
  have ev:sc24+(sc24-(tailUnits (position x):ℤ))=
    2*10^24-(tailUnits (position x):ℤ):=by unfold sc24;ring
  rw [ev]
  change (laneHi (position x):ℤ)=_
  simp only [laneHi,Int.natCast_ediv,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Int.natCast_sub le,
   Nat.cast_ofNat,nearest,sc24,G]
lemma pdfWord (j:ℕ) (hj:j≤131072):getP blobs j=pdfTable j:=by
 let x:=((j:ℤ)-65536).natAbs
 have hb:x≤65536:=by unfold x;omega
 have hx:(if j<65536 then 65536-j else j-65536)=x:=by
  unfold x;split<;>omega
 rw [←fastPdfTable_eq]
 dsimp only [getP]
 rw [hx,stateAt x hb,(encoded_ok x hb).2.1]
 rfl
lemma interp_ok (f:ℕ→ℤ) (g:ℤ→ℤ)
  (e:∀j:ℕ,j≤131072→f j=g j):interp f=tab g:=by
 funext x
 rw [←fastTab_eq]
 unfold interp fastTab
 rw [show 8*G=(800000000:ℤ) by decide,show -8*G=(-800000000:ℤ) by decide]
 split
 ·exact e _ (by decide)
 ·next hi=>
  split
  ·exact e _ (by decide)
  ·next lo=>
   have l:8192*(x+800000000).toNat/100000000<131072:=by omega
   dsimp only
   rw [e _ l.le,e _ l]
   rfl
namespace RawCache
lemma read (f:MSt→ℕ) (n:ℕ) (hn:n<65536)
  (hc:f (position n)<2^81):
  slot (original f) n=f (position n):=by
 have hk:n/2048<32:=by omega
 have h:=takeWord moveMesh f (mark (n/2048)) 2048 (n%2048) (by omega)
 have he:position n=march moveMesh (n%2048) (mark (n/2048)):=by
  dsimp only [position]
  rw [min_eq_left hk.le,show n-(n/2048)*2048=n%2048 by omega]
  rfl
 rw [D7Q.slotE]
 exact h.trans ((congrArg (fun u=>f u % 2^81) he.symm).trans (Nat.mod_eq_of_lt hc))
lemma halfCapAny (n:ℕ) (hn:n≤131072):fastHalfNat n≤10^24:=by
 have a:=(abs_le.mp (halfRaw_error n hn)).2
 have b:=DM.phi_cap (hnod n)
 have c:(hraw n:ℝ)≤10^24:=by
  have bound:sVal (hraw n)≤2/10^20+4/10:=
   (sub_le_iff_le_add.mp a).trans (add_le_add le_rfl b)
  unfold sVal at bound
  linarith only [bound]
 have d:hraw n≤(10:ℤ)^24:=by exact_mod_cast c
 rw [←fastHalfRaw_eq,fastHalfRaw] at d
 exact_mod_cast d
end RawCache
open RawCache
lemma smallQ2_eq:smallQ2=rawTwo:=by
 rw [←fastRawTwo_eq]
 funext n
 unfold smallQ2 smallQ2Nat
 by_cases h:n<65536
 ·rw [if_pos h,cacheQ_eq,read laneQ n h (by unfold laneQ;omega),tailUnits_ok n h.le]
  change ((10^24 - tailUnits (position n):ℕ):ℤ)=_
  rw [Int.natCast_sub (tailCap _),Nat.cast_pow,Nat.cast_ofNat]
  rfl
 ·rw [if_neg h,fastRawTwo,fastSuffix,if_neg h]
  rfl
lemma smallPNat_eq:smallPNat=fastHalfNat:=by
 funext n
 by_cases h:n/2<65536
 ·have hc:=halfCapAny n (by omega)
  have hc':fastHalfNat n<2^81:=by omega
  by_cases e:n%2=0
  ·simp only [smallPNatE,h,e,if_true,cacheE_eq]
   rw [fastHalfNat,if_pos e] at hc' ⊢
   exact read laneE _ h hc'
  ·simp only [smallPNatE,h,e,if_true,if_false,cacheO_eq]
   rw [fastHalfNat,if_neg e] at hc' ⊢
   exact read laneO _ h hc'
 ·have hp:position (n/2)=meshBatch (n/2-65536) (mark 32):=by
   unfold position
   rw [min_eq_right (show 32≤n/2/2048 by omega)]
  by_cases e:n%2=0<;>
   simp only [smallPNatE,fastHalfNat,h,hp,e,if_false,if_true,laneE,laneO]
lemma smallP_eq:smallP=hraw:=by
 rw [←fastHalfRaw_eq]
 unfold smallP
 rw [smallPNat_eq]
 rfl
end D7Q
end
section
namespace D7Q.Stp
def Values (f g : ℕ → ℤ) (lo bits m : ℕ) : Prop :=
  ∀ j, j < m → read bits j 0 = rounded (sSpec f (lo+j)) ∧
    read bits j 1 = rounded (sSpec g (lo+j))
lemma check_ok (f g:ℕ→ℤ) (lo bits:ℕ) (a b:ℤ) (m:ℕ)
  (bound:lo+m≤65536)
  (h:check f g lo bits a b m (sSpec f (lo+m)) (sSpec g (lo+m))=true):
  a=sSpec f lo∧b=sSpec g lo∧Values f g lo bits m:=by
 induction m with
 | zero=>
  simp only [Nat.add_zero,check,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.symm,h.2.symm,fun j hj=>by omega⟩
 | succ m ih=>
  have hn:lo+m<65536:=by omega
  rw [check,←Nat.add_assoc,←suffixSpec_step f _ hn,←suffixSpec_step g _ hn] at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨ea,eb,p⟩:=ih hn.le h.2
  refine ⟨ea,eb,?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
  ·exact h.1
  ·exact p j lt
def Boundary (d:Data) (f g:ℕ→ℤ) (r:ℕ):Prop:=
 d.first r=sSpec f (width*r)∧d.second r=sSpec g (width*r)
lemma one_block (d:Data) (f g:ℕ→ℤ) (r:ℕ) (hr:r<128)
  (checked:d.test f g r=true) (upper:Boundary d f g (r+1)):
  Boundary d f g r∧Values f g (width*r) (d.code r) width:=by
 unfold Data.test at checked
 rw [upper.1,upper.2,Nat.mul_succ] at checked
 obtain ⟨ha,hb,hv⟩:=check_ok f g _ _ _ _ _ (by unfold width;omega) checked
 exact ⟨⟨ha,hb⟩,hv⟩
lemma boundaries (d:Data) (f g:ℕ→ℤ) (fin:d.first 128=0∧d.second 128=0)
  (cert:∀i,i<128→d.test f g i=true) (r:ℕ) (hr:r≤128):
  Boundary d f g r:=by
 suffices ∀s,s≤128→Boundary d f g (128-s) by
  simpa only [Nat.sub_sub_self hr] using this (128-r) (by omega)
 intro s h
 induction s with
 | zero=> simpa [Boundary,width,sSpec] using fin
 | succ s ih=>
  have next:=ih (by omega)
  rw [show 128-s=128-(s+1)+1 by omega] at next
  exact (one_block d f g _ (by omega) (cert _ (by omega)) next).1
lemma sound (d:Data) (f g:ℕ→ℤ) (fin:d.first 128=0∧d.second 128=0)
  (cert:∀i,i<128→d.test f g i=true) (n:ℕ):
  d.get 0 n=rounded (sSpec f n)∧d.get 1 n=rounded (sSpec g n):=by
 by_cases hn:n<65536
 ·have hr:n/width<128:=by unfold width;omega
  have h:=boundaries d f g fin cert (n/width+1) hr
  have v:=(one_block d f g _ hr (cert _ hr) h).2 (n%width) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at v
  simpa only [Data.get,if_pos hn] using v
 ·simp only [Data.get,if_neg hn,sSpec,Nat.sub_eq_zero_of_le (le_of_not_gt hn),
   Finset.range_zero,Finset.sum_empty]
  decide
def LyC (d:ℕ) (q:ℕ→ℕ→ℤ):Prop:=
 ∀k,1≤k→k≤d→q k=rGrid d k
private lemma level_eq (d:ℕ) (lo:4≤d) (k n:ℕ):
  rounded (sSpec (recC d (rGrid (d-1)) k) n)=rGrid d k n:=by
 match d with
 | d+3=>
  rw [rGrid]
  rfl
lemma higherCell_sound (d:ℕ) (lo:4≤d) (hi:d≤7)
  (q:ℕ→ℕ→ℤ) (prev:LyC (d-1) q)
  (grid:Data) (k l:ℕ) (ka:1≤k) (kb:k≤d) (la:1≤l) (lb:l≤d)
  (fin:grid.first 128=0∧grid.second 128=0)
  (cert:∀i,i<128→
   grid.test (hCel q smallP d k) (hCel q smallP d l) i=true):
  grid.get 0=rGrid d k∧grid.get 1=rGrid d l:=by
 have hq:∀k,1≤k→k<d→q k=rGrid (d-1) k:=
  fun k hk lt=>prev k hk (by omega)
 have h:=sound grid _ _ fin cert
 rw [higherCell_eq smallP_eq d lo hi hq k ka kb,
  higherCell_eq smallP_eq d lo hi hq l la lb] at h
 exact ⟨funext fun n=>(h n).1.trans (level_eq d lo k n),
     funext fun n=>(h n).2.trans (level_eq d lo l n)⟩
lemma layer3_correct (a:grid3.get 0=rGrid 3 2) (b:grid3.get 1=rGrid 3 3):
  LyC 3 layer3:=by
 intro k hk hu
 interval_cases k
 ·exact funext fun n=>(rawGrid_one 3 (by decide) n).symm
 ·exact a
 ·exact b
lemma layer4_correct (prev : LyC 3 layer3)
    (a : ∀ i, i < 128 → run4k2 i = true)
    (b : ∀ i, i < 128 → run4k4 i = true) :
    LyC 4 layer4 := by
  have x := higherCell_sound 4 (by decide) (by decide) layer3 prev grid4k2 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) a
  have y := higherCell_sound 4 (by decide) (by decide) layer3 prev grid4k4 4 1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) b
  intro k hk hu
  interval_cases k
  · exact funext fun n => (rawGrid_one 4 (by decide) n).symm
  · exact x.1
  · exact x.2
  · exact y.1
end D7Q.Stp
end
section
open Finset DC DM
namespace D7Q
def tabMemo (A:Array ℤ) (x:ℤ):=tab (fun i=>A[i.toNat]?.getD 0) x
def makeTable (f:ℤ→ℤ):Array ℤ:=Array.ofFn fun i:Fin 131073=>f i.val
lemma tabMemo_eq {A:Array ℤ} {f:ℤ→ℤ}
  (h:∀ {j:ℕ},j ≤ 131072 → A[j]?.getD 0=f j):
  tabMemo A=tab f:=by
 have eq (i:ℤ) (l:0≤ i) (r:i≤131072):
   A[i.toNat]?.getD 0=f i:=by
  rw [h (by omega),Int.toNat_of_nonneg l]
 funext x
 unfold tabMemo tab
 split
 ·exact eq _ (by decide) (by decide)
 split
 ·exact eq _ (by decide) (by decide)
 next hi lo=>
  let y:=8192*(x+8*G)
  let j:=y.tdiv G
  have l:0≤y:=by unfold y;unfold G at*;omega
  have jl:0≤j:=by
   rw [show j=y/G from Int.tdiv_eq_ediv_of_nonneg l]
   exact Int.ediv_nonneg l (by decide)
  have jh:j<131072:=by
   have ub:y<131072*G:=by unfold y;unfold G at*;omega
   rw [show j=y/G from Int.tdiv_eq_ediv_of_nonneg l]
   unfold G at*
   omega
  dsimp only
  rw [eq _ jl (by omega),eq (j+1) (by omega) (by omega)]
lemma make_lookup (f:ℤ→ℤ):tabMemo (makeTable f)=tab f:=by
 apply tabMemo_eq
 intro j h
 rw [makeTable,Array.getElem?_ofFn,dif_pos (show j<131073 by omega)]
 rfl
lemma cached_cdf:tabMemo memoF=tab cdfTable:=tabMemo_eq memoF_eq
lemma cached_pdf:tabMemo memoP=tab pdfTable:=tabMemo_eq memoP_eq
def cuts (w:Wit) (i:Kind) (c:Bool):=
 bisect (tabMemo memoF) (target w i c+if c then 5 else -5) 28 (-G) G
lemma cuts_eq:cuts=endpoints:=by
 funext w i c
 unfold cuts endpoints
 rw [cached_cdf]
def centerZ (w:Wit) (i:Kind):=(cuts w i true).2
def thresholdFn (w:Wit) (i j:Kind):ℤ→ℤ:=
 let l:=certifiedLine i.degree j.degree
 loT l.A l.B (cuts w j false).1
def lowers (w:Wit) (i:Kind):ℤ→ℤ:=
 let fs:=kinds.map (thresholdFn w i)
 fun z=>fs.foldr (fun f u=> min (f z) u) (50*G)
lemma centerZ_eq:centerZ=vInt:=by
 funext w i
 rw [centerZ,vInt,cuts_eq]
lemma thresholdFn_eq:thresholdFn=tInt:=by
 funext w i j
 rw [thresholdFn,cuts_eq]
 rfl
lemma lowers_eq:lowers=commonU:=by
 funext w i z
 rw [lowers,thresholdFn_eq]
 simp only [List.foldr_map]
 rfl
end D7Q
end
section
open Finset
namespace D7Q
abbrev RawLookup:=ℕ→ℕ→ℤ
def memoPrev (d:ℕ) (root:ℤ) (p:RawLookup) (k j:ℕ):ℤ:=
 if k=0 then sc24 else if d≤k then 0
 else resE (p k) (j*root)
def memoProduct (d:ℕ) (root:ℤ) (p:RawLookup) (k j:ℕ):ℤ:=
 (d:ℤ)*cachedHalfRaw j*(memoPrev d root p (k-1) j - memoPrev d root p k j)
def memoCell (d:ℕ) (root:ℤ) (p:RawLookup) (k n:ℕ):ℤ:=
 memoProduct d root p k (2*n)+4*memoProduct d root p k (2*n+1)+
 memoProduct d root p k (2*n+2)
lemma memoCell_eq (d:ℕ) (p:RawLookup) (k:ℕ):
  memoCell d (scaledRoot d) p k=recC d p k:=by
 funext n
 simp only [memoCell,memoProduct,cachedHalfRaw_eq]
 rfl
def roundSuffix (z:ℤ):=sc24 - z/(sc24*6*8192)
def memoColumn (d:ℕ) (root:ℤ) (p:RawLookup) (k:ℕ):Array ℤ:=
 (memoSuffixArray (memoCell d root p k)).map roundSuffix
lemma suffixRead_round (f:ℕ→ℤ) (n:ℕ):
  suffixRead ((memoSuffixArray f).map roundSuffix) n=roundSuffix (memoSuffix f n):=by
 have h:=suffixBuild_spec f 65536 #[] (by simp) (fun _ l r=>by omega)
  (min n 65536) (min_le_right ..)
 rw [show sSpec f 65536=0 by simp [sSpec],
  show 65536-min n 65536=65536-n by omega] at h
 unfold memoSuffix suffixRead memoSuffixArray
 rw [Array.getElem?_map,h]
 rfl
lemma memoColumn_eq (d:ℕ) (p:RawLookup) (k n:ℕ):
  suffixRead (memoColumn d (scaledRoot d) p k) n=nextLevel d p k n:=by
 rw [memoColumn,memoCell_eq,suffixRead_round,memoSuffix_eq]
 rfl
structure RawLayer where
 read:RawLookup
def layerOf (d:ℕ) (root:ℤ) (p:RawLookup) (data:Array (Array ℤ)):
  RawLayer:=
 ⟨fun k n=> match data[k]? with
  | some a=> suffixRead a n
  | none=> suffixRead (memoColumn d root p k) n⟩
def nextLayer (d:ℕ) (p:RawLayer):RawLayer:=
 let r:=scaledRoot d
 layerOf d r p.read (Array.ofFn fun k:Fin (d+1)=> memoColumn d r p.read k)
lemma nextLayer_eq (d:ℕ) (p:RawLayer):
  (nextLayer d p).read=nextLevel d p.read:=by
 funext k n
 simp only [nextLayer,layerOf,Array.getElem?_ofFn]
 by_cases h:k<d+1
 ·rw [dif_pos h]
  exact memoColumn_eq d p.read k n
 ·rw [dif_neg h]
  exact memoColumn_eq d p.read k n
def buildLayer:ℕ→RawLayer
 | 0 | 1=>⟨fun _ _=>0⟩
 | 2=>⟨fun k=> if k=1 then fun _=> sc24 else cachedRawTwo⟩
 | d+3=>nextLayer (d+3) (buildLayer (d+2))
lemma buildLayer_eq (d:ℕ):(buildLayer d).read=rGrid d:=by
 match d with
 | 0 | 1=>rfl
 | 2=>
  simp only [buildLayer,rGrid,cachedRawTwo_eq]
 | d+3=>
  rw [buildLayer,nextLayer_eq,buildLayer_eq (d+2),rGrid]
def memoLayer2:=buildLayer 2
def memoLayer3:=nextLayer 3 memoLayer2
def memoLayer4:=nextLayer 4 memoLayer3
def memoLayer5:=nextLayer 5 memoLayer4
def memoLayer6:=nextLayer 6 memoLayer5
def memoLayer7:=nextLayer 7 memoLayer6
def memoRawGrid (d:ℕ):RawLookup:=
 match d with
 | 2=> memoLayer2.read
 | 3=> memoLayer3.read
 | 4=> memoLayer4.read
 | 5=> memoLayer5.read
 | 6=> memoLayer6.read
 | 7=> memoLayer7.read
 | n=>(buildLayer n).read
lemma memoRawGrid_eq:memoRawGrid=rGrid:=by
 funext d
 have h:memoRawGrid d=(buildLayer d).read:=by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8=>rfl
 exact h.trans (buildLayer_eq d)
end D7Q
end
section
open DC DM
namespace D7Q
def sameKind (i j:Kind):=i.degree==j.degree && i.level==j.level && i.flag==j.flag
def retrieve {α:Type} (f:Kind→α):List (Kind×α)→Kind→α
 | [],i=>f i
 | (j,x)::l,i=> if sameKind i j then x else retrieve f l i
def cached {α:Type} (f:Kind→α):=
 retrieve f (kinds.map (fun i=>(i,f i)))
lemma cached_eq {α:Type} (f:Kind→α):cached f=f:=by
 suffices ∀l:List Kind,retrieve f (l.map (fun i=>(i,f i)))=f from this kinds
 intro l
 induction l with
 | nil=>rfl
 | cons j l ih=>
  funext i
  rw [List.map_cons,retrieve,ih]
  split
  ·next h=>
   have e:i=j:=by
    cases i;cases j
    simp [sameKind] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩:=h
    rfl
   rw [e]
  ·rfl
def bufferedRow (i:Kind):TableRow i:=
 let d:=i.degree
 let k:=nodeK i
 ⟨tabMemo (makeTable (reflectQ (d-1) (memoRawGrid (d-1)) k)),
  tabMemo (makeTable (reflectL d (memoRawGrid d) k)),certifiedC d⟩
def bufferedProgram:Program where
 F:=tabMemo memoF
 P:=tabMemo memoP
 row:=bufferedRow
 line:=certifiedLine
lemma buffered_eq:bufferedProgram=computed.program:=by
 have rowEq:bufferedRow=computed.row:=by
  funext i
  simp only [bufferedRow,memoRawGrid_eq,make_lookup]
  rfl
 rw [bufferedProgram,rowEq,cached_cdf,cached_pdf]
 rfl
def chargeFn (P:Program) (i:Kind):Kind→ℤ→ℤ→ℤ:=
 let r:=P.row i
 let F:=P.F
 fun j=>directedInt i j F r.Q r.B r.c
def charges:=cached (chargeFn bufferedProgram)
def bufferedCost (w:Wit) (i j:Kind):ℤ→ℤ:=
 let T:=thresholdFn w i j
 let U:=lowers w i
 let D:=charges i j
 fun z=>D (U z) (T z)
lemma bufferedCost_eq (w:Wit) (i j:Kind):
  bufferedCost w i j=computed.program.cost (runInput w) i j:=by
 rw [bufferedCost,charges,cached_eq,buffered_eq,lowers_eq,thresholdFn_eq]
 funext z
 simp only [chargeFn,Program.cost,Program.t,tInt,runInput,Data.program]
def bufC (w:Wit) (i j:Kind):=
 accum (tabMemo memoP) (bufferedCost w i j) (centerZ w i)
lemma bufferedColumn_eq:bufC=column computed:=by
 funext w i j
 rw [bufC,cached_pdf,centerZ_eq,bufferedCost_eq]
 rfl
def bufferedCheck:Bool:=allPaired (bandTest bufC) grid sampled
lemma bufferedCheck_eq:bufferedCheck=calculation:=by
 rw [bufferedCheck,bufferedColumn_eq]
 rfl
end D7Q
end
section
open DC DM Finset
namespace D7Q
def runCorr (m:ℕ) (F Q:ℤ→ℤ) (d c u t:ℤ):ℕ→ℤ→ℤ→ℤ
 | 0,_,total=>total
 | n+1,fb,total=>
  let a:=point m u t n
  let fa:=F a
  let mass:=max 0 (fb-fa-4)
  let v:=if mass=0 then 0 else product (max 0 (Q (argument d c u a)-6)) mass
  runCorr m F Q d c u t n fa (total+v)
lemma runCorr_eq (m:ℕ) (F Q:ℤ→ℤ) (d c u t:ℤ) (n:ℕ) (s:ℤ):
  runCorr m F Q d c u t n (F (point m u t n)) s=
   s+∑ i∈range n,piece F Q d c u (point m u t i) (point m u t (i+1)):=by
 induction n generalizing s with
 | zero=> simp [runCorr]
 | succ n ih=>
  rw [runCorr,Finset.sum_range_succ]
  rw [ih]
  unfold piece
  split
  ·next h=>
   rw [h,show ∀b,product b 0=0 by intro b;simp [product]]
   omega
  ·omega
end D7Q
end
section
open DC DM
namespace D7Q
abbrev Direction:=Kind×Kind
def active (e:Direction):Bool:=
 !decide (e.1.degree=2∧(nodeK e.1≠0∨e.2.degree=2))
lemma inactive_cost (w:Wit) (i j:Kind) (h:active (i,j)=false):
  bufC w i j=0:=by
 simp only [active,Bool.not_eq_false',decide_eq_true_eq] at h
 have hz:bufferedCost w i j=fun _=>0:=by
  funext z
  simp only [bufferedCost,charges,cached_eq,chargeFn,directedInt,if_pos h]
 rw [bufC,hz]
 have zero:raised 0 0=0:=by decide
 have z (a:ℤ):raised a 0=0:=by simpa only [raised,mul_zero] using zero
 simp [accum,weight,z]
end D7Q
end
section
open DM DC Finset
namespace D7Q
lemma total_eq (f:ℕ→ℤ) (n:ℕ) (a:ℤ):
  addThese f n a=a+∑ i∈range n,f i:=by
 induction n generalizing a with
 | zero=> simp [addThese]
 | succ n ih=>
  rw [addThese,ih,Finset.sum_range_succ]
  omega
lemma plain_sum (w:Wit) (i j:Kind)
  (act:active (i,j)=true) (k:nodeK i=0)
  (X V:ℤ) (hx:(cuts w j false).1=X) (hv:(cuts w i true).2=V):
  bufC w i j=
   addThese (term0 blobs (certifiedLine i.degree j.degree).A
    (certifiedLine i.degree j.degree).B X V) 700 0:=by
 have off:¬ (i.degree=2∧(nodeK i≠0∨j.degree=2)):=by
  simpa only [active,Bool.not_eq_true',decide_eq_false_iff_not] using act
 have eq:bufferedCost w i j=
   fun z=>G - tab cdfTable (thresholdFn w i j z)+2:=by
  funext z
  simp only [bufferedCost,charges,cached_eq,chargeFn,directedInt,if_neg off,if_pos k,
   bufferedProgram,cached_cdf]
 rw [bufC,eq,cached_pdf,total_eq,zero_add,centerZ,hv,accum]
 apply Finset.sum_congr rfl
 intro n _
 rw [term0]
 simp only [interp_ok _ _ cdfWord,interp_ok _ _ pdfWord]
 unfold weight thresholdFn
 rw [hx]
 rfl
end D7Q
end
section
open DC DM
namespace D7Q.Common
lemma bisect_inside (f:ℤ→ℤ) (p:ℤ) (n:ℕ) (a b:ℤ) (h:a≤b):
  a≤(bisect f p n a b).1∧(bisect f p n a b).1≤b:=by
 induction n generalizing a b with
 | zero=>exact ⟨le_rfl,h⟩
 | succ n ih=>
  rw [bisect]
  split
  ·exact ⟨le_rfl,h⟩
  ·dsimp only
   split
   ·have e:=ih (a+(b-a)/2) b (by omega)
    exact ⟨le_trans (by omega) e.1,e.2⟩
   ·have e:=ih a (a+(b-a)/2) (by omega)
    exact ⟨e.1,le_trans e.2 (by omega)⟩
lemma bisect_mono (f:ℤ→ℤ) (p q:ℤ) (h:p≤q) (n:ℕ) (a b:ℤ):
  (bisect f p n a b).1≤(bisect f q n a b).1:=by
 induction n generalizing a b with
 | zero=>exact le_rfl
 | succ n ih=>
  rw [bisect,bisect]
  split
  ·exact le_rfl
  ·dsimp only
   split
   ·next hp=>rw [if_pos (lt_of_lt_of_le hp h)];exact ih _ _
   ·split
    ·exact (bisect_inside f p n a (a+(b-a)/2) (by omega)).2.trans
      (bisect_inside f q n (a+(b-a)/2) b (by omega)).1
    ·exact ih _ _
lemma x_le (w:Wit) (j:Kind):
  (cuts w ⟨7,3,false⟩ false).1≤(cuts w j false).1:=by
 unfold cuts
 apply bisect_mono
 have h:(⟨7,3,false⟩:Kind).offset w=0:=by
  simp only [Kind.offset,show (⟨7,3,false⟩:Kind).amplitude=0 by decide,zero_mul]
 simp only [D7Q.target,h,Bool.false_eq_true,false_and,if_false]
 omega
lemma representative (j:ℕ) (hj:2≤j) (hj':j≤7):
  ∃k∈kinds,k.degree=j∧k.amplitude=0:=by
 have e:∀t:Fin 6,∃k∈kinds,k.degree=t.val+2∧k.amplitude=0:=by decide +kernel
 simpa only [Nat.sub_add_cancel hj] using e ⟨j-2,by omega⟩
set_option maxHeartbeats 1200000 in
lemma coefficients:∀d:Fin 5,∀j:Fin 6,
  let l:=line (d.val+3) (j.val+2)
  let c:=certifiedLine (d.val+3) (j.val+2)
  let b:=line (d.val+3) 7
  l=(c.A,c.B)∧2≤l.1∧
   l.1-b.1≤l.2-b.2∧7*(l.2-b.2)≤10*(l.1-b.1):=by decide +kernel
lemma facts (d j:ℕ) (hd:3≤d) (hd':d≤7) (hj:2≤j) (hj':j≤7):
  let l:=line d j
  let c:=certifiedLine d j
  let b:=line d 7
  l=(c.A,c.B)∧2≤l.1∧
   l.1-b.1≤l.2-b.2∧7*(l.2-b.2)≤10*(l.1-b.1):=by
 have e:=coefficients ⟨d-3,by omega⟩ ⟨j-2,by omega⟩
 dsimp only at e
 rw [Nat.sub_add_cancel hd,Nat.sub_add_cancel hj] at e
 exact e
lemma threshold_eq (w:Wit) (i j:Kind) (hd:3≤ i.degree)
  (hd':i.degree≤7) (hj:j∈kinds) (a:ℤ):
  threshold i.degree j.degree (cuts w j false).1 a=thresholdFn w i j a:=by
 rw [threshold,(facts _ _ hd hd' (kind_dim hj).1 (kind_dim hj).2).1]
 rfl
lemma intercept_mono (A x y:ℤ) (hA:2≤A) (h:x≤y):
  (A - 2*ipSign x)*x≤(A - 2*ipSign y)*y:=by
 unfold ipSign
 split<;> split<;>nlinarith
lemma threshold_mono (d j:ℕ) (hd:3≤d) (hd':d≤7) (hj:2≤j) (hj':j≤7)
  (x y a:ℤ) (h:x≤y):threshold d j x a≤threshold d j y a:=by
 unfold threshold
 dsimp only
 exact sub_le_sub (Int.tdiv_le_tdiv (by decide)
  (sub_le_sub (intercept_mono _ _ _ (facts d j hd hd' hj hj').2.1 h) le_rfl)) le_rfl
lemma last_best (d j:ℕ) (hd:3≤d) (hd':d≤7) (hj:2≤j) (hj':j≤7)
  (x a:ℤ) (hz:a≤x) (hp:10*a≤7*x):
  threshold d 7 x a≤threshold d j x a:=by
 obtain ⟨h,k⟩:=(facts d j hd hd' hj hj').2.2
 have p:=mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hz)
 have q:=mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp)
 unfold threshold
 dsimp only
 refine sub_le_sub (Int.tdiv_le_tdiv (by decide) ?_) le_rfl
 linarith only [p,q]
lemma six_le (d j:ℕ) (hj:2≤j) (hj':j≤7) (x a:ℤ):
  six d x a≤threshold d j x a:=by
 interval_cases j<;> simp [six,last]
lemma minimum_six (d:ℕ) (hd:3≤d) (hd':d≤7) (x a:ℤ):
  minimum d x a=six d x a:=by
 unfold minimum
 split
 ·next h=>
  apply le_antisymm
  ·have e (j:ℕ) (l:2≤j) (r:j≤7):last d x a≤threshold d j x a:=
    (min_le_left ..).trans (last_best d j hd hd' l r x a h.1 h.2)
   unfold six
   iterate 5
    refine le_min (e _ (by decide) (by decide)) ?_
   exact le_rfl
  ·exact le_min (six_le _ _ (by decide) (by decide) _ _)
    (by simp [six,last])
 ·rfl
lemma minimum_eq (w:Wit) (i:Kind) (hd:3≤ i.degree) (hd':i.degree≤7) (a:ℤ):
  minimum i.degree (cuts w ⟨7,3,false⟩ false).1 a=lowers w i a:=by
 let x:=(cuts w ⟨7,3,false⟩ false).1
 rw [minimum_six _ hd hd',lowers_eq]
 have upper (j:ℕ) (l:2≤j) (r:j≤7):commonU w i a≤threshold i.degree j x a:=by
  obtain ⟨k,hk,e,b⟩:=representative j l r
  have q:=commonU_le w i a hk
  have xc:(cuts w k false).1=x:=by
   simp only [x,cuts,target,Kind.offset,show (⟨7,3,false⟩:Kind).amplitude=0 by decide,
    b,zero_mul,Bool.false_eq_true,false_and,if_false]
  rw [←thresholdFn_eq,←threshold_eq _ _ _ hd hd' hk,xc,e] at q
  exact q
 apply le_antisymm
 ·suffices ∀l:List Kind,l⊆kinds→six i.degree x a≤
    l.foldr (fun j b=> min (tInt w i j a) b) (50*G) from this kinds (by intro k h;exact h)
  intro l
  induction l with
  | nil=>exact fun _=>by simp [six,last,G]
  | cons j l ih=>
   intro h
   have hj:j∈kinds:=h (by simp)
   obtain ⟨p,q⟩:=kind_dim hj
   refine le_min ?_ (ih ?_)
   ·rw [←thresholdFn_eq,←threshold_eq _ _ _ hd hd' hj]
    exact (six_le _ _ p q _ _).trans (threshold_mono _ _ hd hd' p q _ _ _ (x_le w j))
   ·intro k hk
    exact h (List.mem_cons_of_mem _ hk)
 ·unfold six last
  iterate 6
   refine le_min (upper _ (by decide) (by decide)) ?_
  unfold commonU kinds
  simp only [List.foldr_cons,List.foldr_nil,min_le_iff,G]
  simp
end D7Q.Common
end
section
open DC DM Finset
namespace D7Q.Across
open Stp (LyC)
lemma refQ_eq {q:Table} {d k:ℕ} (h:LyC d q)
  (l:1≤k) (r:k≤d) (i:ℕ):
  refQ q d k i=refR d (rGrid d) k i:=by
 by_cases hi:i<65536
 ·have ht:(i:ℤ)<65536:=by omega
  have ha:((i:ℤ)-65536).natAbs=65536-i:=by omega
  rw [refQ,refR,if_pos hi]
  simp only [if_pos ht,ha,h (d-k+1) (by omega) (by omega)]
  rfl
 ·have ht:¬(i:ℤ)<65536:=by omega
  have ha:((i:ℤ)-65536).natAbs=i-65536:=by omega
  simp only [refQ,refR,if_neg hi,if_neg ht,ha,h k l r]
lemma massQ_eq {q:Table} {d k:ℕ} (h:LyC d q)
  (l:1≤k) (r:k≤d):
  interp (massQ q d k)=tab (reflectQ d (rGrid d) k):=by
 apply interp_ok
 intro i _
 rw [massQ,refQ_eq h l r,reflectQ,if_neg (by omega),if_neg (by omega)]
 rfl
lemma lossSum_eq {q:Table} {d:ℕ} (h:LyC d q) (i k:ℕ) (hk:k≤d):
  lossSum q d i k=
   ∑ j∈range k,(sc24 - refR d (rGrid d) (j+1) i):=by
 induction k with
 | zero=> simp [lossSum,loSum,hiSum]
 | succ k ih=>
  rw [lossStep q d i k hk,Finset.sum_range_succ,ih (by omega),refQ_eq h (by omega) hk]
  rfl
lemma loss_eq {q:Table} {d k:ℕ} (h:LyC d q) (hk:k≤d):
  interp (lossNode q d k)=tab (reflectL d (rGrid d) k):=by
 apply interp_ok
 intro i _
 simp only [lossNode,lossSum_eq h i k hk,reflectL]
 rfl
lemma F_eq:F=tab cdfTable:=by
 rw [F,SP7.cached_eq,interp_ok _ _ cdfWord]
lemma P_eq:P=tab pdfTable:=by
 rw [P,SP7.cached_eq,interp_ok _ _ pdfWord]
lemma corrSum_eq (m:ℕ) (q:ℤ→ℤ) (d c u t:ℤ) (n:ℕ) (b s:ℤ):
  corrSum m q d c u t n b s=runCorr m F q d c u t n b s:=by
 induction n generalizing b s with
 | zero=>rfl
 | succ n ih=>
  rw [corrSum,runCorr]
  simp only [ih]
  rfl
lemma correction (m:ℕ) (q:ℤ→ℤ) (d c u t:ℤ):
  corrSum m q d c u t m (F (atPoint m u t m)) 0=corr m F q d c u t:=by
 rw [corrSum_eq,show atPoint=point by rfl,runCorr_eq,zero_add]
 rfl
end D7Q.Across
end
section
namespace SP7.VXJoin
open SP7.VT7 (Pld Acc7 Q B bTable qTable)
open SP7.VCalc (Input p arg u t cdf)
open SP7.VX (coord value)
def scalar (a:Input) (k:ℕ):=
 D7Q.Across.contribution
  (D7Q.interp (Q a.d k))
  (D7Q.interp (B a.d k)) a.d a.j a.m a.c a.v a.x a.y
end SP7.VXJoin
end
section
namespace SP7.VFastJoin
open SP7.VT7 (Pld Acc7 Q B bTable qTable)
open SP7.VCalc (Input p arg u t cdf)
open SP7.VFast (q f ready region nodes terms passes bval cval)
open VXJoin (scalar)
open SP7.VX (coord value)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma validQ {b:Pld} {a:Input} {n:ℕ} (ok:nodes b a n=true)
  (l:ℕ) (hl:l<n):
  VX.argOK a.d a.c (u a) (p a l)=true∧VG.Fast.valid (arg a l) (qTable b)=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw [nodes] at ok
  simp only [Bool.and_eq_true] at ok
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl|hh
  ·exact ⟨ok.1.2,ok.2⟩
  ·exact ih ok.1.1.1 hh
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma validF {b:Pld} {a:Input} {n:ℕ} (ok:nodes b a n=true)
  (l:ℕ) (hl:l≤n):VG.Fast.valid (p a l) cdf=true:=by
 induction n with
 | zero=>rw [show l=0 by omega];exact ok
 | succ n ih=>
  rw [nodes] at ok
  simp only [Bool.and_eq_true] at ok
  rcases Nat.eq_or_lt_of_le hl with rfl|hh
  ·exact ok.1.1.2
  ·exact ih ok.1.1.1 (by omega)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma f_eq {x:ℕ} (ok:VG.Fast.valid x cdf=true) (i:ℕ) (hi:i<700):
  value (VG.Fast.value x cdf) i=D7Q.Across.F (coord x i):=
by
 rw [VCalc.cdf_eq] at ok ⊢
 exact VG.Fast.value_eq (D7Q.getC cached) ⟨_,rfl,VG.cdf_spec cached⟩ ok i hi
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma corr_eq {b:Pld} {a:Input} {k:ℕ} (acc:Acc7 b a.d k)
  (pn:VX.pointOK a.m (u a) (t a)=true) (ns:nodes b a a.m=true)
  (cc:VX.corrOK a.m (q b a) (f a)=true) (i:ℕ) (hi:i<700):
  value (cval b a) i=D7Q.corr a.m D7Q.Across.F
   (D7Q.interp (Q a.d k)) a.d a.c (coord (u a) i) (coord (t a) i):=by
 refine VX.corr_eq cc i hi ?_ ?_
 ·intro l hl
  obtain ⟨ha,hq⟩:=validQ ns l hl
  have h:value (q b a l) i=D7Q.interp (Q a.d k) (coord (arg a l) i):=
   VG.Fast.value_eq (Q a.d k) acc.1 hq i hi
  rw [h,arg,VX.arg_eq ha i hi,p,VX.point_eq pn l hl.le i hi]
 ·intro l hl
  rw [f,f_eq (validF ns l hl) i hi,p,VX.point_eq pn l hl i hi]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma lane_eq {b:Pld} {a:Input} {k:ℕ} (acc:Acc7 b a.d k)
  (hd:3≤a.d) (hd':a.d≤7)
  (ok:ready b a=true) (i:ℕ) (hi:i<700):
  value (terms b a) i=scalar a k i:=by
 simp only [ready,region,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ol,ot⟩,op⟩,od⟩,of'⟩,ob⟩,on'⟩,oc⟩,oe⟩,_⟩:=ok
 have bu:value (bval b a) i=
   D7Q.interp (B a.d k) (coord (u a) i):=
  VG.Fast.value_eq (B a.d k) acc.2 ob i hi
 have eu:coord (u a) i=
   D7Q.Common.minimum a.d a.x (VT.z a.v i):=by
  rw [D7Q.Common.minimum_six a.d hd hd']
  exact (VT.lower_spec ol).2 i hi
 have et:coord (t a) i=
   D7Q.Common.threshold a.d a.j a.y (VT.z a.v i):=
  (VT.cut_fits ot).2 i hi
 rw [terms,VX.terms_eq oe i hi,VT.pdf_eq od i hi,f_eq of' i hi,bu,
  corr_eq acc op on' oc i hi,eu,et]
 simp only [scalar,D7Q.Across.contribution,D7Q.Across.correction]
 rfl
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma checked {b:Pld} {a:Input} {k n:ℕ} (acc:Acc7 b a.d k)
  (hd:3≤a.d) (hd':a.d≤7)
  (ok:passes b a n=true):
  D7Q.addThese (scalar a k) 700 0=(n:ℤ):=by
 obtain ⟨h,s⟩:=Bool.and_eq_true_iff.mp ok
 have bound:∀i,i<700→ln7 81 (terms b a) i≤110000000:=
  cb_le (by decide) (Bool.and_eq_true_iff.mp h).2
 rw [PB.sum_from_lanes (Nat.le_refl _) bound (lane_eq acc hd hd' h),of_decide_eq_true s]
end SP7.VFastJoin
end
section
namespace SP7.Norm
def fn {α:Type} (f:Nat→α):Nat→α
 | 0=>f 0
 | n+1=>f (n+1)
def fi {α:Type} (f:Int→α):Int→α
 | .ofNat n=>fn (fun m=>f (.ofNat m)) n
 | .negSucc n=>fn (fun m=>f (.negSucc m)) n
lemma fn_eq {α:Type} (f:Nat→α):fn f=f:=by funext n;cases n<;>rfl
lemma fi_eq {α:Type} (f:Int→α):fi f=f:=by funext n;cases n<;>simp [fi,fn_eq]
open VCalc (Input t)
open SP7.VT7
open SP7.VCalc (cdf)
def u (a:Input):=fn (fun d=>fi (fun v=>fi (VT.lower d v) a.x) a.v) a.d
def p (a:Input) (l:Nat):=VX.point a.m (u a) (t a) l
def arg (a:Input) (l:Nat):=VX.arg a.d a.c (u a) (p a l)
def q (b:Pld) (a:Input) (l:Nat):=fn VG.Fast.value (arg a l) (qTable b)
def f (a:Input) (l:Nat):=fn VG.Fast.value (p a l) cdf
def bval (b:Pld) (a:Input):=fn VG.Fast.value (u a) (bTable b)
def cval (b:Pld) (a:Input):=VX.corr a.m (q b a) (f a)
def terms (b:Pld) (a:Input):=
 VX.terms (fi VT.pdf a.v) (fn VG.Fast.value (u a) cdf) (bval b a) (cval b a)
def region (a:Input):=
 fn (fun d=>fi (fun v=>fi (VT.lowerOK d v) a.x) a.v) a.d && PB.thresholdsOK (VT.par a.d a.j a.v a.y) &&
  VX.pointOK a.m (u a) (t a)
def nodes (b:Pld) (a:Input):Nat→Bool
 | 0=>fn VG.Fast.valid (p a 0) cdf
 | l+1=>nodes b a l && fn VG.Fast.valid (p a (l+1)) cdf &&
  VX.argOK a.d a.c (u a) (p a l) && fn VG.Fast.valid (arg a l) (qTable b)
def ready (b:Pld) (a:Input):=
 region a && fi VT.pdfOK a.v && fn VG.Fast.valid (u a) cdf && fn VG.Fast.valid (u a) (bTable b) &&
  nodes b a a.m && VX.corrOK a.m (q b a) (f a) &&
  VX.termsOK (fi VT.pdf a.v) (fn VG.Fast.value (u a) cdf) (bval b a) (cval b a) &&
  checkBound 700 110000000 (terms b a)
def passes (b:Pld) (a:Input) (n:Nat):=
 ready b a && decide (sumWords 81 700 (terms b a)=n)
lemma passes_eq:passes=VFast.passes:=by
  have he:u=VCalc.u:=by funext a;simp only [u,fn_eq,fi_eq];rfl
  have hp:p=VCalc.p:=by unfold p;rw [he];rfl
  have ha:arg=VCalc.arg:=by unfold arg;rw [he,hp];rfl
  have hn:nodes=VFast.nodes:=by
   funext b a m
   induction m with
   | zero=>rw [nodes,VFast.nodes];simp only [fn_eq,hp]
   | succ n ih=>rw [nodes,VFast.nodes,ih];simp only [fn_eq,he,hp,ha]
  have hq:q=VFast.q:=by funext b a l;unfold q VFast.q;simp only [fn_eq,ha]
  have hf:f=VFast.f:=by funext a l;unfold f VFast.f;simp only [fn_eq,hp]
  have ht:terms=VFast.terms:=by
    funext b a
    simp only [terms,VFast.terms,bval,VFast.bval,cval,VFast.cval,hq,hf,fn_eq,fi_eq,he]
  have hr:ready=VFast.ready:=by
    funext b a
    simp only [ready,VFast.ready,ht,region,VFast.region,bval,VFast.bval,cval,VFast.cval,hq,hf,fn_eq,fi_eq,hn,he]
  unfold passes VFast.passes
  rw [hr,ht]
end SP7.Norm
namespace SP7.Batch
open VT7 VCalc
structure Job where
 a:Input
 k:Nat
 n:Nat
open VT7
def fastTest (b:Pld) (d k:Nat) (z:Job):Bool:=
 z.a.d==d && z.k==k && Norm.passes b z.a z.n
def fastRun (b:Pld) (d k:Nat) (zs:List Job):Bool:=
 zs.all (fastTest b d k)
end SP7.Batch
end
section
namespace D7Q
private lemma rawTwo_nonneg (i:ℕ):0≤rawTwo i:=by
 rw [←fastRawTwo_eq]
 by_cases h:i≤65536
 ·rw [tailUnits_ok i h,sc24]
  have:=tailCap (position i)
  omega
 ·rw [fastRawTwo,fastSuffix,if_neg (by omega)]
  decide
private lemma cell3Inside_eq {q:ℕ→ℤ} (hq:∀i,0≤q i) (i b:ℕ) (hb:b<1000000000000000000000000):
  cell3Inside q i b=cubicRaw q i (sc24+b):=by
 rw [cell3InsideE]
 unfold cubicRaw cubN sc24
 have h₁:=hb.le
 have h₂:b≤2000000000000000000000000:=by omega
 dsimp only
 rw [Int.subNatNat_eq_coe]
 simp only [Nat.cast_add,Nat.cast_mul,Int.natCast_sub h₁,Int.natCast_sub h₂,
  Int.toNat_of_nonneg (hq _),Nat.cast_ofNat]
 congr 1
 ring
private lemma cell3Edge_eq {q:ℕ→ℤ} (i:ℕ) (u:ℤ):
  cell3Edge q i u=cubicRaw q i u:=by
 unfold cell3Edge cubicRaw cubN sc24
 norm_num
lemma cell3Q_eq_gen {q:ℕ→ℤ} (hq:∀i,0≤q i) (j:ℕ):
  cell3Q q j=resE q (cubicArg 3 j):=by
 rw [cell3QE,resE,cubicArg,show scaledRoot 3=866025403784438646763723 by decide +kernel]
 by_cases h:75675≤j
 ·rw [if_pos h,if_pos (by unfold sc24;omega)]
  rfl
 have hneg:¬65536*sc24≤(j:ℤ)*866025403784438646763723:=by
  unfold sc24
  omega
 rw [if_neg h,if_neg hneg]
 by_cases l:j<2
 ·rw [if_pos l,cell3Edge_eq]
  congr 1<;>unfold cubicIndex sc24<;>omega
 rw [if_neg l]
 by_cases e:j=75674
 ·rw [if_pos e,cell3Edge_eq]
  congr 1<;>unfold cubicIndex sc24<;>omega
 rw [if_neg e,cell3Inside_eq hq _ _ (Nat.mod_lt _ (by decide))]
 congr 1<;>unfold cubicIndex sc24<;>omega
lemma cell3Q_eq (j:ℕ):
  cell3Q rawTwo j=resE rawTwo (cubicArg 3 j):=
 cell3Q_eq_gen rawTwo_nonneg j
private lemma one_eval (v:ℤ):resE (fun _=> sc24) v=sc24:=by
 unfold resE
 split
 ·rfl
 ·have h (i:ℕ) (u:ℤ):
    cubN (fun _=> sc24) i u=sc24*(6*sc24^3):=by
   unfold cubN
   ring
  rw [cubicRaw,h,Int.mul_ediv_cancel _ (by decide)]
private lemma prev_three_one (j:ℕ):prevEval 3 (rGrid 2) 1 j=sc24:=by
 simp only [prevEval,rGrid,show (1:ℕ)≠0 by decide,show ¬3≤(1:ℕ) by decide,
  if_false,if_true,one_eval]
private lemma rec_three_one (j:ℕ):recV 3 (rGrid 2) 1 j=0:=by
 rw [recV,prev_three_one]
 simp only [show 1 - 1=(0:ℕ) by rfl,show prevEval 3 (rGrid 2) 0 j=sc24 by rfl,
  sub_self,mul_zero]
private lemma rec_three_two (j:ℕ):
  recV 3 (rGrid 2) 2 j=
   3*(hraw j*(sc24 - cell3Q rawTwo j)):=by
 rw [recV,mul_assoc,cell3Q_eq]
 rw [show 2-1=1 by rfl,prev_three_one]
 simp only [prevEval,rGrid,show (2:ℕ)≠0 by decide,show ¬3≤(2:ℕ) by decide,
  show (2:ℕ)≠1 by decide,if_false,Nat.cast_ofNat]
private lemma rec_three_three (j:ℕ):
  recV 3 (rGrid 2) 3 j=3*(hraw j*cell3Q rawTwo j):=by
 rw [recV,mul_assoc,cell3Q_eq]
 simp only [show 3-1=(2:ℕ) by rfl,prevEval,rGrid,show (3:ℕ)≠0 by decide,
  show (2:ℕ)≠0 by decide,show ¬3≤(2:ℕ) by decide,show (2:ℕ)≠1 by decide,
  show 3≤(3:ℕ) by decide,if_false,if_true,sub_zero,Nat.cast_ofNat]
lemma cell3_eq {q p:ℕ→ℤ} (hq:q=rawTwo) (hp:p=hraw) (k:ℕ)
  (lo:1≤k) (hi:k≤3):cell3 q p k=recC 3 (rGrid 2) k:=by
 subst q p
 funext n
 interval_cases k
 ·rw [cell3,if_pos rfl]
  simp only [recC,rec_three_one,mul_zero,add_zero]
 ·rw [cell3,if_neg (by decide)]
  by_cases hn:37838≤n
  ·rw [if_pos ⟨rfl,hn⟩]
   have tail (j:ℕ) (hj:75675≤j):
     recV 3 (rGrid 2) 2 j=0:=by
    rw [rec_three_two,cell3QE,if_pos hj,show sc24=1000000000000000000000000 by rfl,
     sub_self,mul_zero,mul_zero]
   rw [recC,tail _ (by omega),tail _ (by omega),tail _ (by omega)]
   ring
  ·rw [if_neg (by simp [hn])]
   simp only [recC,rec_three_two,valAt_eq,cell3Prod,if_true,
    show sc24=1000000000000000000000000 by rfl]
   ring
 ·rw [cell3,if_neg (by decide),if_neg (by simp)]
  simp only [recC,rec_three_three,valAt_eq,cell3Prod,show (3:ℕ)≠2 by decide,if_false]
  ring
end D7Q
end
section
namespace D7Q.Stp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma runs (i:ℕ) (h:i<128):run3 i=true:=by
 have ok:∀j:Fin 128,run3 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
lemma tables (n:ℕ):
  grid3.get 0 n=rGrid 3 2 n∧grid3.get 1 n=rGrid 3 3 n:=by
 have h:=sound grid3 (cell3 smallQ2 smallP 2) (cell3 smallQ2 smallP 3)
  (by decide +kernel) runs n
 rw [cell3_eq smallQ2_eq smallP_eq 2 (by decide) (by decide),
   cell3_eq smallQ2_eq smallP_eq 3 (by decide) (by decide)] at h
 exact h
lemma two_eq:grid3.get 0=rGrid 3 2:=funext fun n=>(tables n).1
lemma three_eq:grid3.get 1=rGrid 3 3:=funext fun n=>(tables n).2
lemma stage3:LyC 3 layer3:=layer3_correct two_eq three_eq
end D7Q.Stp
end
section
namespace D7Q
abbrev Args:=Int×Int×Int×Int×Int
end D7Q
end
section
open DC DM
namespace D7Q
lemma pair_combine {α β : Type} (f g u : α → β → Bool)
    (both : ∀ a b, f a b = true → g a b = true → u a b = true)
    (xs : List α) (ys : List β)
    (h : allPaired f xs ys = true) (k : allPaired g xs ys = true) :
    allPaired u xs ys = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [allPaired] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [allPaired] at h
    | cons y ys =>
      simp only [allPaired,Bool.and_eq_true] at h k ⊢
      exact ⟨both x y h.1 k.1,ih _ h.2 k.2⟩
end D7Q
end
section
open DC DM
namespace D7Q
def validates (a:Args):Prop:=
 addThese (term0 blobs a.1 a.2.1 a.2.2.1 a.2.2.2.1) 700 0=a.2.2.2.2
end D7Q
end
section
open DM DC
namespace D7Q.Middle
def simple (e:Direction):Bool:=!active e || nodeK e.1==0
end D7Q.Middle
end
section
open DM DC
namespace D7Q.PlainBatch
open Middle (simple)
open SP7.PB (Params passes total_of_pass)
open SP7.D33 (full)
abbrev Records:=List (Params×ℕ)
def args (x:Params×ℕ):Args:=
 (x.1.A,x.1.B,x.1.x,x.1.v,x.2)
def valid (xs:Records):=
 xs.all (fun x=>passes x.1 (full SP7.cached) x.2)
lemma each (xs:Records) (h:valid xs=true) (a:Args)
  (ha:a∈xs.map args):validates a:=by
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
 exact total_of_pass v.1 v.2 (List.all_eq_true.mp h v hv)
def endpoint (w:Wit) (i:Kind) (c:Bool):=
 SP7.Norm.fi (fun p=>bisect (interp (getC SP7.cached)) p 28 (-G) G) (target w i c+if c then 5 else -5)
lemma endpoint_eq (w:Wit) (i:Kind) (c:Bool):endpoint w i c=cuts w i c:=by
 simp only [endpoint,SP7.Norm.fi_eq,SP7.cached_eq,interp_ok _ _ cdfWord,cuts_eq,endpoints]
def fits (w:Wit) (i j:Kind) (r:Args):=
 decide ((certifiedLine i.degree j.degree).A=r.1∧
  (certifiedLine i.degree j.degree).B=r.2.1∧
  (endpoint w j false).1=r.2.2.1∧(endpoint w i true).2=r.2.2.2.1)
def sumOf (w:Wit) (xs:List Args) (i j:Kind):ℤ:=
 if active (i,j) then
  match xs.find? (fits w i j) with
  | none=>0
  | some a=>a.2.2.2.2
 else 0
def present (w:Wit) (xs:List Args) (e:Direction):=
 !active e || (xs.find? (fits w e.1 e.2)).isSome
lemma correct (w:Wit) (xs:List Args) (checks:∀a∈xs,validates a)
  (i j:Kind) (h:simple (i,j)=true) (has:present w xs (i,j)=true):
  bufC w i j=sumOf w xs i j:=by
 cases pa:active (i,j) with
 | false=>
  simp only [sumOf,pa,Bool.false_eq_true,if_false]
  exact inactive_cost w i j pa
 | true=>
  have k:nodeK i=0:=by
   simpa only [simple,pa,Bool.not_true,Bool.false_or,beq_iff_eq] using h
  cases f:xs.find? (fits w i j) with
  | none=> simp [present,pa,f] at has
  | some a=>
   have hit:=List.find?_some f
   simp only [fits,decide_eq_true_eq,endpoint_eq] at hit
   obtain ⟨A,B,X,V⟩:=hit
   rw [sumOf,if_pos pa,f,plain_sum w i j pa k _ _ X V,A,B]
   exact checks a (List.mem_of_find?_eq_some f)
end D7Q.PlainBatch
end
section
open DC DM
namespace D7Q
namespace Region
def same (i j:Kind):Bool:=
 i.degree==j.degree && i.level==j.level && i.flag==j.flag
lemma same_eq (i j:Kind):same i j=true↔i=j:=by
 cases i;cases j
 simp only [same,Bool.and_eq_true,beq_iff_eq,Kind.mk.injEq,and_assoc]
end Region
namespace Across
open Stp (LyC)
lemma stage2:LyC 2 layer2:=by
 intro k l h
 interval_cases k
 ·rfl
 ·exact smallQ2_eq
end Across
end D7Q
end
section
namespace D7Q.Grp
open Stp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma all7 (i:Nat) (hi:i<128):run7 i=true:=by
 have ok:∀j:Fin 128,run7 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,hi⟩
open Stp
variable (d:Stp.Data) (k:ℕ)
private lemma lane_cap (i t:ℕ):lane7 d k i t≤5000000000000000000000000:=by
 have h (n:ℕ):n % 2^82≤5000000000000000000000000:=
  (Nat.mod_lt n (by decide:0<2^82)).le.trans (by decide)
 rw [lane7E]
 split
 ·apply h
 ·split
  ·apply h
  ·decide
private lemma lane7_eq (i t:ℕ) (hi:i≤65533) (ht:t≤3):
  (lane7 d k i t:ℤ)=d.get k (i+t)+1000000000000000000000000:=by
 have key:d.get k (i+t)+1000000000000000000000000=
   if i+t<65536 then ((word7 d k (i+t) % 2^82:ℕ):ℤ) else 2000000000000000000000000:=by
  rw [Data.get]
  split
  ·rw [Stp.read,sub_add_cancel]
   rfl
  ·rfl
 rw [key,lane7E]
 split
 ·next h=>
  have r:i+t<65536:=by omega
  rw [if_pos r,word7E,word7E,←Nat.shiftRight_add,
   show (i+t)/512=i/512 by omega,
   show 164*((i+t)%512)+82*k=164*(i%512)+82*k+164*t by omega]
 ·split<;>rfl
private lemma cubic7_eq (i b:ℕ) (hi:i≤65533) (hb:b<1000000000000000000000000):
  (cubic7 d k i b:ℤ)=cubicRaw (d.get k) i (sc24+b)+5000000000000000000000000:=by
 have l:b≤1000000000000000000000000:=hb.le
 have h:b≤2000000000000000000000000:=by omega
 have r:1000000000000000000000000+b≤2000000000000000000000000:=by omega
 have bound:b*(1000000000000000000000000-b)*
   ((2000000000000000000000000-b)*lane7 d k i 0+(1000000000000000000000000+b)*lane7 d k i 3)≤24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=
  (Nat.mul_le_mul (Nat.mul_le_mul l (Nat.sub_le _ _))
   (Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ _) (lane_cap d k i 0))
    (Nat.mul_le_mul r (lane_cap d k i 3)))).trans (by decide)
 rw [cubic7E]
 dsimp only
 rw [Int.natCast_ediv,Int.natCast_sub (bound.trans (Nat.le_add_left _ _))]
 simp only [Nat.cast_add,Nat.cast_mul,Int.natCast_sub h,Int.natCast_sub l,Nat.cast_ofNat,
  lane7_eq d k i 0 hi (by decide),lane7_eq d k i 1 hi (by decide),
  lane7_eq d k i 2 hi (by decide),lane7_eq d k i 3 hi (by decide)]
 rw [cubicRaw,←Int.add_mul_ediv_right _ _ (by decide)]
 unfold cubN sc24
 congr 1
 ring!
namespace Pos
def shift (d:Nat) (q:Nat→Stp.Data) (t j:Nat):=
 bif Nat.ble t 1 then 6000000000000000000000000 else
 bif Nat.ble d t then 5000000000000000000000000 else
 let v:=Nat.mul j (hRt d)
 bif Nat.ble 65536000000000000000000000000 v then 6000000000000000000000000
 else Grp.cubic7 (q (Nat.div t 2)) (Nat.mod t 2) (Nat.sub (Nat.div v 1000000000000000000000000) 1) (Nat.mod v 1000000000000000000000000)
lemma shiftE (d:Nat) (q:Nat→Stp.Data) (t j:Nat):shift d q t j=( 
 if t≤1 then 6000000000000000000000000 else
 if d≤t then 5000000000000000000000000 else
 let v:=j*hRt d
 if 65536000000000000000000000000≤v then 6000000000000000000000000
 else Grp.cubic7 (q (t/2)) (t%2) (v/1000000000000000000000000-1) (v%1000000000000000000000000)):=by
 unfold shift
 simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.succ_le_iff] <;> rfl
def slotSum (q:Nat→Stp.Data) (d n k:Nat):=
 let f:=lookWord (shift d q k)
 let p:=lookWord smallPNat
 let x:=Nat.mul 2 n
 let y:=Nat.add x 1
 let z:=Nat.add x 2
 Nat.add (Nat.add (Nat.mul (p x) (f x)) (Nat.mul 4 (Nat.mul (p y) (f y)))) (Nat.mul (p z) (f z))
lemma slotSumE (q:Nat→Stp.Data) (d n k:Nat):slotSum q d n k=(
 let f:=lookWord (shift d q k)
 let p:=lookWord smallPNat
 p (2*n)*f (2*n)+4*(p (2*n+1)*f (2*n+1))+p (2*n+2)*f (2*n+2)):=rfl
def aa (q:Nat→Stp.Data) (raw:Nat→Nat→Int) (d k n:Nat):Nat×Nat:=
 bif Nat.beq k 1 then (0,0) else
 let j:=Nat.mul 2 n
 let v:=Nat.mul j (hRt d)
 bif Nat.ble (Nat.succ k) d && Nat.ble 65536000000000000000000000000 v then (0,0) else
 bif Nat.beq n 0 || (Nat.ble (Nat.succ v) 65536000000000000000000000000 && Nat.ble 65535000000000000000000000000 (Nat.mul (Nat.add j 2) (hRt d))) then
  let t:=hCel raw smallP d k n
  (t.toNat,(-t).toNat)
 else
  let a:=lookWord (slotSum q d n)
  (Nat.mul d (a (Nat.sub k 1)),Nat.mul d (a k))
lemma aaE (q:Nat→Stp.Data) (raw:Nat→Nat→Int) (d k n:Nat):aa q raw d k n=(
 if k=1 then (0,0) else
 if k<d∧65536000000000000000000000000≤2*n*hRt d then (0,0) else
 if n=0∨(2*n*hRt d<65536000000000000000000000000∧65535000000000000000000000000≤(2*n+2)*hRt d) then
  let t:=hCel raw smallP d k n
  (t.toNat,(-t).toNat)
 else
  let a:=lookWord (slotSum q d n)
  (d*a (k-1),d*a k)):=by
 unfold aa
 simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,Nat.succ_le_iff,Bool.and_eq_true,Bool.or_eq_true] <;> rfl
def den:=49152000000000000000000000000
def off:=3000000000000000000000000*den
def accu (x:Nat) (v:Nat×Nat):=
 Nat.sub (Nat.add x v.1) v.2
lemma accuE (x:Nat) (v:Nat×Nat):accu x v=(x+v.1-v.2):=rfl
def valid (bits i k a:Nat):=
 Nat.beq (Nat.add (Nat.div a den) (Nat.land (Nat.shiftRight bits (Nat.add (Nat.mul 164 i) (Nat.mul 82 k))) 4835703278458516698824703)) 5000000000000000000000000
lemma validE (bits i k a:Nat):valid bits i k a=(
 a/den+((bits>>>(164*i+82*k)) % 2^82)==5000000000000000000000000):=by
 apply Bool.eq_iff_iff.mpr
 unfold valid
 simp only [D7Q.mask82,Nat.beq_eq,beq_iff_eq] <;> rfl
def loop (f g:Nat→Nat×Nat) (lo bits:Nat) (a b:Int):Nat→Nat→Nat→Bool
 | 0,x,y=>(x:Int)==a+off && (y:Int)==b+off
 | m+1,x,y=>
  let u:=accu x (f (lo+m))
  let v:=accu y (g (lo+m))
  valid bits m 0 u && valid bits m 1 v && loop f g lo bits a b m u v
def tst (data:Stp.Data) (r:Nat) (f g:Nat→Nat×Nat):=
 let x:=data.first (r+1)+off
 let y:=data.second (r+1)+off
 decide (0≤x∧0≤y) && loop f g (512*r) (data.code r) (data.first r) (data.second r) 512 x.toNat y.toNat
def signed (v:ℕ×ℕ):ℤ:=(v.1:ℤ)-v.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma step (bits i k x:ℕ) (v:ℕ×ℕ) (h:valid bits i k (accu x v)=true):
  (accu x v:ℤ)-off=(x:ℤ)-off+signed v ∧ Stp.read bits i k=Stp.rounded ((accu x v:ℤ)-(off:ℤ)):=by
 have l:=Nat.mod_lt (bits>>>(164*i+82*k)) (by decide:0<2^82)
 rw [validE,accuE] at h
 unfold den at h
 rw [beq_iff_eq] at h
 rw [accuE]
 unfold signed Stp.read Stp.rounded off den
 rw [Int.ofNat_eq_natCast]
 omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma loop_ok (f g:Nat→Nat×Nat) (lo bits:Nat) (a b:Int) (m x y:Nat)
  (h:loop f g lo bits a b m x y=true):
  Stp.check (fun n=>signed (f n)) (fun n=>signed (g n)) lo bits a b m ((x:Int)-off) ((y:Int)-off)=true:=by
 induction m generalizing x y with
 | zero=>
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at h
  simp only [Stp.check,Bool.and_eq_true,beq_iff_eq]
  constructor<;>omega
 | succ m ih=>
  simp only [loop,Bool.and_eq_true] at h
  obtain ⟨ux,rx⟩:=step _ _ _ _ _ h.1.1
  obtain ⟨uy,ry⟩:=step _ _ _ _ _ h.1.2
  simp only [Stp.check,←ux,←uy,rx,ry,ih _ _ h.2,beq_self_eq_true,Bool.and_self]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tst_ok (data:Stp.Data) (r:Nat) (f g:Nat→Nat×Nat) (h:tst data r f g=true):
  data.test (fun n=>signed (f n)) (fun n=>signed (g n)) r=true:=by
 simp only [tst,Bool.and_eq_true,decide_eq_true_eq] at h
 have u:=loop_ok _ _ _ _ _ _ _ _ _ h.2
 rw [Int.toNat_of_nonneg h.1.1,Int.toNat_of_nonneg h.1.2,add_sub_cancel_right,add_sub_cancel_right] at u
 exact u
variable (q:ℕ→Stp.Data) (raw:ℕ→ℕ→ℤ) (D:ℕ)
def Match:=∀t:ℕ,2≤t→t<D→ raw t=(q (t/2)).get (t%2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma sh (hr:Match q raw D) (j:ℕ) (h:1000000000000000000000000≤j*hRt D)
 (h':j*hRt D<65535000000000000000000000000 ∨ 65536000000000000000000000000≤j*hRt D) (t:ℕ):
 (shift D q t j:ℤ)=higherPrev raw D t (j*hRt D)+5000000000000000000000000:=by
 rw [shiftE,higherPrev]
 split
 ·rfl
 split
 ·rfl
 rw [hr t (by omega) (by omega)]
 dsimp only
 split
 ·next h=>rw [higherQ,if_pos h];rfl
 ·have cap:j*hRt D/1000000000000000000000000-1≤65533:=by omega
  rw [higherQ_eq,cubic7_eq _ _ _ _ cap (Nat.mod_lt _ (by decide)),resE,if_neg (by unfold sc24;omega)]
  congr 2<;>unfold cubicIndex sc24<;>omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma aa_ok (hr:Match q raw D) (hd:500000000000000000000000≤hRt D) (t:ℕ):
 (fun n=>signed (aa q raw D t n))=hCel raw smallP D t:=by
 funext n
 rw [aaE]
 by_cases e:t=1
 ·rw [if_pos e,hCel,if_pos e];rfl
 rw [if_neg e]
 by_cases a:t<D∧65536000000000000000000000000≤2*n*hRt D
 ·rw [if_pos a,hCel,if_neg e,if_pos a];rfl
 rw [if_neg a]
 split
 ·dsimp only [signed]
  omega
 ·have u (j:ℕ) (jl:2*n≤j) (ju:j≤2*n+2):=by
   have l:=Nat.mul_le_mul_right (hRt D) jl
   have r:=Nat.mul_le_mul_right (hRt D) ju
   have l2:=Nat.mul_le_mul_right (hRt D) (by omega:2≤2*n)
   exact sh q raw D hr j (by omega) (by omega)
  simp only [signed,slotSumE,lookWord_eq,hCel,if_neg e,if_neg a,fastProd_eq,higherProd,smallP,
   Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
   u (2*n) (by omega) (by omega),u (2*n+1) (by omega) (by omega),u (2*n+2) (by omega) (by omega)]
  ring
def pair (q:ℕ→Stp.Data) (raw:ℕ→ℕ→ℤ) (D i j:ℕ) (data:Stp.Data) (r:ℕ):=
 tst data r (aa q raw D i) (aa q raw D j)
lemma ok (hr:Match q raw D) (hd:500000000000000000000000≤hRt D) {i j r:ℕ} {data:Stp.Data}
 (h:pair q raw D i j data r=true):
 data.test (hCel raw smallP D i) (hCel raw smallP D j) r=true:=by
 have u:=tst_ok data r (aa q raw D i) (aa q raw D j) h
 rw [aa_ok q raw D hr hd,aa_ok q raw D hr hd] at u
 exact u
end Pos
private lemma eval7_eq (j:ℕ) (lo:2≤j) (hi:j≤110774):
  (eval7 d k j:ℤ)=higherQ (d.get k) (j*hRt 7)+5000000000000000000000000:=by
 rw [eval7E,higherQ_eq,show hRt 7=591607978309961604256732 by rfl]
 let v:=j*591607978309961604256732
 have vl:1000000000000000000000000≤v:=by unfold v;omega
 have vh:v<65535000000000000000000000000:=by unfold v;omega
 change (cubic7 d k (v/1000000000000000000000000-1) (v%1000000000000000000000000):ℤ)=resE _ v+_
 have cap:v/1000000000000000000000000-1≤65533:=by omega
 rw [cubic7_eq d k _ _ cap (Nat.mod_lt _ (by decide)),resE,if_neg (by unfold sc24;omega)]
 congr 2<;>unfold cubicIndex sc24<;>omega
lemma cell7_eq (p:Bool):
  cell7 d k p=groupCell 7 smallP (d.get k) p:=by
 funext n
 by_cases left:n=0
 ·rw [cell7,if_pos left]
 by_cases big:55389≤n
 ·rw [cell7,if_neg left,if_pos big]
  have far (j:ℕ) (hj:110778≤j):
    higherQ (d.get k) (j*hRt 7)=1000000000000000000000000:=by
   rw [higherQ,if_pos (by rw [show hRt 7=591607978309961604256732 by rfl];omega)]
  simp only [groupCell,groupValue,far _ (by omega:110778≤2*n),
   far _ (by omega:110778≤2*n+1),far _ (by omega:110778≤2*n+2),mass7E,Stp.lookWord_eq,
   smallP,Int.ofNat_eq_natCast]
  cases p<;> simp;ring
 rw [cell7,if_neg left,if_neg big]
 split
 ·rfl
 ·next mid=>
  simp only [sum7E,mass7E,Stp.lookWord_eq,groupCell,groupValue,smallP,Int.subNatNat_eq_coe,
   Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
   eval7_eq d k _ (by omega:2≤2*n) (by omega),
   eval7_eq d k _ (by omega:2≤2*n+1) (by omega),
   eval7_eq d k _ (by omega:2≤2*n+2) (by omega)]
  cases p<;> simp<;>ring
open Stp
def Valid7 (z:ℤ) (p:Bool) (a:ℤ):=
 z=value7 p a∧check7 p a=true
def Values7 (f g : ℕ → ℤ) (lo bits m : ℕ) : Prop :=
  ∀ j, j < m → Valid7 (field7 bits j true) true (sSpec f (lo+j)) ∧
    Valid7 (field7 bits j false) false (sSpec g (lo+j))
lemma check7_ok (f g:ℕ→ℤ) (lo bits:ℕ) (a b:ℤ) (m:ℕ)
  (bound:lo+m≤65536)
  (h:checkBlock7 f g lo bits a b m (sSpec f (lo+m)) (sSpec g (lo+m))=true):
  a=sSpec f lo∧b=sSpec g lo∧Values7 f g lo bits m:=by
 induction m with
 | zero=>
  simp only [Nat.add_zero,checkZ,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.symm,h.2.symm,fun j hj=>by omega⟩
 | succ m ih=>
  have hn:lo+m<65536:=by omega
  rw [checkS,←Nat.add_assoc,←suffixSpec_step f _ hn,←suffixSpec_step g _ hn] at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨ea,eb,p⟩:=ih hn.le h.2
  refine ⟨ea,eb,?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
  ·exact h.1
  ·exact p j lt
def Boundary7 (d:Stp.Data) (f g:ℕ→ℤ) (r:ℕ):Prop:=
 d.first r=sSpec f (width*r)∧d.second r=sSpec g (width*r)
lemma one_block7 (d:Stp.Data) (f g:ℕ→ℤ) (r:ℕ) (hr:r<128)
  (checked:runBlock7 d f g r=true) (upper:Boundary7 d f g (r+1)):
  Boundary7 d f g r∧Values7 f g (width*r) (d.code r) width:=by
 unfold runBlock7 at checked
 rw [upper.1,upper.2,Nat.mul_succ] at checked
 obtain ⟨ha,hb,hv⟩:=check7_ok f g _ _ _ _ _ (by unfold width;omega) checked
 exact ⟨⟨ha,hb⟩,hv⟩
lemma boundaries7 (d:Stp.Data) (f g : ℕ → ℤ) (fin : d.first 128 = 0 ∧ d.second 128 = 0)
    (cert : ∀ i, i < 128 → runBlock7 d f g i = true) (r : ℕ) (hr : r ≤ 128) :
    Boundary7 d f g r := by
  suffices ∀ s, s ≤ 128 → Boundary7 d f g (128-s) by
    simpa only [Nat.sub_sub_self hr] using this (128-r) (by omega)
  intro s h
  induction s with
  | zero => simpa [Boundary7,width,sSpec] using fin
  | succ s ih =>
    have next := ih (by omega)
    rw [show 128-s=128-(s+1)+1 by omega] at next
    exact (one_block7 d f g _ (by omega) (cert _ (by omega)) next).1
lemma sound7 (d:Stp.Data) (f g : ℕ → ℤ) (fin : d.first 128 = 0 ∧ d.second 128 = 0)
    (cert : ∀ i, i < 128 → runBlock7 d f g i = true) (n : ℕ) :
    Valid7 (node7 d n true) true (sSpec f n) ∧
    Valid7 (node7 d n false) false (sSpec g n) := by
  by_cases hn : n < 65536
  · have hr : n / width < 128 := by unfold width; omega
    have h := boundaries7 d f g fin cert (n / width + 1) hr
    have v := (one_block7 d f g _ hr (cert _ hr) h).2 (n%width) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at v
    simpa only [node7, if_pos hn] using v
  · simp only [node7,if_neg hn,sSpec,Nat.sub_eq_zero_of_le (le_of_not_gt hn),
      Finset.range_zero,Finset.sum_empty]
    unfold Valid7
    decide
end D7Q.Grp
namespace D7Q.Stp
def q4 (_:ℕ):=grid3
lemma match4:Grp.Pos.Match q4 layer3 4:=by
 intro t h l
 interval_cases t<;>rfl
def p42:=Grp.Pos.pair q4 layer3 4 2 3 grid4k2
def p44:=Grp.Pos.pair q4 layer3 4 4 1 grid4k4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma twin4 (i:ℕ) (h:i<128):(run4k2 i && run4k4 i)=true:=by
 have ok:∀j:Fin 128,(p42 j.val && p44 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 have a:=ok ⟨i,h⟩
 simp only [Bool.and_eq_true] at a ⊢
 have b:=@Grp.Pos.ok q4 layer3 4 match4 (by decide)
 exact ⟨b a.1,b a.2⟩
lemma all4first (i:ℕ) (h:i<128):run4k2 i=true:=by
 have a:=twin4 i h
 simp only [Bool.and_eq_true] at a
 exact a.1
lemma all4last (i:ℕ) (h:i<128):run4k4 i=true:=by
 have a:=twin4 i h
 simp only [Bool.and_eq_true] at a
 exact a.2
lemma stage4:LyC 4 layer4:=layer4_correct stage3 all4first all4last
end D7Q.Stp
end
section
open Finset
namespace D7Q.Grp
def denom:ℤ:=49152000000000000000000000000
lemma floor_sum (f:ℕ→ℤ) (m:ℕ) (hm:0< m):
  (∑ i∈range m,f i/denom)≤(∑ i∈range m,f i)/denom∧
  (∑ i∈range m,f i)/denom≤(∑ i∈range m,f i/denom)+(m:ℤ) - 1:=by
 have step (a b:ℤ):a/denom+b/denom≤(a+b)/denom∧
   (a+b)/denom≤a/denom+b/denom+1:=by
  unfold denom
  omega
 induction m with
 | zero=>omega
 | succ m ih=>
  by_cases h:m=0
  ·simp [h]
  have prev:=ih (by omega)
  have add:=step (∑ i∈range m,f i) (f m)
  rw [sum_range_succ,sum_range_succ]
  omega
lemma nearest_squeeze {l a u h:ℤ} (hh:0<h) (hl:l≤a) (hu:a≤u)
  (same:nearest l h=nearest u h):nearest a h=nearest l h:=by
 have mono:Monotone (fun x=>nearest x h):=by
  intro x y hxy
  exact Int.ediv_le_ediv (by omega:0<2*h)
   (add_le_add_left (mul_le_mul_of_nonneg_right hxy (by decide:0≤G)) _)
 exact le_antisymm ((mono hu).trans same.ge) (mono hl)
def full (d r n:ℕ):=
 sSpec (recC d (rGrid (d-1)) r) n
def pos (d k n:ℕ):=∑ j∈range (k-1),full d (j+2) n
def neg (d k n:ℕ):=∑ j∈range k,full d (d-j) n
private lemma raw_eq (d:ℕ) (hd:4≤d) (r n:ℕ):
  rGrid d r n=sc24 - full d r n/denom:=by
 match d with
 | d+3=>
  rw [rGrid]
  rfl
lemma pos_nearest (d k:ℕ) (hd:4≤d) (hk:2≤k) (i:ℤ) (hi:65536≤ i)
  (same:nearest (pos d k (i-65536).natAbs/denom - ((k:ℤ)-2)) (5*10^23*d)=
   nearest (pos d k (i-65536).natAbs/denom) (5*10^23*d)):
  reflectL d (rGrid d) k i=nearest (pos d k (i-65536).natAbs/denom) (5*10^23*d):=by
 let n:=(i-65536).natAbs
 have shape:(∑ j∈range k,(sc24 - refR d (rGrid d) (j+1) i))=
   ∑ j∈range (k-1),full d (j+2) n/denom:=by
  conv_lhs=>rw [show k=k-1+1 by omega,sum_range_succ']
  simp only [refR,if_neg (not_lt.mpr hi),Nat.zero_add,
   rawGrid_one d (by omega),sub_self,add_zero]
  apply sum_congr rfl
  intro j _
  rw [raw_eq d hd,sub_sub_cancel]
 rw [reflectL,shape,←same]
 have t:=floor_sum (fun j=>full d (j+2) n) (k-1) (by omega)
 apply nearest_squeeze (by positivity) _ _ same
 ·change pos d k n/denom - ((k:ℤ)-2)≤_
  unfold pos
  omega
 ·exact t.1
lemma neg_nearest (d k:ℕ) (hd:4≤d) (hk:1≤k) (ku:k≤d) (i:ℤ) (hi:i<65536)
  (same:nearest (k*sc24 - neg d k (i-65536).natAbs/denom) (5*10^23*d)=
   nearest (k*sc24 - neg d k (i-65536).natAbs/denom+((k:ℤ)-1)) (5*10^23*d)):
  reflectL d (rGrid d) k i=
   nearest (k*sc24 - neg d k (i-65536).natAbs/denom) (5*10^23*d):=by
 let n:=(i-65536).natAbs
 have shape:(∑ j∈range k,(sc24 - refR d (rGrid d) (j+1) i))=
   k*sc24 - ∑ j∈range k,full d (d-j) n/denom:=by
  have z:(∑ _j∈range k,sc24)=(k:ℤ)*sc24:=by simp
  rw [←z,←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hj':=mem_range.mp hj
  rw [refR,if_pos hi,sub_sub_cancel,show d-(j+1)+1=d-j by omega,raw_eq d hd]
 rw [reflectL,shape]
 have t:=floor_sum (fun j=>full d (d-j) n) k (by omega)
 apply nearest_squeeze (by positivity) _ _ same
 ·exact sub_le_sub_left t.1 _
 ·change (k:ℤ)*sc24 - _≤(k:ℤ)*sc24 - neg d k n/denom+_
  unfold neg
  omega
end D7Q.Grp
end
section
open Finset
namespace D7Q.Grp
private lemma prev_k (d k:ℕ) (hd:4≤d) (hu:d≤7)
  (hk:0<k) (kl:k<d) (j:ℕ):
  prevEval d (rGrid (d-1)) k j=higherQ (rGrid (d-1) k) (j*hRt d):=by
 rw [prevEval,if_neg hk.ne',if_neg (not_le.mpr kl),higherQ_eq,
  Nat.cast_mul,higherRoot_eq d hd hu,cubicArg]
private lemma prev_one (d:ℕ) (hd:4≤d) (j:ℕ):
  prevEval d (rGrid (d-1)) 1 j=1000000000000000000000000:=by
 rw [prevEval,if_neg (by decide),if_neg (by omega),funext (rawGrid_one (d-1) (by omega))]
 unfold resE
 split
 ·rfl
 ·have h (i:ℕ) (u:ℤ):
    cubN (fun _=> sc24) i u=sc24*(6*sc24^3):=by
   unfold cubN
   ring
  rw [cubicRaw,h,Int.mul_ediv_cancel _ (by decide)]
  rfl
private lemma pos_values (d k:ℕ) (hd:4≤d) (hu:d≤7)
  (hk:2≤k) (kl:k<d) (j:ℕ):
  (∑ t∈range (k-1),recV d (rGrid (d-1)) (t+2) j)=
   groupValue d hraw (rGrid (d-1) k) true j:=by
 let f:=fun a=>prevEval d (rGrid (d-1)) (a+1) j
 have h:(∑ t∈range (k-1),
   (prevEval d (rGrid (d-1)) (t+2-1) j - prevEval d (rGrid (d-1)) (t+2) j))=
   f 0 - f (k-1):=by
  simpa only [f,show ∀t:ℕ,t+2-1=t+1 by intro t;omega] using
   sum_range_sub' f (k-1)
 simp only [recV,←mul_sum,h,f,groupValue,Int.ofNat_eq_natCast,
  show k-1+1=k by omega,if_true]
 rw [prev_one d hd,prev_k d k hd hu (by omega) kl]
private lemma neg_values (d k:ℕ) (hd:4≤d) (hu:d≤7)
  (hk:1≤k) (kl:k<d) (j:ℕ):
  (∑ t∈range k,recV d (rGrid (d-1)) (d-t) j)=
   groupValue d hraw (rGrid (d-1) (d-k)) false j:=by
 let f:=fun a=>prevEval d (rGrid (d-1)) (d-a) j
 have h:(∑ t∈range k,
   (prevEval d (rGrid (d-1)) (d-t-1) j - prevEval d (rGrid (d-1)) (d-t) j))=
   f k - f 0:=by
  simpa only [f,Nat.sub_sub] using sum_range_sub f k
 have z:prevEval d (rGrid (d-1)) d j=0:=by
  rw [prevEval,if_neg (by omega),if_pos le_rfl]
 simp only [recV,←mul_sum,h,f,Nat.sub_zero,z,sub_zero,groupValue,Int.ofNat_eq_natCast,
  Bool.false_eq_true,if_false]
 rw [prev_k d (d-k) hd hu (by omega) (by omega)]
private lemma combined (d m:ℕ) (rank:ℕ→ℕ) (q:ℕ→ℤ) (side:Bool)
  (value:∀j,
   (∑ t∈range m,recV d (rGrid (d-1)) (rank t) j)=
    groupValue d hraw q side j) (n:ℕ):
  (∑ t∈range m,full d (rank t) n)=sSpec (groupCell d hraw q side) n:=by
 unfold full sSpec
 rw [sum_comm]
 apply sum_congr rfl
 intro a _
 simp only [recC,sum_add_distrib,←mul_sum,value,groupCell]
lemma pos_eq (d k:ℕ) (hd:4≤d) (hu:d≤7) (hk:2≤k) (kl:k<d)
  {p q:ℕ→ℤ} (hp:p=hraw) (hq:q=rGrid (d-1) k) (n:ℕ):
  pos d k n=sSpec (groupCell d p q true) n:=by
 subst p q
 exact combined d (k-1) (fun t=>t+2) _ true (pos_values d k hd hu hk kl) n
lemma neg_eq (d k:ℕ) (hd:4≤d) (hu:d≤7) (hk:1≤k) (kl:k<d)
  {p q:ℕ→ℤ} (hp:p=hraw) (hq:q=rGrid (d-1) (d-k)) (n:ℕ):
  neg d k n=sSpec (groupCell d p q false) n:=by
 subst p q
 exact combined d k (fun t=>d-t) _ false (neg_values d k hd hu hk kl) n
private lemma check7_pos (a:ℤ) (h:check7 true a=true):
  nearest (a/denom - ((4:ℤ)-2)) (5*10^23*7)=nearest (a/denom) (5*10^23*7):=by
 exact eq_of_beq h
private lemma check7_neg (a:ℤ) (h:check7 false a=true):
  nearest (4*sc24 - a/denom) (5*10^23*7)=
   nearest (4*sc24 - a/denom+((4:ℤ)-1)) (5*10^23*7):=by
 exact (eq_of_beq h).symm
lemma loss7_pos {p q:ℕ→ℤ} (hp:p=hraw) (hq:q=rGrid 6 4)
  (i:ℤ) (hi:65536≤ i) {a:ℤ}
  (ha:a=sSpec (groupCell 7 p q true) (i-65536).natAbs)
  (h:check7 true a=true):
  reflectL 7 (rGrid 7) 4 i=value7 true a:=by
 have e:a=pos 7 4 (i-65536).natAbs:=ha.trans
  (pos_eq 7 4 (by decide) (by decide) (by decide) (by decide) hp hq _).symm
 rw [e] at h ⊢
 exact pos_nearest 7 4 (by decide) (by decide) i hi (check7_pos _ h)
lemma loss7_neg {p q:ℕ→ℤ} (hp:p=hraw) (hq:q=rGrid 6 3)
  (i:ℤ) (hi:i<65536) {a:ℤ}
  (ha:a=sSpec (groupCell 7 p q false) (i-65536).natAbs)
  (h:check7 false a=true):
  reflectL 7 (rGrid 7) 4 i=value7 false a:=by
 have e:a=neg 7 4 (i-65536).natAbs:=ha.trans
  (neg_eq 7 4 (by decide) (by decide) (by decide) (by decide) hp hq _).symm
 rw [e] at h ⊢
 exact neg_nearest 7 4 (by decide) (by decide) (by decide) i hi (check7_neg _ h)
open Stp
lemma endpoints7 (n:ℕ):
  Valid7 (node7 grid7 n true) true
   (sSpec (groupCell 7 smallP (layer6 4) true) n)∧
  Valid7 (node7 grid7 n false) false
   (sSpec (groupCell 7 smallP (layer6 3) false) n):=by
 have t:=sound7 grid7 (cell7 grid6k4 0 true) (cell7 grid6k2 1 false)
  (by decide +kernel) all7 n
 rw [cell7_eq,cell7_eq] at t
 exact t
lemma loss7_of_two (h3:layer6 3=rGrid 6 3) (h4:layer6 4=rGrid 6 4)
  (i:ℕ):loss7 i=reflectL 7 (rGrid 7) 4 i:=by
 by_cases hi:i<65536
 ·have hi':(i:ℤ)<65536:=by omega
  have he:((i:ℤ)-65536).natAbs=65536-i:=by omega
  obtain ⟨ev,ec⟩:=(endpoints7 (65536-i)).2
  rw [loss7,if_pos hi,ev]
  exact (loss7_neg smallP_eq h3 _ hi' (by rw [he]) ec).symm
 ·have hi':65536≤(i:ℤ):=by omega
  have he:((i:ℤ)-65536).natAbs=i-65536:=by omega
  obtain ⟨ev,ec⟩:=(endpoints7 (i-65536)).1
  rw [loss7,if_neg hi,ev]
  exact (loss7_pos smallP_eq h4 _ hi' (by rw [he]) ec).symm
lemma loss7_eq (h:Stp.LyC 6 Stp.layer6) (i:ℕ) (_hi:i≤131072):
  loss7 i=reflectL 7 (rGrid 7) 4 i:=
 loss7_of_two (h 3 (by decide) (by decide)) (h 4 (by decide) (by decide)) i
end D7Q.Grp
end
section
open DC DM D7Q
namespace SP7.Batch
open VT7
open D7Q.Across (contribution massQ_eq loss_eq correction F_eq P_eq)
open Stp (LyC)
open Finset
def Layers:=∀d:ℕ,2≤d→d≤6→LyC d (layer d)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma layers_ok (l5:LyC 5 Stp.layer5) (l6:LyC 6 Stp.layer6):Layers:=by
 intro d hl hu
 interval_cases d
 ·exact Across.stage2
 ·exact Stp.stage3
 ·exact Stp.stage4
 ·exact l5
 ·exact l6
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma loss (layers:Layers) (d k:ℕ) (hd:3≤d) (hu:d≤7) (hk:k<d)
  (endpt:d=7→k=4):D7Q.interp (B d k)=tab (reflectL d (rGrid d) k):=by
 unfold B
 split
 ·next h=>
  rw [endpt h,h]
  exact interp_ok _ _ (Grp.loss7_eq (layers 6 (by decide) (by decide)))
 ·exact loss_eq (layers d (by omega) (by omega)) (by omega)
def Good (z:Job):=3≤z.a.d∧z.a.d≤7∧
 addThese (VXJoin.scalar z.a z.k) 700 0=(z.n:ℤ)
def matchesJob (w:Wit) (i j:Kind) (z:Job):=decide (
 i.degree=z.a.d∧nodeK i=z.k∧j.degree=z.a.j∧pieces i j=z.a.m∧
 1≤nodeK i∧nodeK i< i.degree∧(i.degree=7→nodeK i=4)∧
 certifiedC i.degree=(z.a.c:ℤ)∧(PlainBatch.endpoint w i true).2=z.a.v∧
 (PlainBatch.endpoint w ⟨7,3,false⟩ false).1=z.a.x∧(PlainBatch.endpoint w j false).1=z.a.y)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma job_ok (layers:Layers) (w:Wit) (i j:Kind) (hj:j∈kinds) (z:Job)
  (ok:Good z) (fits:matchesJob w i j z=true):
  bufC w i j=(z.n:ℤ):=by
 simp only [matchesJob,decide_eq_true_eq,PlainBatch.endpoint_eq] at fits
 obtain ⟨d,k,e,m,lk,hk,at7,c,v,x,y⟩:=fits
 obtain ⟨hd,hd',sum⟩:=ok
 rw [←d] at hd hd'
 have nd:i.degree≠2:=by omega
 have nk:nodeK i≠0:=by omega
 have hq:D7Q.interp (Q i.degree (nodeK i))=
   tab (reflectQ (i.degree-1) (rGrid (i.degree-1)) (nodeK i)):=
  massQ_eq (layers _ (by omega) (by omega)) lk (by omega)
 have hb:=loss layers _ _ hd hd' hk at7
 rw [←sum,VXJoin.scalar,←d,←k,←e,←m,←c,←v,←x,←y]
 symm
 simp only [hq,hb,total_eq,zero_add,bufC,accum,cached_pdf,centerZ]
 apply Finset.sum_congr rfl
 intro n _
 simp only [contribution,Common.minimum_eq w i hd hd',Common.threshold_eq w i j hd hd' hj,
  correction]
 simp only [F_eq,P_eq,weight,bufferedCost,charges,D7Q.cached_eq,chargeFn,bufferedProgram,bufferedRow,
  directedInt,nd,false_and,if_false,nk,cached_cdf,memoRawGrid_eq,make_lookup,entry]
 rfl
open VT7
lemma fastGood {b:Pld} {d k:ℕ} (acc:Acc7 b d k) (lo:3≤d) (hi:d≤7)
  {xs:List Job} (h:fastRun b d k xs=true):∀z∈xs,Good z:=by
 intro z hz
 have ok:=List.all_eq_true.mp h z hz
 simp only [fastTest,Norm.passes_eq,Bool.and_eq_true,beq_iff_eq] at ok
 obtain ⟨⟨rfl,rfl⟩,pass⟩:=ok
 exact ⟨lo,hi,VFastJoin.checked acc lo hi pass⟩
end SP7.Batch
end
section
open DC DM D7Q
namespace SP7.Batch
def has (w:Wit) (ps:List Args) (xs:List Job) (i j:Kind):Bool:=
 if Middle.simple (i,j) then PlainBatch.present w ps (i,j)
 else kinds.any (Region.same j) && (xs.find? (matchesJob w i j)).isSome
def amount (w:Wit) (ps:List Args) (xs:List Job) (i j:Kind):ℤ:=
 if Middle.simple (i,j) then PlainBatch.sumOf w ps i j
 else match xs.find? (matchesJob w i j) with
  | none=>0
  | some z=>z.n
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
lemma amount_ok (layers:Layers) (w:Wit) (ps:List Args) (xs:List Job)
  (a:∀r∈ps,validates r) (b:∀z∈xs,Good z)
  (i j:Kind) (h:has w ps xs i j=true):bufC w i j=amount w ps xs i j:=by
 unfold has at h
 unfold amount
 split
 ·next ok=>
  rw [if_pos ok] at h
  exact PlainBatch.correct w ps a i j ok h
 ·next no=>
  rw [if_neg no] at h
  simp only [Bool.and_eq_true,List.any_eq_true,Region.same_eq] at h
  obtain ⟨⟨u,hu,eq⟩,he⟩:=h
  subst u
  cases f:xs.find? (matchesJob w i j) with
  | none=> simp [f] at he
  | some z=>exact job_ok layers w i j hu z (b _ (List.mem_of_find?_eq_some f)) (List.find?_some f)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
lemma extend {w:Wit} {vs:List ℕ} {ws:List Wit} {rows:List (List ℕ)}
  (a:rowTest bufC w vs=true) (b:allPaired (bandTest bufC) ws rows=true):
  allPaired (bandTest bufC) (w::ws) (vs::rows)=true:=by
 rw [allPaired,b]
 simp only [bandTest,a,ite_self,Bool.and_self]
lemma sRow (n:ℕ) {ws:List Wit} {rows:List (List ℕ)}
  (a:knotBand (grid.getD n ⟨0,0,0,0⟩).p=false) (b:allPaired (bandTest bufC) ws rows=true):
  allPaired (bandTest bufC) (grid.getD n ⟨0,0,0,0⟩::ws) (sampled.getD n []::rows)=true:=by
 rw [allPaired,b]
 simp only [bandTest,a,Bool.false_eq_true,if_false,Bool.and_self]
end SP7.Batch
end
section
namespace SP7.VT7
def make32 (d k j:Nat):=Id.run do
 let mut x:=0
 for l in [0:512] do
  let i:=512*j+l
  let a:=(Q d k i).toNat+((B d k i).toNat<<<27)
  x:=x ||| (a<<<(81*l))
 return x
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values32:List Nat:=eval% (List.range 256).map (make32 3 2)
def w32 (i:Nat):=values32.getD i 0
def tq32:Nat:=eval% VG.Fast.packT (mq w32 100000000)
def tb32:Nat:=eval% VG.Fast.packT (mb w32 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab32:Pld:=⟨w32,100000000,tq32,tb32,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values42:List Nat:=eval% (List.range 256).map (make32 4 2)
def w42 (i:Nat):=values42.getD i 0
def tq42:Nat:=eval% VG.Fast.packT (mq w42 100000000)
def tb42:Nat:=eval% VG.Fast.packT (mb w42 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab42:Pld:=⟨w42,100000000,tq42,tb42,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values43:List Nat:=eval% (List.range 256).map (make32 4 3)
def w43 (i:Nat):=values43.getD i 0
def tq43:Nat:=eval% VG.Fast.packT (mq w43 100000000)
def tb43:Nat:=eval% VG.Fast.packT (mb w43 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab43:Pld:=⟨w43,100000000,tq43,tb43,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values52:List Nat:=eval% (List.range 256).map (make32 5 2)
def w52 (i:Nat):=values52.getD i 0
def tq52:Nat:=eval% VG.Fast.packT (mq w52 100000000)
def tb52:Nat:=eval% VG.Fast.packT (mb w52 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab52:Pld:=⟨w52,100000000,tq52,tb52,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values53:List Nat:=eval% (List.range 256).map (make32 5 3)
def w53 (i:Nat):=values53.getD i 0
def tq53:Nat:=eval% VG.Fast.packT (mq w53 100000000)
def tb53:Nat:=eval% VG.Fast.packT (mb w53 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab53:Pld:=⟨w53,100000000,tq53,tb53,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values63:List Nat:=eval% (List.range 256).map (make32 6 3)
def w63 (i:Nat):=values63.getD i 0
def tq63:Nat:=eval% VG.Fast.packT (mq w63 100000000)
def tb63:Nat:=eval% VG.Fast.packT (mb w63 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab63:Pld:=⟨w63,100000000,tq63,tb63,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values64:List Nat:=eval% (List.range 256).map (make32 6 4)
def w64 (i:Nat):=values64.getD i 0
def tq64:Nat:=eval% VG.Fast.packT (mq w64 100000000)
def tb64:Nat:=eval% VG.Fast.packT (mb w64 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab64:Pld:=⟨w64,100000000,tq64,tb64,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values74:List Nat:=eval% (List.range 256).map (make32 7 4)
def w74 (i:Nat):=values74.getD i 0
def tq74:Nat:=eval% VG.Fast.packT (mq w74 100000000)
def tb74:Nat:=eval% VG.Fast.packT (mb w74 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab74:Pld:=⟨w74,100000000,tq74,tb74,by decide +kernel,by decide +kernel⟩
end SP7.VT7
end
section
open DC DM D7Q
namespace SP7.Batch
open VT7
structure Tables:Prop where
 a32:Acc7 tab32 3 2
 a42:Acc7 tab42 4 2
 a43:Acc7 tab43 4 3
 a52:Acc7 tab52 5 2
 a53:Acc7 tab53 5 3
 a63:Acc7 tab63 6 3
 a64:Acc7 tab64 6 4
 a74:Acc7 tab74 7 4
end SP7.Batch
end
section
namespace SP7.VT7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma all32 (i:Nat) (h:i<256):test tab32 3 2 i=true:=by
 have ok:∀j:Fin 256,test tab32 3 2 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
lemma cert32:Acc7 tab32 3 2:=
 sound tab32 3 2 all32 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma both4 (i:Nat) (h:i<256):(test tab42 4 2 i && test tab43 4 3 i)=true:=by
 have ok:∀j:Fin 256,(test tab42 4 2 j.val && test tab43 4 3 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
lemma cert42:Acc7 tab42 4 2:=
 sound tab42 4 2 (fun i h=>(Bool.and_eq_true_iff.mp (both4 i h)).1) (by decide +kernel)
lemma cert43:Acc7 tab43 4 3:=
 sound tab43 4 3 (fun i h=>(Bool.and_eq_true_iff.mp (both4 i h)).2) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma both5 (i:Nat) (h:i<256):(test tab52 5 2 i && test tab53 5 3 i)=true:=by
 have ok:∀j:Fin 256,(test tab52 5 2 j.val && test tab53 5 3 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
lemma cert52:Acc7 tab52 5 2:=
 sound tab52 5 2 (fun i h=>(Bool.and_eq_true_iff.mp (both5 i h)).1) (by decide +kernel)
lemma cert53:Acc7 tab53 5 3:=
 sound tab53 5 3 (fun i h=>(Bool.and_eq_true_iff.mp (both5 i h)).2) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma both6 (i:Nat) (h:i<256):(test tab63 6 3 i && test tab64 6 4 i)=true:=by
 have ok:∀j:Fin 256,(test tab63 6 3 j.val && test tab64 6 4 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
lemma cert63:Acc7 tab63 6 3:=
 sound tab63 6 3 (fun i h=>(Bool.and_eq_true_iff.mp (both6 i h)).1) (by decide +kernel)
lemma cert64:Acc7 tab64 6 4:=
 sound tab64 6 4 (fun i h=>(Bool.and_eq_true_iff.mp (both6 i h)).2) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma all74 (i:Nat) (h:i<256):test tab74 7 4 i=true:=by
 have ok:∀j:Fin 256,test tab74 7 4 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
lemma cert74:Acc7 tab74 7 4:=
 sound tab74 7 4 all74 (by decide +kernel)
end SP7.VT7
end
section
open DC DM D7Q
namespace SP7.Batch
open VT7
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma verified_tables:Tables:=⟨cert32,cert42,cert43,cert52,cert53,cert63,cert64,cert74⟩
end SP7.Batch
end
section
namespace D7Q.Stp
def q5 (t:ℕ):=if t=1 then grid4k2 else grid4k4
lemma match5:Grp.Pos.Match q5 layer4 5:=by
 intro t h l
 interval_cases t<;>rfl
def p52:=Grp.Pos.pair q5 layer4 5 2 3 grid5k2
def p54:=Grp.Pos.pair q5 layer4 5 4 5 grid5k4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma twin5 (i:ℕ) (h:i<128):(run5k2 i && run5k4 i)=true:=by
 have ok:∀j:Fin 128,(p52 j.val && p54 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 have a:=ok ⟨i,h⟩
 simp only [Bool.and_eq_true] at a ⊢
 have b:=@Grp.Pos.ok q5 layer4 5 match5 (by decide)
 exact ⟨b a.1,b a.2⟩
lemma all5k2 (i:ℕ) (h:i<128):run5k2 i=true:=by
 have a:=twin5 i h
 simp only [Bool.and_eq_true] at a
 exact a.1
lemma all5k4 (i:ℕ) (h:i<128):run5k4 i=true:=by
 have a:=twin5 i h
 simp only [Bool.and_eq_true] at a
 exact a.2
lemma stage5:LyC 5 layer5:=by
 have h2:=higherCell_sound 5 (by decide) (by decide) layer4 stage4 grid5k2 2 3
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all5k2
 have h4:=higherCell_sound 5 (by decide) (by decide) layer4 stage4 grid5k4 4 5
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all5k4
 intro k hk hu
 interval_cases k
 ·exact funext fun n=>(rawGrid_one 5 (by decide) n).symm
 ·exact h2.1
 ·exact h2.2
 ·exact h4.1
 ·exact h4.2
def q6 (t:ℕ):=if t=1 then grid5k2 else grid5k4
lemma match6:Grp.Pos.Match q6 layer5 6:=by
 intro t h l
 interval_cases t<;>rfl
def p62:=Grp.Pos.pair q6 layer5 6 2 3 grid6k2
def p64:=Grp.Pos.pair q6 layer5 6 4 5 grid6k4
def p66:=Grp.Pos.pair q6 layer5 6 6 1 grid6k6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma twin6 (i:ℕ) (h:i<128):(run6k2 i && run6k4 i && run6k6 i)=true:=by
 have ok:∀j:Fin 128,(p62 j.val && p64 j.val && p66 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 have a:=ok ⟨i,h⟩
 simp only [Bool.and_eq_true] at a ⊢
 have b:=@Grp.Pos.ok q6 layer5 6 match6 (by decide)
 exact ⟨⟨b a.1.1,b a.1.2⟩,b a.2⟩
lemma all6k2 (i:ℕ) (h:i<128):run6k2 i=true:=by
 have a:=twin6 i h
 simp only [Bool.and_eq_true] at a
 exact a.1.1
lemma all6k4 (i:ℕ) (h:i<128):run6k4 i=true:=by
 have a:=twin6 i h
 simp only [Bool.and_eq_true] at a
 exact a.1.2
lemma all6k6 (i:ℕ) (h:i<128):run6k6 i=true:=by
 have a:=twin6 i h
 simp only [Bool.and_eq_true] at a
 exact a.2
lemma stage6:LyC 6 layer6:=by
 have h2:=higherCell_sound 6 (by decide) (by decide) layer5 stage5 grid6k2 2 3
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all6k2
 have h4:=higherCell_sound 6 (by decide) (by decide) layer5 stage5 grid6k4 4 5
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all6k4
 have h6:=higherCell_sound 6 (by decide) (by decide) layer5 stage5 grid6k6 6 1
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all6k6
 intro k hk hu
 interval_cases k
 ·exact funext fun n=>(rawGrid_one 6 (by decide) n).symm
 ·exact h2.1
 ·exact h2.2
 ·exact h4.1
 ·exact h4.2
 ·exact h6.1
end D7Q.Stp
end
section
open DC DM D7Q
namespace SP7.Batch
structure Family where
 j32:List Job
 j42:List Job
 j43:List Job
 j52:List Job
 j53:List Job
 j63:List Job
 j64:List Job
 j74:List Job
def Family.pick (x:Family) (i:Kind):List Job:=
 if i.degree=3∧nodeK i=2 then x.j32 else
 if i.degree=4∧nodeK i=2 then x.j42 else
 if i.degree=4∧nodeK i=3 then x.j43 else
 if i.degree=5∧nodeK i=2 then x.j52 else
 if i.degree=5∧nodeK i=3 then x.j53 else
 if i.degree=6∧nodeK i=3 then x.j63 else
 if i.degree=6∧nodeK i=4 then x.j64 else
 x.j74
structure Passed (x:Family):Prop where
 p32:∀z∈x.j32,Good z
 p42:∀z∈x.j42,Good z
 p43:∀z∈x.j43,Good z
 p52:∀z∈x.j52,Good z
 p53:∀z∈x.j53,Good z
 p63:∀z∈x.j63,Good z
 p64:∀z∈x.j64,Good z
 p74:∀z∈x.j74,Good z
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 15000 in
lemma Passed.pick {x:Family} (h:Passed x) (i:Kind):∀z∈x.pick i,Good z:=by
 unfold Family.pick
 split
 ·exact h.p32
 split
 ·exact h.p42
 split
 ·exact h.p43
 split
 ·exact h.p52
 split
 ·exact h.p53
 split
 ·exact h.p63
 split
 ·exact h.p64
 exact h.p74
def address (i:Kind):=8*i.degree+2*i.level+i.flag.toNat
def offsetAt (i j:Kind):=6*(64*address i+address j)
def hits (w:Wit) (ps:List Args) (x:Family):Nat:=
 kinds.foldr (fun i a=>kinds.foldr (fun j t=>
  let k:=if Middle.simple (i,j) then ps.findIdx (PlainBatch.fits w i j)
   else (x.pick i).findIdx (matchesJob w i j)
  t+((k%64)<<<offsetAt i j)) a) 0
def skip (r:Nat) (i j:Kind):=(r>>>offsetAt i j)%64
def fastEdge (r:Nat) (w:Wit) (ps:List Args) (x:Family) (e:Direction) (s:ℕ):Bool:=
 has w (ps.drop (skip r e.1 e.2)) ((x.pick e.1).drop (skip r e.1 e.2)) e.1 e.2 && has w (ps.drop (skip r e.2 e.1)) ((x.pick e.2).drop (skip r e.2 e.1)) e.2 e.1 &&
  decide (amount w (ps.drop (skip r e.1 e.2)) ((x.pick e.1).drop (skip r e.1 e.2)) e.1 e.2+amount w (ps.drop (skip r e.2 e.1)) ((x.pick e.2).drop (skip r e.2 e.1)) e.2 e.1≤100*(s:ℤ))
def fastRow (r:Nat) (w:Wit) (vs:List ℕ) (ps:List Args) (x:Family):=
 allPaired (fastEdge r w ps x) typePairs vs
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 15000 in
lemma fastRow_ok {r:Nat} {w:Wit} {vs:List ℕ} {ps:List Args} {x:Family}
  (a:∀r∈ps,validates r) (b:Passed x)
  (h:fastRow r w vs ps x=true) (layers:Layers):rowTest bufC w vs=true:=by
 refine pair_combine (fastEdge r w ps x) (fastEdge r w ps x) _ ?_ _ _ h h
 intro e n ok _
 simp only [fastEdge,Bool.and_eq_true] at ok
 rw [amount_ok layers w _ _ (fun z p=>a z (List.mem_of_mem_drop p)) (fun z p=>b.pick e.1 z (List.mem_of_mem_drop p)) _ _ ok.1.1,amount_ok layers w _ _ (fun z p=>a z (List.mem_of_mem_drop p)) (fun z p=>b.pick e.2 z (List.mem_of_mem_drop p)) _ _ ok.1.2]
 exact ok.2
open VT7
structure JobInput where
 v0:Int
 v1:Int
 v2:Int
 x0:Int
 x1:Int
 x2:Int
 x3:Int
 x4:Int
 values:Nat
def JobInput.val (q:JobInput) (n:Nat):=(q.values>>>(31*n)) &&& 0x7fffffff
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def jb (q:JobInput) (d k start n z:Nat):List Job:=
 let scale:=if d=3 then 57735026 else if d=4 then 35355339
  else if d=5 then 25819888 else if d=6 then 20412414 else 16903085
 (List.range n).map fun i=>
  let b:=z>>>(12*i)
  let j:=b % 8
  let m:=(b>>>3) % 16
  let v:=(b>>>7) % 4
  let y:=(b>>>9) % 8
  let u:=if v=0 then q.v0 else if v=1 then q.v1 else q.v2
  let t:=if y=0 then q.x0 else if y=1 then q.x1 else if y=2 then q.x2 else if y=3 then q.x3 else q.x4
  ⟨⟨d,j,m,scale,u,q.x0,t⟩,k,q.val (start+i)⟩
end SP7.Batch
end
section
open DC DM D7Q
namespace SP7.Batch
open VT7
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def jobsMid (q:JobInput):Family:=
 ⟨jb q 3 2 0 1 0x842++jb q 3 2 1 4 0x60c00b60b00a++jb q 3 2 5 4 0xd40d00c40c++jb q 3 2 9 3 0xf00e20e++jb q 3 2 12 1 0x42,
  jb q 4 2 13 4 0x10b70b10a90a++jb q 4 2 17 4 0x50d10c50c70c++jb q 4 2 21 3 0x10e30e10d++jb q 4 2 24 1 0x127,
  jb q 4 3 25 1 0x842++jb q 4 3 26 4 0x60c00b60b00a++jb q 4 3 30 4 0xd40d00c40c++jb q 4 3 34 3 0xf00e20e,
  jb q 5 2 37 4 0x10b70b10a90a++jb q 5 2 41 4 0x50d10c50c70c++jb q 5 2 45 4 0x10f10e30e10d++jb q 5 2 49 4 0xb60b00a80a++jb q 5 2 53 4 0x40d00c40c60c++jb q 5 2 57 4 0xf00e20e00d,
  jb q 5 3 61 1 0x842++jb q 5 3 62 4 0x60c00b60b00a++jb q 5 3 66 4 0xd40d00c40c++jb q 5 3 70 3 0xf00e226++jb q 5 3 73 1 0x42,
  jb q 6 3 74 1 0x8c2++jb q 6 3 75 4 0x68c08b68b08a++jb q 6 3 79 3 0x48d08c48c++jb q 6 3 82 1 0xa5++jb q 6 3 83 2 0x8e2a6++jb q 6 3 85 1 0xa7++jb q 6 3 86 1 0xc2++jb q 6 3 87 1 0x8d++jb q 6 3 88 1 0x842++jb q 6 3 89 4 0x60c00b60b00a++jb q 6 3 93 4 0xd40d00c40c++jb q 6 3 97 3 0xf00e20e++jb q 6 3 100 1 0x42,
  jb q 6 4 101 1 0x842++jb q 6 4 102 4 0x60c00b60b00a++jb q 6 4 106 4 0xd40d00c40c++jb q 6 4 110 3 0xf00e20e,
  jb q 7 4 113 1 0x842++jb q 7 4 114 4 0x60c00b60b00a++jb q 7 4 118 3 0x40d00c424++jb q 7 4 121 3 0xe22600d++jb q 7 4 124 1 0xf++jb q 7 4 125 1 0x42⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def tests (fam:Family):Prop:=
 fastRun tab32 3 2 fam.j32=true∧
 fastRun tab42 4 2 fam.j42=true∧
 fastRun tab43 4 3 fam.j43=true∧
 fastRun tab52 5 2 fam.j52=true∧
 fastRun tab53 5 3 fam.j53=true∧
 fastRun tab63 6 3 fam.j63=true∧
 fastRun tab64 6 4 fam.j64=true∧
 fastRun tab74 7 4 fam.j74=true
lemma goodJobs (fam:Family) (t:Tables) (h:tests fam):Passed fam:=by
 obtain ⟨h32,h42,h43,h52,h53,h63,h64,h74⟩:=h
 exact ⟨fastGood t.a32 (by decide) (by decide) h32,
  fastGood t.a42 (by decide) (by decide) h42,
  fastGood t.a43 (by decide) (by decide) h43,
  fastGood t.a52 (by decide) (by decide) h52,
  fastGood t.a53 (by decide) (by decide) h53,
  fastGood t.a63 (by decide) (by decide) h63,
  fastGood t.a64 (by decide) (by decide) h64,
  fastGood t.a74 (by decide) (by decide) h74⟩
open D7Q
open D7Q.Across (atPoint arg)
def vec (f:Nat→Int):Array Int:=Id.run do
 let mut a:=Array.emptyWithCapacity 131073
 for i in [0:131073] do
  a:=a.push (f i)
 return a
def normC:=vec (getC SP7.cached)
def normP:=vec (getP SP7.cached)
def F:=D7Q.interp fun i=>normC[i]?.getD 0
def P:=D7Q.interp fun i=>normP[i]?.getD 0
def qSum (m:Nat) (q:Int→Int) (d c u t:Int):Nat→Int→Int→Int
 | 0,_,s=> s
 | n+1,fb,s=>
  let a:=atPoint m u t n
  let fa:=F a
  let w:=max 0 (fb-fa-4)
  let v:=if w=0 then 0 else ((max 0 (q (arg d c u a)-6))*w).tdiv 100000000
  qSum m q d c u t n fa (s+v)
def qTerm (q b:Int→Int) (d j m:Nat) (c v x y:Int) (n:Nat):Int:=
 let z:=v - (2*(Int.ofNat n)+1)*500000
 let u:=Common.minimum d x z
 let t:=Common.threshold d j y z
 let base:=100000000 - F u+2 - b u+6
 let cost:=base - qSum m q d c u t m (F (atPoint m u t m)) 0
 ((P z+2)*max 0 cost+100000000 - 1).tdiv 100000000
def qMake (b:Pld):Array Nat:=Id.run do
  let mut out:=Array.emptyWithCapacity 131073
  for i in [0:256] do
   let word:=b.words i
   for j in [0:512] do
    out:=out.push (ln7 81 word j)
  return out.push b.last
def qFn (a:Array Nat):Job→Nat:=
 let q:=D7Q.interp fun i=>Int.ofNat (a[i]?.getD 0 &&& low 27)
 let r:=D7Q.interp fun i=>Int.ofNat ((a[i]?.getD 0)>>>27)
 fun z=>let t:=z.a
        (addThese (qTerm q r t.d t.j t.m t.c t.v t.x t.y) 700 0).toNat
def mem32:=qMake tab32
def gen32:=qFn mem32
def mem42:=qMake tab42
def gen42:=qFn mem42
def mem43:=qMake tab43
def gen43:=qFn mem43
def mem52:=qMake tab52
def gen52:=qFn mem52
def mem53:=qMake tab53
def gen53:=qFn mem53
def mem63:=qMake tab63
def gen63:=qFn mem63
def mem64:=qMake tab64
def gen64:=qFn mem64
def mem74:=qMake tab74
def gen74:=qFn mem74
def suggestBatch (x:Family):Nat:=
 (x.j32.map gen32++x.j42.map gen42++x.j43.map gen43++x.j52.map gen52++
  x.j53.map gen53++x.j63.map gen63++x.j64.map gen64++x.j74.map gen74).foldr
   (fun n z=>n+(z<<<31)) 0
def qPlain (p:PB.Params) (i:Nat):Int:=
 let u:=P (PB.z p i)+2
 let v:=100000002-F (PB.t p i)
 (u*max 0 v+99999999).tdiv 100000000
end SP7.Batch
end
section
namespace D7Q.VP
open PlainBatch (Records args)
open SP7.PB (Params)
def cell (a b x v:Int) (w:Nat):Params×Nat:=
 (⟨a,b,x,v,w % 1024⟩,(w>>>10) % 2147483648)
def inner (x0 x1 x2 x3 x4 v0 v1:Int) (z:Nat):Records:=
 [cell 591359135 582842712 x3 v0 (z>>>0),
 cell 386370330 373205080 x3 v0 (z>>>41),
 cell 591359135 582842712 x0 v0 (z>>>82),
 cell 386370330 373205080 x0 v0 (z>>>123),
 cell 591359135 582842712 x4 v1 (z>>>164),
 cell 591359135 582842712 x0 v1 (z>>>205),
 cell 300000000 282842712 x3 v1 (z>>>246),
 cell 238987659 217060133 x3 v1 (z>>>287),
 cell 300000000 282842712 x0 v1 (z>>>328),
 cell 238987659 217060133 x0 v1 (z>>>369),
 cell 386370330 373205080 x4 v1 (z>>>410),
 cell 386370330 373205080 x0 v1 (z>>>451),
 cell 200000000 173205080 x3 v1 (z>>>492),
 cell 200000000 173205080 x0 v1 (z>>>533),
 cell 591359135 582842712 x4 v0 (z>>>574),
 cell 300000000 282842712 x3 v0 (z>>>615),
 cell 238987659 217060133 x3 v0 (z>>>656),
 cell 300000000 282842712 x0 v0 (z>>>697),
 cell 238987659 217060133 x0 v0 (z>>>738),
 cell 386370330 373205080 x4 v0 (z>>>779),
 cell 200000000 173205080 x3 v0 (z>>>820),
 cell 200000000 173205080 x0 v0 (z>>>861),
 cell 386370330 373205080 x2 v0 (z>>>902),
 cell 316227766 300000000 x2 v0 (z>>>943),
 cell 316227766 300000000 x0 v0 (z>>>984),
 cell 280251707 261803398 x1 v0 (z>>>1025),
 cell 280251707 261803398 x0 v0 (z>>>1066),
 cell 258136175 237979589 x0 v0 (z>>>1107),
 cell 238987659 217060133 x2 v1 (z>>>1148),
 cell 211820492 186729540 x2 v1 (z>>>1189),
 cell 211820492 186729540 x0 v1 (z>>>1230),
 cell 196211650 168816503 x1 v1 (z>>>1271),
 cell 196211650 168816503 x0 v1 (z>>>1312),
 cell 185973486 156799674 x0 v1 (z>>>1353),
 cell 200000000 173205080 x2 v1 (z>>>1394),
 cell 181491539 151456854 x2 v1 (z>>>1435),
 cell 181491539 151456854 x0 v1 (z>>>1476),
 cell 170518896 138118405 x1 v1 (z>>>1517),
 cell 170518896 138118405 x0 v1 (z>>>1558),
 cell 163184982 128954791 x0 v1 (z>>>1599),
 cell 238987659 217060133 x2 v0 (z>>>1640),
 cell 211820492 186729540 x2 v0 (z>>>1681),
 cell 211820492 186729540 x0 v0 (z>>>1722),
 cell 196211650 168816503 x1 v0 (z>>>1763),
 cell 196211650 168816503 x0 v0 (z>>>1804),
 cell 185973486 156799674 x0 v0 (z>>>1845),
 cell 200000000 173205080 x2 v0 (z>>>1886),
 cell 181491539 151456854 x2 v0 (z>>>1927),
 cell 181491539 151456854 x0 v0 (z>>>1968),
 cell 170518896 138118405 x1 v0 (z>>>2009),
 cell 170518896 138118405 x0 v0 (z>>>2050),
 cell 163184982 128954791 x0 v0 (z>>>2091)]
def suggestPlain (xs:Records) (counts:Nat):Nat:=Id.run do
 let mut output:=0
 let mut j:=0
 for r in xs do
  let c:=(counts>>>(10*j)) % 1024
  let p:={r.1 with count:=c}
  let v:=(addThese (SP7.Batch.qPlain p) 700 0).toNat
  output:=output+((c+(v<<<10))<<<(41*j))
  j:=j+1
 return output
lemma fullRows (a:Records)
  (h:∀i:Fin 13,PlainBatch.valid ((a.drop (4*i.val)).take 4)=true)
  (len:a.length≤52):PlainBatch.valid a=true:=by
 unfold PlainBatch.valid
 apply List.all_eq_true.mpr
 intro x hx
 obtain ⟨n,hn,rfl⟩:=List.mem_iff_getElem.mp hx
 let i:Fin 13:=⟨n/4,by omega⟩
 have m:a[n]∈(a.drop (4*i.val)).take 4:=by
  apply List.mem_iff_getElem.mpr
  have hq:i.val=n/4:=rfl
  have lt:n % 4<((a.drop (4*i.val)).take 4).length:=by
   rw [List.length_take,List.length_drop]
   omega
  refine ⟨n%4,lt,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  congr 1
  omega
 exact List.all_eq_true.mp (h i) _ m
end D7Q.VP
end
section
open DC DM D7Q
namespace SP7.Batch
open PlainBatch (Records args each)
def midCoords (n:Nat):List Int×Nat:=
 let w:=grid.getD (n+1) ⟨0,0,0,0⟩
 let a (d k:Nat):=(PlainBatch.endpoint w ⟨d,k,false⟩ true).2
 let b (d k:Nat):=(PlainBatch.endpoint w ⟨d,k,false⟩ false).1
 let xs:=VP.inner (b 7 3) (b 6 2) (b 4 1) (b 3 0) (b 2 0) (a 7 3) (a 3 0) 0
 let c:=xs.foldr (fun r acc=>
  let mask:=units 81 700 - geBits 700 (PB.cIdx r.1) (fill 700 131072)
  (if mask=0 then 0 else mask.log2/81+1)+(acc<<<10)) 0
 ([a 7 3,a 6 2,a 4 1,b 7 3,b 6 2,b 4 1,b 3 0,b 2 0,a 3 0],c)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def coords:List (List Int×Nat):=eval% (List.range 107).map fun i => if i = 49 ∨ (39 ≤ i ∧ i < 80) then midCoords i else ([],0)
def entryAt (i:Nat):JobInput×Int×Nat:=
 let x:=coords.getD i ([],0)
 let f (n:Nat):=x.1.getD n 0
 (⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,0⟩,f 8,x.2)
def plainAt (i z:Nat):=
 let (q,v,_):=entryAt i
 VP.inner q.x0 q.x1 q.x2 q.x3 q.x4 q.v0 v z
def propose (i:Nat):Nat×Nat:=
 (suggestBatch (jobsMid (entryAt i).1),VP.suggestPlain (plainAt i 0) (entryAt i).2.2)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000000 in
def proposed:List (Nat×Nat):=eval% (List.range 41).map fun i=>propose (i+39)
def candidateAt (i:Nat):={ (entryAt i).1 with values:=(proposed.getD (i-39) (0,0)).1 }
def plainRow (i:Nat):=plainAt i (proposed.getD (i-39) (0,0)).2
def witnessAt (i:Nat):=grid.getD (i+1) ⟨0,0,0,0⟩
def chargesAt (i:Nat):=sampled.getD (i+1) []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def plan:Nat:=eval% hits (witnessAt 49) ((plainAt 49 0).map args) (jobsMid (entryAt 49).1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000000 in
lemma checkedMid (i:Fin 41):tests (jobsMid (candidateAt (i.val+39))):=by
 fin_cases i<;>as_aux_lemma=>
  unfold tests
  repeat' apply And.intro
  all_goals as_aux_lemma=>decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000000 in
lemma checkedPlain (i:Fin 41):PlainBatch.valid (plainRow (i.val+39))=true:=by
 fin_cases i<;>as_aux_lemma=>
  apply VP.fullRows
  ·intro j
   fin_cases j<;>as_aux_lemma=>decide +kernel
  ·decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000000 in
lemma fittedMid (i:Fin 41):
  fastRow plan (witnessAt (i.val+39)) (chargesAt (i.val+39)) ((plainRow (i.val+39)).map args)
   (jobsMid (candidateAt (i.val+39)))=true:=by
 fin_cases i<;>as_aux_lemma=>decide +kernel
lemma vmid (i:Fin 41) (h:Tables) (l:Layers):
  rowTest bufC (witnessAt (i.val+39)) (chargesAt (i.val+39))=true:=
 fastRow_ok (each _ (checkedPlain i))
  (goodJobs _ h (checkedMid i)) (fittedMid i) l
end SP7.Batch
end
section
open DC DM D7Q
namespace SP7.Batch
open VT7
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma closed:calculation=true:=by
 have h:=verified_tables
 have l:=layers_ok Stp.stage5 Stp.stage6
 rw [←bufferedCheck_eq,bufferedCheck]
 exact
  sRow 0 (by decide) (
  sRow 1 (by decide) (
  sRow 2 (by decide) (
  sRow 3 (by decide) (
  sRow 4 (by decide) (
  sRow 5 (by decide) (
  sRow 6 (by decide) (
  sRow 7 (by decide) (
  sRow 8 (by decide) (
  sRow 9 (by decide) (
  sRow 10 (by decide) (
  sRow 11 (by decide) (
  sRow 12 (by decide) (
  sRow 13 (by decide) (
  sRow 14 (by decide) (
  sRow 15 (by decide) (
  sRow 16 (by decide) (
  sRow 17 (by decide) (
  sRow 18 (by decide) (
  sRow 19 (by decide) (
  sRow 20 (by decide) (
  sRow 21 (by decide) (
  sRow 22 (by decide) (
  sRow 23 (by decide) (
  sRow 24 (by decide) (
  sRow 25 (by decide) (
  sRow 26 (by decide) (
  sRow 27 (by decide) (
  sRow 28 (by decide) (
  sRow 29 (by decide) (
  sRow 30 (by decide) (
  sRow 31 (by decide) (
  sRow 32 (by decide) (
  sRow 33 (by decide) (
  sRow 34 (by decide) (
  sRow 35 (by decide) (
  sRow 36 (by decide) (
  sRow 37 (by decide) (
  sRow 38 (by decide) (
  sRow 39 (by decide) (
  extend (vmid 0 h l) (
  extend (vmid 1 h l) (
  extend (vmid 2 h l) (
  extend (vmid 3 h l) (
  extend (vmid 4 h l) (
  extend (vmid 5 h l) (
  extend (vmid 6 h l) (
  extend (vmid 7 h l) (
  extend (vmid 8 h l) (
  extend (vmid 9 h l) (
  extend (vmid 10 h l) (
  extend (vmid 11 h l) (
  extend (vmid 12 h l) (
  extend (vmid 13 h l) (
  extend (vmid 14 h l) (
  extend (vmid 15 h l) (
  extend (vmid 16 h l) (
  extend (vmid 17 h l) (
  extend (vmid 18 h l) (
  extend (vmid 19 h l) (
  extend (vmid 20 h l) (
  extend (vmid 21 h l) (
  extend (vmid 22 h l) (
  extend (vmid 23 h l) (
  extend (vmid 24 h l) (
  extend (vmid 25 h l) (
  extend (vmid 26 h l) (
  extend (vmid 27 h l) (
  extend (vmid 28 h l) (
  extend (vmid 29 h l) (
  extend (vmid 30 h l) (
  extend (vmid 31 h l) (
  extend (vmid 32 h l) (
  extend (vmid 33 h l) (
  extend (vmid 34 h l) (
  extend (vmid 35 h l) (
  extend (vmid 36 h l) (
  extend (vmid 37 h l) (
  extend (vmid 38 h l) (
  extend (vmid 39 h l) (
  extend (vmid 40 h l) (
  sRow 81 (by decide) (
  sRow 82 (by decide) (
  sRow 83 (by decide) (
  sRow 84 (by decide) (
  sRow 85 (by decide) (
  sRow 86 (by decide) (
  sRow 87 (by decide) (
  sRow 88 (by decide) (
  sRow 89 (by decide) (
  sRow 90 (by decide) (
  sRow 91 (by decide) (
  sRow 92 (by decide) (
  sRow 93 (by decide) (
  sRow 94 (by decide) (
  sRow 95 (by decide) (
  sRow 96 (by decide) (
  sRow 97 (by decide) (
  sRow 98 (by decide) (
  sRow 99 (by decide) (
  sRow 100 (by decide) (
  sRow 101 (by decide) (
  sRow 102 (by decide) (
  sRow 103 (by decide) (
  sRow 104 (by decide) (
  sRow 105 (by decide) (
  sRow 106 (by decide) (
  sRow 107 (by decide) (
  sRow 108 (by decide) (
  (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end SP7.Batch
end

theorem OMA.solution : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1.H3 :=
  Slice.model_of_calculation SP7.Batch.closed
