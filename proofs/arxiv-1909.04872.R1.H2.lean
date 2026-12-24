import OMAReductions.R_arxiv_1909_04872_R1
import Mathlib

-- Credit: @ywb10150011
/-!
# A normalized, truncated singular Dirichlet problem

Step H2 of arxiv-1909.04872.R1, reduction in PR #264693.
The underlying question is from Papageorgiou, Rădulescu and Repovš,
arXiv:1909.04872, equation (25) and Remark 2.

Write d for distance to the boundary. We close the graph of the pair
(grad v, v/d) for compactly supported smooth tests in a product of L²
spaces. A local defining function and integration by parts give Hardy's
inequality, so the gradient controls both coordinates. We also prove
d^(-γ) integrable by regularizing in the same boundary charts.

For a trial value v the normalized source Y(v) = d (ℓ(v) h(v) - g(v))
has a uniform essential bound. It acts on the second graph coordinate.
The energy solver followed by the projection onto function values gives
a compact map into L². We prove compactness by smoothing and finite
sampling, and obtain a fixed point via finite dimensional approximation.

Finally a two-sided smooth truncation, Hardy's inequality and a Sobolev
estimate with exponent q > 2 give a Stampacchia iteration. This yields
the essential bound on the solution. No positivity of that solution
or uniform estimate as the cap tends to infinity is used.

The deformation argument and parts of the L² and convolution calculations
adapt the author's earlier proof in lefttosolve2/open-math-agents#326092.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Sing
open OMA.S_arxiv_1909_04872


section
/-! ## A finite dimensional zero theorem

We use the compact deformation proof from the same author's proof of
arxiv-2412.20094 (PR 326092, finite dimensional portion). Polynomial
dependence and change of variables near time zero give the integral
identity for all times. -/

abbrev V (I : Type) := I → ℝ
section
variable {I : Type} [Fintype I]
def dot (x y : V I) := ∑ i, x i * y i
abbrev vol (U : Set (V I)) : Measure (V I) := volume.restrict U
lemma dot_nn (v : V I) : 0 ≤ dot v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_pos {v : V I} (hv : v ≠ 0) : 0 < dot v v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
end

section
open Polynomial
section
variable {X : Type} [TopologicalSpace X]
def Tensor (f : ℝ → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Polynomial ℝ) (b : ι → X → ℝ),
    (∀ i, Continuous (b i)) ∧ ∀ t x, f t x = ∑ i, (a i).eval t * b i x

variable {f g : ℝ → X → ℝ}
lemma Tensor.c {u : X → ℝ} (h : Continuous u) : Tensor (fun _ => u) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => u,fun _ => h,by simp⟩

lemma Tensor.x : Tensor (fun t (_ : X) => t) :=
  ⟨Unit,inferInstance,fun _ => Polynomial.X,fun _ => 1,fun _ => continuous_const,by simp⟩

lemma Tensor.add (hf : Tensor f) (hg : Tensor g) : Tensor (fun t x => f t x + g t x) := by
  obtain ⟨I,i,a,b,h,e⟩ := hf
  obtain ⟨J,j,c,d,k,w⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,?_,?_⟩
  · rintro (l|l); exact h l; exact k l
  · intro t x
    simp [e,w,Fintype.sum_sum_type]

lemma Tensor.mul (hf : Tensor f) (hg : Tensor g) : Tensor (fun t x => f t x * g t x) := by
  obtain ⟨I,i,a,b,h,e⟩ := hf
  obtain ⟨J,j,c,d,k,w⟩ := hg
  refine ⟨I × J,inferInstance,fun l => a l.1 * c l.2,fun l x => b l.1 x * d l.2 x,
    fun l => (h _).mul (k _),fun t x => ?_⟩
  dsimp only
  rw [e,w,Finset.sum_mul,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,eval_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Tensor.sum {ι : Type} (s : Finset ι) {u : ι → ℝ → X → ℝ}
    (h : ∀ i, Tensor (u i)) : Tensor (fun t x => ∑ i ∈ s, u i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact c continuous_const
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma Tensor.prod {ι : Type} (s : Finset ι) {u : ι → ℝ → X → ℝ}
    (h : ∀ i, Tensor (u i)) : Tensor (fun t x => ∏ i ∈ s, u i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact c continuous_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma Tensor.integral [MeasurableSpace X] [BorelSpace X] [T2Space X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {s : Set X} (hs : IsCompact s) (h : Tensor f) :
    ∃ p : Polynomial ℝ, ∀ t, (∫ x in s, f t x ∂μ) = p.eval t := by
  obtain ⟨I,i,a,b,k,e⟩ := h
  refine ⟨∑ j, a j * C (∫ x in s, b j x ∂μ),fun t => ?_⟩
  simp only [e,eval_finsetSum,eval_mul,eval_C]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · exact fun i _ => ((k i).continuousOn.integrableOn_compact hs).const_mul _
end
end

section
open Metric
variable {I : Type} [Fintype I] {p : V I → V I}

section
variable [DecidableEq I]

def flow (p : V I → V I) (t : ℝ) (x : V I) := x + t • p x
def jac (p : V I → V I) (t : ℝ) (x : V I) :=
  ContinuousLinearMap.id ℝ (V I) + t • fderiv ℝ p x
end

lemma bij_flow {K : ℝ≥0} (h : LipschitzWith K p) {t : ℝ} (ht : |t| * K < 1) :
    Function.Bijective (flow p t) := by
  have e (y : V I) : ContractingWith (‖t‖₊ * K) (fun x => y - t • p x) := by
    refine ⟨by exact_mod_cast (show ‖t‖ * (K:ℝ) < 1 by rwa [Real.norm_eq_abs]),?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_sub_left,dist_smul₀,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dist_le_mul _ _) (norm_nonneg _)
  constructor
  · intro x y hxy
    exact (e (flow p t x)).fixedPoint_unique' (x:=x) (y:=y)
      (show x + t • p x - t • p x = x by abel)
      (show flow p t x - t • p y = y by rw [hxy]; unfold flow; abel)
  · intro y
    let x := (e y).fixedPoint
    have a : y - t • p x = x := (e y).fixedPoint_isFixedPt
    exact ⟨x,(sub_eq_iff_eq_add.mp a).symm⟩

section
variable [DecidableEq I]

lemma jac_tensor (h : ContDiff ℝ 1 p) : Tensor (fun t x => (jac p t x).det) := by
  have a (t : ℝ) (x : V I) : (jac p t x).det =
      (LinearMap.toMatrix' (jac p t x).toLinearMap).det :=
    (LinearMap.det_toMatrix' _).symm
  simp_rw [a,Matrix.det_apply']
  refine Tensor.sum _ fun σ => Tensor.mul (Tensor.c continuous_const) (Tensor.prod _ fun i => ?_)
  simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,jac,
    add_apply,smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  refine Tensor.add (Tensor.c continuous_const) (Tensor.mul Tensor.x (Tensor.c ?_))
  exact (continuous_apply _).comp ((h.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma flow_const {s : Set (V I)} (hs : IsCompact s) (hs' : Function.support p ⊆ s)
    (h : ContDiff ℝ 1 p) (w : V I → ℝ) (hw : Tensor (fun t x => w (flow p t x))) :
    (∫ x in s, (jac p 1 x).det * w (flow p 1 x)) = ∫ x in s, w x := by
  have hp : HasCompactSupport p := hs.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs' hs.isClosed)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hp h (by simp)
  have ct : Continuous fun q : ℝ × V I => (jac p q.1 q.2).det := by
    apply ContinuousLinearMap.continuous_det.comp
    exact continuous_const.add (continuous_fst.smul ((h.continuous_fderiv (by simp)).comp continuous_snd))
  obtain ⟨u,v,hu,_,hu',hv',hw'⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) hs
    (isOpen_lt continuous_const ct) (show {0} ×ˢ s ⊆ {q | 0 < (jac p q.1 q.2).det} from by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      change t = 0 at ht
      simp [jac,ht]
      change 0 < LinearMap.det (LinearMap.id : V I →ₗ[ℝ] V I)
      rw [LinearMap.det_id]; norm_num)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ u ∧ |t| * K < 1 :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ u from hu.mem_nhds (hu' (mem_singleton _))).and
      ((show Continuous fun y : ℝ => |y| * K by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp)))
  obtain ⟨P,e⟩ := Tensor.integral (μ:=volume) hs ((jac_tensor h).mul hw)
  have eq : P = Polynomial.C (∫ x in s, w x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (x:=(0:ℝ))
    filter_upwards [ht] with t hh
    have bi := bij_flow hK hh.2
    have fixed {x} (hx : x ∉ s) : flow p t x = x := by
      have he : p x = 0 := by_contra fun hn => hx (hs' hn)
      simp [flow,he]
    have hS : flow p t '' s = s := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        by_contra hn
        exact hn ((bi.1 (fixed hn)).symm ▸ hy)
      · intro hx
        obtain ⟨y,rfl⟩ := bi.2 x
        exact ⟨y,by_contra fun hn => hn ((fixed hn) ▸ hx),rfl⟩
    have hd (x) (_ : x ∈ s) : HasFDerivWithinAt (flow p t) (jac p t x) s x :=
      ((hasFDerivAt_id x).add (((h.differentiable (by simp)) x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
    have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs.measurableSet hd bi.1.injOn w
    rw [hS] at he
    rw [Polynomial.eval_C,← e,he]
    apply setIntegral_congr_fun hs.measurableSet
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < (jac p t x).det from hw' (show (t,x) ∈ u ×ˢ v from ⟨hh.1,hv' hx⟩))]
    rfl
  rw [e,eq,Polynomial.eval_C]
end
end

section
open Metric
variable {I : Type} [Fintype I] {p : V I → V I}

section
variable [DecidableEq I]

lemma Tensor.pow {X : Type} [TopologicalSpace X] {f : ℝ → X → ℝ}
    (h : Tensor f) (n : ℕ) : Tensor (fun t x => f t x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact c continuous_const
  | succ n ih => simp only [pow_succ]; exact ih.mul h
end

lemma ct_dot : Continuous (fun x : V I => dot x x) := by unfold dot; fun_prop

lemma Tensor.dot_flow (h : Continuous p) :
    Tensor (fun t x => dot (flow p t x) (flow p t x)) := by
  have a (i : I) : Tensor (fun t x => flow p t x i) :=
    (Tensor.c (continuous_apply i)).add (Tensor.x.mul (Tensor.c ((continuous_apply i).comp h)))
  exact Tensor.sum _ fun i => (a i).mul (a i)

lemma dct_power {s : Set (V I)} (hs : IsCompact s)
    {w j : V I → ℝ} (hw : Continuous w) (hj : Continuous j)
    (h : ∀ x ∈ s, 0 ≤ w x ∧ w x < 1) :
    Tendsto (fun n : ℕ => ∫ x in s, j x * w x ^ n) atTop (𝓝 0) := by
  rw [show (0:ℝ) = ∫ _x in s, (0:ℝ) by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖j x‖)
    (fun n => (hj.mul (hw.pow n)).aestronglyMeasurable)
    (hj.norm.continuousOn.integrableOn_compact hs)
  · intro n
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow,Real.norm_eq_abs (w x),abs_of_nonneg (h x hx).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (h x hx).1 (h x hx).2.le)
  · filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (h x hx).1 (h x hx).2).const_mul (j x)

section
variable [DecidableEq I]

lemma no_hole (h : ContDiff ℝ 1 p) (hc : HasCompactSupport p) : ∃ x, flow p 1 x = 0 := by
  by_contra! he
  let s := tsupport p ∪ closedBall (0 : V I) 1
  have hs : IsCompact s := hc.union (isCompact_closedBall _ _)
  have h0 : s ∈ 𝓝 0 := mem_of_superset (closedBall_mem_nhds _ one_pos) subset_union_right
  let F := flow p 1
  have hF : Continuous F := by unfold F flow; simp; fun_prop
  obtain ⟨y,hy,miny⟩ := hs.exists_isMinOn (nonempty_of_mem h0) (ct_dot.comp hF).continuousOn
  let m := dot (F y) (F y)
  have hm : 0 < m := dot_pos (he y)
  obtain ⟨M,hM⟩ := ((hs.union (hs.image hF)).image ct_dot).bddAbove
  have h1 (x) (hx : x ∈ s) : dot x x ≤ M := hM ⟨x,.inl hx,rfl⟩
  have h2 (x) (hx : x ∈ s) : dot (F x) (F x) ≤ M := hM ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩
  have h3 (x) (hx : x ∈ s) : m ≤ dot (F x) (F x) := miny hx
  let d := M+1-m/2
  have hd : 0 < d := by unfold d m; linarith [h2 y hy,dot_nn (F y)]
  let w (x : V I) := (M+1-dot x x) / d
  have hw : Continuous w := ((continuous_const.sub ct_dot).div_const d)
  have cw (x) (hx : x ∈ s) : 0 ≤ w x := div_nonneg (by linarith [h1 x hx]) hd.le
  have hw0 : 1 < w 0 := by
    unfold w
    rw [lt_div_iff₀ hd,one_mul]
    simp [d,dot]
    linarith
  have q : Tensor (fun t x => w (flow p t x)) := by
    simp only [w,sub_eq_add_neg,div_eq_mul_inv,← neg_one_mul (dot _ _)]
    exact ((Tensor.c continuous_const).add ((Tensor.c continuous_const).mul
      (Tensor.dot_flow h.continuous))).mul (Tensor.c continuous_const)
  have hj : Continuous fun x => (jac p 1 x).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add
      ((continuous_const (y:=(1:ℝ))).smul (h.continuous_fderiv (by simp))))
  have ht : Tendsto (fun n : ℕ => ∫ x in s, w x ^ n) atTop (𝓝 0) := by
    have a := dct_power hs (hw.comp hF) hj (fun x hx =>
      ⟨div_nonneg (by linarith [h2 x hx]) hd.le,(div_lt_iff₀ hd).mpr (by
        rw [one_mul]; unfold d; linarith [h3 x hx])⟩)
    exact a.congr (fun n => flow_const hs
      ((subset_tsupport p).trans subset_union_left) h _ (q.pow n))
  obtain ⟨r,hr,u⟩ := Metric.mem_nhds_iff.mp
    (inter_mem h0 (hw.continuousAt.preimage_mem_nhds (lt_mem_nhds hw0)))
  let T := ball (0 : V I) r
  have hp : 0 < (volume : Measure (V I)).real T :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  have g := (hw.pow n).continuousOn.integrableOn_compact (μ:=volume) hs
  apply hn.not_ge
  calc
    _ = ∫ _x in T, (1 : ℝ) := by simp
    _ ≤ ∫ x in T, w x ^ n := by
      have : IsFiniteMeasure (vol T) := ⟨by simp [vol,T,measure_ball_lt_top]⟩
      exact setIntegral_mono_on (integrable_const _) (g.mono_set fun x hx => (u hx).1)
        measurableSet_ball (fun x hx => one_le_pow₀ (show 1 ≤ w x from le_of_lt (u hx).2))
    _ ≤ _ := setIntegral_mono_set g
      ((ae_restrict_mem hs.measurableSet).mono fun x hx => pow_nonneg (cw x hx) _)
      (.of_forall fun x hx => (u hx).1)
end
end

/-! ## Persistence of an interior preimage -/

section
open Metric
variable {I : Type} [Fintype I]

section
variable [DecidableEq I]

lemma root {p : V I → V I} (h : Continuous p) (hc : HasCompactSupport p) :
    ∃ x, x + p x = 0 := by
  by_contra! he
  obtain ⟨g,hg,ha,hs⟩ := h.exists_contDiff_approx 1
    (ε:=fun x => ‖x+p x‖) (continuous_id.add h).norm (fun x => norm_pos_iff.mpr (he x))
  obtain ⟨x,hx⟩ := no_hole hg (hc.mono hs)
  simp only [flow,one_smul] at hx
  have hh := ha x
  rw [dist_eq_norm,eq_neg_of_add_eq_zero_right hx,show -x-p x = -(x+p x) by abel,norm_neg] at hh
  exact lt_irrefl _ hh

def ramp (r : ℝ) (z : V I) := max 0 (min 1 (2 - ‖z‖ / r))
end

lemma ramp_c (r : ℝ) : Continuous (ramp r : V I → ℝ) := by unfold ramp; fun_prop

lemma ramp_b (r : ℝ) (z : V I) : |ramp r z| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma ramp_e {r : ℝ} (hr : 0 < r) {z : V I} (h : ‖z‖ ≤ r) : ramp r z = 1 := by
  have := (div_le_one hr).mpr h
  unfold ramp
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

lemma ramp_z {r : ℝ} (hr : 0 < r) {z : V I} (h : 2*r ≤ ‖z‖) : ramp r z = 0 := by
  have := (le_div_iff₀ hr).mpr h
  unfold ramp
  exact max_eq_left (min_le_of_right_le (by linarith))

section
variable [DecidableEq I]

lemma touch {r : ℝ} (hr : 0 < r) {f : V I → V I} (hf : Continuous f)
    (hh : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ 2*r → ‖f z - z‖ ≤ ‖z‖/2) :
    ∃ z, ‖z‖ ≤ r ∧ f z = 0 := by
  let p := fun z => ramp r z • (f z - z)
  have hc : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V I) (2*r))
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun he => hz (by simp [p,ramp_z hr he.le])
  obtain ⟨z,hz⟩ := root (p:=p) ((ramp_c r).smul (hf.sub continuous_id)) hc
  by_cases h : ‖z‖ ≤ r
  · simp only [p,ramp_e hr h,one_smul] at hz
    exact ⟨z,h,by rw [← hz]; abel⟩
  have hp : 0 < ‖z‖ := hr.trans (lt_of_not_ge h)
  have e : ‖z‖ = ‖p z‖ := (congrArg norm (eq_neg_of_add_eq_zero_left hz)).trans (norm_neg _)
  by_cases h' : 2*r ≤ ‖z‖
  · have : p z = 0 := by simp [p,ramp_z hr h']
    rw [this,norm_zero] at e
    exact (hp.ne' e).elim
  have : ‖p z‖ ≤ ‖f z - z‖ := by
    unfold p
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (ramp_b _ _)
  exact False.elim (by linarith [hh z (le_of_not_ge h) (le_of_not_ge h')])
end
end
end

section
open Metric

lemma finite_fix {I : Type} [Fintype I] [DecidableEq I]
    {F : V I → V I} (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1) : ∃ x, F x = x := by
  obtain ⟨x,_,hx⟩ := touch (r:=2) (by norm_num) (continuous_id.sub hf)
    (fun z hz _ => by
      change ‖z - F z - z‖ ≤ ‖z‖/2
      simp only [sub_right_comm (z : V I) (F z) z, sub_self, zero_sub, norm_neg]
      linarith [hb z])
  exact ⟨x, (sub_eq_zero.mp hx).symm⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℝ} {F : E → E}

lemma approx_fix (hf : Continuous F) (_hr : 0 < r) (s : Finset E)
    (cover : ∀ x, ∃ i ∈ s, dist (F x) i < r) :
    ∃ x, ‖x - F x‖ ≤ r := by
  classical
  let W (x : E) (i : s) := max 0 (r - dist (F x) (i:E))
  let T (x : E) := ∑ i : s, W x i
  have nn (x : E) (i : s) : 0 ≤ W x i := le_max_left _ _
  have pos (x : E) : 0 < T x := by
    obtain ⟨i,hi,d⟩ := cover x
    exact Finset.sum_pos' (fun j _ => nn x j)
      ⟨⟨i,hi⟩, Finset.mem_univ _,lt_max_of_lt_right (sub_pos.mpr d)⟩
  let U (x : E) (i : s) := W x i / T x
  let L (a : V s) := ∑ i : s, (a i) • (i:E)
  have c (i : s) : Continuous fun x => W x i := by unfold W; fun_prop
  have ct : Continuous T := by unfold T; fun_prop
  have cl : Continuous L := by unfold L; fun_prop
  have cf : Continuous fun a => U (L a) :=
    (continuous_pi fun i => (c i).div ct (fun x => (pos x).ne')).comp cl
  have b (x : E) (i : s) : 0 ≤ U x i := div_nonneg (nn _ _) (pos _).le
  have one (x : E) : ∑ i : s, U x i = 1 := by
    unfold U
    rw [← Finset.sum_div]
    exact div_self (pos _).ne'
  have bd (a : V s) : ‖U (L a)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (b _ _), ← one (L a)]
    exact Finset.single_le_sum (fun j _ => b _ j) (Finset.mem_univ i)
  obtain ⟨a,ha⟩ := finite_fix (F:=fun a => U (L a)) cf bd
  let x := L a
  have he : x = L (U x) := congrArg L ha.symm
  refine ⟨x, ?_⟩
  have e : x - F x = ∑ i : s, U x i • ((i:E) - F x) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,one,one_smul]
    exact congrArg (· - F x) he
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : s, U x i * r := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (b _ _),← dist_eq_norm,dist_comm]
      by_cases h : dist (F x) (i:E) ≤ r
      · exact mul_le_mul_of_nonneg_left h (b _ _)
      · have hz : U x i = 0 := by
          simp [U,W,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
        simp [hz]
    _ = r := by rw [← Finset.sum_mul,one,one_mul]
end
end

section
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma fixed_of_totallyBounded {F : E → E} (hf : Continuous F)
    (ht : TotallyBounded (range F)) : ∃ x, F x = x := by
  classical
  obtain ⟨r,_,pr,tr⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have a (n : ℕ) : ∃ x, ‖x - F x‖ ≤ r n := by
    obtain ⟨s,hs,cover⟩ := Metric.totallyBounded_iff.mp ht (r n) (pr n)
    apply approx_fix hf (pr n) hs.toFinset
    intro x
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cover (mem_range_self x))
    exact ⟨i,hs.mem_toFinset.mpr hi,mem_ball.mp h⟩
  choose x hx using a
  have sub (n : ℕ) : F (x n) ∈ closure (range F) := subset_closure (mem_range_self _ )
  obtain ⟨y,_,φ,m,t⟩ :=
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure,isClosed_closure.isComplete⟩).tendsto_subseq sub
  have e : Tendsto (fun n => x (φ n) - F (x (φ n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hx (φ n)) (tr.comp m.tendsto_atTop)
  change Tendsto (fun n => F (x (φ n))) atTop (𝓝 y) at t
  have p : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := by
    simpa using e.add t
  exact ⟨y,tendsto_nhds_unique (hf.continuousAt.tendsto.comp p) t⟩
end

section
/-! ## The Dirichlet norm and the boundary distance -/

open Metric
variable {n : ℕ}

structure Dom (n : ℕ) where
  Ω : Set (Space n)
  hn : 2 ≤ n
  reg : IsC2Domain Ω

abbrev grad := @OMA.S_arxiv_1909_04872.gradient n
abbrev Sc (n : ℕ) := Space n → ℝ
abbrev Vec (n : ℕ) := Space n → Space n
abbrev L {X : Type} [MeasurableSpace X] (μ : Measure X) (E : Type)
    [NormedAddCommGroup E] := Lp E 2 μ
abbrev N {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X)
    (f : X → E) := lpNorm f 2 μ

namespace Dom
variable (D : Dom n)

lemma op : IsOpen D.Ω := D.reg.1
lemma bd : Bornology.IsBounded D.Ω := D.reg.2.2.1
lemma ms : MeasurableSet D.Ω := D.op.measurableSet
lemma ne : D.Ω.Nonempty := D.reg.2.1.nonempty
lemma cp : IsCompact (closure D.Ω) := D.bd.isCompact_closure
abbrev μ := volume.restrict D.Ω
instance fin : IsFiniteMeasure D.μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.bd.measure_lt_top⟩
lemma ae : ∀ᵐ x ∂D.μ, x ∈ D.Ω := ae_restrict_mem D.ms

def d (x : Space n) := infDist x (frontier D.Ω)
lemma dc : Continuous D.d := continuous_infDist_pt _
lemma dn (x) : 0 ≤ D.d x := infDist_nonneg
lemma fn : (frontier D.Ω).Nonempty := by
  have hn := D.hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact nonempty_frontier_iff.mpr
    ⟨D.ne,fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ D.bd)⟩
lemma pos {x} (hx : x ∈ D.Ω) : 0 < D.d x :=
  (isClosed_frontier.notMem_iff_infDist_pos D.fn).mp fun h => h.2 (D.op.interior_eq.symm ▸ hx)
lemma dp : ∀ᵐ x ∂D.μ, 0 < D.d x := D.ae.mono fun _ hx => D.pos hx
lemma dup : ∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ x ∂D.μ, D.d x ≤ M :=
  (OMA.R_arxiv_1909_04872_R1.distance_control D.hn D.reg).2.2.2.2

abbrev U : TopologicalSpace.Opens (Space n) := ⟨D.Ω,D.op⟩
abbrev Test := TestFunction D.U ℝ ⊤

end Dom

variable {D : Dom n}

lemma fderiv_grad (u : Sc n) (x v : Space n) :
    fderiv ℝ u x v = ⟪grad u x,v⟫ := by
  let f := fderiv ℝ u x
  have eq : f = innerSL ℝ (grad u x) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro i
    simp [f,grad,OMA.S_arxiv_1909_04872.gradient,EuclideanSpace.inner_single_right]
  exact congrArg (fun l : Space n →L[ℝ] ℝ => l v) eq

lemma norm_fderiv_grad (u : Sc n) (x : Space n) :
    ‖fderiv ℝ u x‖ = ‖grad u x‖ := by
  have e : fderiv ℝ u x = InnerProductSpace.toDual ℝ (Space n) (grad u x) := by
    ext v
    rw [fderiv_grad,InnerProductSpace.toDual_apply_apply]
  rw [e,LinearIsometryEquiv.norm_map]

lemma grad_ct {u : Sc n} (h : ContDiff ℝ 1 u) : Continuous (grad u) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (f:=fun x i => fderiv ℝ u x (EuclideanSpace.single i 1))
  exact continuous_pi fun i => (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma grad_ts (u : Sc n) : tsupport (grad u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra e
  have f : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => e (tsupport_fderiv_subset ℝ h))
  exact hx (by ext; simp [grad,OMA.S_arxiv_1909_04872.gradient,f])

namespace Dom
variable {D : Dom n} (v : D.Test)
lemma tm (p : ℝ≥0∞) : MemLp v p D.μ :=
  v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport
lemma gm : MemLp (grad v) 2 D.μ :=
  (grad_ct (v.contDiff.of_le (by simp))).memLp_of_hasCompactSupport
    (v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (grad_ts _))
end Dom
end

section
section
variable {X E F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
abbrev ML (μ : Measure X) (f : X → E) := MemLp f 2 μ
variable {u : X → E} {v : X → F}

lemma nn (μ : Measure X) (u : X → E) : 0 ≤ N μ u := by
  unfold N lpNorm
  split <;> positivity

lemma nm (h : ML μ u) : ‖h.toLp u‖ = N μ u :=
  (Lp.norm_toLp _ _).trans (toReal_eLpNorm h.1)

lemma nlp (u : L μ E) : N μ u = ‖u‖ := by
  rw [← nm (Lp.memLp u), Lp.toLp_coeFn]

lemma nsq (h : ML μ u) : N μ u ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have e : N μ u = N μ (fun x => ‖u x‖) := by
    rw [← nm h,← nm h.norm, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  rw [e,← nm h.norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.norm.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma ng {v : X → E} (h : u =ᵐ[μ] v) : N μ u = N μ v := by
  unfold N lpNorm
  rw [eLpNorm_congr_ae h, aestronglyMeasurable_congr h]

lemma nmono (hu : ML μ u) (hv : ML μ v) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) :
    N μ u ≤ N μ v := by
  rw [← nm hu,← nm hv,Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hv.2.ne (eLpNorm_mono_ae h)

lemma nsub {w : X → E} (hu : ML μ u) (hw : ML μ w) :
    N μ (u-w) ≤ N μ u + N μ w := by
  rw [← nm (hu.sub hw),← nm hu,← nm hw,MemLp.toLp_sub]
  exact norm_sub_le _ _

end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

lemma n2_eq (hf : ML μ f) : N μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← nm hf,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma n2_ip (hf : ML μ f) (hg : ML μ g) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma n2_mul (hf : ML μ f) (hg : ML μ g) :
    |∫ x, f x * g x ∂μ| ≤ N μ f * N μ g := by
  rw [← n2_ip hf hg, ← nm hf, ← nm hg]
  exact abs_real_inner_le_norm _ _

lemma n2_restrict (hf : ML μ f) (s : Set X) : N (μ.restrict s) f ≤ N μ f := by
  unfold N
  rw [← toReal_eLpNorm (hf.restrict s).1,← toReal_eLpNorm hf.1]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

end
end

section
open Metric
variable {n : ℕ}
structure Cutoff (a : Sc n) : Prop where
  cd : ContDiff ℝ 1 a
  cs : HasCompactSupport a
  rng : ∀ x, a x ∈ Icc (0:ℝ) 1

lemma glue (s : Set (Space n)) (hc : IsCompact s) (P : Sc n → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (loc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ φ : Sc n, Cutoff φ → tsupport φ ⊆ U → P φ) :
    ∃ θ : Sc n, (∀ x ∈ s, θ x = 1) ∧ P θ := by
  let R := fun a : Sc n => ∀ x, a x ∈ Icc (0:ℝ) 1
  let p := fun t : Set (Space n) => ∃ θ : Sc n,
      ContDiff ℝ 1 θ ∧ R θ ∧ (∀ x ∈ t, θ x = 1) ∧
      ∀ a : Sc n, ContDiff ℝ 1 a → R a → P (a*θ)
  suffices h : p s by
    obtain ⟨θ,_,_,e,f⟩ := h
    exact ⟨θ,e,by simpa using f 1 contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩)⟩
  have mul {a b : Sc n} (h : R a) (k : R b) : R (a*b) := fun x =>
    ⟨mul_nonneg (h x).1 (k x).1,mul_le_one₀ (h x).2 (k x).1 (k x).2⟩
  refine hc.induction_on (p:=p) ⟨0,contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩,
    by simp,fun a _ _ => by simpa using zero⟩ ?_ ?_ ?_
  · rintro t u h ⟨θ,hθ,k,e,f⟩
    exact ⟨θ,hθ,k,fun x hx => e x (h hx),f⟩
  · rintro t u ⟨a,ha,ka,ea,fa⟩ ⟨b,hb,kb,eb,fb⟩
    have j : R (1-a) := fun x => ⟨sub_nonneg.mpr (ka x).2,sub_le_self _ (ka x).1⟩
    refine ⟨a+(1-a)*b,ha.add ((contDiff_const.sub ha).mul hb),?_,?_,?_⟩
    · intro x
      refine ⟨add_nonneg (ka x).1 (mul j kb x).1,?_⟩
      exact (add_le_add_right (mul_le_of_le_one_right (j x).1 (kb x).2) _).trans_eq
        (add_sub_cancel _ _)
    · rintro x (hx|hx)
      · simp [ea _ hx]
      · simp [eb _ hx]
    intro c h k
    rw [mul_add,← mul_assoc]
    exact add _ _ (fa _ h k) (fb _ (h.mul (contDiff_const.sub ha)) (mul k j))
  · intro x hx
    obtain ⟨U,hU,H⟩ := loc x hx
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
    exact ⟨ball x b.rIn,mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds _ b.rIn_pos),b,b.contDiff,fun _ => ⟨b.nonneg,b.le_one⟩,
        fun _ h => (b.eventuallyEq_one_of_mem_ball h).self_of_nhds,
      fun a ha k => H (a*b) ⟨ha.mul b.contDiff,b.hasCompactSupport.mul_left,
        mul k (fun _ => ⟨b.nonneg,b.le_one⟩)⟩
        (tsupport_mul_subset_right.trans (by rw [b.tsupport_eq];exact hsub))⟩
end

section
open Metric
variable {n : ℕ}
namespace Dom
variable {D : Dom n} {x : Space n}

lemma smooth_mul {f g : Sc n} (h : ContDiff ℝ 1 f)
    (hg : ∀ y ∈ tsupport f, ContDiffAt ℝ 1 g y) : ContDiff ℝ 1 (f*g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport f
  · exact h.contDiffAt.mul (hg y hy)
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds hy] with z hz
    simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport f from hz)]

lemma choose_defining (h : x ∈ frontier D.Ω) :
    ∃ r : Sc n, ContDiff ℝ 1 r ∧ fderiv ℝ r x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ D.Ω → 0 < r y) ∧ (∀ y ∈ frontier D.Ω, r y = 0) ∧
      HasCompactSupport r := by
  obtain ⟨V,g,o,xV,c,_,d,e⟩ := D.reg.2.2.2 x h
  obtain ⟨a,p,s⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds xV)
  let b : ContDiffBump x := ⟨a/2,a,by linarith,by linarith⟩
  have k : tsupport (b : Sc n) ⊆ V := by rw [b.tsupport_eq];exact s
  have b1 : (b : Sc n) =ᶠ[𝓝 x] 1 :=
    b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)
  let r := (b : Sc n)*(-g)
  have eq : r =ᶠ[𝓝 x] -g := by filter_upwards [b1] with y hy; simp [r,hy]
  refine ⟨r,smooth_mul b.contDiff (fun y hy =>
    ((c.contDiffAt (o.mem_nhds (k hy))).of_le (by norm_num)).neg),?_,?_,?_,b.hasCompactSupport.mul_right⟩
  · rw [eq.fderiv_eq, fderiv_neg]
    exact neg_ne_zero.mpr d
  · filter_upwards [o.mem_nhds xV,eq] with y hy he
    intro hz
    rw [he,Pi.neg_apply]
    exact neg_pos.mpr ((e y hy).mp hz)
  · intro y hy
    by_cases hb : y ∈ tsupport (b : Sc n)
    · have v := k hb
      have l : 0 ≤ g y := le_of_not_gt fun h' => hy.2
        (D.op.interior_eq.symm ▸ (e y v).mpr h')
      have u : g y ≤ 0 := by
        by_contra! h'
        have ev : ∀ᶠ z in 𝓝 y, z ∈ V ∧ 0 < g z :=
          (eventually_mem_set.mpr (o.mem_nhds v)).and
            ((c.continuousOn.continuousAt (o.mem_nhds v)).eventually (lt_mem_nhds h'))
        obtain ⟨z,⟨zv,zp⟩,zm⟩ := mem_closure_iff_nhds.mp hy.1 _ ev
        exact zp.not_gt ((e z zv).mp zm)
      simp [r,le_antisymm u l]
    · simp [r,image_eq_zero_of_notMem_tsupport hb]

lemma local_rho (hx : x ∈ closure D.Ω) :
    ∃ (r : Sc n) (v : Space n), ContDiff ℝ 1 r ∧
    ∀ᶠ y in 𝓝 x, 1 ≤ fderiv ℝ r y v ∧ (y ∈ D.Ω → 0 < r y ∧ r y ≤ D.d y) := by
  by_cases h : x ∈ D.Ω
  · have hn := D.hn
    let i : Fin n := ⟨0,by omega⟩
    let l : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
    let r := fun y => l y + (D.d x/2-l x)
    have c : ContDiff ℝ 1 r := l.contDiff.add contDiff_const
    refine ⟨r, EuclideanSpace.single i 1,c,?_⟩
    have a := D.pos h
    have k : 0 < r x := by unfold r;linarith
    have j : r x < D.d x := by unfold r;linarith
    filter_upwards [c.continuous.continuousAt.eventually (lt_mem_nhds k),
      (isOpen_lt c.continuous D.dc).mem_nhds j] with y hy hy'
    refine ⟨?_,fun _ => ⟨hy,le_of_lt hy'⟩⟩
    rw [show fderiv ℝ r y = l from (l.hasFDerivAt.add_const _).fderiv]
    simp [l]
  have y : x ∈ frontier D.Ω := ⟨hx,fun z => h (interior_subset z)⟩
  obtain ⟨r,c,b,p,e,cs⟩ := choose_defining y
  obtain ⟨K,k⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cs c one_ne_zero
  let a := ((K:ℝ)+1)⁻¹
  have ha : 0 < a := by unfold a;positivity
  let w : Sc n := fun z => a*r z
  have cw : ContDiff ℝ 1 w := contDiff_const.mul c
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp b
  have hne : fderiv ℝ w x v ≠ 0 := by
    unfold w
    rw [fderiv_const_mul (c.differentiable one_ne_zero x)]
    exact mul_ne_zero ha.ne' hv
  let u := (2/fderiv ℝ w x v) • v
  have hw : 1 < fderiv ℝ w x u := by
    unfold u
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]
    norm_num
  refine ⟨w,u,cw,?_⟩
  filter_upwards [p,((cw.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y:=u))).continuousAt.eventually (lt_mem_nhds hw)] with z hz he
  refine ⟨le_of_lt he,fun zΩ => ⟨mul_pos ha (hz zΩ),?_⟩⟩
  obtain ⟨t,ht,eq⟩ := isClosed_frontier.exists_infDist_eq_dist D.fn z
  have g := k.dist_le_mul z t
  rw [e t ht,dist_zero_right,Real.norm_eq_abs,abs_of_pos (hz zΩ),← eq] at g
  unfold w a d
  exact (inv_mul_le_iff₀ (by positivity : 0 < (K:ℝ)+1)).mpr
    (by linarith [infDist_nonneg (x:=z) (s:=frontier D.Ω)])
end Dom
end

section
variable {n : ℕ}

section
variable {X F : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F]

lemma down {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq : q ≠ ⊤) (hpq : p ≤ q) {u : X → F} (h : MemLp u q μ) :
    lpNorm u p μ ≤ lpNorm u q μ * (μ.real univ) ^ (1/p.toReal - 1/q.toReal) := by
  have b := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq h.1
  have hfin : μ univ ^ (1/p.toReal - 1/q.toReal) ≠ ⊤ := by
    have e := hp0
    have := ENNReal.toReal_mono hq hpq
    have ep := ENNReal.toReal_pos e (ne_top_of_le_ne_top hq hpq)
    have eq := ENNReal.toReal_pos (ne_of_gt ((pos_of_ne_zero e).trans_le hpq)) hq
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le ep this)) (measure_ne_top _ _)
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top h.2.ne hfin) b
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,toReal_eLpNorm h.1,toReal_eLpNorm h.1] at r
  exact r
end

namespace Dom
variable (D : Dom n)

lemma exponents (hn : 2 ≤ n) :
    ∃ p q : ℝ, 1 < p ∧ p ≤ 2 ∧ 2 < q ∧ q⁻¹ = p⁻¹ - (n:ℝ)⁻¹ := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by linarith
  have b : 0 < (n:ℝ)-1 := by linarith
  refine ⟨2*n/(n+1),2*n/(n-1),?_,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)];linarith
  · rw [div_le_iff₀ (by positivity)];linarith
  · rw [lt_div_iff₀ b];linarith
  · field_simp;ring

def Sq (q C : ℝ) : Prop :=
  2 < q ∧ 0 < C ∧ ∀ v : D.Test, lpNorm v (ENNReal.ofReal q) D.μ ≤ C * N D.μ (grad v)

lemma sob : ∃ q C, D.Sq q C := by
  obtain ⟨p,q,a,b,c,e⟩ := exponents D.hn
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have dim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hn := D.hn
  have dimpos : 0 < Module.finrank ℝ (Space n) := by omega
  have hp' : 1 ≤ p.toNNReal := by exact_mod_cast
    (show (1:ℝ) ≤ (p.toNNReal:ℝ) by rw [Real.coe_toNNReal _ hp.le];exact a.le)
  have he : (q.toNNReal : ℝ)⁻¹ = (p.toNNReal : ℝ)⁻¹ -
      (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    simpa only [Real.coe_toNNReal _ hp.le,Real.coe_toNNReal _ hq.le,dim] using e
  let S := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) (p.toNNReal : ℝ)
  let M := (D.μ.real univ) ^ (1/(ENNReal.ofReal p).toReal - 1/(2:ℝ≥0∞).toReal)
  have hm : 0 ≤ M := by unfold M;positivity
  refine ⟨q,S*M+1,c,by positivity,fun v => ?_⟩
  have g := gm v
  have hf : MemLp (fderiv ℝ v) 2 D.μ :=
    g.mono ((v.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (.of_forall fun x => (norm_fderiv_grad v x).le)
  have le : ENNReal.ofReal p ≤ 2 := by exact_mod_cast ENNReal.ofReal_le_ofReal b
  have bnd : eLpNorm v (ENNReal.ofReal q) D.μ ≤
      (S:ℝ≥0∞) * eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) D.μ := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_le_self
      (μ:=volume) (s:=D.Ω))).trans ?_
    unfold μ
    rw [eLpNorm_restrict_eq_of_support_subset (f:=fderiv ℝ v) (s:=D.Ω) (((subset_tsupport _).trans
      (tsupport_fderiv_subset ℝ)).trans v.tsupport_subset)]
    exact eLpNorm_le_eLpNorm_fderiv_of_eq (p:=p.toNNReal) (p':=q.toNNReal) volume (v.contDiff.of_le (by simp))
      v.hasCompactSupport hp' dimpos he
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hf.mono_exponent le).2.ne) bnd
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm (tm v (ENNReal.ofReal q)).1,toReal_eLpNorm hf.1] at k
  have nd : N D.μ (fderiv ℝ v) ≤ N D.μ (grad v) :=
    nmono hf g (.of_forall fun x => (norm_fderiv_grad v x).le)
  have r := down (by positivity) (by norm_num) le hf
  exact k.trans ((mul_le_mul_of_nonneg_left
    (r.trans (mul_le_mul_of_nonneg_right nd hm)) S.coe_nonneg).trans
      (by nlinarith [nn D.μ (grad v)]))

lemma pc : ∃ C : ℝ, 0 < C ∧ ∀ v : D.Test, N D.μ v ≤ C * N D.μ (grad v) := by
  obtain ⟨q,C,c,hc,s⟩ := D.sob
  let M := (D.μ.real univ) ^ (1/(2:ℝ≥0∞).toReal - 1/(ENNReal.ofReal q).toReal)
  have hm : 0 ≤ M := by unfold M;positivity
  have b : (2:ℝ≥0∞) ≤ ENNReal.ofReal q := by exact_mod_cast ENNReal.ofReal_le_ofReal c.le
  refine ⟨C*M+1,by positivity,fun v => ?_⟩
  exact (down (by norm_num) ENNReal.ofReal_ne_top b (tm v _)).trans
    ((mul_le_mul_of_nonneg_right (s v) hm).trans (by nlinarith [nn D.μ (grad v)]))
end Dom
end

section
variable {n : ℕ} {u r : Sc n} {x : Space n}
def dd (v : Space n) (u : Sc n) (x : Space n) := fderiv ℝ u x v

lemma dd_ct (c : ContDiff ℝ 1 u) (v : Space n) : Continuous (dd v u) :=
  (c.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dd_support (v : Space n) (u : Sc n) : tsupport (dd v u) ⊆ tsupport u :=
  tsupport_fderiv_apply_subset ℝ _

lemma dd_cs (h : HasCompactSupport u) (v : Space n) : HasCompactSupport (dd v u) :=
  h.of_isClosed_subset (isClosed_tsupport _) (dd_support _ _)

lemma dd_mul (c : ContDiff ℝ 1 u) (e : ContDiff ℝ 1 r) (v x : Space n) :
    dd v (u*r) x = u x * dd v r x + r x * dd v u x := by
  unfold dd
  rw [fderiv_mul (c.differentiable one_ne_zero x) (e.differentiable one_ne_zero x)]
  simp

lemma dd_int (c : ContDiff ℝ 1 u) (h : HasCompactSupport u) (v : Space n) :
    Integrable (dd v u) := (dd_ct c v).integrable_of_hasCompactSupport (dd_cs h v)

lemma dd_zero (c : ContDiff ℝ 1 u) (h : HasCompactSupport u) (v : Space n) :
    (∫ x, dd v u x) = 0 := by
  have f : Differentiable ℝ (fun _ : Space n => (1:ℝ)) := differentiable_const _
  have q := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (v:=v) (f:=fun _ : Space n => (1:ℝ)) (g:=u)
    (by simp) (by simpa only [one_mul] using! dd_int c h v)
    (by simpa only [one_mul] using c.continuous.integrable_of_hasCompactSupport h)
    (fun x _ => f x) (fun x _ => c.differentiable one_ne_zero x)
  simpa [dd] using q

lemma dd_bd (v : Space n) (u : Sc n) (x) :
    |dd v u x| ≤ ‖v‖ * ‖grad u x‖ := by
  rw [dd,fderiv_grad,mul_comm]
  exact abs_real_inner_le_norm _ _

lemma over_cd (c : ContDiff ℝ 1 u) (cr : ContDiff ℝ 1 r)
    (hp : ∀ x ∈ tsupport u, 0 < r x) : ContDiff ℝ 1 (u/r) := by
  rw [div_eq_mul_inv]
  exact Dom.smooth_mul c (g:=r⁻¹) (fun x hx => cr.contDiffAt.inv (hp x hx).ne')

lemma hardy_local (v : Space n) (c : ContDiff ℝ 1 u) (h : HasCompactSupport u)
    (cr : ContDiff ℝ 1 r) (hp : ∀ x ∈ tsupport u, 0 < r x)
    (hl : ∀ x ∈ tsupport u, 1 ≤ dd v r x) :
    N volume (u/r) ≤ 2*N volume (dd v u) := by
  let a := u/r
  have ca := over_cd c cr hp
  have ha : HasCompactSupport a := by
    rw [show a = u*r⁻¹ from div_eq_mul_inv _ _]
    exact h.mul_right
  have ma : ML volume a := ca.continuous.memLp_of_hasCompactSupport ha
  have md : ML volume (dd v u) := (dd_ct c v).memLp_of_hasCompactSupport (dd_cs h v)
  have e : r*a = u := by
    funext x
    by_cases b : x ∈ tsupport u
    · exact mul_div_cancel₀ (u x) (hp x b).ne'
    · simp [a,image_eq_zero_of_notMem_tsupport b]
  have bound (x : Space n) :
      a x ^ 2 ≤ 4*(dd v u x)^2 - 2*dd v (u*a) x := by
    have dl : dd v u x = r x * dd v a x + a x * dd v r x :=
      (congrArg (fun t => dd v t x) e.symm).trans (dd_mul cr ca v x)
    have ee : u x = r x * a x := congrFun e.symm x
    have da := dd_mul c ca v x
    have k : a x ^ 2 ≤ dd v r x * a x ^ 2 := by
      by_cases b : x ∈ tsupport u
      · exact le_mul_of_one_le_left (sq_nonneg _) (hl x b)
      · simp [a,image_eq_zero_of_notMem_tsupport b]
    have z : dd v (u*a) x = 2*a x*dd v u x - dd v r x*a x^2 := by
      rw [da,dl,ee]
      ring
    rw [z]
    nlinarith only [k,sq_nonneg (2*dd v u x - a x)]
  have it := integral_mono ma.integrable_sq
    ((md.integrable_sq.const_mul 4).sub ((dd_int (c.mul ca) h.mul_right v).const_mul 2)) bound
  simp only [Pi.sub_apply] at it
  rw [integral_sub (md.integrable_sq.const_mul _) ((dd_int (c.mul ca) h.mul_right v).const_mul _),
    integral_const_mul,integral_const_mul,dd_zero (c.mul ca) h.mul_right,
    ← n2_eq ma,← n2_eq md] at it
  change N volume a ≤ _
  nlinarith only [nn volume (dd v u),it]
end

section
variable {n : ℕ}

section
variable {X E F : Type} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedAddCommGroup F] {v : X → E} {w : X → F}

lemma dom_norm {C : ℝ} (c : 0 ≤ C) (h : AEStronglyMeasurable v μ) (m : ML μ w)
    (b : ∀ᵐ x ∂μ, ‖v x‖ ≤ C * ‖w x‖) : ML μ v ∧ N μ v ≤ C*N μ w := by
  have g := m.norm.const_mul C
  have a : ML μ v := g.mono' h b
  have l := nmono a g (b.mono fun x hx => hx.trans (le_abs_self _))
  have e : N μ (fun x => C * ‖w x‖) = C*N μ w := by
    rw [show (fun x => C * ‖w x‖) = C • (fun x => ‖w x‖) from rfl]
    simp only [N,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg c]
    rw [← toReal_eLpNorm m.norm.1,eLpNorm_norm,toReal_eLpNorm m.1]
  exact ⟨a,l.trans_eq e⟩

lemma n_same {s : Set X} (m : ML μ v) (a : Function.support v ⊆ s) :
    N (μ.restrict s) v = N μ v := by
  unfold N
  rw [← toReal_eLpNorm (m.restrict s).1,← toReal_eLpNorm m.1,eLpNorm_restrict_eq_of_support_subset a]
end

namespace Dom
variable {D : Dom n}

def HardOn (D : Dom n) (η : Sc n) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : D.Test,
    ML D.μ ((η*⇑u)/D.d) ∧ N D.μ ((η*⇑u)/D.d) ≤ C*N D.μ (grad u)

set_option maxHeartbeats 600000 in
lemma hard_patch {η r : Sc n} {v : Space n} (a : Cutoff η) (c : ContDiff ℝ 1 r)
    (h : ∀ x ∈ tsupport η, 1 ≤ dd v r x ∧ (x ∈ D.Ω → 0 < r x ∧ r x ≤ D.d x)) :
    D.HardOn η := by
  obtain ⟨C,p,pc⟩ := D.pc
  obtain ⟨M,b⟩ := D.cp.exists_bound_of_continuousOn (dd_ct a.cd v).continuousOn
  refine ⟨2*(‖v‖ + |M| * C),by positivity,fun u => ?_⟩
  let t := η * ⇑u
  have cu : ContDiff ℝ 1 ⇑u := u.contDiff.of_le (by simp)
  have ct : ContDiff ℝ 1 t := a.cd.mul cu
  have ht : HasCompactSupport t := a.cs.mul_right
  have ts : tsupport t ⊆ D.Ω := tsupport_mul_subset_right.trans u.tsupport_subset
  have tp (x) (hx : x ∈ tsupport t) := (h x (tsupport_mul_subset_left hx)).2 (ts hx)
  have tr := fun x hx => (tp x hx).1
  have mr : ML volume (t/r) :=
    (over_cd ct c tr).continuous.memLp_of_hasCompactSupport (by
      rw [div_eq_mul_inv]; exact ht.mul_right)
  have l := hardy_local v ct ht c tr (fun x hx => (h x (tsupport_mul_subset_left hx)).1)
  have j : ML volume (dd v t) := (dd_ct ct v).memLp_of_hasCompactSupport (dd_cs ht v)
  rw [← n_same j ((subset_tsupport _).trans ((dd_support v t).trans ts))] at l
  have g : ∀ᵐ x ∂D.μ, ‖(t/D.d) x‖ ≤ ‖(t/r) x‖ := by
    filter_upwards with x
    by_cases u : x ∈ tsupport t
    · have k := tp x u
      simp only [Pi.div_apply,norm_div,Real.norm_eq_abs,abs_of_pos k.1,
        abs_of_pos (k.1.trans_le k.2)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) k.1 k.2
    · simp [image_eq_zero_of_notMem_tsupport u]
  have m := (mr.restrict D.Ω).mono ((ct.continuous.measurable.div D.dc.measurable).aestronglyMeasurable) g
  refine ⟨m, (nmono m (mr.restrict D.Ω) g).trans ((n2_restrict mr D.Ω).trans (l.trans ?_))⟩
  have a1 := dom_norm (v:=η*(dd v ⇑u)) (norm_nonneg v)
    (a.cd.continuous.mul (dd_ct cu v)).aestronglyMeasurable (gm u) (by
      filter_upwards with x
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (a.rng x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (a.rng x).2).trans (dd_bd _ _ _))
  have a2 := dom_norm (v:=⇑u*(dd v η)) (abs_nonneg M)
    (u.continuous.mul (dd_ct a.cd v)).aestronglyMeasurable (tm u 2) (by
      filter_upwards [D.ae] with x hx
      rw [Pi.mul_apply,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((b x (subset_closure hx)).trans (le_abs_self _)) (norm_nonneg _))
  have ee : dd v t = η*(dd v ⇑u) + ⇑u*(dd v η) := funext (dd_mul a.cd cu v)
  rw [ee]
  have s := lpNorm_add_le a1.1 (g:=⇑u*(dd v η)) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have z := a2.2.trans (mul_le_mul_of_nonneg_left (pc u) (abs_nonneg M))
  apply le_trans (mul_le_mul_of_nonneg_left (s.trans (add_le_add a1.2 z)) (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_eq;ring

lemma hardy (D : Dom n) : ∃ C : ℝ, 0 < C ∧ ∀ u : D.Test, ML D.μ (⇑u/D.d) ∧
    N D.μ (⇑u/D.d) ≤ C*N D.μ (grad u) := by
  have h0 : D.HardOn 0 := by
    exact ⟨0,le_rfl,fun u => by simp [N,ML,div_eq_mul_inv]⟩
  have add (a b : Sc n) (h : D.HardOn a) (k : D.HardOn b) : D.HardOn (a+b) := by
    obtain ⟨C,c,p⟩ := h
    obtain ⟨B,f,t⟩ := k
    refine ⟨C+B,add_nonneg c f,fun u => ?_⟩
    have e (s t : Sc n) : (s+t)/D.d = s/D.d + t/D.d := by ext x; simp [add_div]
    rw [add_mul,e,add_mul]
    exact ⟨(p u).1.add (t u).1,(lpNorm_add_le (p u).1 (by norm_num)).trans
      (add_le_add (p u).2 (t u).2)⟩
  have loc (x) (hx : x ∈ closure D.Ω) :
      ∃ U ∈ 𝓝 x, ∀ φ : Sc n, Cutoff φ → tsupport φ ⊆ U → D.HardOn φ := by
    obtain ⟨r,v,c,h⟩ := local_rho hx
    exact ⟨_,h,fun φ a s => hard_patch (v:=v) a c (fun y hy => s hy)⟩
  obtain ⟨θ,e,C,c,p⟩ := glue _ D.cp _ h0 add loc
  refine ⟨C+1,by positivity,fun u => ?_⟩
  have eq : θ*⇑u = ⇑u := by
    ext x
    by_cases a : x ∈ D.Ω
    · simp [e x (subset_closure a)]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => a (u.tsupport_subset h))]
  have b := p u
  rw [eq] at b
  exact ⟨b.1,b.2.trans (mul_le_mul_of_nonneg_right (by linarith) (nn _ _))⟩
end Dom
end

section
/-! A regular primitive for estimating the singular coefficient, including
    the exponents for which that coefficient need not belong to L². -/

def kernel (γ ε t : ℝ) : ℝ := (t^2+ε)^(-γ/2)
def prim (γ ε t : ℝ) : ℝ := t * kernel γ ε t

variable {γ ε t : ℝ}

lemma kp (γ : ℝ) (he : 0 < ε) (t) : 0 < kernel γ ε t :=
  Real.rpow_pos_of_pos (by positivity) _

lemma kc (γ : ℝ) (he : 0 < ε) : ContDiff ℝ 1 (kernel γ ε) := by
  unfold kernel
  exact ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
    (fun x => (show x^2+ε ≠ 0 by positivity))

lemma prim_cd (γ : ℝ) (he : 0 < ε) : ContDiff ℝ 1 (prim γ ε) :=
  contDiff_id.mul (kc γ he)

lemma prim_der (g : γ ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (t : ℝ) :
    ∃ a, (1-γ)*kernel γ ε t ≤ a ∧ HasDerivAt (prim γ ε) a t := by
  have h : 0 < t^2+ε := by positivity
  have der := (hasDerivAt_id' t).mul
    ((((hasDerivAt_id' t).pow 2).add_const ε).rpow_const (p := -γ/2) (Or.inl h.ne'))
  refine ⟨_,?_,der⟩
  simp only [kernel,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
  rw [Real.rpow_sub_one h.ne']
  have le := mul_nonneg g.1.le he.le
  field_simp
  nlinarith only [le]

lemma prim_bound (g : γ ∈ Ioo (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1)
    {M : ℝ} (h : |t| ≤ M) : |prim γ ε t| ≤ (M^2+1)^((1-γ)/2) := by
  have p := he.1
  have pos : 0 < t^2+ε := by positivity
  rw [prim,abs_mul,abs_of_pos (kp γ p t)]
  calc
    _ ≤ (t^2+ε)^(1/(2:ℝ)) * kernel γ ε t := by
      apply mul_le_mul_of_nonneg_right _ (kp γ p t).le
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    _ = (t^2+ε)^((1-γ)/2) := by
      rw [kernel,← Real.rpow_add pos]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow pos.le
      (add_le_add (by nlinarith [sq_abs t, abs_nonneg t]) he.2) (by linarith [g.2])

lemma kp_lim (γ : ℝ) (h : 0 < t) :
    Tendsto (fun ε => kernel γ ε t) (𝓝[>] (0:ℝ)) (𝓝 (t^(-γ))) := by
  have q : Tendsto (fun ε => t^2+ε) (𝓝[>] (0:ℝ)) (𝓝 (t^2)) := by
    simpa using (tendsto_const_nhds (x:=t^2)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have k := q.rpow_const (p := -γ/2) (Or.inl (by positivity))
  have e : (t^2)^(-γ/2) = t^(-γ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul h.le]; congr 1; push_cast; ring
  exact e ▸ k
end

section
variable {n : ℕ} {γ : ℝ} {η r : Sc n} {v : Space n}

lemma prim_inc (c : ContDiff ℝ 1 r) (g : γ ∈ Ioo (0:ℝ) 1)
    {ε : ℝ} (he : 0 < ε) {x} (b : 1 ≤ dd v r x) :
    (1-γ)*kernel γ ε (r x) ≤ dd v (prim γ ε ∘ r) x := by
  obtain ⟨a,le,d⟩ := prim_der g he (r x)
  have gr := sub_nonneg.mpr g.2.le
  have e : dd v (prim γ ε ∘ r) x = a * dd v r x := by
    unfold dd
    rw [fderiv_comp x d.differentiableAt (c.differentiable one_ne_zero x),
      d.hasFDerivAt.fderiv]
    simp [mul_comm]
  rw [e]
  exact le.trans (le_mul_of_one_le_right ((mul_nonneg gr (kp γ he _).le).trans le) b)

lemma prim_budget (c : ContDiff ℝ 1 r) (g : γ ∈ Ioo (0:ℝ) 1)
    (a : Cutoff η) (h : ∀ x ∈ tsupport η, 1 ≤ dd v r x) :
    ∃ B : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1,
      (∫ x, η x * kernel γ ε (r x)) ≤ B := by
  obtain ⟨M,k⟩ := a.cs.exists_bound_of_continuousOn c.continuous.continuousOn
  let C := (M^2+1)^((1-γ)/2)
  refine ⟨(C * ∫ x, |dd v η x|)/(1-γ),fun ε he => ?_⟩
  have cp := (prim_cd γ he.1).comp c
  have t := dd_int (a.cd.mul cp) a.cs.mul_right v
  have t₁ := (dd_int a.cd a.cs v).abs.const_mul C
  have i : Integrable (fun x => η x * kernel γ ε (r x)) :=
    (a.cd.continuous.mul ((kc γ he.1).continuous.comp c.continuous)).integrable_of_hasCompactSupport
      a.cs.mul_right
  apply (le_div_iff₀ (sub_pos.mpr g.2)).2
  rw [mul_comm,← integral_const_mul,← integral_const_mul,
    ← add_zero (∫ x, C * |dd v η x|),← dd_zero (a.cd.mul cp) a.cs.mul_right v,
    ← integral_add t₁ t]
  refine integral_mono (i.const_mul _) (t₁.add t) fun x => ?_
  change (1-γ)*(η x * kernel γ ε (r x)) ≤ C * |dd v η x| + dd v (η*(prim γ ε ∘ r)) x
  rw [dd_mul a.cd cp,Function.comp_apply]
  by_cases b : x ∈ tsupport η
  · have e := mul_le_mul_of_nonneg_left (prim_inc c g he.1 (h x b)) (a.rng x).1
    have o : |prim γ ε (r x)| ≤ C :=
      prim_bound g he (by simpa only [Real.norm_eq_abs] using k x b)
    have z := (neg_le_abs (prim γ ε (r x)*dd v η x)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right o (abs_nonneg _)))
    linarith only [e,z]
  · simp [image_eq_zero_of_notMem_tsupport b,
      image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (dd v η) from
        fun p => b (dd_support _ _ p))]

namespace Dom
variable {D : Dom n}

lemma sing_patch (c : ContDiff ℝ 1 r) (g : γ ∈ Ioo (0:ℝ) 1)
    (a : Cutoff η)
    (h : ∀ x ∈ tsupport η, 1 ≤ dd v r x ∧ (x ∈ D.Ω → 0 < r x ∧ r x ≤ D.d x)) :
    Integrable (fun x => η x * D.d x ^ (-γ)) D.μ := by
  obtain ⟨B,hB⟩ := prim_budget (v:=v) c g a (fun x hx => (h x hx).1)
  let f := fun (ε : ℝ) x => η x * kernel γ ε (D.d x)
  apply memLp_one_iff_integrable.mp
  refine ⟨a.cd.continuous.aestronglyMeasurable.mul
    (D.dc.measurable.pow_const _).aestronglyMeasurable,lt_of_le_of_lt
    (Lp.eLpNorm_le_of_ae_tendsto (C:=ENNReal.ofReal B) (f:=f) (u:=𝓝[>] (0:ℝ)) ?_ ?_ ?_)
      ENNReal.ofReal_lt_top⟩
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with ε he
    have i : Integrable (fun x => η x * kernel γ ε (r x)) :=
      (a.cd.continuous.mul ((kc γ he.1).continuous.comp c.continuous)).integrable_of_hasCompactSupport
        a.cs.mul_right
    have b : ∀ᵐ x ∂D.μ, ‖f ε x‖ ≤ η x * kernel γ ε (r x) := by
      filter_upwards [D.ae] with x hx
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (a.rng x).1 (kp γ he.1 _).le)]
      by_cases k : x ∈ tsupport η
      · obtain ⟨p,l⟩ := (h x k).2 hx
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by have := he.1; positivity)
            (add_le_add_left (by nlinarith) _) (by linarith [g.1])) (a.rng x).1
      · simp [image_eq_zero_of_notMem_tsupport k]
    refine (eLpNorm_mono_ae (g:=fun x => η x * kernel γ ε (r x))
      (b.mono fun x e => e.trans (le_abs_self _))).trans ?_
    apply le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm i]
    apply ENNReal.ofReal_le_ofReal
    convert hB ε he using 1
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (a.rng x).1 (kp γ he.1 _).le)])
  · intro ε
    exact (a.cd.continuous.measurable.mul
      (((D.dc.measurable.pow_const (2:ℕ)).add_const ε).pow_const _)).aestronglyMeasurable
  · filter_upwards [D.dp] with x hx
    exact tendsto_const_nhds.mul (kp_lim γ hx)

lemma sing (D : Dom n) (g : γ ∈ Ioo (0:ℝ) 1) :
    Integrable (fun x => D.d x ^ (-γ)) D.μ := by
  let P := fun η : Sc n => Integrable (fun x => η x * D.d x ^ (-γ)) D.μ
  have add (a b : Sc n) (h : P a) (k : P b) : P (a+b) := by
    simpa only [P,Pi.add_apply,add_mul] using! h.add k
  have loc (x) (hx : x ∈ closure D.Ω) :
      ∃ U ∈ 𝓝 x, ∀ φ : Sc n, Cutoff φ → tsupport φ ⊆ U → P φ := by
    obtain ⟨r,v,c,h⟩ := local_rho hx
    exact ⟨_,h,fun φ a s => sing_patch (v:=v) c g a (fun y hy => s hy)⟩
  obtain ⟨θ,e,i⟩ := glue _ D.cp P (by simp [P]) add loc
  exact i.congr (D.ae.mono fun x hx => by simp [e x (subset_closure hx)])
end Dom
end

section
/-! The graph of smooth tests in the product of the grad and weighted L² spaces. -/
variable {n : ℕ}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma mult_exists (w : X → ℝ) (m : AEStronglyMeasurable w μ)
    (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |w x| ≤ C) :
    ∃ T : L μ ℝ →L[ℝ] L μ ℝ, ∀ u, ⇑(T u) =ᵐ[μ] w * ⇑u := by
  obtain ⟨C,c,h⟩ := b
  have aux (u : L μ ℝ) : ML μ (w * ⇑u) ∧ N μ (w * ⇑u) ≤ C*N μ ⇑u := by
    refine dom_norm c (m.mul (Lp.memLp u).1) (Lp.memLp u) ?_
    filter_upwards [h] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let p := fun u => (aux u).1.toLp _
  have e (u) : ⇑(p u) =ᵐ[μ] w * ⇑u := (aux u).1.coeFn_toLp
  let a : L μ ℝ →ₗ[ℝ] L μ ℝ :=
    { toFun := p
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [e (u+v),e u,e v,Lp.coeFn_add u v,Lp.coeFn_add (p u) (p v)]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₅,Pi.add_apply,Pi.mul_apply,h₂,h₃,h₄,mul_add]
      map_smul' := by
        intro k u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [e (k • u),e u,Lp.coeFn_smul k u,Lp.coeFn_smul k (p u)]
          with x a b c d
        simp only [a,d,Pi.smul_apply,Pi.mul_apply,c,b,smul_eq_mul,mul_left_comm] }
  have ha (u : L μ ℝ) : ‖a u‖ ≤ C * ‖u‖ := by
    change ‖(aux u).1.toLp _‖ ≤ _
    rw [nm,← nlp u]
    exact (aux u).2
  exact ⟨a.mkContinuous C ha,e⟩
end

namespace Dom
variable (D : Dom n)
lemma dist_exists :
    ∃ T : L D.μ ℝ →L[ℝ] L D.μ ℝ, ∀ u, ⇑(T u) =ᵐ[D.μ] D.d * ⇑u := by
  obtain ⟨C,p,h⟩ := D.dup
  exact mult_exists _ D.dc.aestronglyMeasurable
    ⟨C,by linarith,h.mono fun x hx => by rw [abs_of_nonneg (D.dn x)]; exact hx⟩

def T := D.dist_exists.choose
lemma t_ae (u) : ⇑(D.T u) =ᵐ[D.μ] D.d * ⇑u := D.dist_exists.choose_spec u
end Dom
end

section
variable {n : ℕ}
namespace Dom

variable {D : Dom n}

lemma grad_add (u v : D.Test) :
    grad ⇑(u+v) = grad u + grad v := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [Pi.add_apply,inner_add_left,← fderiv_grad,← fderiv_grad,← fderiv_grad]
  change fderiv ℝ (⇑u + ⇑v) x w = _
  rw [fderiv_add (u.contDiff.differentiable (by simp) x)
    (v.contDiff.differentiable (by simp) x)]
  rfl

lemma grad_smul (k : ℝ) (u : D.Test) :
    grad ⇑(k • u) = k • grad u := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [Pi.smul_apply,real_inner_smul_left,← fderiv_grad,← fderiv_grad]
  change fderiv ℝ (k • ⇑u) x w = _
  rw [fderiv_const_smul (u.contDiff.differentiable (by simp) x)]
  rfl

lemma grad_sub (u v : D.Test) :
    grad ⇑(u-v) = grad u - grad v := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v,grad_add,grad_smul,neg_one_smul,sub_eq_add_neg]

lemma wm (u : D.Test) : ML D.μ (⇑u/D.d) := (D.hardy.choose_spec.2 u).1

variable (D)
abbrev Pair := WithLp 2 (L D.μ (Space n) × L D.μ ℝ)

def G : D.Test →ₗ[ℝ] D.Pair where
  toFun u := WithLp.toLp 2 ((gm u).toLp _,(wm u).toLp _)
  map_add' u v := by
    apply (WithLp.equiv 2 _).injective
    change ((gm (u+v)).toLp _,(wm (u+v)).toLp _) =
      ((gm u).toLp _ + (gm v).toLp _, (wm u).toLp _ + (wm v).toLp _)
    refine Prod.ext ?_ ?_
    · exact (MemLp.toLp_congr (gm (u+v)) _ (Eventually.of_forall (congrFun (grad_add u v)))).trans
        (MemLp.toLp_add (gm u) (gm v))
    · have eq : ⇑(u+v)/D.d = ⇑u/D.d + ⇑v/D.d := by
        funext x
        exact add_div (u x) (v x) (D.d x)
      exact (MemLp.toLp_congr (wm (u+v)) _ (Eventually.of_forall (congrFun eq))).trans
        (MemLp.toLp_add (wm u) (wm v))
  map_smul' k u := by
    apply (WithLp.equiv 2 _).injective
    change ((gm (k • u)).toLp _,(wm (k • u)).toLp _) =
      (k • (gm u).toLp _, k • (wm u).toLp _)
    refine Prod.ext ?_ ?_
    · exact (MemLp.toLp_congr (gm (k • u)) _ (Eventually.of_forall (congrFun (grad_smul k u)))).trans
        (MemLp.toLp_const_smul k (gm u))
    · have eq : ⇑(k • u)/D.d = k • (⇑u/D.d) := by
        ext x
        change (k * u x)/D.d x = k * (u x / D.d x)
        exact mul_div_assoc _ _ _
      exact (MemLp.toLp_congr (wm (k • u)) _ (Eventually.of_forall (congrFun eq))).trans
        (MemLp.toLp_const_smul k (wm u))

def W : Submodule ℝ D.Pair := (LinearMap.range D.G).topologicalClosure

instance wc : CompleteSpace D.W :=
  (LinearMap.range D.G).isClosed_topologicalClosure.completeSpace_coe

def A : D.W →L[ℝ] L D.μ (Space n) :=
  (WithLp.fstL 2 ℝ _ _).comp D.W.subtypeL
def B : D.W →L[ℝ] L D.μ ℝ :=
  (WithLp.sndL 2 ℝ _ _).comp D.W.subtypeL
def J := D.T.comp D.B
def embed : D.Test →ₗ[ℝ] D.W := D.G.codRestrict D.W
  (fun u => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u))

lemma A_emb (u : D.Test) : D.A (D.embed u) = (gm u).toLp _ := rfl
lemma B_emb (u : D.Test) : D.B (D.embed u) = (wm u).toLp _ := rfl
lemma J_ae (u : D.W) : ⇑(D.J u) =ᵐ[D.μ] D.d * ⇑(D.B u) := D.t_ae _
lemma J_emb (u : D.Test) : D.J (D.embed u) = (tm u 2).toLp _ := by
  apply Lp.ext
  refine (D.J_ae _).trans (EventuallyEq.trans ?_ (tm u 2).coeFn_toLp.symm)
  rw [B_emb]
  filter_upwards [(wm u).coeFn_toLp,D.dp] with x h hx
  simp only [Pi.mul_apply,h,Pi.div_apply]
  exact mul_div_cancel₀ _ hx.ne'
end Dom
end

section
variable {n : ℕ}
namespace Dom
variable (D : Dom n)

lemma dense (u : D.W) : ∃ φ : ℕ → D.Test, Tendsto (D.embed ∘ φ) atTop (𝓝 u) := by
  have h : u.val ∈ closure (Set.range D.G) := u.property
  obtain ⟨z,e,t⟩ := mem_closure_iff_seq_limit.mp h
  choose φ j using e
  refine ⟨φ,tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun i => D.G (φ i)) _ _
  simpa only [j] using t

lemma bw : ∃ C : ℝ, 0 < C ∧ ∀ u : D.W, ‖D.B u‖ ≤ C * ‖D.A u‖ := by
  obtain ⟨C,c,h⟩ := D.hardy
  refine ⟨C,c,fun u => ?_⟩
  obtain ⟨φ,t⟩ := D.dense u
  refine le_of_tendsto_of_tendsto (D.B.continuous.continuousAt.tendsto.comp t).norm
    (tendsto_const_nhds.mul (D.A.continuous.continuousAt.tendsto.comp t).norm) ?_
  filter_upwards with i
  change ‖D.B (D.embed (φ i))‖ ≤ C * ‖D.A (D.embed (φ i))‖
  rw [B_emb,A_emb,nm,nm]
  exact (h _).2

lemma control : ∃ C : ℝ, 0 < C ∧ ∀ u : D.W, ‖u‖ ≤ C * ‖D.A u‖ := by
  obtain ⟨C,c,b⟩ := D.bw
  refine ⟨1+C,by positivity,fun u => ?_⟩
  have eq : ‖u‖^2 = ‖D.A u‖^2 + ‖D.B u‖^2 := WithLp.prod_norm_sq_eq_of_L2 u.val
  have h : ‖u‖ ≤ ‖D.A u‖ + ‖D.B u‖ := by
    nlinarith only [eq,norm_nonneg (D.A u),norm_nonneg (D.B u),
      mul_nonneg (norm_nonneg (D.A u)) (norm_nonneg (D.B u))]
  linarith [b u]

def energy : D.W →L[ℝ] D.W →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D.A D.A

lemma coercive : IsCoercive D.energy := by
  obtain ⟨C,c,h⟩ := D.control
  refine ⟨(C^2)⁻¹,by positivity,fun x => ?_⟩
  change _ ≤ ⟪D.A x,D.A x⟫
  rw [real_inner_self_eq_norm_sq,mul_assoc,← sq,inv_mul_le_iff₀ (sq_pos_of_pos c)]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h x) 2

/-- Linear Dirichlet solver with datum Y corresponding to the source Y/d. -/
def P : L D.μ ℝ →L[ℝ] D.W :=
  D.coercive.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint D.B)

lemma weak (Y : L D.μ ℝ) (u : D.W) : ⟪D.A (D.P Y),D.A u⟫ = ⟪Y,D.B u⟫ := by
  let e := D.coercive.continuousLinearEquivOfBilin
  change D.energy (D.P Y) u = _
  rw [← D.coercive.continuousLinearEquivOfBilin_apply]
  change ⟪e (e.symm _),u⟫ = _
  rw [e.apply_symm_apply]
  exact ContinuousLinearMap.adjoint_inner_left D.B u Y

end Dom
end

section
/-! The graph is precisely the simultaneous L² closure in the question. -/
variable {n : ℕ}
namespace Dom
variable (D : Dom n)

lemma closed_pair : IsClosed (range (D.J.prod D.A)) := by
  obtain ⟨C,c,h⟩ := D.control
  have a : AntilipschitzWith ⟨C,c.le⟩ (D.J.prod D.A) := by
    refine (antilipschitzWith_iff_le_mul_dist (f:=D.J.prod D.A) (K:=⟨C,c.le⟩)).mpr ?_
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,Prod.norm_def]
    exact (h (x-y)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) c.le)
  exact a.isClosed_range (D.J.prod D.A).uniformContinuous

lemma lift_test {v : Sc n} {V : Vec n} (h : HasZeroTraceGradient D.Ω v V) :
    ∃ x : D.W, ⇑(D.J x) =ᵐ[D.μ] v ∧ ⇑(D.A x) =ᵐ[D.μ] V := by
  obtain ⟨m,p,t⟩ := h
  have e : (m.toLp v,p.toLp V) ∈ range (D.J.prod D.A) := by
    apply D.closed_pair.closure_subset
    rw [EMetric.mem_closure_iff]
    intro ε hε
    obtain ⟨φ,c,k,s,b,d⟩ := t ε hε
    let u : D.Test := ⟨φ,c,k,s⟩
    refine ⟨(D.J (D.embed u),D.A (D.embed u)),⟨D.embed u,rfl⟩,?_⟩
    rw [J_emb,A_emb,Prod.edist_eq]
    simp only [Lp.edist_toLp_toLp,max_lt_iff]
    exact ⟨b,d⟩
  obtain ⟨x,hx⟩ := e
  have a : D.J x = m.toLp v := congrArg Prod.fst hx
  have j : D.A x = p.toLp V := congrArg Prod.snd hx
  exact ⟨x,by rw [a];exact m.coeFn_toLp, by rw [j];exact p.coeFn_toLp⟩

lemma zero_trace (u : D.W) :
    HasZeroTraceGradient D.Ω (D.J u) (D.A u) := by
  obtain ⟨φ,t⟩ := D.dense u
  refine ⟨Lp.memLp _,Lp.memLp _,fun ε hε => ?_⟩
  have a := EMetric.tendsto_nhds.mp (D.J.continuous.continuousAt.tendsto.comp t) ε hε
  have b := EMetric.tendsto_nhds.mp (D.A.continuous.continuousAt.tendsto.comp t) ε hε
  obtain ⟨j,a',b'⟩ := (a.and b).exists
  refine ⟨φ j,(φ j).contDiff,(φ j).hasCompactSupport,(φ j).tsupport_subset,?_⟩
  change edist (D.J (D.embed (φ j))) (D.J u) < ε at a'
  change edist (D.A (D.embed (φ j))) (D.A u) < ε at b'
  rw [edist_comm,J_emb,← Lp.toLp_coeFn (D.J u) (Lp.memLp _),Lp.edist_toLp_toLp] at a'
  rw [edist_comm,A_emb,← Lp.toLp_coeFn (D.A u) (Lp.memLp _),Lp.edist_toLp_toLp] at b'
  exact ⟨a',b'⟩
end Dom
end

section
variable {n : ℕ}

def smoothBy (f κ : Sc n) := MeasureTheory.convolution f κ
  (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma smoothBy_eq (f κ : Sc n) (x : Space n) :
    smoothBy f κ x = ∫ z, f (x-z) * κ z := by
  rw [smoothBy, MeasureTheory.convolution_eq_swap]
  rfl

lemma smoothBy_int {f g κ : Sc n} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous κ) (hs : HasCompactSupport κ) :
    Integrable (Function.uncurry fun x z => f (x-z) * κ z * g x) (volume.prod volume) := by
  obtain ⟨c,hc'⟩ := hs.exists_bound_of_continuous hc
  have hi := hf.comp_neg
  have h := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hg.mul_prod hi)
  have hg' := h.bdd_mul (show AEStronglyMeasurable (fun p : Space n × Space n => κ p.2) _
    from (hc.comp continuous_snd).aestronglyMeasurable) (ae_of_all _ (fun p => hc' p.2))
  refine hg'.congr (ae_of_all _ fun p => ?_)
  change κ p.2 * (g p.1 * f (-(p.2-p.1))) = f (p.1-p.2) * κ p.2 * g p.1
  rw [neg_sub]
  ring

structure Kernel (κ : Sc n) : Prop where
  sm : ContDiff ℝ (↑(⊤ : ℕ∞)) κ
  cs : HasCompactSupport κ
  nn : ∀ z, 0 ≤ κ z
  mass : ∫ z, κ z = 1

lemma Kernel.int {κ : Sc n} (k : Kernel κ) : Integrable κ :=
  k.sm.continuous.integrable_of_hasCompactSupport k.cs

lemma Kernel.smooth {κ f : Sc n} (k : Kernel κ) (hf : Integrable f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (smoothBy f κ) :=
  k.cs.contDiff_convolution_right _ hf.locallyIntegrable k.sm

lemma smoothBy_pair {f g κ : Sc n} (k : Kernel κ)
    (hf : ML volume f) (hg : ML volume g) (fi : Integrable f) (gi : Integrable g) :
    (∫ x, (smoothBy f κ x-f x)*g x) =
    ∫ z, (∫ x, (f (x-z)-f x)*g x) * κ z := by
  have hi := (smoothBy_int fi gi k.sm.continuous k.cs).sub
    ((hf.integrable_mul hg).mul_prod k.int)
  let h := fun x z => f (x-z)*κ z*g x - f x*g x*κ z
  have hu : Integrable (Function.uncurry h) (volume.prod volume) := hi
  refine Eq.trans ?_ ((integral_integral_swap hu).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have hix : Integrable (fun z => f (x-z)*κ z) :=
      (hf.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul
        (k.sm.continuous.memLp_of_hasCompactSupport k.cs : ML volume κ)
    unfold h
    rw [integral_sub (hix.mul_const _) (k.int.const_mul _),integral_mul_const,
      integral_const_mul,k.mass,smoothBy_eq]
    ring
  · apply integral_congr_ae
    filter_upwards with z
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold h
    ring
end

section
variable {n : ℕ} {D : Dom n}
namespace Dom

lemma tmv (u : D.Test) : ML volume ⇑u :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

lemma tiv (u : D.Test) : Integrable ⇑u :=
  u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport

lemma gmv (u : D.Test) : ML volume (grad u) :=
  (grad_ct (u.contDiff.of_le (by simp))).memLp_of_hasCompactSupport
    (u.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (grad_ts _))

lemma tv (u : D.Test) : N D.μ u = N volume u :=
  n_same (tmv _) ((subset_tsupport _).trans u.tsupport_subset)
lemma gv (u : D.Test) : N D.μ (grad u) = N volume (grad u) :=
  n_same (gmv _) ((subset_tsupport _).trans ((grad_ts _).trans u.tsupport_subset))

lemma shift_der (u : D.Test) (z : Space n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, u (x + s • z) * u x)
      (∫ x, dd z u (x + t • z) * u x) t := by
  have c : ContDiff ℝ 1 ⇑u := u.contDiff.of_le (by simp)
  obtain ⟨K,h⟩ := ContDiff.lipschitzWith_of_hasCompactSupport u.hasCompactSupport c one_ne_zero
  have i (s : ℝ) : Integrable (fun x => u (x + s • z) * u x) :=
    ((tmv u).comp_measurePreserving (measurePreserving_add_right volume (s • z))).integrable_mul
      (tmv u)
  have b := (tiv u).norm.const_mul ((K:ℝ) * ‖z‖)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ:=volume)
    (F:=fun s : ℝ => fun x => u (x + s • z)*u x)
    (F':=fun x => dd z u (x+t • z)*u x)
    univ_mem (.of_forall fun s => (i s).1) (i t)
    (((dd_ct c z).comp (continuous_id.add continuous_const)).mul u.continuous).aestronglyMeasurable
    ?_ b ?_).2
  · filter_upwards with x
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ s _
    rw [dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_right (h.dist_le_mul _ _) (norm_nonneg _)).trans ?_
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm]
    simp only [Real.coe_nnabs,abs_of_nonneg (show 0 ≤ (K:ℝ) * ‖z‖ * ‖u x‖ by positivity)]
    exact le_of_eq (by ring)
  · filter_upwards with x
    have j : HasDerivAt (fun s : ℝ => x+s • z) z t := by
      simpa using (((hasDerivAt_id' t).smul_const z).const_add x)
    exact (((c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t j)).mul_const (u x)

lemma shift_pair (u : D.Test) (z : Space n) :
    |∫ x, (u (x-z)-u x)*u x| ≤ ‖z‖ * N volume (grad u) * N volume u := by
  let F := fun s : ℝ => ∫ x, u (x+s • (-z))*u x
  have b (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
      ‖deriv F s‖ ≤ ‖z‖ * N volume (grad u) * N volume u := by
    rw [show deriv F s = _ from (shift_der u (-z) s).deriv,Real.norm_eq_abs]
    have h := measurePreserving_add_right volume (s • (-z))
    have c := dd_ct (u.contDiff.of_le (by simp)) (-z)
    have m := (gmv u).comp_measurePreserving h
    have a := dom_norm (norm_nonneg z) (c.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      m (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs,norm_neg,Function.comp_apply,id_eq,Pi.add_apply] using dd_bd (-z) u (x + s • (-z)))
    have e : N volume (grad u ∘ (fun x => x+s • (-z))) = N volume (grad u) := by
      unfold N
      rw [← toReal_eLpNorm m.1,eLpNorm_comp_measurePreserving (gmv u).1 h,toReal_eLpNorm (gmv u).1]
    rw [← e]
    exact (n2_mul a.1 (tmv u)).trans (mul_le_mul_of_nonneg_right a.2 (nn _ _))
  have r := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (shift_der u (-z) s).differentiableAt) b (convex_Icc _ _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [sub_mul]
  have m : ML volume (fun x => u (x-z)) :=
    (tmv u).comp_measurePreserving (measurePreserving_sub_right volume z)
  erw [integral_sub (m.integrable_mul (tmv u)) ((tmv u).integrable_mul (tmv u))]
  simpa only [F,one_smul,zero_smul,add_zero,← sub_eq_add_neg,sub_zero,norm_one,mul_one,
    Real.norm_eq_abs,abs_one,Pi.mul_apply] using r
end Dom
end

section
variable {n : ℕ} {D : Dom n} {κ : Sc n}

lemma pick_kernel {r : ℝ} (p : 0 < r) :
    ∃ κ : Sc n, Kernel κ ∧ ∀ z ∈ tsupport κ, ‖z‖ ≤ r := by
  let b : ContDiffBump (0 : Space n) := ⟨r/2,r,by linarith,by linarith⟩
  exact ⟨b.normed volume,⟨b.contDiff_normed,b.hasCompactSupport_normed,
    b.nonneg_normed,b.integral_normed⟩,fun z hz => by
      rw [b.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hz
      exact hz⟩

namespace Dom

def mass (D : Dom n) := N D.μ (fun _ => (1:ℝ))

lemma mass_nn (D : Dom n) : 0 ≤ D.mass := nn _ _

lemma l1 (u : D.Test) : (∫ x, ‖u x‖) ≤ N D.μ u * D.mass := by
  have e : (∫ x in D.Ω, ‖u x‖) = ∫ x, ‖u x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (u.tsupport_subset h)),norm_zero])
  have b := n2_mul (tm u 2).norm (memLp_const (1:ℝ))
  simp only [mul_one] at b
  rw [← e]
  refine (le_abs_self _).trans (b.trans ?_)
  unfold mass N
  rw [← toReal_eLpNorm (tm u 2).norm.1,eLpNorm_norm,toReal_eLpNorm (tm u 2).1]

lemma pair_error (u : D.Test) (k : Kernel κ) {r : ℝ}
    (s : ∀ z ∈ tsupport κ, ‖z‖ ≤ r) :
    |∫ x, (smoothBy u κ x-u x)*u x| ≤ r * N D.μ (grad u) * N D.μ u := by
  rw [smoothBy_pair k (tmv u) (tmv u) (tiv u) (tiv u),← Real.norm_eq_abs,gv,tv]
  refine (norm_integral_le_of_norm_le (k.int.const_mul
    (r * N volume (grad u) * N volume u)) ?_).trans_eq
    (by rw [integral_const_mul,k.mass,mul_one])
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.nn z)]
  by_cases hx : z ∈ tsupport κ
  · exact mul_le_mul_of_nonneg_right ((shift_pair u z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s z hx) (nn _ _)) (nn _ _))) (k.nn z)
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma smooth_control (u : D.Test) (k : Kernel κ) {r δ : ℝ}
    (s : ∀ z ∈ tsupport κ, ‖z‖ ≤ r) (p : 0 < r) (d : 0 < δ)
    (b : ∀ x ∈ D.Ω, ‖smoothBy u κ x‖ ≤ δ) :
    N D.μ u ≤ r*N D.μ (grad u) + δ * D.mass := by
  have q : Integrable (fun x => smoothBy u κ x * u x) :=
    ((k.smooth (tiv u)).continuous.mul u.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_left
  have j : |∫ x, smoothBy u κ x * u x| ≤ δ * (N D.μ u * D.mass) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((tiv u).norm.const_mul δ) ?_).trans ?_
    · filter_upwards with x
      rw [norm_mul]
      by_cases h : x ∈ D.Ω
      · exact mul_le_mul_of_nonneg_right (b x h) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport (fun t => h (u.tsupport_subset t))]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (l1 u) d.le
  have a := neg_le_of_abs_le (pair_error u k s)
  simp only [sub_mul] at a
  erw [integral_sub q ((tmv u).integrable_mul (tmv u))] at a
  have e : N D.μ u ^ 2 = ∫ x, (⇑u * ⇑u) x := by
    rw [tv,n2_eq (tmv u)]
    simp [sq]
  rcases (nn D.μ ⇑u).eq_or_lt with h|h
  · rw [← h]
    exact add_nonneg (mul_nonneg p.le (nn _ _)) (mul_nonneg d.le D.mass_nn)
  apply le_of_mul_le_mul_right _ h
  linarith only [e,a,le_of_abs_le j]

end Dom
end

section
open Metric
variable {n : ℕ}

/-- Finite sampling of a bounded, uniformly Lipschitz family. -/
lemma sample {X I : Type} [MetricSpace X] {s : Set X} (h : TotallyBounded s)
    (f : I → X → ℝ) {B C : ℝ} (b : 0 ≤ B) (_c : 0 ≤ C)
    (p : ∀ i x, ‖f i x‖ ≤ B) (l : ∀ i x y, dist (f i x) (f i y) ≤ C * dist x y)
    {δ : ℝ} (d : 0 < δ) :
    ∃ a : Set I, a.Finite ∧ ∀ i, ∃ j ∈ a, ∀ x ∈ s, dist (f i x) (f j x) ≤ δ := by
  classical
  let r := δ/3/(C+1)
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨t,ht,hs⟩ := Metric.totallyBounded_iff.mp h r hr
  let := ht.fintype
  let F : I → t → ℝ := fun i y => f i y
  have k : TotallyBounded (range F) := by
    apply (isCompact_closedBall (0 : t → ℝ) B).totallyBounded.subset
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg b).mpr fun y => p i y
  obtain ⟨u,hu,fin,cover⟩ := finite_approx_of_totallyBounded k (δ/3) (by positivity)
  let := fin.fintype
  choose g e using fun y : u => hu y.property
  refine ⟨range g,finite_range g,fun i => ?_⟩
  obtain ⟨y,hy,hiy⟩ := mem_iUnion₂.mp (cover (mem_range_self i))
  let j := g ⟨y,hy⟩
  have eq : F j = y := e _
  have a : dist (F i) (F j) ≤ δ/3 := by rw [eq];exact (mem_ball.mp hiy).le
  refine ⟨j,mem_range_self _,fun x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
  have e' := (dist_le_pi_dist (F i) (F j) ⟨z,hz⟩).trans a
  have q (k) : dist (f k x) (f k z) ≤ δ/3 :=
    (l k _ _).trans ((mul_le_mul_of_nonneg_right
      (show C ≤ C+1 by linarith) dist_nonneg).trans
      (by rw [mul_comm];exact (le_div_iff₀ (by positivity : 0 < C+1)).mp (mem_ball.mp hxz).le))
  have v : dist (f i z) (f j z) ≤ δ/3 := e'
  linarith only [q i,q j,v,dist_triangle (f i x) (f i z) (f j z),
    dist_triangle (f i x) (f j z) (f j x),dist_comm (f j z) (f j x)]
end

section
variable {n : ℕ} {D : Dom n} {κ : Sc n}
namespace Dom

lemma smooth_pi (u : D.Test) (k : Kernel κ) (x : Space n) :
    Integrable (fun y => u y * κ (x-y)) :=
  (u.continuous.mul (k.sm.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    u.hasCompactSupport.mul_right

lemma smooth_sub (u w : D.Test) (k : Kernel κ) (x) :
    smoothBy ⇑(u-w) κ x = smoothBy u κ x - smoothBy w κ x := by
  change (∫ y, (u y - w y)*κ (x-y)) =
    (∫ y, u y * κ (x-y)) - ∫ y, w y * κ (x-y)
  simp only [sub_mul,integral_sub (smooth_pi u k x) (smooth_pi w k x)]

lemma smooth_sup (u : D.Test) {M : ℝ} (k : ∀ x, ‖κ x‖ ≤ M) (x : Space n) :
    ‖smoothBy u κ x‖ ≤ (∫ y, ‖u y‖) * M := by
  change ‖∫ y, u y * κ (x-y)‖ ≤ _
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((tiv u).norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (k _) (norm_nonneg _)

lemma smooth_lip (u : D.Test) (k : Kernel κ) {L : ℝ≥0} (l : LipschitzWith L κ)
    (x z : Space n) :
    dist (smoothBy u κ x) (smoothBy u κ z) ≤ (∫ y, ‖u y‖) * L * dist x z := by
  rw [dist_eq_norm]
  change ‖(∫ y, u y * κ (x-y)) - ∫ y, u y * κ (z-y)‖ ≤ _
  rw [← integral_sub (smooth_pi u k x) (smooth_pi u k z),mul_assoc,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((tiv u).norm.mul_const _) (ae_of_all _ fun y => ?_)
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((l.dist_le_mul _ _).trans_eq
    (by rw [dist_sub_right])) (norm_nonneg _)

lemma smooth_samples (k : Kernel κ) {δ M : ℝ} (p : 0 < δ) (q : 0 < M) :
    let s := {u : D.Test | N D.μ (grad u) ≤ M}
    ∃ a : Set s, a.Finite ∧ ∀ u : s, ∃ w ∈ a,
      ∀ x ∈ D.Ω, ‖smoothBy ⇑(u.val-w.val) κ x‖ ≤ δ := by
  intro s
  obtain ⟨B,b⟩ := k.cs.exists_bound_of_continuous k.sm.continuous
  obtain ⟨L,l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport k.cs (k.sm.of_le (by simp)) one_ne_zero
  obtain ⟨C,c,m⟩ := D.pc
  let H := C * M * D.mass
  have o : 0 ≤ H := mul_nonneg (mul_nonneg c.le q.le) D.mass_nn
  have r (u : s) : (∫ x, ‖u.val x‖) ≤ H :=
    (l1 _).trans (mul_le_mul_of_nonneg_right ((m _).trans
      (mul_le_mul_of_nonneg_left u.property c.le)) D.mass_nn)
  have a := sample D.cp.totallyBounded (fun u : s => smoothBy u.val κ)
    (mul_nonneg o (abs_nonneg B)) (mul_nonneg o L.coe_nonneg)
    (fun u x => (smooth_sup u.val (fun y => (b y).trans (le_abs_self _)) x).trans
      (mul_le_mul_of_nonneg_right (r u) (abs_nonneg B)))
    (fun u x z => (smooth_lip u.val k l x z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (r u) L.coe_nonneg) dist_nonneg)) p
  obtain ⟨t,fin,h⟩ := a
  refine ⟨t,fin,fun u => ?_⟩
  obtain ⟨w,hw,e⟩ := h u
  refine ⟨w,hw,fun x hx => ?_⟩
  rw [smooth_sub _ _ k,← dist_eq_norm]
  exact e x (subset_closure hx)
end Dom
end

section
/-! Compactness of the value projection. -/
open Metric
variable {n : ℕ}
namespace Dom
variable (D : Dom n)

lemma rellich_test {M : ℝ} (m : 0 < M) :
    TotallyBounded (range (fun u : {u : D.Test | N D.μ (grad u) ≤ M} =>
      D.J (D.embed u.val))) := by
  let s := {u : D.Test | N D.μ (grad u) ≤ M}
  rw [Metric.totallyBounded_iff]
  intro ε he
  let r := ε/3/(2*M)
  let δ := ε/3/(D.mass+1)
  have k := D.mass_nn
  have p : 0 < r := by unfold r; positivity
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨κ,h,hκ⟩ := pick_kernel (n:=n) p
  obtain ⟨a,fin,b⟩ := smooth_samples (D:=D) h d m
  refine ⟨(fun u : s => D.J (D.embed u.val)) '' a,fin.image _,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,hw,e⟩ := b u
  refine mem_iUnion₂.mpr ⟨_,⟨w,hw,rfl⟩,?_⟩
  rw [mem_ball,dist_eq_norm,← map_sub,← map_sub,J_emb,nm]
  have g : N D.μ (grad ⇑(u.val-w.val)) ≤ 2*M := by
    rw [grad_sub]
    exact (nsub (gm _) (gm _)).trans (by rw [two_mul];exact add_le_add u.property w.property)
  have ra : r*(2*M) = ε/3 := div_mul_cancel₀ _ (by positivity)
  have db : δ*D.mass ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left (show D.mass ≤ D.mass+1 by linarith) d.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  exact (smooth_control (u.val-w.val) h hκ p d e).trans_lt
    (by linarith only [he,ra,db,mul_le_mul_of_nonneg_left g p.le])

lemma rellich {M : ℝ} (m : 0 < M) :
    TotallyBounded (D.J '' {u : D.W | ‖D.A u‖ < M}) := by
  apply (D.rellich_test m).closure.subset
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨φ,t⟩ := D.dense u
  apply mem_closure_of_tendsto (D.J.continuous.continuousAt.tendsto.comp t)
  have g := (D.A.continuous.continuousAt.tendsto.comp t).norm
  filter_upwards [g.eventually (gt_mem_nhds (show ‖D.A u‖ < M from hu))] with j hj
  have e : N D.μ (grad (φ j)) ≤ M := by
    change ‖D.A (D.embed (φ j))‖ < M at hj
    rw [A_emb,nm] at hj
    exact hj.le
  exact ⟨⟨φ j,e⟩,rfl⟩

lemma solve (F : L D.μ ℝ → L D.μ ℝ) (c : Continuous F)
    (b : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) : ∃ u : D.W, u = D.P (F (D.J u)) := by
  obtain ⟨C,k⟩ := b
  let U := D.A.comp D.P
  let M := ‖U‖ * |C| + 1
  let f := fun x => D.J (D.P (F x))
  have ct : Continuous f := D.J.continuous.comp (D.P.continuous.comp c)
  have tb : TotallyBounded (range f) := by
    apply (D.rellich (M:=M) (by unfold M;positivity)).subset
    rintro _ ⟨x,rfl⟩
    refine ⟨D.P (F x),?_,rfl⟩
    change ‖U (F x)‖ < ‖U‖ * |C| + 1
    exact ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((k x).trans (le_abs_self _)) (norm_nonneg _))).trans_lt
      (lt_add_one _)
  obtain ⟨x,e⟩ := fixed_of_totallyBounded ct tb
  exact ⟨D.P (F x),by rw [show D.J (D.P (F x)) = x from e]⟩
end Dom
end

section
/-! ## The normalized reaction -/
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma meas_substitution {f : X → ℝ → ℝ}
    (m : ∀ t, AEMeasurable (fun x => f x t) μ) (c : ∀ᵐ x ∂μ, Continuous (f x))
    {u : X → ℝ} (h : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => f x (u x)) μ := by
  classical
  have a (s : SimpleFunc X ℝ) : AEMeasurable (fun x => f x (s x)) μ := by
    let F := fun t : ℝ => {x | s x = t}.indicator (fun x => f x t)
    have q : (fun x => f x (s x)) = ∑ t ∈ s.range, F t := by
      funext x
      rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
      · simp [F]
      · intro y _ hy
        exact indicator_of_notMem (show x ∉ {x | s x = y} from Ne.symm hy) _
    rw [q]
    exact Finset.aemeasurable_sum _ fun t _ =>
      (m t).indicator (s.measurable (measurableSet_singleton t))
  obtain ⟨v,⟨s,t⟩,e⟩ := h
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (a (s i)).aestronglyMeasurable)
  filter_upwards [e,c] with x hx cx
  rw [hx]
  exact (cx.tendsto _).comp (t x)

lemma ess_bound {u : X → ℝ} (h : MemLp u ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |u x| ≤ C := by
  refine ⟨(eLpNormEssSup u μ).toReal,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f:=u) (μ:=μ)] with x hx
  simpa only [toReal_enorm,Real.norm_eq_abs] using
    ENNReal.toReal_mono (show eLpNormEssSup u μ ≠ ⊤ from h.2.ne) hx
end

section
variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E]

lemma tend_L2 {f : ℕ → X → E} {g : X → E} (m : ∀ i, ML μ (f i)) (h : ML μ g)
    {a : X → ℝ} (b : ML μ a) (k : ∀ i, ∀ᵐ x ∂μ, ‖f i x - g x‖ ≤ a x)
    (t : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Tendsto (fun i => (m i).toLp _) atTop (𝓝 (h.toLp _)) := by
  have q : Tendsto (fun i => ∫ x, ‖(f i - g) x‖^2 ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun i =>
      ((m i).sub h).norm.integrable_sq.1) b.integrable_sq ?_ ?_
    · intro i
      filter_upwards [k i] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · filter_upwards [t] with x hx
      simpa only [Pi.sub_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
        ((hx.sub (tendsto_const_nhds (x:=g x))).norm.pow 2)
  rw [integral_zero] at q
  have p := q.sqrt
  rw [Real.sqrt_zero] at p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine p.congr (fun i => ?_)
  rw [← nsq ((m i).sub h),Real.sqrt_sq (nn _ _),← nm ((m i).sub h),MemLp.toLp_sub,dist_eq_norm]

lemma ct_of_ae {Y : Type} [TopologicalSpace Y] (F : L μ ℝ → Y)
    (h : ∀ (u : ℕ → L μ ℝ) (v : L μ ℝ),
      (∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (v x))) →
      Tendsto (F ∘ u) atTop (𝓝 (F v))) : Continuous F := by
  apply continuous_iff_seqContinuous.mpr
  intro u v t
  by_contra a
  obtain ⟨s,hs,p⟩ := not_tendsto_iff_exists_frequently_notMem.mp a
  choose k e q using frequently_atTop.mp p
  have tk : Tendsto k atTop atTop := tendsto_atTop_mono e tendsto_id
  obtain ⟨l,_,j⟩ := (tendstoInMeasure_of_tendsto_Lp (t.comp tk)).exists_seq_tendsto_ae
  obtain ⟨i,hi⟩ := ((h (u ∘ k ∘ l) v j).eventually hs).exists
  exact q (l i) hi
end

section
variable {n : ℕ}

structure Data (D : Dom n) where
  γ : ℝ
  f : Space n → ℝ → ℝ
  R : ℝ
  K : ℝ
  hg : γ ∈ Ioo (0:ℝ) 1
  hf : ReactionHypotheses D.Ω f
  hr : 1 ≤ R
  hk : 1 ≤ K

namespace Data
variable {D : Dom n} (Q : Data D)

def H (u : Sc n) (x) := Q.f x (min Q.K (max (u x) (D.d x)))
def G (u : Sc n) (x) := (max (u x) (D.d x))^(-Q.γ)
def H₁ (u : Sc n) (x) := D.d x * Q.H u x
def G₁ (u : Sc n) (x) := D.d x * Q.G u x
def amt (u : Sc n) := ∫ x, Q.H₁ u x ∂D.μ
def ell (u : Sc n) := Q.R / Q.amt u
def Y (u : Sc n) (x) := Q.ell u * Q.H₁ u x - Q.G₁ u x

lemma kp : 0 < Q.K := zero_lt_one.trans_le Q.hk
lemma rp : 0 < Q.R := zero_lt_one.trans_le Q.hr

lemma signs (u : Sc n) :
    ∀ᵐ x ∂D.μ, 0 ≤ Q.H u x ∧ 0 ≤ Q.G u x ∧ Q.G u x ≤ D.d x ^ (-Q.γ) :=
  OMA.R_arxiv_1909_04872_R1.cutoff_signs Q.hf Q.hg Q.kp.le D.dp

lemma hm {u : Sc n} (m : ML D.μ u) : AEStronglyMeasurable (Q.H u) D.μ := by
  apply meas_substitution Q.hf.1 (Q.hf.2.1.mono fun _ h => h.1)
  exact (aemeasurable_const.min (m.1.aemeasurable.max D.dc.measurable.aemeasurable)).aestronglyMeasurable

lemma gm {u : Sc n} (m : ML D.μ u) : AEStronglyMeasurable (Q.G u) D.μ :=
  ((m.1.aemeasurable.max D.dc.measurable.aemeasurable).pow_const _).aestronglyMeasurable

lemma gi {u : Sc n} (m : ML D.μ u) : Integrable (Q.G u) D.μ :=
  (D.sing Q.hg).mono' (Q.gm m) ((Q.signs u).mono fun x h =>
    by rw [Real.norm_eq_abs,abs_of_nonneg h.2.1]; exact h.2.2)

lemma H_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ∀ᵐ x ∂D.μ, ‖Q.H u x‖ ≤ C := by
  obtain ⟨_,_,r,a,hr,_,ma,h,_⟩ := Q.hf
  obtain ⟨C,c,b⟩ := ess_bound ma
  have p := Q.kp
  refine ⟨C * (1+Q.K^(r-1)),by positivity,fun u => ?_⟩
  filter_upwards [h,b,Q.signs u] with x hx bx s
  rw [Real.norm_eq_abs,abs_of_nonneg s.1]
  have y := le_min p.le ((D.dn x).trans (le_max_right (u x) _))
  exact (hx _ y).trans (mul_le_mul ((le_abs_self _).trans bx)
    (add_le_add le_rfl (Real.rpow_le_rpow y (min_le_left _ _) (by linarith)))
    (by positivity) c)

lemma hinf {u : Sc n} (m : ML D.μ u) : MemLp (Q.H u) ⊤ D.μ := by
  obtain ⟨_,_,b⟩ := Q.H_bound
  exact MemLp.of_bound (Q.hm m) _ (b u)

lemma H₁_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ∀ᵐ x ∂D.μ, ‖Q.H₁ u x‖ ≤ C := by
  obtain ⟨M,l,b⟩ := D.dup
  obtain ⟨C,c,h⟩ := Q.H_bound
  have p := zero_lt_one.trans_le l
  refine ⟨M*C,by positivity,fun u => ?_⟩
  filter_upwards [b,h u] with x hx e
  rw [H₁,norm_mul,Real.norm_eq_abs,abs_of_nonneg (D.dn x)]
  exact mul_le_mul hx e (norm_nonneg _) p.le

lemma G₁_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ∀ᵐ x ∂D.μ, ‖Q.G₁ u x‖ ≤ C := by
  obtain ⟨M,l,b⟩ := D.dup
  have p := zero_lt_one.trans_le l
  refine ⟨M^(-Q.γ+1),by positivity,fun u => ?_⟩
  filter_upwards [b,D.dp,Q.signs u] with x hx d e
  rw [G₁,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg d.le e.2.1),mul_comm]
  refine (mul_le_mul_of_nonneg_right e.2.2 d.le).trans ?_
  rw [← Real.rpow_add_one d.ne']
  exact Real.rpow_le_rpow d.le hx (by linarith [Q.hg.2])

lemma hi {u : Sc n} (m : ML D.μ u) : Integrable (Q.H₁ u) D.μ := by
  obtain ⟨_,_,b⟩ := Q.H₁_bound
  exact memLp_one_iff_integrable.mp (MemLp.of_bound
    (D.dc.aestronglyMeasurable.mul (Q.hm m)) _ (b u))

end Data
end

section
variable {n : ℕ} {D : Dom n}
namespace Data
variable (Q : Data D)

/-- The mass cannot go to zero even if the input to the fixed point map
    does. The positive ray in H(f) is used on a fixed interior set only. -/
lemma lower : ∃ a : ℝ, 0 < a ∧ ∀ u, ML D.μ u → a ≤ Q.amt u := by
  obtain ⟨x,hx⟩ := D.ne
  let δ := min 1 (D.d x/2)
  have p : 0 < δ := lt_min zero_lt_one (half_pos (D.pos hx))
  let s := {y | δ < D.d y}
  have op : IsOpen s := isOpen_lt continuous_const D.dc
  have ms : 0 < D.μ.real s := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    unfold Dom.μ
    rw [Measure.restrict_apply op.measurableSet]
    apply ne_of_gt
    exact (op.inter D.op).measure_pos volume
      ⟨x,(min_le_right _ _).trans_lt (half_lt_self (D.pos hx)),hx⟩
  obtain ⟨_,_,r,a,_,_,_,_,_,_,_,ray,_⟩ := Q.hf
  obtain ⟨m,hm,k⟩ := ray δ p
  refine ⟨D.μ.real s * (δ*m),by positivity,fun u h => ?_⟩
  rw [← smul_eq_mul,← integral_indicator_const _ op.measurableSet]
  refine integral_mono_ae ((integrable_const _).indicator op.measurableSet) (Q.hi h) ?_
  filter_upwards [k,Q.signs u] with z hz e
  by_cases b : z ∈ s
  · rw [indicator_of_mem b]
    have l := (show δ < D.d z from b).le
    have q : m ≤ Q.H u z := hz.1 ⟨_,show δ ≤ min Q.K (max (u z) (D.d z)) from
      le_min ((min_le_left _ _).trans Q.hk) (l.trans (le_max_right _ _)),rfl⟩
    exact mul_le_mul l q hm.le (D.dn _)
  · rw [indicator_of_notMem b]
    exact mul_nonneg (D.dn _) e.1

lemma amt_pos {u} (h : ML D.μ u) : 0 < Q.amt u :=
  Q.lower.choose_spec.1.trans_le (Q.lower.choose_spec.2 _ h)

lemma ell_pos {u} (h : ML D.μ u) : 0 < Q.ell u := div_pos Q.rp (Q.amt_pos h)

lemma normal {u} (h : ML D.μ u) : Q.ell u * Q.amt u = Q.R :=
  div_mul_cancel₀ _ (Q.amt_pos h).ne'

lemma y_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ML D.μ u → ∀ᵐ x ∂D.μ, ‖Q.Y u x‖ ≤ C := by
  obtain ⟨a,p,k⟩ := Q.lower
  obtain ⟨B,b,b₁⟩ := Q.H₁_bound
  obtain ⟨C,c,c₁⟩ := Q.G₁_bound
  have r := Q.rp
  refine ⟨Q.R/a*B+C,by positivity,fun u h => ?_⟩
  filter_upwards [b₁ u,c₁ u] with x hb hc
  refine (norm_sub_le _ _).trans (add_le_add ?_ hc)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Q.ell_pos h)]
  exact mul_le_mul (div_le_div_of_nonneg_left r.le p (k u h)) hb (norm_nonneg _)
    (div_nonneg r.le p.le)

lemma ym {u} (h : ML D.μ u) : ML D.μ (Q.Y u) := by
  obtain ⟨C,_,b⟩ := Q.y_bound
  exact MemLp.of_bound (((D.dc.aestronglyMeasurable.mul (Q.hm h)).const_mul _).sub
    (D.dc.aestronglyMeasurable.mul (Q.gm h))) C (b _ h)

def F (v : L D.μ ℝ) : L D.μ ℝ := (Q.ym (Lp.memLp v)).toLp _

lemma Fb : ∃ B, ∀ v, ‖Q.F v‖ ≤ B := by
  obtain ⟨C,c,b⟩ := Q.y_bound
  refine ⟨N D.μ (fun _ => C),fun v => ?_⟩
  rw [F,nm]
  exact nmono (Q.ym (Lp.memLp v)) (memLp_const _) ((b _ (Lp.memLp v)).mono fun x hx =>
    hx.trans (le_abs_self _))
end Data
end

section
variable {n : ℕ} {D : Dom n}
namespace Data
variable (Q : Data D)

lemma Fc : Continuous Q.F := by
  apply ct_of_ae
  intro u v t
  have h : ∀ᵐ x ∂D.μ, Tendsto (fun i => Q.H₁ (u i) x) atTop (𝓝 (Q.H₁ v x)) := by
    filter_upwards [t,Q.hf.2.1] with x hx cx
    exact tendsto_const_nhds.mul ((cx.1.tendsto _).comp
      (tendsto_const_nhds.min (hx.max tendsto_const_nhds)))
  have g : ∀ᵐ x ∂D.μ, Tendsto (fun i => Q.G₁ (u i) x) atTop (𝓝 (Q.G₁ v x)) := by
    filter_upwards [t,D.dp] with x hx px
    exact tendsto_const_nhds.mul
      ((hx.max tendsto_const_nhds).rpow_const (Or.inl (lt_max_of_lt_right px).ne'))
  have m : Tendsto (fun i => Q.amt (u i)) atTop (𝓝 (Q.amt v)) := by
    obtain ⟨C,_,b⟩ := Q.H₁_bound
    exact tendsto_integral_of_dominated_convergence (fun _ => C) (F:=fun i => Q.H₁ (u i))
      (fun i => (Q.hi (Lp.memLp _)).1) (integrable_const _) (fun i => b (u i)) h
  have l : Tendsto (fun i => Q.ell (u i)) atTop (𝓝 (Q.ell v)) :=
    tendsto_const_nhds.div m (Q.amt_pos (Lp.memLp _)).ne'
  obtain ⟨C,c,b⟩ := Q.y_bound
  apply tend_L2 (f:=fun i => Q.Y (u i)) (g:=Q.Y v) (fun i => Q.ym (Lp.memLp _))
    (Q.ym (Lp.memLp _)) (memLp_const (C+C))
  · intro i
    filter_upwards [b _ (Lp.memLp (u i)),b _ (Lp.memLp v)] with x hi hv
    exact (norm_sub_le _ _).trans (add_le_add hi hv)
  · filter_upwards [h,g] with x hx gx
    exact (l.mul hx).sub gx

lemma fixed : ∃ u : D.W, u = D.P (Q.F (D.J u)) := D.solve Q.F Q.Fc Q.Fb

end Data
end

section
/-! ## Truncation tests and the L∞ estimate -/
variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma prod_limit {u : ℕ → L μ E} {v : L μ E} (tu : Tendsto u atTop (𝓝 v))
    {a : ℕ → X → ℝ} {b : X → ℝ} (m : ∀ j, AEStronglyMeasurable (a j) μ)
    (mb : AEStronglyMeasurable b μ) (k : ∀ j x, |a j x| ≤ 2) (h : ∀ x, |b x| ≤ 2)
    (t : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (b x))) (w : ℕ → L μ E)
    (e : ∀ j, ⇑(w j) =ᵐ[μ] fun x => a j x • u j x) :
    ∃ z : L μ E, ⇑z =ᵐ[μ] (fun x => b x • v x) ∧ Tendsto w atTop (𝓝 z) := by
  have p {f : X → ℝ} (q : AEStronglyMeasurable f μ) (r : ∀ x, |f x| ≤ 2) :
      ML μ (fun x => f x • v x) := by
    refine (dom_norm (by norm_num : (0:ℝ) ≤ 2) (q.smul (Lp.memLp v).1) (Lp.memLp v) ?_).1
    filter_upwards with x
    change ‖f x • v x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (r _) (norm_nonneg _)
  let P := fun j => (p (m j) (k j)).toLp _
  let z := (p mb h).toLp _
  have r : Tendsto P atTop (𝓝 z) := by
    apply tend_L2 _ _ ((Lp.memLp v).norm.const_mul 4)
    · intro j
      filter_upwards with x
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [mul_le_mul_of_nonneg_right (k j x) (norm_nonneg (v x)),
        mul_le_mul_of_nonneg_right (h x) (norm_nonneg (v x))]
    · filter_upwards [t] with x hx
      exact hx.smul tendsto_const_nhds
  have l (j) : ‖w j - P j‖ ≤ 2 * ‖u j - v‖ := by
    rw [← nlp,← nlp (u j - v)]
    refine (dom_norm (by norm_num : (0:ℝ) ≤ 2) (Lp.memLp _).1 (Lp.memLp _) ?_).2
    filter_upwards [Lp.coeFn_sub (w j) (P j),e j,(p (m j) (k j)).coeFn_toLp,
      Lp.coeFn_sub (u j) v] with x hx ex px ux
    change P j x = a j x • v x at px
    simp only [hx,Pi.sub_apply,ex,px,ux,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (k j x) (norm_nonneg _)
  have r' : Tendsto (fun j => w j - P j) atTop (𝓝 0) := by
    refine squeeze_zero_norm l ?_
    simpa using (tu.sub (tendsto_const_nhds (x:=v))).norm.const_mul (2:ℝ)
  exact ⟨z,(p mb h).coeFn_toLp,by simpa using r'.add r⟩
end

section
variable {n : ℕ} {D : Dom n}
namespace Dom

lemma dense_ae (u : D.W) : ∃ φ : ℕ → D.Test,
    Tendsto (D.embed ∘ φ) atTop (𝓝 u) ∧
    ∀ᵐ x ∂D.μ, Tendsto (fun i => D.J (D.embed (φ i)) x) atTop (𝓝 (D.J u x)) := by
  obtain ⟨a,t⟩ := D.dense u
  obtain ⟨s,p,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    (D.J.continuous.continuousAt.tendsto.comp t)).exists_seq_tendsto_ae
  exact ⟨a ∘ s,t.comp p.tendsto_atTop,h⟩

variable {f : ℝ → ℝ}

def test_comp (c : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (h : f 0 = 0) (v : D.Test) : D.Test :=
  ⟨f ∘ ⇑v,c.comp v.contDiff,v.hasCompactSupport.comp_left h,
    (tsupport_comp_subset h _).trans v.tsupport_subset⟩

lemma grad_comp (c : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (h : f 0 = 0) (v : D.Test) (x) :
    grad (test_comp c h v) x = deriv f (v x) • grad v x := by
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left,← fderiv_grad,← fderiv_grad]
  have p := (c.differentiable (by simp) (v x)).hasDerivAt
  change fderiv ℝ (f ∘ ⇑v) x y = _
  rw [(p.comp_hasFDerivAt x (v.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

lemma val_test (v : D.Test) : ⇑(D.J (D.embed v)) =ᵐ[D.μ] v := by
  rw [J_emb]; exact (tm v _).coeFn_toLp

lemma grad_test (v : D.Test) : ⇑(D.A (D.embed v)) =ᵐ[D.μ] grad v := by
  rw [A_emb]; exact (gm v).coeFn_toLp

lemma chain (u : D.W) (c : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (h : f 0 = 0)
    (b : ∀ t, |deriv f t| ≤ 2) :
    ∃ w : D.W, ⇑(D.J w) =ᵐ[D.μ] f ∘ ⇑(D.J u) ∧
      ⇑(D.A w) =ᵐ[D.μ] (fun x => deriv f (D.J u x) • D.A u x) := by
  obtain ⟨φ,t,r⟩ := dense_ae u
  let a := D.embed ∘ φ
  let z := fun j => D.embed (test_comp c h (φ j))
  have l : LipschitzWith 2 f :=
    lipschitzWith_of_nnnorm_deriv_le (c.differentiable (by simp))
      (fun x => by change ‖deriv f x‖ ≤ ((2:ℝ≥0):ℝ);simpa using b x)
  have eq (j) : D.J (z j) = l.compLp h (D.J (a j)) := by
    apply Lp.ext
    refine (val_test _).trans (EventuallyEq.trans ?_ (l.coeFn_compLp h _).symm)
    filter_upwards [val_test (φ j)] with x hx
    exact congrArg f hx.symm
  have tj : Tendsto (D.J ∘ z) atTop (𝓝 (l.compLp h (D.J u))) :=
    ((l.continuous_compLp h).continuousAt.tendsto.comp
      (D.J.continuous.continuousAt.tendsto.comp t)).congr (fun i => (eq i).symm)
  have m (v : D.W) : AEStronglyMeasurable (deriv f ∘ ⇑(D.J v)) D.μ :=
    (c.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.memLp _).1
  have g : ∀ᵐ x ∂D.μ, Tendsto (fun j => deriv f (D.J (a j) x))
      atTop (𝓝 (deriv f (D.J u x))) :=
    r.mono fun x hx => ((c.continuous_deriv (by simp)).tendsto _).comp hx
  have e (i) : ⇑(D.A (z i)) =ᵐ[D.μ]
      fun x => deriv f (D.J (a i) x) • D.A (a i) x := by
    refine (grad_test (test_comp c h (φ i))).trans ?_
    filter_upwards [val_test (φ i),grad_test (φ i)] with x hx hy
    simp only [a,Function.comp_apply,hx,hy,grad_comp]
  obtain ⟨Z,ez,tz⟩ := prod_limit (D.A.continuous.continuousAt.tendsto.comp t)
    (fun j => m (a j)) (m u) (fun _ _ => b _) (fun _ => b _) g (D.A ∘ z) e
  have hz : (l.compLp h (D.J u),Z) ∈ range (D.J.prod D.A) :=
    D.closed_pair.closure_subset (mem_closure_of_tendsto (tj.prodMk_nhds tz)
      (Eventually.of_forall fun i => ⟨z i,rfl⟩))
  obtain ⟨w,hw⟩ := hz
  have x : D.J w = l.compLp h (D.J u) := congrArg Prod.fst hw
  have y : D.A w = Z := congrArg Prod.snd hw
  exact ⟨w,by rw [x];exact l.coeFn_compLp h _,by rw [y];exact ez⟩
end Dom
end

section
variable {n : ℕ}
namespace Dom
variable {D : Dom n} {q C : ℝ}

def high (u : D.W) (k : ℝ) := {x | k ≤ |D.J u x|}

lemma high_ms (u : D.W) (k) : MeasurableSet (high u k) :=
  measurableSet_le measurable_const (Lp.stronglyMeasurable (D.J u)).measurable.abs

lemma sob_limit (s : D.Sq q C) (u : D.W) {ε : ℝ} (p : 0 < ε) :
    eLpNorm (D.J u) (ENNReal.ofReal q) D.μ ≤ ENNReal.ofReal (C * ‖D.A u‖ + ε) := by
  obtain ⟨φ,t,r⟩ := dense_ae u
  have c := s.2.1
  refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun i => Lp.aestronglyMeasurable _) r
  have g := (D.A.continuous.continuousAt.tendsto.comp t).norm.const_mul C
  filter_upwards [g.eventually (gt_mem_nhds (lt_add_of_pos_right (C * ‖D.A u‖) p))] with i hi
  change C * ‖D.A (D.embed (φ i))‖ < _ at hi
  rw [A_emb,nm] at hi
  have m := tm (φ i) (ENNReal.ofReal q)
  rw [eLpNorm_congr_ae (val_test (φ i))]
  rw [ENNReal.le_ofReal_iff_toReal_le m.2.ne (by positivity),toReal_eLpNorm m.1]
  exact (s.2.2 _).trans hi.le

lemma sob_level (s : D.Sq q C) (w : D.W) {S : Set (Space n)} (m : MeasurableSet S)
    {h : ℝ} (p : 0 ≤ h) (a : ∀ᵐ x ∂D.μ, x ∈ S → h ≤ |D.J w x|) :
    h * D.μ.real S ^ (1/q) ≤ C * ‖D.A w‖ := by
  have q0 : 0 < q := by linarith [s.1]
  have c := s.2.1
  apply le_of_forall_pos_le_add
  intro ε he
  have b : eLpNorm (S.indicator (fun _ => h)) (ENNReal.ofReal q) D.μ ≤
      ENNReal.ofReal (C * ‖D.A w‖ + ε) := by
    refine (eLpNorm_mono_ae ?_).trans (sob_limit s w he)
    filter_upwards [a] with x hx
    by_cases k : x ∈ S
    · rw [indicator_of_mem k,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg p]
      exact hx k
    · rw [indicator_of_notMem k,norm_zero];exact norm_nonneg _
  rw [eLpNorm_indicator_const m (by positivity) ENNReal.ofReal_ne_top] at b
  have j := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rwa [ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs,abs_of_nonneg p,
    ← ENNReal.toReal_rpow,ENNReal.toReal_ofReal q0.le,ENNReal.toReal_ofReal (by positivity)] at j

end Dom
end

section
open intervalIntegral

lemma soft_plus {δ : ℝ} (p : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ x, deriv f x ∈ Icc (0:ℝ) 1) ∧ (∀ x ≤ 0, f x = 0) ∧
      ∀ x ≥ δ, x-δ ≤ f x := by
  let a := fun t : ℝ => Real.smoothTransition (t / δ)
  let f := fun t => ∫ s in (0:ℝ)..t, a s
  have c : ContDiff ℝ (↑(⊤ : ℕ∞)) a :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have ct := c.continuous
  have d (t) : HasDerivAt f (a t) t :=
    integral_hasDerivAt_right (ct.intervalIntegrable _ _)
      ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt
  have e : deriv f = a := funext fun t => (d t).deriv
  refine ⟨f,contDiff_infty_iff_deriv.mpr
    ⟨fun t => (d t).differentiableAt,by rw [e];exact c⟩,?_,?_,?_⟩
  · rw [e]
    exact fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro x hx
    have k : EqOn a (fun _ => 0) (uIcc 0 x) := by
      rw [uIcc_of_ge hx]
      exact fun s hs => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hs.2 p.le)
    unfold f
    rw [integral_congr k]
    simp
  · intro x hx
    have k : EqOn a (fun _ => 1) (uIcc δ x) := by
      rw [uIcc_of_le hx]
      exact fun s hs => Real.smoothTransition.one_of_one_le ((le_div_iff₀ p).mpr
        (by rw [one_mul];exact hs.1))
    have s : 0 ≤ ∫ y in (0:ℝ)..δ, a y :=
      intervalIntegral.integral_nonneg p.le (fun y _ => Real.smoothTransition.nonneg _)
    unfold f
    rw [← integral_add_adjacent_intervals (ct.intervalIntegrable 0 δ)
      (ct.intervalIntegrable δ x),integral_congr k,intervalIntegral.integral_const]
    simpa using s

lemma truncation {k l : ℝ} (p : 0 ≤ k) (q : k < l) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ f 0 = 0 ∧
      (∀ x, deriv f x ∈ Icc (0:ℝ) 2) ∧ (∀ x, |x| ≤ k → f x = 0) ∧
      ∀ x, l ≤ |x| → (l-k)/2 ≤ |f x| := by
  let δ := (l-k)/2
  obtain ⟨a,c,d,h,b⟩ := soft_plus (show 0 < δ by unfold δ;linarith)
  let f := fun x : ℝ => a (x-k) - a (-x-k)
  have m (x) (hx : |x| ≤ k) : f x = 0 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    unfold f
    rw [h _ (by linarith),h _ (by linarith),sub_self]
  refine ⟨f,(c.comp (contDiff_id.sub contDiff_const)).sub
    (c.comp (contDiff_id.neg.sub contDiff_const)),m 0 (by simpa),?_,m,?_⟩
  · intro x
    have r (t) := (c.differentiable (by simp) t).hasDerivAt
    have e : deriv f x = deriv a (x-k) * (1:ℝ) - deriv a (-x-k) * -1 :=
      (((r (x-k)).comp x ((hasDerivAt_id' x).sub_const k)).sub
        ((r (-x-k)).comp x ((hasDerivAt_id' x).neg.sub_const k))).deriv
    rw [e]
    constructor <;> linarith [(d (x-k)).1,(d (x-k)).2,(d (-x-k)).1,(d (-x-k)).2]
  · intro x hx
    unfold f
    rcases le_abs.mp hx with h₁|h₁
    · rw [h (-x-k) (by linarith),sub_zero]
      exact le_trans (by unfold δ; linarith) ((b (x-k) (by unfold δ;linarith)).trans (le_abs_self _))
    · rw [h (x-k) (by linarith),zero_sub,abs_neg]
      exact le_trans (by unfold δ; linarith) ((b (-x-k) (by unfold δ;linarith)).trans (le_abs_self _))
end

section
variable {n : ℕ}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma level_pair (Y w : L μ ℝ) {C : ℝ} (c : 0 ≤ C) (b : ∀ᵐ x ∂μ, ‖Y x‖ ≤ C)
    {s : Set X} (m : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∉ s → w x = 0) :
    ⟪Y,w⟫ ≤ C * μ.real s ^ (1/(2:ℝ)) * ‖w‖ := by
  have a : ML μ (s.indicator (fun _ => C)) := (memLp_const _).indicator m
  have e : N μ (s.indicator (fun _ => C)) = C * μ.real s ^ (1/(2:ℝ)) := by
    unfold N
    rw [← toReal_eLpNorm a.1,eLpNorm_indicator_const m (by norm_num) (by norm_num),
      ENNReal.toReal_mul,toReal_enorm,Real.norm_eq_abs,abs_of_nonneg c,
      ← ENNReal.toReal_rpow,ENNReal.toReal_ofNat]
    rfl
  have g := (Lp.memLp w).norm
  have r : N μ (fun x => ‖w x‖) = ‖w‖ := by
    unfold N
    rw [← toReal_eLpNorm g.1,eLpNorm_norm,toReal_eLpNorm (Lp.memLp w).1]
    exact nlp w
  rw [← e,← r,L2.inner_def]
  refine le_trans (b:=∫ x, s.indicator (fun _ => C) x * ‖w x‖ ∂μ)
    (integral_mono_ae (L2.integrable_inner _ _) (a.integrable_mul g) ?_)
    ((le_abs_self _).trans (n2_mul a g))
  filter_upwards [b,h] with x bx hx
  by_cases p : x ∈ s
  · rw [indicator_of_mem p]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bx (norm_nonneg _))
  · simp [hx p]
end

namespace Dom
variable {D : Dom n}

lemma cutoff_energy {u w : D.W} {f : ℝ → ℝ} (b : ∀ x, deriv f x ∈ Icc (0:ℝ) 2)
    (g : ⇑(D.A w) =ᵐ[D.μ] (fun x => deriv f (D.J u x) • D.A u x)) :
    ‖D.A w‖ ^ 2 ≤ 2 * ⟪D.A u,D.A w⟫ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _) ?_
  filter_upwards [g] with x hx
  rw [hx,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have a := b (D.J u x)
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a.2 a.1) (sq_nonneg ‖D.A u x‖)]

lemma source_energy {u w : D.W} {Y : L D.μ ℝ} {k M B : ℝ}
    (sol : u = D.P Y) (c : 0 ≤ M) (e : ∀ᵐ x ∂D.μ, ‖Y x‖ ≤ M)
    (p : 0 < B) (a : ∀ v : D.W, ‖D.B v‖ ≤ B * ‖D.A v‖)
    (g : ‖D.A w‖ ^ 2 ≤ 2 * ⟪D.A u,D.A w⟫)
    (h : ∀ᵐ x ∂D.μ, |D.J u x| ≤ k → D.J w x = 0) :
    ‖D.A w‖ ≤ 2*M*B * D.μ.real (high u k) ^ (1/(2:ℝ)) := by
  have z : ∀ᵐ x ∂D.μ, x ∉ high u k → D.B w x = 0 := by
    filter_upwards [D.dp,D.J_ae w,h] with x hx j b
    intro l
    have s := b (not_le.mp l).le
    rw [j,Pi.mul_apply] at s
    exact (mul_eq_zero.mp s).resolve_left hx.ne'
  rw [sol,D.weak] at g
  have f := (level_pair _ _ c e (high_ms u k) z).trans
    (mul_le_mul_of_nonneg_left (a w) (by positivity))
  rcases (norm_nonneg (D.A w)).eq_or_lt with r|r
  · rw [← r];positivity
  exact le_of_mul_le_mul_right (by linarith only [g,f]) r
end Dom
end

section
/-- Stampacchia's finite extinction lemma. -/
lemma extinction {y : ℝ → ℝ} (a : Antitone y) (b : ∀ k, 0 ≤ y k)
    {p C : ℝ} (hp : 1 < p) (c : 0 < C)
    (h : ∀ k l : ℝ, 0 ≤ k → k < l → (l-k) * y l ≤ C * (y k)^p) :
    ∃ K : ℝ, y K = 0 := by
  let A := y 0 + 1
  have pa : 0 < A := by unfold A; linarith [b 0]
  let r := (2:ℝ)⁻¹
  have pr : 0 < r := by unfold r;norm_num
  have lr : r < 1 := by unfold r;norm_num
  let s := r ^ (p-1)
  have ps : 0 < s := by unfold s; positivity
  have ls : s < 1 := Real.rpow_lt_one pr.le lr (sub_pos.mpr hp)
  have eq : r^p = s*r := by
    rw [show s = r^p/r from Real.rpow_sub_one pr.ne' p, div_mul_cancel₀ _ pr.ne']
  let T := C * A^p / (A*r)
  have pt : 0 < T := by unfold T; positivity
  have et : T * (A*r) = C * A^p := div_mul_cancel₀ _ (by positivity)
  let K := T/(1-s)
  have pk : 0 < K := div_pos pt (sub_pos.mpr ls)
  have ek : K*(1-s) = T := div_mul_cancel₀ _ (sub_pos.mpr ls).ne'
  let k := fun n : ℕ => K * (1 - s^n)
  have kd (j) : k (j+1) - k j = T * s^j := by
    unfold k
    rw [pow_succ,← ek]
    ring
  have yk (j) : y (k j) ≤ A * r^j := by
    induction j with
    | zero => simp [k,A]
    | succ j ih =>
      have z : 0 ≤ k j := mul_nonneg pk.le (sub_nonneg.mpr (pow_le_one₀ ps.le ls.le))
      have l : 0 < k (j+1) - k j := by rw [kd];positivity
      apply le_of_mul_le_mul_left _ l
      refine (h _ _ z (sub_pos.mp l)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (b _) ih (by linarith : 0 ≤ p)) c.le).trans ?_
      rw [Real.mul_rpow pa.le (by positivity),← Real.rpow_natCast_mul pr.le,
        mul_comm (j:ℝ), Real.rpow_mul_natCast pr.le,eq,mul_pow,kd,pow_succ]
      exact le_of_eq (by rw [← mul_assoc C,← et]; ring)
  refine ⟨K,le_antisymm ?_ (b _)⟩
  have t : Tendsto (fun j : ℕ => A*r^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pr.le lr).const_mul A
  refine ge_of_tendsto t (Eventually.of_forall fun j => (a ?_).trans (yk j))
  exact mul_le_of_le_one_right pk.le (sub_le_self _ (by positivity))
end

section
variable {n : ℕ}
namespace Dom
variable {D : Dom n}

lemma level_step {u : D.W} {Y : L D.μ ℝ} {q S M B : ℝ}
    (sol : u = D.P Y) (c : 0 ≤ M) (e : ∀ᵐ x ∂D.μ, ‖Y x‖ ≤ M)
    (p : 0 < B) (a : ∀ v : D.W, ‖D.B v‖ ≤ B * ‖D.A v‖)
    (s : D.Sq q S) (k l : ℝ) (hk : 0 ≤ k) (hl : k < l) :
    (l-k) * D.μ.real (high u l) ^ (1/q) ≤
      4*S*M*B * D.μ.real (high u k) ^ (1/(2:ℝ)) := by
  obtain ⟨f,d,z,r,i,j⟩ := truncation hk hl
  have b (x) : |deriv f x| ≤ 2 := by rw [abs_of_nonneg (r x).1];exact (r x).2
  obtain ⟨w,v,g⟩ := chain u d z b
  have m : ∀ᵐ x ∂D.μ, |D.J u x| ≤ k → D.J w x = 0 := by
    filter_upwards [v] with x hx
    rw [hx];exact i _
  have h := source_energy sol c e p a (cutoff_energy r g) m
  have t : ∀ᵐ x ∂D.μ, x ∈ high u l → (l-k)/2 ≤ |D.J w x| := by
    filter_upwards [v] with x hx
    rw [hx];exact j _
  have o := sob_level s w (high_ms u l) (by linarith : 0 ≤ (l-k)/2) t
  linarith only [o,mul_le_mul_of_nonneg_left h s.2.1.le]

lemma bounded {u : D.W} {Y : L D.μ ℝ} (sol : u = D.P Y)
    (e : ∃ M : ℝ, 0 < M ∧ ∀ᵐ x ∂D.μ, ‖Y x‖ ≤ M) : MemLp ⇑(D.J u) ⊤ D.μ := by
  obtain ⟨M,c,b⟩ := e
  obtain ⟨B,p,a⟩ := D.bw
  obtain ⟨q,S,s⟩ := D.sob
  have g := s.2.1
  have hq : 0 < q := by linarith [s.1]
  let y := fun t => D.μ.real (high u t) ^ (1/q)
  have y₀ (t) : 0 ≤ y t := by unfold y;positivity
  have ym : Antitone y := by
    intro k l h
    exact Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (show high u l ⊆ high u k from fun _ hx => h.trans hx)) (by positivity)
  have r : ∀ k l : ℝ, 0 ≤ k → k < l → (l-k) * y l ≤ 4*S*M*B * (y k)^(q/2) := by
    intro k l hk hl
    unfold y
    rw [← Real.rpow_mul measureReal_nonneg,show 1/q*(q/2) = 1/(2:ℝ) by field_simp]
    exact level_step sol c.le b p a s k l hk hl
  obtain ⟨K,z⟩ := extinction ym y₀ (by linarith [s.1] : 1 < q/2)
    (by positivity : 0 < 4*S*M*B) r
  have f := (Real.rpow_eq_zero measureReal_nonneg (by positivity : (1:ℝ)/q ≠ 0)).mp z
  have hz : D.μ (high u K) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp f
  refine MemLp.of_bound (Lp.memLp _).1 K ?_
  have q : ∀ᵐ x ∂D.μ, x ∉ high u K := ae_iff.mpr (by simpa using hz)
  filter_upwards [q] with x hx
  rw [Real.norm_eq_abs]
  exact (not_le.mp hx).le

end Dom
end

section
/-! ## Return to the unweighted weak formulation -/
variable {n : ℕ} {D : Dom n}

namespace Data
variable (Q : Data D)

lemma solution_bound {u : D.W} (sol : u = D.P (Q.F (D.J u))) :
    MemLp ⇑(D.J u) ⊤ D.μ := by
  obtain ⟨M,p,b⟩ := Q.y_bound
  refine Dom.bounded sol ⟨M+1,by positivity,?_⟩
  filter_upwards [(Q.ym (Lp.memLp (D.J u))).coeFn_toLp,b _ (Lp.memLp (D.J u))] with x hx k
  exact (congrArg norm hx).le.trans (k.trans (lt_add_one M).le)

lemma weighted_integrable {v : Sc n} {w : D.W} (h : ⇑(D.J w) =ᵐ[D.μ] v)
    {f : Sc n} (m : ML D.μ (fun x => D.d x * f x)) :
    Integrable (fun x => f x * v x) D.μ := by
  refine (m.integrable_mul (Lp.memLp (D.B w))).congr ?_
  filter_upwards [h,D.J_ae w] with x hx e
  rw [Pi.mul_apply,← hx,e,Pi.mul_apply]
  ring

set_option maxHeartbeats 800000 in
lemma equation {u : D.W} (sol : u = D.P (Q.F (D.J u)))
    (v : Sc n) (V : Vec n) (t : HasZeroTraceGradient D.Ω v V) :
    Integrable (fun x => Q.G (D.J u) x * v x) D.μ ∧
    Integrable (fun x => Q.H (D.J u) x * v x) D.μ ∧
    (∫ x, ⟪D.A u x,V x⟫ ∂D.μ) + (∫ x, Q.G (D.J u) x * v x ∂D.μ) =
      Q.ell (D.J u) * (∫ x, Q.H (D.J u) x * v x ∂D.μ) := by
  obtain ⟨w,h,e⟩ := D.lift_test t
  obtain ⟨B,_,b⟩ := Q.G₁_bound
  obtain ⟨C,_,c⟩ := Q.H₁_bound
  have m := Lp.memLp (D.J u)
  have gi := weighted_integrable (f:=Q.G (D.J u)) h
    (MemLp.of_bound (D.dc.aestronglyMeasurable.mul (Q.gm m)) B (b _))
  have hi := weighted_integrable (f:=Q.H (D.J u)) h
    (MemLp.of_bound (D.dc.aestronglyMeasurable.mul (Q.hm m)) C (c _))
  refine ⟨gi,hi,?_⟩
  have lhs : (∫ x, ⟪D.A u x,V x⟫ ∂D.μ) = ⟪D.A u,D.A w⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]
  have weak : ⟪D.A u,D.A w⟫ = ⟪Q.F (D.J u),D.B w⟫ :=
    (congrArg (fun y => ⟪D.A y,D.A w⟫) sol).trans (D.weak _ _)
  rw [lhs,weak,L2.inner_def,← eq_sub_iff_add_eq,← integral_const_mul,
    ← integral_sub (hi.const_mul _) gi]
  apply integral_congr_ae
  filter_upwards [(Q.ym m).coeFn_toLp,h,D.J_ae w] with x q hx j
  change Q.F (D.J u) x = _ at q
  rw [Real.inner_apply,q,← hx,j,Pi.mul_apply,Y,H₁,G₁]
  ring
end Data
end

end Sing
end

open MeasureTheory Set
open scoped RealInnerProductSpace
open Sing OMA.S_arxiv_1909_04872

theorem OMA.solution : OMA.R_arxiv_1909_04872_R1.H2 := by
  intro n hn Ω hΩ γ hg f hf R hr K hk
  let D : Dom n := ⟨Ω,hn,hΩ⟩
  let Q : Data D := ⟨γ,f,R,K,hg,hf,hr,hk⟩
  obtain ⟨u,e⟩ := Q.fixed
  have m := Lp.memLp (D.J u)
  exact ⟨Q.ell (D.J u),D.J u,D.A u,Q.ell_pos m,D.zero_trace u,Q.solution_bound e,
    Q.hinf m,Q.gi m,Q.hi m,Q.normal m,Q.equation e⟩
