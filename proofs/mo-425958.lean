import OMAStatements.S_mo_425958
import Mathlib

/-!
# Two-sided estimates for the distance of the Dirichlet spectrum to zero

Source: https://mathoverflow.net/questions/425958
Credit: @Cameron-Lyons

Work with the full spherical harmonic description in the question's
N=3, p=3 case. We prove convergence and explicit error estimates for
the regular shot, equivalence with the flux system, an angular cutoff,
sign change at each zero, existence and compact attainment, then
finite tests for both strict bounds on the gap. The estimate adapts
to the individual profile. It asserts no limit as m tends to infinity.
-/

namespace OMA.S_mo_425958

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real NNReal ENNReal ContDiff

noncomputable section

/-! ## Uniform estimates for the Volterra series -/

section

lemma zero_mem : (0:ℝ) ∈ unitSeg := ⟨le_rfl,zero_le_one⟩
lemma one_mem : (1:ℝ) ∈ unitSeg := ⟨zero_le_one,le_rfl⟩

lemma mul_mem {x y : ℝ} (hx : x ∈ unitSeg) (hy : y ∈ unitSeg) : x*y ∈ unitSeg :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

lemma order_pos (l : ℕ) : 0 < order l := Nat.succ_pos _

def window (M : ℝ) := Icc (-(M+49)) (M+49)

def controlled (V : ℝ → ℝ) (M : ℝ) : Prop :=
  Continuous V ∧ ∀ r ∈ unitSeg, 0 ≤ V r ∧ V r ≤ M

variable {V : ℝ → ℝ} {M μ r t : ℝ} {d : ℕ}

lemma controlled.nonneg (h : controlled V M) : 0 ≤ M :=
  (h.2 0 zero_mem).1.trans (h.2 0 zero_mem).2

lemma controlled.bpos (h : controlled V M) : 0 < budget M := by
  unfold budget; linarith [h.nonneg]

lemma controlled.bound (h : controlled V M) (hμ : μ ∈ window M) (hr : r ∈ unitSeg) :
    |V r + μ| ≤ budget M := by
  obtain ⟨hl,hu⟩ := h.2 r hr
  obtain ⟨h₁,h₂⟩ := hμ
  unfold budget
  rw [abs_le]; constructor <;> linarith

def monoTerm (B : ℝ) (n : ℕ) := B^n / n.factorial

lemma majorant_sum (B : ℝ) : HasSum (monoTerm B) (Real.exp B) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp B

lemma kernel_bounds (hd : 0 < d) (ht : t ∈ unitSeg) :
    0 ≤ t * (1-t^d) / d ∧ t * (1-t^d) / d ≤ (d:ℝ)⁻¹ ∧ (d:ℝ)⁻¹ ≤ 1 := by
  have hl := ht.1
  have h₁ := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := d))
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity,?_,inv_le_one_of_one_le₀ hp⟩
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_right hl (by simp [pow_nonneg hl])).trans ht.2)

lemma term_cont (hc : Continuous V) (d n : ℕ) :
    Continuous (fun z : ℝ × ℝ => term V d z.1 n z.2) := by
  induction n with
  | zero => simp [term,continuous_const]
  | succ n ih =>
    simp only [term,step]
    apply Continuous.neg
    apply Continuous.mul (by fun_prop)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have he : Continuous (fun p : (ℝ × ℝ) × ℝ => term V d p.1.1 n (p.1.2*p.2)) :=
      ih.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2*p.2)) (by fun_prop)
    unfold uncurry
    fun_prop

end

section

variable {V y : ℝ → ℝ} {M μ r B C : ℝ} {d : ℕ}

lemma step_estimate (hd : 0 < d) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ r ∈ unitSeg, |V r+μ| ≤ B) (n : ℕ)
    (hy : ∀ r ∈ unitSeg, |y r| ≤ C * monoTerm B n * r^n) (hr : r ∈ unitSeg) :
    |step V d μ y r| ≤ C * monoTerm B (n+1) * r^(n+1) := by
  have h₀ := hr.1
  have hn : 0 ≤ monoTerm B n := by unfold monoTerm; positivity
  let K := B * (C * monoTerm B n * r^n)
  have hK : 0 ≤ K := by unfold K; positivity
  have H (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖t * (1-t^d) / d * ((V (r*t) + μ) * y (r*t))‖ ≤ K * t^n := by
    have ht' : t ∈ unitSeg := ⟨ht.1.le,ht.2⟩
    obtain ⟨h₁,h₂,h₃⟩ := kernel_bounds hd ht'
    have hu := mul_mem hr ht'
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h₁,abs_mul]
    apply (mul_le_of_le_one_left (by positivity) (h₂.trans h₃)).trans
    have e : K*t^n = B * (C * monoTerm B n * (r*t)^n) := by unfold K; rw [mul_pow]; ring
    rw [e]
    exact mul_le_mul (h _ hu) (hy _ hu) (abs_nonneg _) hB
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (.of_forall H) ((show Continuous (fun t : ℝ => K*t^n) by fun_prop).intervalIntegrable _ _)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_pow,one_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero] at hi
  rw [step,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ r * (K * (1 / (n+1))) := mul_le_mul
      (by nlinarith [hr.2] : r^2 ≤ r) hi (abs_nonneg _) h₀
    _ = _ := by
      unfold K monoTerm
      rw [Nat.factorial_succ,pow_succ,pow_succ]
      push_cast
      simp only [div_eq_mul_inv,mul_inv]
      ring

lemma term_est (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (n : ℕ) (hr : r ∈ unitSeg) :
    |term V d μ n r| ≤ monoTerm (budget M) n * r^n := by
  induction n generalizing r with
  | zero => simp [term,monoTerm]
  | succ n ih =>
    simpa only [term,one_mul] using step_estimate hd h.bpos.le zero_le_one (V := V) (μ := μ) (fun _ hx => h.bound hμ hx)
      n (y := term V d μ n) (fun x hx => by simpa using ih hx) hr

lemma term_bound (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (n : ℕ) (hr : r ∈ unitSeg) :
    ‖term V d μ n r‖ ≤ monoTerm (budget M) n := by
  have hB := h.bpos
  rw [Real.norm_eq_abs]
  exact (term_est h hd hμ n hr).trans (mul_le_of_le_one_right
    (by unfold monoTerm; positivity) (pow_le_one₀ hr.1 hr.2))

end

/-! ## The shooting function and its remainder bound -/

section

def shot (V : ℝ → ℝ) (d : ℕ) (μ r : ℝ) := ∑' n, term V d μ n r

variable {V : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

lemma shot_sum (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (hr : r ∈ unitSeg) : HasSum (fun n => term V d μ n r) (shot V d μ r) :=
  (Summable.of_norm_bounded (majorant_sum (budget M)).summable
    (fun n => term_bound h hd hμ n hr)).hasSum

lemma shot_cont (h : controlled V M) (hd : 0 < d) :
    ContinuousOn (fun z : ℝ × ℝ => shot V d z.1 z.2) (window M ×ˢ unitSeg) :=
  continuousOn_tsum (f := fun n (z : ℝ × ℝ) => term V d z.1 n z.2)
    (fun n => (term_cont h.1 d n).continuousOn)
    (majorant_sum (budget M)).summable (fun n _ hz => term_bound h hd hz.1 n hz.2)

lemma cont_r (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M) :
    ContinuousOn (shot V d μ) unitSeg :=
  (shot_cont h hd).comp (f := fun r => (μ,r)) (by fun_prop) (fun _ hr => ⟨hμ,hr⟩)

lemma cont_energy (h : controlled V M) (hd : 0 < d) (hr : r ∈ unitSeg) :
    ContinuousOn (fun μ => shot V d μ r) (window M) :=
  (shot_cont h hd).comp (f := fun μ => (μ,r)) (by fun_prop) (fun _ hμ => ⟨hμ,hr⟩)

lemma error_bound (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M) (N : ℕ) :
    |shot V d μ 1 - truncation V d N μ| ≤ tailBound (budget M) N := by
  rw [← Real.norm_eq_abs]
  exact ((hasSum_nat_add_iff' N).mpr (shot_sum h hd hμ one_mem)).norm_le_of_bounded
    ((hasSum_nat_add_iff' N).mpr (majorant_sum (budget M)))
    (fun n => term_bound h hd hμ _ one_mem)

lemma tail_limit (B : ℝ) : Tendsto (tailBound B) atTop (𝓝 0) := by
  have ht := (majorant_sum B).tendsto_sum_nat.const_sub (Real.exp B)
  rw [sub_self] at ht
  exact ht

lemma tail_nonneg {B : ℝ} (hB : 0 ≤ B) (N : ℕ) : 0 ≤ tailBound B N := by
  have hh := (hasSum_nat_add_iff' N).mpr (majorant_sum B)
  rw [show tailBound B N = ∑' n, monoTerm B (n+N) from hh.tsum_eq.symm]
  exact tsum_nonneg (fun n => by unfold monoTerm; positivity)

end

section

variable {V : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

lemma shot_fixed (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (hr : r ∈ unitSeg) :
    shot V d μ r = 1 + step V d μ (shot V d μ) r := by
  let F (n : ℕ) (t : ℝ) :=
    (t * (1-t^d) / d) * ((V (r*t) + μ) * term V d μ n (r*t))
  let g (t : ℝ) := (t * (1-t^d) / d) * ((V (r*t) + μ) * shot V d μ (r*t))
  let B := budget M
  have hc (n : ℕ) : Continuous (F n) := by
    have hu : Continuous (fun t : ℝ => term V d μ n (r*t)) :=
      (term_cont h.1 d n).comp (f := fun t : ℝ => (μ,r*t)) (by fun_prop)
    have hv := h.1
    unfold F
    fun_prop
  have hi : HasSum (fun n => ∫ t in Ioc (0:ℝ) 1, F n t) (∫ t in Ioc (0:ℝ) 1, g t) := by
    apply hasSum_integral_of_dominated_convergence (fun n _ => B * monoTerm B n)
    · exact fun n => (hc n).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : t ∈ unitSeg := ⟨ht.1.le,ht.2⟩
      have hu := mul_mem hr ht'
      obtain ⟨hk,hle,h₁⟩ := kernel_bounds hd ht'
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
      apply (mul_le_of_le_one_left (by positivity) (hle.trans h₁)).trans
      exact mul_le_mul (h.bound hμ hu) (by
        simpa only [Real.norm_eq_abs] using term_bound h hd hμ n hu) (by positivity) h.bpos.le
    · exact .of_forall fun _ => (majorant_sum B).summable.mul_left B
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ((shot_sum h hd hμ (mul_mem hr ⟨ht.1.le,ht.2⟩)).mul_left _).mul_left _
  have hs : HasSum (fun n => term V d μ (n+1) r) (step V d μ (shot V d μ) r) := by
    simp only [term,step,intervalIntegral.integral_of_le zero_le_one]
    exact (hi.mul_left (r^2)).neg
  exact (shot_sum h hd hμ hr).unique
    (HasSum.zero_add (f := fun n => term V d μ n r) hs)

lemma shot_zero (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M) :
    shot V d μ 0 = 1 := by
  rw [shot_fixed h hd hμ zero_mem]
  simp [step]

end

/-! ## From the integral equation to the radial equation and back -/

section

variable {F V y : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

def mom (F : ℝ → ℝ) (k : ℕ) (r : ℝ) := ∫ t in (0:ℝ)..r, t^k * F t
def force (V : ℝ → ℝ) (μ : ℝ) (y : ℝ → ℝ) (r : ℝ) := (V r + μ) * y r
def flux (V : ℝ → ℝ) (d : ℕ) (μ : ℝ) (y : ℝ → ℝ) (r : ℝ) :=
  -mom (force V μ y) (d+1) r

lemma mom_scaled (F : ℝ → ℝ) (k : ℕ) (r : ℝ) :
    mom F k r = r^(k+1) * ∫ t in (0:ℝ)..1, t^k * F (r*t) := by
  by_cases hr : r = 0
  · simp [hr,mom]
  have he := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun s => s^k*F s) hr
  simp only [mul_zero,mul_one,mul_pow,mul_assoc,intervalIntegral.integral_const_mul,
    smul_eq_mul] at he
  unfold mom
  rw [pow_succ,mul_comm (r^k),mul_assoc,he,mul_inv_cancel_left₀ hr]

lemma mom_cont (hc : ContinuousOn F unitSeg) (k : ℕ) : ContinuousOn (mom F k) unitSeg := by
  have hf : ContinuousOn (fun t : ℝ => t^k * F t) (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow k).mul hc
  refine (intervalIntegral.continuousOn_primitive_Icc
    (μ:=volume) hf.integrableOn_Icc).congr ?_
  intro r hr
  simp only [mom,intervalIntegral.integral_of_le hr.1,integral_Icc_eq_integral_Ioc]

lemma mom_deriv (hc : ContinuousOn F unitSeg) (k : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (mom F k) (r^k * F r) r := by
  have hf : ContinuousOn (fun t : ℝ => t^k * F t) (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow k).mul hc
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))

lemma force_cont (hc : Continuous V) (μ : ℝ) (hy : ContinuousOn y unitSeg) :
    ContinuousOn (force V μ y) unitSeg :=
  (hc.continuousOn.add continuousOn_const).mul hy

end

section

variable {F V y : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

lemma dilate_cont (hf : ContinuousOn F unitSeg) (hr : r ∈ unitSeg) :
    ContinuousOn (fun t => F (r*t)) unitSeg :=
  hf.comp (f:=fun t => r*t) (by fun_prop) (fun _ ht => mul_mem hr ht)

lemma step_mom (hv : Continuous V) (hy : ContinuousOn y unitSeg) (d : ℕ) (μ : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    step V d μ y r =
      (mom (force V μ y) (d+1) r / r^d - mom (force V μ y) 1 r) / d := by
  let F := force V μ y
  have hc := dilate_cont (force_cont hv μ hy) (Ioo_subset_Icc_self hr)
  have hi (k : ℕ) : IntervalIntegrable (fun t => t^k * F (r*t)) volume 0 1 :=
    ((continuousOn_id.pow k).mul hc).intervalIntegrable_of_Icc zero_le_one
  have eq (t : ℝ) : (t * (1-t^d) / d) * ((V (r*t) + μ) * y (r*t)) =
      (d:ℝ)⁻¹ * (t^1 * F (r*t) - t^(d+1)*F (r*t)) := by
    simp only [div_eq_mul_inv,pow_succ,F,force]
    ring
  have hr' := hr.1.ne'
  unfold step
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hi 1) (hi (d+1)),
    mom_scaled,mom_scaled]
  change _ = (r^(d+1+1) * (∫ t in (0:ℝ)..1, t^(d+1) * F (r*t)) / r^d -
    r^(1+1) * (∫ t in (0:ℝ)..1, t^1 * F (r*t))) / d
  rw [pow_succ r (d+1),pow_succ r d]
  rw [show ∀ a : ℝ, r^d * r * r * a / r^d = r*r*a from fun a => by field_simp]
  ring

lemma step_deriv (hv : Continuous V) (hy : ContinuousOn y unitSeg) (hd : 0 < d)
    (μ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (step V d μ y) (flux V d μ y r / r^(d+1)) r := by
  have hc := force_cont hv μ hy
  have h₁ := mom_deriv hc (d+1) hr
  have h₂ := mom_deriv hc 1 hr
  have hr' := hr.1.ne'
  have h₃ := ((h₁.div ((hasDerivAt_id' r).pow d) (pow_ne_zero _ hr')).sub h₂).div_const (d:ℝ)
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun x =>
    (mom (force V μ y) (d+1) x / x^d - mom (force V μ y) 1 x) / d) ?_ ?_
  · convert h₃ using 1 <;> try rfl
    simp only [flux,Pi.pow_apply,mul_one,pow_one]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [pow_succ,Nat.succ_sub_one]
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using step_mom hv hy d μ hx

end

section

variable {F G V y p : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

lemma shot_regular (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M) :
    regular V d μ (shot V d μ) (flux V d μ (shot V d μ)) := by
  have hy := cont_r h hd hμ
  have hc := force_cont h.1 μ hy
  refine ⟨hy,(mom_cont hc (d+1)).neg,shot_zero h hd hμ,by simp [flux,mom],?_⟩
  intro r hr
  constructor
  · apply ((step_deriv h.1 hy hd μ hr).const_add 1).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using
      shot_fixed h hd hμ (Ioo_subset_Icc_self hx)
  · rw [mul_assoc]
    exact (mom_deriv hc (d+1) hr).neg

lemma integral_identity (hf : ContinuousOn F unitSeg) (hg : ContinuousOn G unitSeg)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (G t) t) (hr : r ∈ unitSeg) :
    ∫ t in (0:ℝ)..r, G t = F r - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hf.mono (Icc_subset_Icc_right hr.2)) (fun t ht => hd t ⟨ht.1,ht.2.trans_le hr.2⟩)
    ((hg.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)

lemma regular_flux (hv : Continuous V) (hy : regular V d μ y p) (hr : r ∈ unitSeg) :
    p r = flux V d μ y r := by
  have hc := force_cont hv μ hy.1
  have hg : ContinuousOn (fun t : ℝ => -(t^(d+1) * force V μ y t)) unitSeg :=
    ((continuousOn_id.pow (d+1)).mul hc).neg
  have he := integral_identity hy.2.1 hg (fun t ht => by
    simpa only [force,mul_assoc] using (hy.2.2.2.2 t ht).2) hr
  rw [hy.2.2.2.1,sub_zero,intervalIntegral.integral_neg] at he
  exact he.symm

def clamp (a b x : ℝ) := max a (min b x)

lemma clamp_cont (a b : ℝ) : Continuous (clamp a b) := by unfold clamp; fun_prop

lemma clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

lemma clamp_eq {a b x : ℝ} (hx : x ∈ Icc a b) : clamp a b x = x := by
  simp [clamp,min_eq_right hx.2,max_eq_right hx.1]

lemma step_cont (hv : Continuous V) (hy : ContinuousOn y unitSeg) (μ : ℝ) (d : ℕ) :
    ContinuousOn (step V d μ y) unitSeg := by
  let Y := y ∘ clamp 0 1
  have he : Continuous Y := hy.comp_continuous (clamp_cont 0 1) (clamp_mem zero_le_one)
  have hc : Continuous (step V d μ Y) := by
    unfold step
    apply Continuous.neg
    apply Continuous.mul (by fun_prop)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold uncurry
    fun_prop
  refine hc.continuousOn.congr ?_
  intro r hr
  unfold step
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [Y,comp_apply,clamp_eq (mul_mem hr ht)]

lemma regular_fixed (hv : Continuous V) (hd : 0 < d) (hy : regular V d μ y p)
    (hr : r ∈ unitSeg) : y r = 1 + step V d μ y r := by
  have hc := hy.1.sub (step_cont hv hy.1 μ d)
  have he := integral_identity hc (G:=fun _ => 0) continuousOn_const (fun t ht => by
    have h₁ := (hy.2.2.2.2 t ht).1
    rw [regular_flux hv hy (Ioo_subset_Icc_self ht)] at h₁
    simpa only [sub_self] using h₁.sub (step_deriv hv hy.1 hd μ ht)) hr
  have hz : step V d μ y 0 = 0 := by simp [step]
  simp [hz,hy.2.2.1] at he
  linarith

end

/-! ## Uniqueness and the eigenvalue condition -/

section

variable {V y p z : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

lemma step_sub (hv : Continuous V) (hy : ContinuousOn y unitSeg)
    (hz : ContinuousOn z unitSeg) (μ : ℝ) (d : ℕ) (hr : r ∈ unitSeg) :
    step V d μ (y - z) r = step V d μ y r - step V d μ z r := by
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f unitSeg) :
      IntervalIntegrable (fun t => t * (1-t^d) / d * ((V (r*t) + μ) * f (r*t)))
        volume 0 1 :=
    (ContinuousOn.mul (f:=fun t : ℝ => t * (1-t^d) / d) (by fun_prop)
      (dilate_cont (force_cont hv μ hf) hr)).intervalIntegrable_of_Icc zero_le_one
  simp only [step,Pi.sub_apply,mul_sub _ (y _) (z _),mul_sub _ (_ * y _) (_ * z _)]
  rw [intervalIntegral.integral_sub (hi y hy) (hi z hz)]
  ring

lemma zero_of_iterate (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (hy : ContinuousOn y unitSeg) (hf : ∀ x ∈ unitSeg, y x = step V d μ y x)
    (hr : r ∈ unitSeg) : y r = 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  simp only [Real.norm_eq_abs] at hC
  have hC' := (abs_nonneg _).trans (hC r hr)
  have ha (n : ℕ) (x : ℝ) (hx : x ∈ unitSeg) :
      |y x| ≤ C * monoTerm (budget M) n * x^n := by
    induction n generalizing x with
    | zero => simpa [monoTerm] using hC x hx
    | succ n ih =>
      rw [hf x hx]
      exact step_estimate hd h.bpos.le hC' (fun _ ht => h.bound hμ ht) n ih hx
  have ht := (majorant_sum (budget M)).summable.tendsto_atTop_zero.const_mul C
  rw [mul_zero] at ht
  have hb := h.bpos
  apply abs_nonpos_iff.mp
  exact ge_of_tendsto ht (.of_forall fun n => (ha n r hr).trans (mul_le_of_le_one_right
    (by unfold monoTerm; positivity) (pow_le_one₀ hr.1 hr.2)))

lemma regular_unique (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (hy : regular V d μ y p) (hr : r ∈ unitSeg) : y r = shot V d μ r := by
  have hc := cont_r h hd hμ
  refine sub_eq_zero.mp (zero_of_iterate (y:=y-shot V d μ) h hd hμ (hy.1.sub hc) ?_ hr)
  intro x hx
  rw [step_sub h.1 hy.1 hc μ d hx,Pi.sub_apply]
  linarith [regular_fixed h.1 hd hy hx,shot_fixed h hd hμ hx]

lemma eigen_iff (h : controlled V M) (hμ : μ ∈ window M) :
    eigen V μ ↔ ∃ l : ℕ, shot V (order l) μ 1 = 0 := by
  constructor
  · rintro ⟨l,y,p,hy,he⟩
    exact ⟨l,(regular_unique h (order_pos l) hμ hy one_mem).symm.trans he⟩
  · rintro ⟨l,he⟩
    exact ⟨l,_,_,shot_regular h (order_pos l) hμ,he⟩

end

/-! ## Only finitely many angular degrees can contribute -/

section

variable {V y : ℝ → ℝ} {M μ r S : ℝ} {d l : ℕ}

lemma angular_estimate (h : controlled V M) (hd : 0 < d) (hμ : μ ∈ window M)
    (hy : ∀ x ∈ unitSeg, |y x| ≤ S) (hr : r ∈ unitSeg) :
    |step V d μ y r| ≤ budget M * S / d := by
  have hs := (abs_nonneg _).trans (hy 0 zero_mem)
  have hb := h.bpos
  let g := fun t : ℝ => (t * (1-t^d)/d) * ((V (r*t) + μ) * y (r*t))
  have hi (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖g t‖ ≤ budget M * S / d := by
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ unitSeg := ⟨ht.1.le,ht.2⟩
    obtain ⟨hk,hk',_⟩ := kernel_bounds hd ht'
    have hu := mul_mem hr ht'
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,abs_mul,
      div_eq_inv_mul (budget M * S)]
    exact mul_le_mul hk' (mul_le_mul (h.bound hμ hu) (hy _ hu) (abs_nonneg _) hb.le)
      (by positivity) (by positivity)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hi
  rw [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at he
  rw [step,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.1 hr.2)).trans he

lemma cutoff (h : controlled V M) (hμ : μ ∈ window M)
    (he : shot V (order l) μ 1 = 0) : l ≤ ⌈budget M⌉₊ := by
  have hd := order_pos l
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero_mem⟩ (cont_r h hd hμ).abs
  let S := |shot V (order l) μ r|
  have hs (x : ℝ) (hx : x ∈ unitSeg) : |shot V (order l) μ x| ≤ S := hm hx
  have h₀ : 1 ≤ S := by simpa [shot_zero h hd hμ] using hs 0 zero_mem
  have h₁ : 1 ≤ budget M * S / order l := by
    have hz := shot_fixed h hd hμ one_mem
    rw [he] at hz
    have ho := angular_estimate h hd hμ hs one_mem
    rw [show step V (order l) μ (shot V (order l) μ) 1 = -1 from by linarith,
      abs_neg,abs_one] at ho
    exact ho
  have h₂ : S ≤ 1 + budget M * S / order l := by
    have ht := abs_add_le 1 (step V (order l) μ (shot V (order l) μ) r)
    rw [← shot_fixed h hd hμ hr,abs_one] at ht
    exact ht.trans (by gcongr; exact angular_estimate h hd hμ hs hr)
  have h₃ : S ≤ 2 * (budget M * S / order l) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hd)] at h₃
  by_contra! hn
  have hb : budget M < l := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
  unfold order at h₃
  push_cast at h₃
  nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < S by linarith)]

end

/-! ## A Wronskian identity detects sign changes at every zero -/

section

variable {V y z p q : ℝ → ℝ} {M μ ν r : ℝ} {d : ℕ}

def pairing (d : ℕ) (y z : ℝ → ℝ) (r : ℝ) :=
  ∫ t in (0:ℝ)..r, t^(d+1)*y t*z t

lemma wronskian (hy : regular V d μ y p) (hz : regular V d ν z q)
    (hr : r ∈ unitSeg) :
    p r * z r - q r * y r = (ν-μ) * pairing d y z r := by
  let W := fun t => p t*z t - q t*y t
  let G := fun t : ℝ => (ν-μ) * (t^(d+1)*y t*z t)
  have hW : ContinuousOn W unitSeg :=
    (hy.2.1.mul hz.1).sub (hz.2.1.mul hy.1)
  have hG : ContinuousOn G unitSeg :=
    continuousOn_const.mul (((continuousOn_id.pow _).mul hy.1).mul hz.1)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt W (G t) t := by
    obtain ⟨h₁,h₂⟩ := hy.2.2.2.2 t ht
    obtain ⟨h₃,h₄⟩ := hz.2.2.2.2 t ht
    convert (h₂.mul h₃).sub (h₄.mul h₁) using 1 <;> try rfl
    unfold G
    ring
  have h := integral_identity hW hG hd hr
  simp only [G,W,hy.2.2.2.1,hz.2.2.2.1,zero_mul,sub_zero,
    intervalIntegral.integral_const_mul] at h
  exact h.symm

lemma pairing_pos (hy : ContinuousOn y unitSeg) (h₀ : y 0 = 1)
    (hr : r ∈ unitSeg) (he : y r = 0) (d : ℕ) : 0 < pairing d y y r := by
  have hpos : 0 < r := hr.1.lt_of_ne (by intro h; rw [← h,h₀] at he; exact one_ne_zero he)
  have hc := hy.mono (Icc_subset_Icc_right hr.2)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hr.1 hc (show (1:ℝ)/2 ∈ Icc (y r) (y 0)
    from by rw [he,h₀]; constructor <;> norm_num)
  have htp : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h,h₀] at ht'; norm_num at ht')
  refine intervalIntegral.integral_pos hpos (((continuousOn_id.pow _).mul hc).mul hc) ?_ ?_
  · intro x hx
    rw [mul_assoc]
    exact mul_nonneg (pow_nonneg hx.1.le _) (mul_self_nonneg _)
  · exact ⟨t,ht,by rw [ht']; positivity⟩

lemma pairing_cont (h : controlled V M) (hd : 0 < d)
    (hy : ContinuousOn y unitSeg) (hr : r ∈ unitSeg) :
    ContinuousOn (fun ν => pairing d y (shot V d ν) r) (window M) := by
  let U := clamp 0 1
  let L := clamp (-(M+49)) (M+49)
  have hM : -(M+49) ≤ M+49 := by linarith [h.nonneg]
  have hU : Continuous U := clamp_cont 0 1
  have hL : Continuous L := clamp_cont _ _
  have hY : Continuous (fun t => y (U t)) := hy.comp_continuous hU (clamp_mem zero_le_one)
  have hZ : Continuous (fun z : ℝ × ℝ => shot V d (L z.1) (U z.2)) :=
    (shot_cont h hd).comp_continuous
      (f:=fun z : ℝ × ℝ => (L z.1,U z.2)) (by fun_prop)
      (fun _ => ⟨clamp_mem hM _,clamp_mem zero_le_one _⟩)
  let f (ν t : ℝ) := t^(d+1)*y (U t)*shot V d (L ν) (U t)
  have hf : Continuous (uncurry f) :=
    ((continuous_snd.pow _).mul (hY.comp continuous_snd)).mul hZ
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hf 0 r).continuousOn.congr ?_
  intro ν hν
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.1]
  intro t ht
  simp only [f,L,U,clamp_eq hν,clamp_eq (Icc_subset_Icc_right hr.2 ht)]

end

section

variable {V y p : ℝ → ℝ} {M μ r R : ℝ} {d : ℕ}

/-- At any zero of the solution the flux is nonzero, and at that radius
the shooting function takes both signs arbitrarily near this energy. -/
lemma crossing (h : controlled V M) (hd : 0 < d)
    (hy : regular V d μ y p) (hr : r ∈ unitSeg) (he : y r = 0)
    (hμ : μ ∈ Ioo (-R) R) (hR : R ≤ M+49) :
    p r ≠ 0 ∧ ∃ a ∈ Ioo (-R) R, ∃ b ∈ Ioo (-R) R,
      shot V d a r < 0 ∧ 0 < shot V d b r := by
  have hin (ν : ℝ) (hν : ν ∈ Ioo (-R) R) : ν ∈ window M :=
    ⟨(neg_le_neg hR).trans hν.1.le,hν.2.le.trans hR⟩
  have hwin : window M ∈ 𝓝 μ :=
    mem_of_superset (isOpen_Ioo.mem_nhds hμ) (fun _ => hin _)
  let g (ν : ℝ) := pairing d y (shot V d ν) r
  have hex : g μ = pairing d y y r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    intro t ht
    simp only [← regular_unique h hd (hin _ hμ) hy (Icc_subset_Icc_right hr.2 ht)]
  have hp : 0 < g μ := hex.symm ▸ pairing_pos hy.1 hy.2.2.1 hr he d
  have hc : ContinuousAt g μ := (pairing_cont h hd hy.1 hr).continuousAt hwin
  have hu : ∀ᶠ ν in 𝓝 μ, ν ∈ Ioo (-R) R ∧ 0 < g ν :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hμ) (hc (Ioi_mem_nhds hp))
  obtain ⟨l,u,⟨hl,h₁⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between h₁
  obtain ⟨hA,hga⟩ := hs (show a ∈ Ioo l u from ⟨ha,ha'.trans h₁⟩)
  obtain ⟨hB,hgb⟩ := hs (show b ∈ Ioo l u from ⟨hl.trans hb,hb'⟩)
  have hw (ν : ℝ) (hν : ν ∈ Ioo (-R) R) :
      p r * shot V d ν r = (ν-μ)*g ν := by
    simpa only [he,mul_zero,sub_zero] using
      wronskian hy (shot_regular h hd (hin _ hν)) hr
  have hn : p r * shot V d a r < 0 := (hw _ hA).trans_lt
    (mul_neg_of_neg_of_pos (sub_neg.mpr ha') hga)
  have hpos : 0 < p r * shot V d b r := (hw _ hB).symm ▸ mul_pos (sub_pos.mpr hb) hgb
  rcases mul_pos_iff.mp hpos with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨h₁.ne',a,hA,b,hB,neg_of_mul_neg_right hn h₁.le,h₂⟩
  · exact ⟨h₁.ne,b,hB,a,hA,h₂,pos_of_mul_neg_right hn h₁.le⟩

end

/-! ## Existence by the first loss of positivity -/

section

variable {V y p : ℝ → ℝ} {M μ r : ℝ} {d : ℕ}

lemma subwindow (h : controlled V M) (hμ : μ ∈ Icc (-M) 48) :
    μ ∈ Ioo (-(M+49)) (M+49) :=
  ⟨by linarith [hμ.1],by linarith [hμ.2,h.nonneg]⟩

lemma start_pos (h : controlled V M) (hr : r ∈ unitSeg) :
    0 < shot V 1 (-M) r := by
  have hm : -M ∈ window M := ⟨by linarith,by linarith [h.nonneg]⟩
  have hp (n : ℕ) (x : ℝ) (hx : x ∈ unitSeg) : 0 ≤ term V 1 (-M) n x := by
    induction n generalizing x with
    | zero => simp [term]
    | succ n ih =>
      rw [term,step,neg_nonneg]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      rw [← neg_nonneg,← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg zero_le_one
      intro t ht
      have hu := mul_mem hx ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (kernel_bounds (d:=1) (by decide) ht).1 (mul_nonpos_of_nonpos_of_nonneg
          (by linarith [(h.2 _ hu).2]) (ih _ hu)))
  have hb := (shot_sum h (d:=1) (by decide) hm hr).summable
  have hl := hb.le_tsum 0 (fun n _ => hp n r hr)
  rw [(shot_sum h (d:=1) (by decide) hm hr).tsum_eq,term] at hl
  exact zero_lt_one.trans_le hl

lemma loss_of_positivity (h : controlled V M) (hy : regular V 1 48 y p) :
    ∃ r ∈ unitSeg, y r ≤ 0 := by
  by_contra! hp
  let F (t : ℝ) := t^2 * ((V t + 48) * y t)
  have hf : ContinuousOn F unitSeg :=
    (continuousOn_id.pow 2).mul (force_cont h.1 48 hy.1)
  have hn (t : ℝ) (ht : t ∈ unitSeg) : 0 ≤ F t := mul_nonneg (sq_nonneg _)
    (mul_nonneg (by linarith [(h.2 _ ht).1]) (hp _ ht).le)
  have he (x : ℝ) (hx : x ∈ unitSeg) : p x = -(∫ t in (0:ℝ)..x, F t) :=
    regular_flux h.1 hy hx
  have ha : AntitoneOn y unitSeg := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hy.1
    · rw [interior_Icc]
      exact fun x hx => (hy.2.2.2.2 x hx).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hy.2.2.2.2 x hx).1.deriv,he x (Ioo_subset_Icc_self hx)]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (intervalIntegral.integral_nonneg hx.1.le
          (fun _ ht => hn _ (Icc_subset_Icc_right hx.2.le ht)))) (pow_nonneg hx.1.le _)
  let a := (1:ℝ)/2
  have ha₀ : 0 ≤ a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  have ha' : a ∈ unitSeg := ⟨ha₀,ha₁.le⟩
  have h₁ : 2 * y a ≤ ∫ t in (0:ℝ)..a, F t := by
    calc
      _ = ∫ t in (0:ℝ)..a, t^2 * (48*y a) := by
        rw [intervalIntegral.integral_mul_const,integral_pow]
        norm_num [a]
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on ha₀
          ((show Continuous (fun t : ℝ => t^2*(48*y a)) by fun_prop).intervalIntegrable _ _)
          ((hf.mono (Icc_subset_Icc_right ha₁.le)).intervalIntegrable_of_Icc ha₀)
        intro t ht
        have hu := Icc_subset_Icc_right ha₁.le ht
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (by linarith [(h.2 _ hu).1]) (ha hu ha' ht.2) (hp a ha').le
          (by linarith [(h.2 _ hu).1])) (sq_nonneg _)
  obtain ⟨x,hx,heq⟩ := exists_hasDerivAt_eq_slope y (fun t => p t / t^(1+1)) ha₁
    (hy.1.mono (Icc_subset_Icc_left ha₀))
    (fun t ht => (hy.2.2.2.2 t ⟨ha₀.trans_lt ht.1,ht.2⟩).1)
  have hx' : x ∈ unitSeg := ⟨ha₀.trans hx.1.le,hx.2.le⟩
  have h₂ := intervalIntegral.integral_mono_interval (μ:=volume) (f:=F) le_rfl ha₀ hx.1.le
    (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => hn t ⟨ht.1.le,ht.2.trans hx.2.le⟩))
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx'.1)
  have h₃ : p x / x^(1+1) ≤ -(2*y a) := by
    rw [he _ hx',div_le_iff₀ (pow_pos (ha₀.trans_lt hx.1) _),neg_mul,neg_le_neg_iff]
    exact (mul_le_of_le_one_right (by linarith [hp a ha']) (pow_le_one₀ hx'.1 hx'.2)).trans
      (h₁.trans h₂)
  rw [heq,div_le_iff₀ (sub_pos.mpr ha₁)] at h₃
  unfold a at *
  linarith [hp 1 one_mem]

end

section

variable {V : ℝ → ℝ} {M : ℝ}

lemma compact_test {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}
    {f : X → ℝ} {t : Set ℝ} (hs : IsCompact s) (hf : ContinuousOn f s) (ht : IsClosed t) :
    IsCompact (s ∩ f ⁻¹' t) :=
  hs.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hs.isClosed ht) inter_subset_left

lemma first_root (h : controlled V M) : ∃ μ ∈ window M, eigen V μ ∧ |μ| ≤ M+48 := by
  let T := Icc (-M) (48:ℝ) ×ˢ unitSeg
  let f (z : ℝ × ℝ) := shot V 1 z.1 z.2
  let S := T ∩ f ⁻¹' Iic 0
  have hd : (0:ℕ) < 1 := by decide
  have hc : ContinuousOn f T := (shot_cont h hd).mono
    (fun _ hz => ⟨Ioo_subset_Icc_self (subwindow h hz.1),hz.2⟩)
  have hs : IsCompact S := compact_test (isCompact_Icc.prod isCompact_Icc) hc isClosed_Iic
  have h₄ : (48:ℝ) ∈ Icc (-M) 48 := ⟨by linarith [h.nonneg],le_rfl⟩
  obtain ⟨x,hx,hx'⟩ := loss_of_positivity h
    (shot_regular h hd (Ioo_subset_Icc_self (subwindow h h₄)))
  have hn : S.Nonempty := ⟨(48,x),⟨h₄,hx⟩,hx'⟩
  obtain ⟨⟨μ,r⟩,⟨⟨hμ,hr⟩,he⟩,hm⟩ := hs.exists_isMinOn hn continuous_fst.continuousOn
  change μ ∈ Icc (-M) 48 at hμ
  change r ∈ unitSeg at hr
  change shot V 1 μ r ≤ 0 at he
  have hu := subwindow h hμ
  have hv : μ ∈ window M := Ioo_subset_Icc_self hu
  have h₀ (t : ℝ) (ht : t ∈ unitSeg) : 0 ≤ shot V 1 μ t := by
    by_contra! hneg
    have hI : Icc (-M) μ ⊆ window M := fun _ hν => Ioo_subset_Icc_self
      (subwindow h ⟨hν.1,hν.2.trans hμ.2⟩)
    obtain ⟨ν,hν,hν'⟩ := intermediate_value_Icc' hμ.1 ((cont_energy h hd ht).mono hI)
      (show (0:ℝ) ∈ Icc (shot V 1 μ t) (shot V 1 (-M) t) from
        ⟨hneg.le,(start_pos h ht).le⟩)
    have hle : μ ≤ ν := hm (show (ν,t) ∈ S from ⟨⟨⟨hν.1,hν.2.trans hμ.2⟩,ht⟩,hν'.le⟩)
    exact hneg.ne (hle.antisymm hν.2 ▸ hν')
  have heq := he.antisymm (h₀ _ hr)
  have hy := shot_regular h hd hv
  have h₁ : r = 1 := by
    by_contra hne
    have hp : 0 < r := hr.1.lt_of_ne (by
      intro he'; rw [← he',hy.2.2.1] at heq; exact one_ne_zero heq)
    have hi : r ∈ Ioo (0:ℝ) 1 := ⟨hp,hr.2.lt_of_ne hne⟩
    have hl : IsMinOn (shot V 1 μ) unitSeg r := fun t ht => heq.trans_le (h₀ t ht)
    have hz := (hl.isLocalMin (Icc_mem_nhds hi.1 hi.2)).hasDerivAt_eq_zero
      (hy.2.2.2.2 r hi).1
    exact (crossing h hd hy hr heq hu le_rfl).1
      ((div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hp.ne'))
  refine ⟨μ,hv,⟨0,_,_,hy,h₁ ▸ heq⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith [hμ.1,hμ.2,h.nonneg]

end

/-! ## The nearest eigenvalue is attained -/

section

variable {V : ℝ → ℝ} {M μ R : ℝ}

lemma eigen_compact (h : controlled V M) :
    IsCompact (window M ∩ {μ | eigen V μ}) := by
  let S := fun l : ℕ => window M ∩ (fun μ => shot V (order l) μ 1) ⁻¹' ({0} : Set ℝ)
  have hc (l : ℕ) : IsCompact (S l) := compact_test isCompact_Icc
    (cont_energy h (order_pos l) one_mem) isClosed_singleton
  have he : window M ∩ {μ | eigen V μ} = ⋃ l ∈ Iic ⌈budget M⌉₊, S l := by
    ext μ
    simp only [mem_iUnion,mem_Iic]
    constructor
    · rintro ⟨hμ,h₁⟩
      obtain ⟨l,hl⟩ := (eigen_iff h hμ).mp h₁
      exact ⟨l,cutoff h hμ hl,hμ,hl⟩
    · rintro ⟨l,_,hμ,hl⟩
      exact ⟨hμ,(eigen_iff h hμ).mpr ⟨l,hl⟩⟩
  rw [he]
  exact (finite_Iic _).isCompact_biUnion (fun l _ => hc l)

lemma gap_le (he : eigen V μ) : gap V ≤ |μ| := by
  apply csInf_le _ (show |μ| ∈ {a | ∃ ν, eigen V ν ∧ |ν| = a} from ⟨μ,he,rfl⟩)
  exact ⟨0,by rintro _ ⟨ν,_,rfl⟩; exact abs_nonneg ν⟩

lemma attained (h : controlled V M) : ∃ μ, eigen V μ ∧ |μ| = gap V ∧ gap V ≤ M+48 := by
  obtain ⟨ν,hν,hν',hb⟩ := first_root h
  have hn : (window M ∩ {μ | eigen V μ}).Nonempty := ⟨ν,hν,hν'⟩
  obtain ⟨μ,⟨hμ,hμ'⟩,hm⟩ := (eigen_compact h).exists_isMinOn hn continuous_abs.continuousOn
  have h₁ : |μ| ≤ M+48 :=
    (show |μ| ≤ |ν| from hm (show ν ∈ window M ∩ {μ | eigen V μ} from ⟨hν,hν'⟩)).trans hb
  have hl : IsLeast {a | ∃ s : ℝ, eigen V s ∧ |s| = a} |μ| := by
    refine ⟨⟨μ,hμ',rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    by_cases h₂ : |x| ≤ M+49
    · exact hm (show x ∈ window M ∩ {μ | eigen V μ} from ⟨abs_le.mp h₂,hx⟩)
    · exact (h₁.trans (by linarith : M+48 ≤ M+49)).trans (le_of_not_ge h₂)
  have he : gap V = |μ| := hl.csInf_eq
  exact ⟨μ,hμ',he.symm,he.trans_le h₁⟩

lemma in_window (hR : R ≤ M+49) : Icc (-R) R ⊆ window M :=
  Icc_subset_Icc (neg_le_neg hR) hR

end

/-! ## Completeness and soundness of the two bounds -/

section

variable {V : ℝ → ℝ} {M R : ℝ}

lemma lower_iff (h : controlled V M) (h₀ : 0 ≤ R) (hR : R ≤ M+49) :
    R < gap V ↔ ∃ N, exclude V M R N := by
  constructor
  · intro hgap
    have hseq : ∀ᶠ N in atTop, ∀ l ∈ Iic ⌈budget M⌉₊, ∀ μ ∈ Icc (-R) R,
        tailBound (budget M) N < |truncation V (order l) N μ| := by
      apply (eventually_all_finite (finite_Iic _)).mpr
      intro l _
      have hd := order_pos l
      have hc := ((cont_energy h hd one_mem).mono (in_window hR)).abs
      obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,neg_nonpos.mpr h₀,h₀⟩ hc
      have hp : 0 < |shot V (order l) a 1| := by
        apply abs_pos.mpr
        intro he
        have hg := gap_le ((eigen_iff h (in_window hR ha)).mpr ⟨l,he⟩)
        exact hgap.not_ge (hg.trans (abs_le.mpr ha))
      have ht : ∀ᶠ N in atTop, tailBound (budget M) N < |shot V (order l) a 1| / 2 :=
        (tail_limit _) (Iio_mem_nhds (half_pos hp))
      filter_upwards [ht] with N hN
      intro μ hμ
      have he := (abs_sub_abs_le_abs_sub _ _).trans (error_bound h hd (in_window hR hμ) N)
      have hm' : |shot V (order l) a 1| ≤ |shot V (order l) μ 1| := hm hμ
      linarith
    obtain ⟨N,hN⟩ := hseq.exists
    exact ⟨N,hN⟩
  · rintro ⟨N,hN⟩
    by_contra! hn
    obtain ⟨μ,hμ,he,_⟩ := attained h
    have hI : μ ∈ Icc (-R) R := abs_le.mp (he.trans_le hn)
    have hw := in_window hR hI
    obtain ⟨l,hl⟩ := (eigen_iff h hw).mp hμ
    have hx := hN l (cutoff h hw hl) μ hI
    have hb := error_bound h (order_pos l) hw N
    rw [hl,zero_sub,abs_neg] at hb
    exact hx.not_ge hb

end

section

variable {V : ℝ → ℝ} {M R : ℝ}

lemma upper_iff (h : controlled V M) (hR : R ≤ M+49) :
    gap V < R ↔ ∃ N, bracket V M R N := by
  have hin : Ioo (-R) R ⊆ window M := Ioo_subset_Icc_self.trans (in_window hR)
  constructor
  · intro hg
    obtain ⟨μ,he,hg',_⟩ := attained h
    have hμ : μ ∈ Ioo (-R) R := abs_lt.mp (hg'.trans_lt hg)
    have hw := hin hμ
    obtain ⟨l,hl⟩ := (eigen_iff h hw).mp he
    have hd := order_pos l
    obtain ⟨_,a,ha,b,hb,ha',hb'⟩ :=
      crossing h hd (shot_regular h hd hw) one_mem hl hμ hR
    have ht : ∀ᶠ N in atTop, tailBound (budget M) N <
        min (-shot V (order l) a 1) (shot V (order l) b 1) / 2 :=
      (tail_limit _) (Iio_mem_nhds (half_pos (lt_min (neg_pos.mpr ha') hb')))
    obtain ⟨N,hN⟩ := ht.exists
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),lt_min_iff] at hN
    refine ⟨N,l,cutoff h hw hl,a,ha,b,hb,?_,?_⟩
    · linarith [hN.1,(abs_sub_le_iff.mp (error_bound h hd (hin ha) N)).2]
    · linarith [hN.2,(abs_sub_le_iff.mp (error_bound h hd (hin hb) N)).1]
  · rintro ⟨N,l,_,a,ha,b,hb,ha',hb'⟩
    have hd := order_pos l
    have hn : 0 ∈ Icc (shot V (order l) a 1) (shot V (order l) b 1) := by
      constructor
      · linarith [(abs_sub_le_iff.mp (error_bound h hd (hin ha) N)).1]
      · linarith [(abs_sub_le_iff.mp (error_bound h hd (hin hb) N)).2]
    obtain ⟨μ,hμ,he⟩ := isPreconnected_Ioo.intermediate_value ha hb
      ((cont_energy h hd one_mem).mono hin) hn
    exact (gap_le ((eigen_iff h (hin hμ)).mpr ⟨l,he⟩)).trans_lt (abs_lt.mpr hμ)

end

end

end OMA.S_mo_425958

open OMA.S_mo_425958

theorem OMA.solution : type_of% @OMA.S_mo_425958.main := by
  intro u M hu hM
  let V := fun r => 3*(u r)^2
  have h : controlled V M := ⟨by unfold V; fun_prop,fun r hr =>
    ⟨by unfold V; positivity,hM r hr⟩⟩
  exact ⟨attained h,fun _ h₀ hR => ⟨lower_iff h h₀ hR,upper_iff h hR⟩⟩
