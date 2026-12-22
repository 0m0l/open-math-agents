import OMAStatements.S_mo_287403
import Mathlib

/-!
# A moving front for logarithmic diffusion
Source: https://mathoverflow.net/questions/287403
Credit: @Cameron-Lyons

Build a smooth monotone similarity profile f by a contraction on
bounded continuous functions. Its derivative g is positive and
trapped between two Gaussian functions. The identity
  g' = -x exp(f) g / 2
makes F(t,x) = f((x-R)/sqrt(l²+t)) an exact solution of F_t = exp(-F) F_xx.

For 0 < l < 1 put R = sqrt(-log l). Take F(0,·) as the initial log metric
and F(t,·) - F(0,·) as the solution. For l ≤ 0 use the constant left limit
of f as the log metric and zero as the solution. Every joint derivative
of the initial metric extends smoothly across l = 0. But at t = 4 the
right difference quotient at the origin goes to positive infinity.
The curvature bound is spatially global for each parameter.
-/

namespace OMA.S_mo_287403

open Filter Set Function Real MeasureTheory
open scoped Topology BigOperators ContDiff Real NNReal

noncomputable section

/-! ## Elementary bounds and the integrated exponent -/

theorem expLimit : exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]

theorem expLimits {x : ℝ} (hx : |x| ≤ 1) : 1 / 4 ≤ exp x ∧ exp x ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  refine ⟨?_, (exp_le_exp.mpr h₂).trans expLimit⟩
  apply le_trans _ (exp_le_exp.mpr h₁)
  rw [exp_neg]
  exact one_div_le_one_div_of_le (exp_pos _) expLimit |>.trans_eq (one_div _)

theorem expChange {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) :
    |exp a - exp b| ≤ exp m * |a-b| := by
  have one (x y : ℝ) (h : x ≤ m) : exp x - exp y ≤ exp m * |x-y| := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add, sub_add_cancel] at h₁
    calc
      _ ≤ exp x * (x - y) := by linarith
      _ ≤ exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨one a b ha, by simpa only [abs_sub_comm b a] using one b a hb⟩

def pot (f : ℝ → ℝ) (x : ℝ) := ∫ s in (0:ℝ)..x, s * (exp (f s) / 2)

theorem derivPot {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (pot f) (x * (exp (f x) / 2)) x := by
  have h : Continuous (fun s => s * (exp (f s) / 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-! ## Quadratic control in both directions from the origin -/

def moment (a : ℝ → ℝ) (x : ℝ) := ∫ s in (0:ℝ)..x, s * a s

theorem moment_mono {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, a x ≤ b x) (x : ℝ) : moment a x ≤ moment b x := by
  unfold moment
  rcases le_total 0 x with h₁|h₁
  · exact intervalIntegral.integral_mono_on h₁ ((continuous_id'.mul ha).intervalIntegrable _ _)
      ((continuous_id'.mul hb).intervalIntegrable _ _)
      fun s hs => mul_le_mul_of_nonneg_left (h s) hs.1
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (b := 0)]
    exact neg_le_neg (intervalIntegral.integral_mono_on (μ := volume) h₁
      ((continuous_id'.mul hb).intervalIntegrable _ _) ((continuous_id'.mul ha).intervalIntegrable _ _)
      fun s hs => mul_le_mul_of_nonpos_left (h s) hs.2)

theorem moment_const (a x : ℝ) : moment (fun _ => a) x = x^2 / 2 * a := by
  rw [moment, intervalIntegral.integral_mul_const, integral_id]
  ring

theorem moment_sub {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (x : ℝ) :
    moment (fun s => a s - b s) x = moment a x - moment b x := by
  unfold moment
  simp only [mul_sub]
  exact intervalIntegral.integral_sub ((continuous_id'.mul ha).intervalIntegrable _ _)
    ((continuous_id'.mul hb).intervalIntegrable _ _)

theorem pot_range {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ s, |f s| ≤ 1) (x : ℝ) :
    x^2 / 16 ≤ pot f x ∧ pot f x ≤ x^2 := by
  let g := fun s => exp (f s) / 2
  have hg : Continuous g := by unfold g; fun_prop
  have lo := moment_mono (a := fun _ => 1/8) continuous_const hg
    (fun s => by dsimp [g]; linarith [(expLimits (h s)).1]) x
  have hi := moment_mono (b := fun _ => 2) hg continuous_const
    (fun s => by dsimp [g]; linarith [(expLimits (h s)).2]) x
  rw [moment_const] at lo hi
  change x^2 / 16 ≤ moment g x ∧ moment g x ≤ x^2
  constructor <;> linarith

/-! ## Uniform estimates on the closed unit ball -/

abbrev Space := BoundedContinuousFunction ℝ ℝ
abbrev Ball := ↥(Metric.closedBall (0 : Space) 1)

def atB (u : Ball) (x : ℝ) := u.1 x

theorem atB_cont (u : Ball) : Continuous (atB u) := u.1.continuous

theorem atB_bound (u : Ball) (x : ℝ) : |atB u x| ≤ 1 := by
  have h : ‖u.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using u.2
  exact (u.1.norm_coe_le_norm x).trans h

theorem pot_diff (u v : Ball) (x : ℝ) :
    |pot (atB u) x - pot (atB v) x| ≤ x^2 * dist u v := by
  have one (a b : Ball) :
      pot (atB a) x - pot (atB b) x ≤ x^2 * dist a b := by
    let m (a : Ball) (s : ℝ) := exp (atB a s) / 2
    have hm (a : Ball) : Continuous (m a) := (Real.continuous_exp.comp (atB_cont a)).div_const 2
    change moment (m a) x - moment (m b) x ≤ _
    rw [← moment_sub (hm a) (hm b)]
    have h : ∀ s, m a s - m b s ≤ 2 * dist a b := by
      intro s
      have ha := (abs_le.mp (atB_bound a s)).2
      have hb := (abs_le.mp (atB_bound b s)).2
      have h₁ := expChange ha hb
      have h₂ : |atB a s - atB b s| ≤ dist a b := by
        simpa only [Real.dist_eq, atB, Subtype.dist_eq] using
          (BoundedContinuousFunction.dist_coe_le_dist (f := a.1) (g := b.1) s)
      have h₃ := mul_le_mul expLimit h₂ (abs_nonneg _) (by norm_num)
      unfold m
      linarith [(le_abs_self _).trans (h₁.trans h₃)]
    apply (moment_mono ((hm a).sub (hm b)) continuous_const h x).trans
    rw [moment_const]
    exact le_of_eq (by ring)
  exact abs_sub_le_iff.mpr ⟨one u v, by rw [dist_comm]; exact one v u⟩

def wt (x : ℝ) := (1 + x^2) * exp (-(1/16) * x^2)

theorem wt_int : Integrable wt := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/16) (by norm_num) (s := 2) (by norm_num)
  have k := integrable_exp_neg_mul_sq (b := 1/16) (by norm_num)
  unfold wt
  simpa [add_mul,Pi.add_def] using k.add h

theorem wt_nonneg (x : ℝ) : 0 ≤ wt x := by unfold wt; positivity

def mass : ℝ := ∫ x : ℝ, wt x

theorem mass_nonneg : 0 ≤ mass := integral_nonneg wt_nonneg

def amp : ℝ := 1 / (2 * (mass + 1))

theorem amp_pos : 0 < amp := by
  have := mass_nonneg
  unfold amp
  positivity

theorem amp_mass : amp * mass ≤ 1/2 := by
  have := mass_nonneg
  rw [amp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-! ## Gaussian estimates for the integral operator -/

def speedB (u : Ball) (x : ℝ) := amp * exp (-pot (atB u) x)

theorem speed_bound (u : Ball) (x : ℝ) :
    amp * exp (-(x^2)) ≤ speedB u x ∧ speedB u x ≤ amp * exp (-(1/16) * x^2) := by
  obtain ⟨h,k⟩ := pot_range (atB_cont u) (atB_bound u) x
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg k)) amp_pos.le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) amp_pos.le⟩

theorem speed_deriv (u : Ball) (x : ℝ) :
    HasDerivAt (speedB u) (-(x * (exp (atB u x) / 2)) * speedB u x) x := by
  convert (((derivPot (atB_cont u) x).neg.exp).const_mul amp) using 1 <;> try rfl
  simp only [speedB, Pi.neg_apply]
  ring

theorem speed_cont (u : Ball) : Continuous (speedB u) :=
  continuous_iff_continuousAt.mpr fun x => (speed_deriv u x).continuousAt

theorem speed_diff (u v : Ball) (x : ℝ) :
    |speedB u x - speedB v x| ≤ (amp * dist u v) * wt x := by
  have h (w : Ball) : -pot (atB w) x ≤ -(1/16) * x^2 := by
    linarith [(pot_range (atB_cont w) (atB_bound w) x).1]
  unfold speedB
  rw [← mul_sub,abs_mul,abs_of_pos amp_pos]
  calc
    _ ≤ amp * (exp (-(1/16)*x^2) * |-pot (atB u) x - -pot (atB v) x|) :=
      mul_le_mul_of_nonneg_left (expChange (h u) (h v)) amp_pos.le
    _ ≤ amp * (exp (-(1/16)*x^2) * ((1+x^2) * dist u v)) := by
      rw [neg_sub_neg,abs_sub_comm]
      apply mul_le_mul_of_nonneg_left _ amp_pos.le
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact (pot_diff u v x).trans
        (mul_le_mul_of_nonneg_right (show x^2 ≤ 1+x^2 by linarith) (dist_nonneg (x := u) (y := v)))
    _ = _ := by unfold wt; ring

theorem int_bound {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |f x| ≤ c * wt x) (x : ℝ) :
    |∫ s in (0:ℝ)..x, f s| ≤ c * mass := by
  have hh := wt_int.const_mul c
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hh.integrableOn (Eventually.of_forall h)).trans
  unfold mass
  rw [← integral_const_mul]
  exact setIntegral_le_integral hh (Eventually.of_forall fun s => mul_nonneg hc (wt_nonneg s))

/-! ## A global contraction -/

def integrateB (u : Ball) (x : ℝ) := ∫ t in (0 : ℝ)..x, speedB u t

theorem integrate_deriv (u : Ball) (x : ℝ) : HasDerivAt (integrateB u) (speedB u x) x :=
  intervalIntegral.integral_hasDerivAt_right ((speed_cont u).intervalIntegrable _ _)
    (speed_cont u).stronglyMeasurable.stronglyMeasurableAtFilter (speed_cont u).continuousAt

theorem integrate_bound (u : Ball) (x : ℝ) : |integrateB u x| ≤ 1 := by
  have h (s : ℝ) : |speedB u s| ≤ amp * wt s := by
    obtain ⟨ha,hb⟩ := speed_bound u s
    rw [abs_of_nonneg ((mul_nonneg amp_pos.le (exp_pos _).le).trans ha)]
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ amp_pos.le
    unfold wt
    exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith)
  exact (int_bound amp_pos.le h x).trans (amp_mass.trans (by norm_num))

def updateBC (u : Ball) : Space := BoundedContinuousFunction.mkOfBound
  ⟨integrateB u,continuous_iff_continuousAt.mpr fun x => (integrate_deriv u x).continuousAt⟩ 2
  (fun x y => by
    change dist (integrateB u x) (integrateB u y) ≤ 2
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [integrate_bound u x,integrate_bound u y]))

def update (u : Ball) : Ball :=
  ⟨updateBC u,by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 1)).mpr (integrate_bound u)⟩

theorem updateContract : ContractingWith (1/2 : ℝ≥0) update := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [Subtype.dist_eq]
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro x
  change dist (integrateB u x) (integrateB v x) ≤ _
  rw [Real.dist_eq,integrateB,integrateB,← intervalIntegral.integral_sub
    ((speed_cont u).intervalIntegrable _ _) ((speed_cont v).intervalIntegrable _ _)]
  apply (int_bound (f := fun s => speedB u s - speedB v s)
    (mul_nonneg amp_pos.le dist_nonneg) (speed_diff u v) x).trans
  push_cast
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right amp_mass dist_nonneg

theorem exists_start : ∃ u : Ball, ∀ x, atB u x = integrateB u x := by
  have : Nonempty Ball := ⟨⟨0,Metric.mem_closedBall_self (by norm_num)⟩⟩
  have : IsClosed (Metric.closedBall (0 : Space) 1) := Metric.isClosed_closedBall
  have : CompleteSpace Ball := IsClosed.completeSpace_coe
  let u := updateContract.fixedPoint update
  have h : update u = u := updateContract.fixedPoint_isFixedPt
  exact ⟨u,fun x => congrArg (fun v => atB v x) h.symm⟩

/-! ## Smoothness of the similarity profile -/

section

structure Profile where
  f : ℝ → ℝ
  g : ℝ → ℝ
  bound : ∀ x, |f x| ≤ 1
  df : ∀ x, HasDerivAt f (g x) x
  dg : ∀ x, HasDerivAt g (-(x * (exp (f x) / 2)) * g x) x
  estimate : ∀ x, amp * exp (-(x^2)) ≤ g x ∧ g x ≤ amp * exp (-(1/16) * x^2)

theorem profile_exists : Nonempty Profile := by
  obtain ⟨u,hu⟩ := exists_start
  exact ⟨⟨atB u,speedB u,atB_bound u,
    fun x => (integrate_deriv u x).congr_of_eventuallyEq (Eventually.of_forall hu),
    speed_deriv u,speed_bound u⟩⟩

variable (p : Profile)

theorem Profile.deriv_f : deriv p.f = p.g := funext fun x => (p.df x).deriv

theorem Profile.deriv_g :
    deriv p.g = fun x => -(x * (exp (p.f x) / 2)) * p.g x :=
  funext fun x => (p.dg x).deriv

theorem Profile.smooth (n : ℕ) : ContDiff ℝ n p.f ∧ ContDiff ℝ n p.g := by
  have ha : Differentiable ℝ p.f := fun x => (p.df x).differentiableAt
  have hb : Differentiable ℝ p.g := fun x => (p.dg x).differentiableAt
  induction n with
  | zero => simpa using And.intro ha.continuous hb.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv, p.deriv_f, p.deriv_g]
    exact ⟨⟨ha,by simp,ih.2⟩, hb,by simp,
      (contDiff_id.mul (ih.1.exp.div_const 2)).neg.mul ih.2⟩

theorem Profile.smooth_f : ContDiff ℝ ∞ p.f := contDiff_infty.mpr fun n => (p.smooth n).1

theorem Profile.positive (x : ℝ) : 0 < p.g x :=
  lt_of_lt_of_le (mul_pos amp_pos (exp_pos _)) (p.estimate x).1

theorem Profile.mono : Monotone p.f :=
  monotone_of_deriv_nonneg (fun x => (p.df x).differentiableAt) fun x => by
    rw [p.deriv_f]
    exact (p.positive x).le

def Profile.leftEnd := ⨅ x, p.f x

theorem Profile.lower : BddBelow (range p.f) :=
  ⟨-1, by rintro _ ⟨x,rfl⟩; exact (abs_le.mp (p.bound x)).1⟩

theorem Profile.limit : Tendsto p.f atBot (𝓝 p.leftEnd) :=
  tendsto_atBot_ciInf p.mono p.lower

theorem Profile.le (x : ℝ) : p.leftEnd ≤ p.f x := ciInf_le p.lower x

theorem Profile.absLeft : |p.leftEnd| ≤ 1 :=
  le_of_tendsto p.limit.abs (Eventually.of_forall p.bound)

end

/-! ## The left tail and a global curvature estimate -/

section

variable (p : Profile)

theorem Profile.decay (x : ℝ) (hx : x ≤ -16) : p.g x ≤ amp * exp x := by
  apply (p.estimate x).2.trans
  apply mul_le_mul_of_nonneg_left _ amp_pos.le
  rw [exp_le_exp]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by linarith) (show x+16 ≤ 0 by linarith)]

theorem Profile.tail (x : ℝ) (hx : x ≤ -16) :
    |p.f x - p.leftEnd| ≤ amp * exp x := by
  let F (s : ℝ) := p.f s - amp * exp s
  have hd (s : ℝ) : HasDerivAt F (p.g s - amp * exp s) s :=
    (p.df s).sub ((Real.hasDerivAt_exp s).const_mul _)
  have h : AntitoneOn F (Iic (-16)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    exact sub_nonpos.mpr (p.decay s (show s ∈ Iic (-16) from interior_subset hs))
  have ht : Tendsto F atBot (𝓝 p.leftEnd) := by
    simpa [F] using p.limit.sub (tendsto_const_nhds (x := amp) |>.mul Real.tendsto_exp_atBot)
  have hf : F x ≤ p.leftEnd := ge_of_tendsto ht (by
    filter_upwards [eventually_le_atBot x] with s hs
    exact h (hs.trans hx) hx hs)
  unfold F at hf
  rw [abs_of_nonneg (sub_nonneg.mpr (p.le x))]
  linarith

theorem Profile.weighted (x : ℝ) : |x| * p.g x ≤ 16 * amp := by
  apply (mul_le_mul_of_nonneg_left (p.estimate x).2 (abs_nonneg x)).trans
  rw [show -(1/16) * x^2 = -(x^2 / 16) by ring, exp_neg, ← div_eq_mul_inv, ← mul_div_assoc]
  rw [div_le_iff₀ (exp_pos _)]
  have h : |x| ≤ 16 * exp (x^2 / 16) := by
    nlinarith [Real.add_one_le_exp (x^2 / 16),sq_nonneg (|x|-1), sq_abs x]
  nlinarith [mul_le_mul_of_nonneg_right h amp_pos.le]

end

/-! ## Translation and rescaling near the parameter seam -/

abbrev Pt := ℝ × ℝ

def place (l : ℝ) := √(-log l)

def W (q : Pt) := q.1⁻¹
def S (q : Pt) := (place q.1)⁻¹
def Z (q : Pt) := (q.2 - place q.1) * W q

def posSide := {q : Pt | 0 < q.1}
def strip := {q : Pt | q.1 < 1}

theorem place_pos {l : ℝ} (hl : 0 < l) (h1 : l < 1) : 0 < place l :=
  Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hl h1))

theorem place_limit : Tendsto place (𝓝[>] 0) atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

theorem first_pos {a : Pt} (ha : a.1 = 0) :
    Tendsto Prod.fst (𝓝[posSide] a) (𝓝[>] (0:ℝ)) := by
  rw [← ha]
  have h := (continuousAt_fst (p := a)).continuousWithinAt (s := posSide)
  exact tendsto_nhdsWithin_iff.mpr ⟨h,by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [mem_Ioi,ha]
    exact hq⟩

theorem scale_control {a : Pt} (ha : a.1 = 0) :
    ∀ᶠ q in 𝓝[posSide] a, |S q| ≤ 1 ∧ |W q| ≤ -Z q := by
  have ht := place_limit.comp (first_pos ha)
  have h : Tendsto Prod.snd (𝓝[posSide] a) (𝓝 a.2) := continuousAt_snd.continuousWithinAt
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (a.2+2)), h.eventually (gt_mem_nhds
      (show a.2 < a.2+1 by linarith)),self_mem_nhdsWithin] with q hq hq' hy hp
  change 1 ≤ place q.1 at hq
  change a.2 + 2 ≤ place q.1 at hq'
  have hw : 0 < W q := inv_pos.mpr hp
  constructor
  · unfold S
    rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < place q.1))]
    exact inv_le_one_of_one_le₀ hq
  · unfold Z
    rw [abs_of_pos hw,← neg_mul]
    apply le_mul_of_one_le_left hw.le
    change q.2 < a.2 + 1 at hy
    linarith

theorem Z_limit {a : Pt} (ha : a.1 = 0) : Tendsto Z (𝓝[posSide] a) atBot := by
  have ht : Tendsto W (𝓝[posSide] a) atTop :=
    tendsto_inv_nhdsGT_zero.comp (first_pos ha)
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (-b)), scale_control ha] with q h k
  linarith [k.2,le_abs_self (W q)]

/-! ## Vanishing faster than every power -/

section

def Rapid (f : Pt → ℝ) : Prop :=
  ∀ a : Pt, a.1 = 0 → ∀ n : ℕ,
    Tendsto (fun q => |Z q|^n * |f q|) (𝓝[posSide] a) (𝓝 0)

variable {f g : Pt → ℝ}

theorem Rapid.bound {g' : ℝ → ℝ} (h : ∀ x : ℝ, x ≤ -16 → |g' x| ≤ amp * exp x) :
    Rapid (fun q => g' (Z q)) := by
  intro a ha n
  have ht := Z_limit ha
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_neg_atBot_atTop.comp ht)
  have h0 : Tendsto (fun q => (-Z q)^n * exp (- -Z q) * amp)
      (𝓝[posSide] a) (𝓝 0) := by simpa using he.mul_const amp
  apply tendsto_const_nhds.squeeze' h0 (Eventually.of_forall fun _ => by positivity)
  filter_upwards [ht.eventually (eventually_le_atBot (-16))] with q hq
  rw [abs_of_nonpos (show Z q ≤ 0 by linarith),neg_neg,mul_assoc,mul_comm _ amp]
  exact mul_le_mul_of_nonneg_left (h _ hq) (pow_nonneg (by linarith) _)

theorem Rapid.add (h : Rapid f) (k : Rapid g) : Rapid (fun q => f q + g q) := by
  intro a ha n
  have ht := (h a ha n).add (k a ha n)
  rw [add_zero] at ht
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => by positivity)
  apply Eventually.of_forall
  intro q
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem Rapid.byConst (h : Rapid f) (c : ℝ) : Rapid (fun q => c * f q) := by
  intro a ha n
  simpa only [abs_mul,mul_left_comm _ |c|,mul_zero] using (h a ha n).const_mul |c|

theorem Rapid.byZ (h : Rapid f) : Rapid (fun q => Z q * f q) := by
  intro a ha n
  simpa only [abs_mul, pow_succ,mul_assoc] using h a ha (n+1)

theorem Rapid.byS (h : Rapid f) : Rapid (fun q => S q * f q) := by
  intro a ha n
  apply tendsto_const_nhds.squeeze' (h a ha n) (Eventually.of_forall fun _ => by positivity)
  filter_upwards [scale_control ha] with q hq
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hq.1) (by positivity)

theorem Rapid.byW (h : Rapid f) : Rapid (fun q => W q * f q) := by
  intro a ha n
  apply tendsto_const_nhds.squeeze' (h.byZ a ha n) (Eventually.of_forall fun _ => by positivity)
  filter_upwards [scale_control ha] with q hq
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hq.2.trans (neg_le_abs _))
    (abs_nonneg _)) (by positivity)

end

/-! ## Zero extension with a prescribed differential -/

def cut (f : Pt → ℝ) (q : Pt) := if 0 < q.1 then f q else 0

def lin (a b : ℝ) : Pt →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem lin_apply (a b : ℝ) (q : Pt) : lin a b q = a*q.1 + b*q.2 := rfl

theorem Rapid.zero {f : Pt → ℝ} (h : Rapid f) {a : Pt} (ha : a.1 = 0) :
    HasFDerivAt (cut f) (0 : Pt →L[ℝ] ℝ) a := by
  rw [hasFDerivAt_iff_tendsto]
  have h₀ : Tendsto (fun q => |W q * f q|) (𝓝[posSide] a) (𝓝 0) := by
    simpa only [pow_zero, one_mul] using h.byW a ha 0
  have h₁ : Tendsto (fun q => if 0 < q.1 then |W q * f q| else 0) (𝓝 a) (𝓝 0) :=
    h₀.if tendsto_const_nhds
  apply tendsto_const_nhds.squeeze' h₁ (Eventually.of_forall fun _ => by positivity)
  apply Eventually.of_forall
  intro q
  simp only [cut,ha,lt_self_iff_false,if_false,zero_apply,sub_zero]
  split_ifs with hl
  · rw [abs_mul,Real.norm_eq_abs,abs_of_pos (show 0 < W q from inv_pos.mpr hl)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply inv_anti₀ hl
    simpa only [Prod.fst_sub,ha,sub_zero,Real.norm_eq_abs,abs_of_pos hl] using norm_fst_le (q-a)
  · simp

theorem Rapid.glue {f : Pt → ℝ} (h : Rapid f) {a b : Pt → ℝ}
    (grad : ∀ q : Pt, q.1 < 1 → 0 < q.1 → HasFDerivAt f (lin (a q) (b q)) q)
    (q : Pt) (hq : q ∈ strip) :
    HasFDerivAt (cut f) (lin (cut a q) (cut b q)) q := by
  rcases lt_trichotomy q.1 0 with hl|hl|hl
  · simp only [cut,not_lt_of_ge hl.le,if_false,lin,zero_smul,add_zero]
    apply (hasFDerivAt_const (0:ℝ) q).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hl)] with p hp
    exact if_neg (not_lt_of_ge hp.le)
  · simpa only [cut,hl,lt_self_iff_false,if_false,lin,zero_smul,add_zero] using h.zero hl
  · simp only [cut,hl,if_true]
    apply (grad q hq hl).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hl)] with p hp
    exact if_pos hp

/-! ## Derivatives of the three rescaled variables -/

theorem dPlace {l : ℝ} (hl : 0 < l) (h1 : l < 1) :
    HasDerivAt place (-l⁻¹ / (2 * place l)) l :=
  (Real.hasDerivAt_log hl.ne').neg.sqrt (neg_pos.mpr (Real.log_neg hl h1)).ne'

theorem dW {q : Pt} (hl : 0 < q.1) :
    HasFDerivAt W (lin (-1 * W q * W q) 0) q := by
  apply ((hasDerivAt_inv hl.ne').comp_hasFDerivAt q hasFDerivAt_fst).congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  simp [lin, W]
  ring_nf
  simp

theorem dS {q : Pt} (hl : 0 < q.1) (h1 : q.1 < 1) :
    HasFDerivAt S (lin ((1/2) * W q * S q * S q * S q) 0) q := by
  apply (((dPlace hl h1).inv (place_pos hl h1).ne').comp_hasFDerivAt q
    hasFDerivAt_fst).congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  simp [lin,S,W,div_eq_mul_inv]
  ring_nf
  simp

def Zl (q : Pt) := ((1/2) * S q * W q + -1 * Z q) * W q

theorem dZ {q : Pt} (hl : 0 < q.1) (h1 : q.1 < 1) :
    HasFDerivAt Z (lin (Zl q) (W q)) q := by
  have base := (dPlace hl h1).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  apply ((hasFDerivAt_snd.sub base).mul (dW hl)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  simp [lin,Zl,Z,W,S,div_eq_mul_inv]
  ring

/-! ## A polynomial algebra stable under both differentiations -/

inductive Poly : (Pt → ℝ) → Prop where
  | number (c : ℝ) : Poly (fun _ => c)
  | w : Poly W
  | s : Poly S
  | z : Poly Z
  | add {f g} : Poly f → Poly g → Poly (fun q => f q + g q)
  | mul {f g} : Poly f → Poly g → Poly (fun q => f q * g q)

theorem polyZl : Poly Zl :=
  ((((Poly.number (1/2)).mul .s).mul .w).add ((Poly.number (-1)).mul .z)).mul .w

theorem Poly.rapid {f g : Pt → ℝ} (h : Poly f) (k : Rapid g) :
    Rapid (fun q => f q * g q) := by
  induction h generalizing g with
  | number c => exact k.byConst c
  | w => exact k.byW
  | s => exact k.byS
  | z => exact k.byZ
  | add _ _ ha hb => simpa only [add_mul] using (ha k).add (hb k)
  | mul _ _ ha hb => simpa only [mul_assoc] using ha (hb k)

theorem Poly.grad {f : Pt → ℝ} (h : Poly f) :
    ∃ a b : Pt → ℝ, Poly a ∧ Poly b ∧ ∀ q : Pt, q.1 < 1 → 0 < q.1 →
      HasFDerivAt f (lin (a q) (b q)) q := by
  induction h with
  | number c =>
    refine ⟨_,_,.number 0,.number 0,fun q _ _ => ?_⟩
    simpa [lin] using hasFDerivAt_const (𝕜 := ℝ) c q
  | w => exact ⟨_,_,((Poly.number (-1)).mul .w).mul .w,.number 0,fun _ _ hl => dW hl⟩
  | s => exact ⟨_,_,((((Poly.number (1/2)).mul .w).mul .s).mul .s).mul .s,
      .number 0,fun _ h1 hl => dS hl h1⟩
  | z => exact ⟨_,_,polyZl,.w,fun _ h1 hl => dZ hl h1⟩
  | add _ _ ih ik =>
    obtain ⟨a,b,ha,hb,hd⟩ := ih
    obtain ⟨c,d,hc,hd',he⟩ := ik
    refine ⟨_,_,ha.add hc,hb.add hd',fun q h1 hl => ?_⟩
    apply ((hd q h1 hl).add (he q h1 hl)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp [lin]
    ring
  | mul hf hg ih ik =>
    obtain ⟨a,b,ha,hb,hd⟩ := ih
    obtain ⟨c,d,hc,hd',he⟩ := ik
    refine ⟨_,_,(hf.mul hc).add (hg.mul ha),(hf.mul hd').add (hg.mul hb),fun q h1 hl => ?_⟩
    apply ((hd q h1 hl).mul (he q h1 hl)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp [lin]
    ring

/-! ## A family of functions containing every derivative term -/

section

def initial (p : Profile) (q : Pt) :=
  cut (fun q => p.f (Z q) - p.leftEnd) q + p.leftEnd

def jet (p : Profile) (A : Pt → ℝ) := cut fun q => A q * p.g (Z q)

variable (p : Profile)

theorem initial_pos {q : Pt} (h : 0 < q.1) : initial p q = p.f (Z q) := by
  simp [initial,cut,h]

theorem initial_nonpos {q : Pt} (h : q.1 ≤ 0) : initial p q = p.leftEnd := by
  simp [initial,cut,not_lt.mpr h]

theorem dInitial (q : Pt) (hq : q ∈ strip) :
    HasFDerivAt (initial p) (lin (jet p Zl q) (jet p W q)) q := by
  have h : Rapid (fun x => p.f (Z x) - p.leftEnd) :=
    Rapid.bound (g' := fun y => p.f y - p.leftEnd) p.tail
  apply HasFDerivAt.add_const p.leftEnd
  apply h.glue (a := fun z => Zl z * p.g (Z z)) (b := fun z => W z * p.g (Z z)) _ q hq
  intro z h1 hl
  apply (((p.df _).comp_hasFDerivAt z (dZ hl h1)).sub_const _).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [lin]
  ring

def lowerJet (p : Profile) (A B C : Pt → ℝ) (q : Pt) :=
  jet p B q - exp (initial p q) * jet p (fun z => 1/2 * A z * Z z * C z) q

theorem dJet {A B C : Pt → ℝ} (hA : Poly A)
    (hder : ∀ z : Pt, z.1 < 1 → 0 < z.1 → HasFDerivAt A (lin (B z) (C z)) z)
    (q : Pt) (hq : q ∈ strip) :
    HasFDerivAt (jet p A) (lin (lowerJet p A B Zl q) (lowerJet p A C W q)) q := by
  have hg : Rapid (fun z => p.g (Z z)) := Rapid.bound fun x hx => by
    rw [abs_of_pos (p.positive _)]
    exact p.decay x hx
  have eq (b c : Pt → ℝ) : cut (lowerJet p A b c) q = lowerJet p A b c q := by
    by_cases h : 0 < q.1
    · exact if_pos h
    · simp [cut,lowerJet,jet,h]
  rw [← eq B Zl,← eq C W]
  apply (hA.rapid hg).glue _ q hq
  intro z h1 hl
  apply ((hder z h1 hl).mul ((p.dg _).comp_hasFDerivAt z (dZ hl h1))).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [lin,lowerJet,initial_pos p hl,jet,cut,hl]
  ring

end

/-! ## Joint smoothness across the seam -/

theorem smooth_step {f A B : Pt → ℝ} {n : ℕ}
    (d : ∀ q ∈ strip, HasFDerivAt f (lin (A q) (B q)) q)
    (ha : ContDiffOn ℝ n A strip) (hb : ContDiffOn ℝ n B strip) :
    ContDiffOn ℝ (n+1 : ℕ) f strip := by
  have ho : IsOpen strip := isOpen_lt continuous_fst continuous_const
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun q hq => (d q hq).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply ((ha.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hb.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr
  exact fun q hq => (d q hq).fderiv

theorem smoothStart (p : Profile) : ContDiffOn ℝ ∞ (initial p) strip := by
  have H (n : ℕ) : ContDiffOn ℝ n (initial p) strip ∧
      ∀ A, Poly A → ContDiffOn ℝ n (jet p A) strip := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,contDiffOn_zero]
      refine ⟨fun q hq => (dInitial p q hq).continuousAt.continuousWithinAt, ?_⟩
      intro A hA q hq
      obtain ⟨B,C,_,_,hd⟩ := hA.grad
      exact (dJet p hA hd q hq).continuousAt.continuousWithinAt
    | succ n ih =>
      have low (A B C : Pt → ℝ) (hA : Poly A) (hB : Poly B) (hC : Poly C) :
          ContDiffOn ℝ n (lowerJet p A B C) strip := by
        exact (ih.2 B hB).sub (ih.1.exp.mul
          (ih.2 _ ((((Poly.number (1/2)).mul hA).mul .z).mul hC)))
      refine ⟨smooth_step (dInitial p) (ih.2 _ polyZl) (ih.2 _ .w), ?_⟩
      intro A hA
      obtain ⟨B,C,hB,hC,hd⟩ := hA.grad
      exact smooth_step (dJet p hA hd) (low A B Zl hA hB polyZl) (low A C W hA hC .w)
  exact contDiffOn_infty.mpr fun n => (H n).1

/-! ## Initial metric and bounded smooth solutions -/

section

def arg (l t x : ℝ) := (x - place l) / √(l^2 + t)
def move (p : Profile) (l t x : ℝ) := p.f (arg l t x)
def dataF (p : Profile) (l x : ℝ) := initial p (l,x)
def changeF (p : Profile) (l t x : ℝ) :=
  if 0 < l then move p l t x - move p l 0 x else 0

variable (p : Profile) {l t : ℝ}

theorem match_pos (hl : 0 < l) : dataF p l = move p l 0 := by
  ext x
  unfold dataF
  rw [initial_pos p (q := (l,x)) hl]
  simp [move,arg,Z,W,Real.sqrt_sq hl.le,div_eq_mul_inv]

theorem match_neg (hl : l ≤ 0) : dataF p l = fun _ => p.leftEnd := by
  ext x
  exact initial_nonpos p (q := (l,x)) hl

theorem change_pos (hl : 0 < l) (t : ℝ) :
    changeF p l t = fun x => move p l t x - move p l 0 x := by
  ext
  simp only [changeF,hl,if_true]

theorem change_neg (hl : l ≤ 0) : changeF p l = fun _ _ => 0 := by
  ext
  simp [changeF,not_lt.mpr hl]

theorem change_zero (l x : ℝ) : changeF p l 0 x = 0 := by
  simp [changeF]

theorem data_bound (l x : ℝ) : |dataF p l x| ≤ 1 := by
  rcases le_or_gt l 0 with hl|hl
  · rw [match_neg p hl]
    exact p.absLeft
  · rw [match_pos p hl]
    exact p.bound _

theorem change_bound (l t x : ℝ) : |changeF p l t x| ≤ 2 := by
  rcases le_or_gt l 0 with hl|hl
  · rw [change_neg p hl]
    norm_num
  · rw [change_pos p hl]
    apply (abs_sub _ _).trans
    exact (add_le_add (p.bound _) (p.bound _)).trans (by norm_num)

theorem change_smooth (l : ℝ) :
    ContDiffOn ℝ ∞ (fun q : Pt => changeF p l q.1 q.2) {q | 0 ≤ q.1} := by
  rcases le_or_gt l 0 with hl|hl
  · rw [change_neg p hl]
    exact contDiffOn_const
  · intro q hq
    change 0 ≤ q.1 at hq
    have h₁ : 0 < l^2 + q.1 := by positivity
    have h₂ : 0 < l^2 + 0 := by positivity
    have aux (t : Pt → ℝ) (ht : ContDiffAt ℝ ∞ t q) (h : 0 < l^2 + t q) :
        ContDiffAt ℝ ∞ (fun z : Pt => move p l (t z) z.2) q := by
      apply p.smooth_f.contDiffAt.comp q (f := fun z => arg l (t z) z.2)
      exact (contDiffAt_snd.sub contDiffAt_const).div
        ((contDiffAt_const.add ht).sqrt h.ne') (sqrt_pos.mpr h).ne'
    simp only [change_pos p hl]
    exact ((aux Prod.fst contDiffAt_fst h₁).sub
      (aux (fun _ => 0) contDiffAt_const h₂)).contDiffWithinAt

end

/-! ## The similarity equation and bounded curvature -/

section

variable (p : Profile) {l t : ℝ}

theorem dxArg (l t x : ℝ) : HasDerivAt (arg l t) (1 / √(l^2 + t)) x :=
  ((hasDerivAt_id' x).sub_const _).div_const _

theorem dxMove (l t x : ℝ) : HasDerivAt (move p l t)
    (p.g (arg l t x) * (1 / √(l^2 + t))) x :=
  (p.df _).comp x (dxArg l t x)

theorem ddxMove (l t x : ℝ) : HasDerivAt (deriv (move p l t))
    (-(arg l t x * (exp (move p l t x) / 2)) * p.g (arg l t x) *
      (1 / √(l^2 + t)) * (1 / √(l^2 + t))) x := by
  rw [show deriv (move p l t) =
      fun y => p.g (arg l t y) * (1 / √(l^2 + t)) from funext fun y => (dxMove p l t y).deriv]
  exact (((p.dg _).comp x (dxArg l t x)).mul_const _)

theorem move_eq (hl : 0 < l) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => move p l s x)
      (exp (-move p l t x) * deriv (deriv (move p l t)) x) t := by
  have h : 0 < l^2 + t := by positivity
  have hw : 0 < √(l^2 + t) := sqrt_pos.mpr h
  have he := (((hasDerivAt_id' t).const_add (l^2)).sqrt h.ne').inv hw.ne'
  have ha : HasDerivAt (fun s => arg l s x)
      ((x - place l) * (-(1 / (2 * √(l^2 + t))) / √(l^2 + t)^2)) t := by
    simpa only [arg,div_eq_mul_inv,Pi.inv_apply] using he.const_mul (x - place l)
  apply ((p.df _).comp t ha).congr_deriv
  rw [(ddxMove p l t x).deriv,exp_neg]
  have hn := (exp_pos (move p l t x)).ne'
  generalize exp (move p l t x) = E at *
  unfold arg
  field_simp

theorem curvature_pos (hl : 0 < l) (x : ℝ) :
    |scalar (dataF p l) x| ≤ 8 * amp * (1/l)^2 := by
  rw [match_pos p hl,scalar,lap,(ddxMove p l 0 x).deriv,add_zero,Real.sqrt_sq hl.le,
      abs_neg, exp_neg]
  have he := (exp_pos (move p l 0 x)).ne'
  generalize exp (move p l 0 x) = E at *
  rw [show E⁻¹ * (-(arg l 0 x * (E / 2)) * p.g (arg l 0 x) * (1/l) * (1/l)) =
      -(arg l 0 x * p.g (arg l 0 x)) / 2 * (1/l)^2 by field_simp,
    abs_mul,abs_div,abs_neg,abs_mul,abs_of_pos (p.positive _),
    abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (sq_nonneg (1/l))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [p.weighted (arg l 0 x)]

end

/-! ## Verification in the original dependent variable -/

section

variable (p : Profile) {l t : ℝ}

theorem curvature_bounded (l : ℝ) :
    ∃ C, ∀ x, |scalar (dataF p l) x| ≤ C := by
  rcases le_or_gt l 0 with h|h
  · exact ⟨0,fun x => by simp [match_neg p h,scalar,lap]⟩
  · exact ⟨_,curvature_pos p h⟩

theorem diff2 (hl : 0 < l) (t x : ℝ) :
    deriv (deriv (changeF p l t)) x =
      deriv (deriv (move p l t)) x - deriv (deriv (move p l 0)) x := by
  have he : deriv (changeF p l t) = fun s => deriv (move p l t) s - deriv (move p l 0) s := by
    rw [change_pos p hl]
    ext s
    exact deriv_sub (dxMove p l t s).differentiableAt (dxMove p l 0 s).differentiableAt
  rw [he]
  exact deriv_sub (ddxMove p l t x).differentiableAt (ddxMove p l 0 x).differentiableAt

theorem equation (l : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => changeF p l s x)
      (exp (-changeF p l t x) * lap (dataF p l) (changeF p l t) x -
       exp (-changeF p l t x) * scalar (dataF p l) x) t := by
  rcases le_or_gt l 0 with hl|hl
  · simp only [change_neg p hl, match_neg p hl,scalar,lap]
    simpa using hasDerivAt_const t (0:ℝ)
  · have h := (move_eq p hl ht x).sub_const (move p l 0 x)
    have he : (fun s => changeF p l s x) = (fun s => move p l s x - move p l 0 x) :=
      funext fun s => congrFun (change_pos p hl s) x
    rw [he]
    apply h.congr_deriv
    rw [scalar,lap,lap,diff2 p hl,match_pos p hl,change_pos p hl,
      ← mul_sub,sub_neg_eq_add,← mul_add,sub_add_cancel, ← mul_assoc,← exp_add]
    ring_nf

end

/-! ## A diverging difference quotient at positive time -/

section

variable (p : Profile) {l : ℝ}

theorem window (hl : 0 < l) (h1 : l < 1) :
    arg l 0 0 ≤ -place l ∧ -(place l)/2 ≤ arg l 4 0 := by
  have hr := place_pos hl h1
  unfold arg
  rw [zero_sub,add_zero,sqrt_sq hl.le,div_le_iff₀ hl,
    le_div_iff₀ (by positivity)]
  have h : 2 ≤ √(l^2 + 4) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  constructor <;> nlinarith

theorem slope_lower (hl : 0 < l) (h1 : l < 1) :
    amp * (place l / 2) ≤ l⁻¹ * changeF p l 4 0 := by
  have hr := place_pos hl h1
  have hab : -place l < -place l / 2 := by linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope p.f p.g hab p.smooth_f.continuous.continuousOn
    (fun x _ => p.df x)
  have hsq : (place l)^2 = -log l := Real.sq_sqrt (neg_pos.mpr (Real.log_neg hl h1)).le
  have hlow : amp * l ≤ p.g z := by
    apply le_trans _ (p.estimate z).1
    apply mul_le_mul_of_nonneg_left _ amp_pos.le
    apply (Real.log_le_iff_le_exp hl).mp
    nlinarith [hz.1,hz.2]
  rw [he, le_div_iff₀ (sub_pos.mpr hab)] at hlow
  rw [change_pos p hl,inv_mul_eq_div,le_div_iff₀ hl]
  unfold move
  obtain ⟨ha,hb⟩ := window hl h1
  linarith [p.mono ha,p.mono hb]

theorem slope_infinite :
    Tendsto (fun l => l⁻¹ * changeF p l 4 0) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    place_limit.eventually (eventually_ge_atTop (2*b / amp))] with l hl h1 h
  have h' := (div_le_iff₀ amp_pos).mp h
  exact le_trans (by linarith : b ≤ amp * (place l/2)) (slope_lower p hl h1)

theorem failure : ¬ DifferentiableAt ℝ (fun l => changeF p l 4 0) 0 := by
  intro hd
  have ht := hd.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add, change_neg p le_rfl, sub_zero, smul_eq_mul] at ht
  exact not_tendsto_atTop_of_tendsto_nhds ht (slope_infinite p)

end

end

end OMA.S_mo_287403

open OMA.S_mo_287403

theorem OMA.solution : type_of% @OMA.S_mo_287403.main := by
  obtain ⟨p⟩ := profile_exists
  refine ⟨dataF p, changeF p, smoothStart p, fun l _ => ?_, failure p⟩
  exact ⟨data_bound p l, curvature_bounded p l, change_smooth p l, change_zero p l,
    fun t ht x => ⟨change_bound p l t x,equation p l ht x⟩⟩
