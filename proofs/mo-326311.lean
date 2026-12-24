import OMAStatements.S_mo_326311

-- Credit: @mjkang-estrella

open Real Filter Topology Set Metric OMA.S_mo_326311
open scoped NNReal ContDiff

noncomputable section
namespace PlaneFlow

/- A bounded globally Lipschitz extension of the scalar equation.
The actual solution stays in x ≥ 1. -/

def rhs (t x : ℝ) := 2 * expNegInvGlue (2*t / max 1 x)

lemma rhs_neg (t : ℝ) (ht : t ≤ 0) (x : ℝ) : rhs t x = 0 := by
  have hx : 0 < max 1 x := by positivity
  rw [rhs, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*t ≤ 0) hx.le), mul_zero]

lemma rhs_pos (t : ℝ) (ht : 0 < t) (x : ℝ) : rhs t x = 2 * exp (-(max 1 x / (2*t))) := by
  simp only [rhs, expNegInvGlue, if_neg (not_le.mpr
    (show 0 < 2*t / max 1 x by positivity)), inv_div]

lemma rhs_range (t x : ℝ) : 0 ≤ rhs t x ∧ rhs t x ≤ 2 := by
  constructor
  · exact mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)
  rcases le_or_gt t 0 with ht|ht
  · rw [rhs_neg t ht]; norm_num
  rw [rhs_pos t ht]
  have hx : 0 ≤ max 1 x / (2*t) := by positivity
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

lemma rhs_time (x : ℝ) : Continuous (fun t => rhs t x) :=
  continuous_const.mul (expNegInvGlue.contDiff (n := 0) |>.continuous.comp
    ((continuous_const.mul continuous_id).div_const _))

lemma rhs_lip (t : ℝ) : LipschitzWith 2 (rhs t) := by
  rcases le_or_gt t 0 with ht|ht
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [rhs_neg _ ht, rhs_neg _ ht, dist_self]
    positivity
  let g := fun x : ℝ => 2 * exp (-(x / (2*t)))
  have hg (x : ℝ) : HasDerivAt g (-(exp (-(x/(2*t))) / t)) x := by
    convert! ((((hasDerivAt_id' x).div_const (2*t)).neg).exp.const_mul 2) using 1
    simp only [Pi.neg_apply]
    field_simp
  have h : LipschitzOnWith 2 g (Ici 1) := by
    apply (convex_Ici (1:ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => (hg x).differentiableAt)
    intro x hx
    rw [(hg x).deriv]
    change ‖_‖ ≤ ((2:ℝ≥0):ℝ)
    push_cast
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    rw [div_le_iff₀ ht, Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    have he := Real.add_one_le_exp (x/(2*t))
    have hp : x / (2*t) ≤ exp (x/(2*t)) := by linarith
    rw [mul_comm]
    exact (show 1 ≤ x from hx).trans ((div_le_iff₀ (by positivity : 0 < 2*t)).mp hp)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [rhs_pos t ht, rhs_pos t ht]
  have he := h.dist_le_mul (max 1 x) (show (1:ℝ) ≤ max 1 x from le_max_left _ _)
    (max 1 y) (show (1:ℝ) ≤ max 1 y from le_max_left _ _)
  exact he.trans (mul_le_mul_of_nonneg_left
    (by simpa using (LipschitzWith.id.const_max (1:ℝ)).dist_le_mul x y) (by positivity))

lemma solve_interval (a : ℝ) (ha : 0 < a) :
    ∃ f : ℝ → ℝ, f 0 = 1 ∧ ∀ t ∈ Ioo (-a) a, HasDerivAt f (rhs t (f t)) t := by
  let z : Icc (-a) a := ⟨0,by constructor <;> linarith⟩
  have h : IsPicardLindelof rhs z 1 ⟨2*a,by positivity⟩ 0 2 2 := by
    refine ⟨fun t _ => (rhs_lip t).lipschitzOnWith, fun x _ => (rhs_time x).continuousOn,?_,?_⟩
    · intro t _ x _
      rw [Real.norm_eq_abs,abs_of_nonneg (rhs_range t x).1]
      simpa using (rhs_range t x).2
    · simp [z]; exact le_rfl
  obtain ⟨f,hf,hdf⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,hf,fun t ht => (hdf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

lemma solve : ∃ f : ℝ → ℝ, f 0 = 1 ∧ ∀ t, HasDerivAt f (rhs t (f t)) t := by
  choose g hg hd using solve_interval
  let f := fun t : ℝ => g (|t|+1) (by positivity) t
  have he (a : ℝ) (ha : 0 < a) : EqOn f (g a ha) (Ioo (-a) a) := by
    intro t ht
    let b := |t| + 1
    have hb : 0 < b := by unfold b; positivity
    let c := min a b
    have hc : 0 < c := lt_min ha hb
    have hm : t ∈ Ioo (-c) c := by
      rw [mem_Ioo, ← abs_lt]
      exact lt_min (abs_lt.mpr ht) (by unfold b; linarith)
    have h1 : Ioo (-c) c ⊆ Ioo (-a) a :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have h2 : Ioo (-c) c ⊆ Ioo (-b) b :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun x _ => (rhs_lip x).lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-c) c by
        constructor <;> linarith)
      (fun x hx => ⟨hd b hb x (h2 hx), trivial⟩)
      (fun x hx => ⟨hd a ha x (h1 hx), trivial⟩)
      ((hg b hb).trans (hg a ha).symm) hm
  refine ⟨f,hg _ _, ?_⟩
  intro t
  have ha : 0 < |t|+1 := by positivity
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := abs_lt.mp (by linarith)
  exact (hd _ ha t ht).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem ht).mono fun _ hx => he _ ha hx)

lemma scalar : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧ (∀ z, 1 ≤ f z) ∧
    ∀ z, HasDerivAt f (2 * expNegInvGlue (2*z / f z)) z := by
  obtain ⟨f,hf,hd⟩ := solve
  have diff : Differentiable ℝ f := fun z => (hd z).differentiableAt
  have mono := monotone_of_deriv_nonneg diff fun z => by
    rw [(hd z).deriv]; exact (rhs_range _ _).1
  have lower : ∀ x, 1 ≤ f x := by
    intro x
    rw [← hf]
    rcases le_total 0 x with h|h
    · exact mono h
    have hd' (z : ℝ) (hz : z ∈ uIcc 0 x) : HasDerivAt f 0 z := by
      rw [uIcc_of_ge h] at hz
      simpa only [rhs_neg _ hz.2] using hd z
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' intervalIntegrable_const
    simp at he
    linarith
  have he (z) : HasDerivAt f (2 * expNegInvGlue (2*z / f z)) z := by
    simpa only [rhs,max_eq_right (lower z)] using hd z
  refine ⟨f,?_,hf,lower,he⟩
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr diff.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨diff,by simp, ?_⟩
    rw [show deriv f = fun z => 2 * expNegInvGlue (2*z / f z) from funext fun z => (he z).deriv]
    exact contDiff_const.mul (expNegInvGlue.contDiff.comp
      ((contDiff_const.mul contDiff_id).div ih (fun z => by linarith [lower z])))


/- Similarity reduction. The definitions make sense at time zero as
well, because expNegInvGlue vanishes to every order there. -/

structure Profile where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  initial : f 0 = 1
  lower : ∀ x, 1 ≤ f x
  ode : ∀ x, HasDerivAt f (2 * expNegInvGlue (2*x / f x)) x

namespace Profile

variable (p : Profile)

def F (t r : ℝ) := exp (2*r) * p.f (t / exp (2*r))
def e (t r : ℝ) := expNegInvGlue (2*t / p.F t r)
def A (t r : ℝ) := 2 * p.F t r - 4*t * p.e t r

lemma F_pos (t r : ℝ) : 0 < p.F t r := by
  have hp := p.lower (t / exp (2*r))
  exact mul_pos (exp_pos _) (by linarith)

lemma F_smooth : ContDiff ℝ ∞ (Function.uncurry p.F) := by
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ => exp (2*z.2) * p.f (z.1 / exp (2*z.2)))
  apply ContDiff.mul
  · fun_prop
  · exact p.smooth.comp (by fun_prop (disch := intro x; positivity) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 / exp (2*z.2)))

lemma A_smooth : ContDiff ℝ ∞ (Function.uncurry p.A) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ => 2*z.1 / p.F z.1 z.2) :=
    (contDiff_const.mul contDiff_fst).div p.F_smooth (fun z => (p.F_pos _ _).ne')
  exact (contDiff_const.mul p.F_smooth).sub ((contDiff_const.mul contDiff_fst).mul
    (expNegInvGlue.contDiff.comp h))

lemma A_zero (r : ℝ) : p.A 0 r = 2 * exp (2*r) := by simp [A,F,p.initial]

lemma e_rewrite (t r : ℝ) :
    p.e t r = expNegInvGlue (2*(t / exp (2*r)) / p.f (t / exp (2*r))) := by
  unfold e F
  congr 1
  ring

lemma F_time (t r : ℝ) : HasDerivAt (fun u => p.F u r) (2*p.e t r) t := by
  have h := p.ode (t / exp (2*r))
  rw [← p.e_rewrite] at h
  convert! ((h.comp t ((hasDerivAt_id' t).div_const (exp (2*r)))).const_mul (exp (2*r)))
    using 1
  field_simp

lemma F_space (t r : ℝ) : HasDerivAt (p.F t) (p.A t r) r := by
  have h := p.ode (t / exp (2*r))
  rw [← p.e_rewrite] at h
  have hr : HasDerivAt (fun x : ℝ => exp (2*x)) (2*exp (2*r)) r := by
    simpa [mul_comm] using ((hasDerivAt_id' r).const_mul 2).exp
  convert! hr.mul (h.comp r ((hasDerivAt_const r t).div hr (exp_pos _).ne')) using 1
  unfold A F
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp
  ring

lemma glue (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

lemma e_time (t r : ℝ) :
    HasDerivAt (fun u => p.e u r) (p.e t r * p.A t r / (4*t^2)) t := by
  have h := ((hasDerivAt_id' t).const_mul 2).div (p.F_time t r) (p.F_pos t r).ne'
  convert! (glue (2*t / p.F t r)).comp t h using 1
  unfold A e
  simp only [inv_div]
  by_cases ht : t = 0
  · simp [ht]
  have hf := p.F_pos t r
  field_simp
  ring

lemma e_space (t r : ℝ) :
    HasDerivAt (p.e t) (-(p.e t r * p.A t r / (2*t))) r := by
  have h := (hasDerivAt_const r (2*t)).div (p.F_space t r) (p.F_pos t r).ne'
  convert! (glue (2*t / p.F t r)).comp r h using 1
  unfold e
  simp only [inv_div]
  by_cases ht : t = 0
  · simp [ht]
  have hf := p.F_pos t r
  field_simp
  ring

lemma A_time (t r : ℝ) :
    HasDerivAt (fun u => p.A u r) (-(p.e t r / t) * p.A t r) t := by
  convert! ((p.F_time t r).const_mul 2).sub
    (((hasDerivAt_id' t).const_mul 4).mul (p.e_time t r)) using 1
  by_cases ht : t = 0
  · simp [ht,e]
  field_simp
  ring

lemma A_space (t r : ℝ) :
    HasDerivAt (p.A t) (2 * p.A t r * (1 + p.e t r)) r := by
  convert! ((p.F_space t r).const_mul 2).sub ((p.e_space t r).const_mul (4*t)) using 1
  by_cases ht : t = 0
  · simp [ht,e]
  field_simp
  ring

lemma continuous_rate (r : ℝ) : Continuous (fun t => p.e t r / t) := by
  have hF : Continuous (fun t => p.F t r) := continuous_iff_continuousAt.mpr
    (fun t => (p.F_time t r).continuousAt)
  have hu : Continuous (fun t => 2*t / p.F t r) :=
    (continuous_const.mul continuous_id).div hF (fun t => (p.F_pos _ _).ne')
  have hh : Continuous (fun x => x⁻¹ * expNegInvGlue x) := by
    simpa using expNegInvGlue.continuous_polynomial_eval_inv_mul Polynomial.X
  have he : (fun t => p.e t r / t) = fun t =>
      (2 / p.F t r) * ((2*t/p.F t r)⁻¹ * expNegInvGlue (2*t/p.F t r)) := by
    ext t
    unfold e
    have hf := p.F_pos t r
    by_cases ht : t = 0
    · simp [ht]
    field_simp
  rw [he]
  exact (continuous_const.div hF (fun t => (p.F_pos _ _).ne')).mul (hh.comp hu)

lemma A_pos (t r : ℝ) : 0 < p.A t r := by
  let B := fun x => p.e x r / x
  let I := fun x => ∫ y in (0:ℝ)..x, B y
  let G := fun x => p.A x r * exp (I x)
  have hb : Continuous B := p.continuous_rate r
  have hd (x) : HasDerivAt G 0 x := by
    have hi : HasDerivAt I (B x) x :=
      intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
        hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
    convert! (p.A_time x r).mul hi.exp using 1
    unfold B
    ring
  have he : G t = G 0 := is_const_of_deriv_eq_zero
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) _ _
  have h : 0 < p.A t r * exp (I t) := by
    change 0 < G t
    rw [he]
    unfold G
    rw [p.A_zero]
    positivity
  exact pos_of_mul_pos_left h (exp_pos _).le

/- In the global plane coordinates the Christoffel symbols are fixed
signs times q=1+e. Their quadratic terms cancel in the curvature. -/

def symbolSign : Bool → Bool → Bool → ℝ
  | false, false, false => 1
  | false, true, true => -1
  | true, false, true => 1
  | true, true, false => 1
  | _, _, _ => 0

lemma metric_eq (t : ℝ) (i j : Bool) :
    metric p.A t i j = if i = j then p.A t else fun _ => 0 := by
  funext r
  by_cases h : i = j <;> simp [metric,h]

lemma gamma_eq (t : ℝ) (k i j : Bool) (r : ℝ) :
    gamma p.A t k i j r = symbolSign k i j * (1+p.e t r) := by
  have hp := p.A_pos t r
  cases k <;> cases i <;> cases j <;>
    simp [gamma,partialD,p.metric_eq,symbolSign,(p.A_space t r).deriv] <;>
    field_simp; ring

lemma gamma_partial (t : ℝ) (c k i j : Bool) (r : ℝ) :
    partialD c (gamma p.A t k i j) r =
      if c then 0 else symbolSign k i j * -(p.e t r * p.A t r / (2*t)) := by
  have he := funext (p.gamma_eq t k i j)
  cases c
  · rw [he]
    exact (((p.e_space t r).const_add 1).const_mul (symbolSign k i j)).deriv
  · rfl

lemma initially_flat (r : ℝ) (k i a j : Bool) : curvature p.A 0 k i a j r = 0 := by
  cases k <;> cases i <;> cases a <;> cases j <;>
    norm_num [curvature,Fintype.sum_bool,p.gamma_partial,p.gamma_eq,symbolSign,e]

lemma ric_eq (t : ℝ) (i j : Bool) (r : ℝ) :
    ric p.A t i j r = if i = j then p.e t r * p.A t r / (2*t) else 0 := by
  cases i <;> cases j <;>
    simp [ric,curvature,p.gamma_partial,p.gamma_eq,symbolSign]; ring

lemma flow_eq (t r : ℝ) (i j : Bool) :
    HasDerivAt (fun u => metric p.A u i j r) (-2 * ric p.A t i j r) t := by
  rw [p.ric_eq]
  by_cases h : i = j
  · simp only [metric, h, if_true]
    convert! p.A_time t r using 1
    ring
  · simp only [metric, h, if_false, mul_zero]
    exact hasDerivAt_const _ _

lemma radial (t r : ℝ) :
    nablaRic p.A t false false false r = -(p.e t r * p.A t r ^ 2 / (4*t^2)) := by
  have he : ric p.A t false false = fun x => p.e t x * p.A t x / (2*t) := by
    funext x
    rw [p.ric_eq, if_pos rfl]
  have hd : deriv (ric p.A t false false) r =
      (-(p.e t r * p.A t r / (2*t)) * p.A t r +
        p.e t r * (2 * p.A t r * (1 + p.e t r))) / (2*t) := by
    rw [he]
    exact (((p.e_space t r).mul (p.A_space t r)).div_const _).deriv
  simp only [nablaRic, partialD, Bool.false_eq_true, if_false, hd, Fintype.sum_bool,
    p.gamma_eq,p.ric_eq,symbolSign,if_true, Bool.true_eq_false]
  ring

lemma lost (t : ℝ) (ht : 0 < t) (r : ℝ) : nablaRic p.A t false false false r < 0 := by
  rw [p.radial]
  have hp := p.A_pos t r
  have hf := p.F_pos t r
  have he : 0 < p.e t r := expNegInvGlue.pos_of_pos (by positivity)
  exact neg_neg_of_pos (by positivity)

lemma escape (R : ℝ) (_hR : 0 ≤ R) : (∫ x in (0:ℝ)..R, √(p.A 0 (-x))) ≤ √2 := by
  have he (x : ℝ) : √(p.A 0 (-x)) = √2 * exp (-x) := by
    rw [p.A_zero, Real.sqrt_mul (by norm_num), two_mul, Real.exp_add, Real.sqrt_mul_self
      (exp_pos _).le]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  have hd (x : ℝ) (_ : x ∈ uIcc 0 R) :
      HasDerivAt (fun t => -exp (-t)) (exp (-x)) x := by
    simpa using! ((hasDerivAt_neg x).exp).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun x : ℝ => exp (-x)) from Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp only [neg_zero, Real.exp_zero]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-R)])

end Profile
end PlaneFlow
open PlaneFlow

theorem OMA.solution : type_of% @OMA.S_mo_326311.main := by
  obtain ⟨f,hf,h0,hl,hd⟩ := scalar
  let p : Profile := ⟨f,hf,h0,hl,hd⟩
  exact ⟨p.A,p.A_smooth,p.A_pos,p.flow_eq,p.A_zero,p.escape,p.initially_flat,p.lost⟩
