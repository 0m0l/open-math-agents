import OMAStatements.S_mo_326311

-- Credit: @mjkang-estrella

open Real Filter Topology Set Metric OMA.S_mo_326311
open scoped NNReal ContDiff

noncomputable section
namespace PlaneFlow

/- A bounded globally Lipschitz extension of the scalar equation.
The actual solution stays in x ≥ 1. -/

def rhs (t x : ℝ) := 2 * expNegInvGlue (2*t / max x 1)

lemma rhs_neg (t : ℝ) (ht : t ≤ 0) (x : ℝ) : rhs t x = 0 :=
  mul_eq_zero_of_right _ (expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

lemma rhs_pos (t : ℝ) (ht : 0 < t) (x : ℝ) : rhs t x = 2 * exp (-(max x 1 / (2*t))) := by
  simp only [rhs, expNegInvGlue, if_neg (not_le.mpr
    (show 0 < 2*t / max x 1 by positivity)), inv_div]

lemma rhs_le (t x : ℝ) : ‖rhs t x‖ ≤ 2 := by
  rcases le_or_gt t 0 with ht|ht
  · simp [rhs_neg t ht]
  rw [rhs_pos t ht, Real.norm_of_nonneg (by positivity)]
  linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity : 0 ≤ max x 1 / (2*t)))]

lemma rhs_time (x : ℝ) : Continuous (fun t => rhs t x) :=
  continuous_const.mul (expNegInvGlue.contDiff (n := 0) |>.continuous.comp
    ((continuous_const.mul continuous_id).div_const _))

lemma rhs_lip (t : ℝ) : LipschitzWith 2 (rhs t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  push_cast
  rcases le_or_gt t 0 with ht|ht
  · rw [rhs_neg _ ht, rhs_neg _ ht, dist_self]; positivity
  have hg (z : ℝ) : HasDerivAt (fun y => 2 * exp (-(y/(2*t)))) (-(exp (-(z/(2*t))) / t)) z := by
    convert! (((hasDerivAt_id' z).div_const (2*t)).fun_neg.exp.const_mul 2) using 1
    field_simp
  rw [rhs_pos t ht, rhs_pos t ht]
  refine ((convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hg z).hasDerivWithinAt) (fun z (hz : 1 ≤ z) => ?_) (le_max_right y 1)
    (le_max_right x 1)).trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 1) zero_le_two)
  rw [norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ ht, Real.exp_neg,
    inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [Real.add_one_le_exp (z/(2*t)), div_mul_cancel₀ z (by positivity : 2*t ≠ 0)]

lemma solve : ∃ f : ℝ → ℝ, f 0 = 1 ∧ ∀ t, HasDerivAt f (rhs t (f t)) t := by
  have (a : ℝ) (ha : 0 < a) :
      ∃ f : ℝ → ℝ, f 0 = 1 ∧ ∀ t ∈ Ioo (-a) a, HasDerivAt f (rhs t (f t)) t := by
    let z : Icc (-a) a := ⟨0,by constructor <;> linarith⟩
    have h : IsPicardLindelof rhs z 1 ⟨2*a,by positivity⟩ 0 2 2 :=
      ⟨fun t _ => (rhs_lip t).lipschitzOnWith, fun x _ => (rhs_time x).continuousOn,
        fun t _ x _ => by exact_mod_cast rhs_le t x, by simp [z]; exact le_rfl⟩
    obtain ⟨f,hf,hdf⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f,hf,fun t ht => (hdf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose g hg hd using this
  have he (a b) (ha : 0 < a) (hb : 0 < b) : EqOn (g a ha) (g b hb) (Ioo (-min a b) (min a b)) :=
    ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (fun x _ => (rhs_lip x).lipschitzOnWith)
      (by simp [ha, hb])
      (fun x hx => ⟨hd a ha x (abs_lt.1 ((abs_lt.2 hx).trans_le (min_le_left _ _))), trivial⟩)
      (fun x hx => ⟨hd b hb x (abs_lt.1 ((abs_lt.2 hx).trans_le (min_le_right _ _))), trivial⟩)
      ((hg a ha).trans (hg b hb).symm)
  refine ⟨fun t => g (|t|+1) (by positivity) t, hg _ _, fun t => ?_⟩
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := abs_lt.1 (by linarith)
  exact (hd _ _ t ht).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem ht).mono fun x hx =>
    he _ _ _ _ (abs_lt.1 (lt_min (by linarith) (abs_lt.2 hx))))

lemma scalar : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧ (∀ z, 1 ≤ f z) ∧
    ∀ z, HasDerivAt f (2 * expNegInvGlue (2*z / f z)) z := by
  obtain ⟨f,hf,hd⟩ := solve
  have diff : Differentiable ℝ f := fun z => (hd z).differentiableAt
  have lower (x) : 1 ≤ f x := by
    rcases le_or_gt 0 x with h|h
    · exact hf ▸ monotone_of_deriv_nonneg diff (fun z => (hd z).deriv ▸
        mul_nonneg zero_le_two (expNegInvGlue.nonneg _)) h
    obtain ⟨c,hc,hs⟩ := exists_hasDerivAt_eq_slope f _ h diff.continuous.continuousOn
      fun z _ => hd z
    rw [rhs_neg _ hc.2.le, eq_div_iff (sub_pos.2 h).ne'] at hs
    linarith
  have he (z) : HasDerivAt f (2 * expNegInvGlue (2*z / f z)) z := by
    simpa only [rhs,max_eq_left (lower z)] using hd z
  refine ⟨f, contDiff_infty.2 fun n => ?_, hf, lower, he⟩
  induction n with
  | zero => exact contDiff_zero.2 diff.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv f = _ from funext fun z => (he z).deriv]
    exact ⟨diff, by simp, contDiff_const.mul (expNegInvGlue.contDiff.comp
      ((contDiff_const.mul contDiff_id).div ih (fun z => by linarith [lower z])))⟩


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

lemma F_pos (t r : ℝ) : 0 < p.F t r :=
  mul_pos (exp_pos _) (by linarith [p.lower (t / exp (2*r))])

lemma F_smooth : ContDiff ℝ ∞ (Function.uncurry p.F) := by
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ => exp (2*z.2) * p.f (z.1 / exp (2*z.2)))
  apply ContDiff.mul
  · fun_prop
  · exact p.smooth.comp (by fun_prop (disch := intro x; positivity))

lemma A_smooth : ContDiff ℝ ∞ (Function.uncurry p.A) :=
  (contDiff_const.mul p.F_smooth).sub ((contDiff_const.mul contDiff_fst).mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.mul contDiff_fst).div p.F_smooth
      (fun _ => (p.F_pos _ _).ne'))))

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
  have hr := ((hasDerivAt_id' r).const_mul 2).exp
  convert! hr.mul (h.comp r ((hasDerivAt_const r t).div hr (exp_pos _).ne')) using 1
  unfold A F
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp
  ring

lemma glue (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

lemma e_space (t r : ℝ) :
    HasDerivAt (p.e t) (-(p.e t r * p.A t r / (2*t))) r := by
  convert! (glue (2*t / p.F t r)).comp r ((hasDerivAt_const r (2*t)).div (p.F_space t r)
    (p.F_pos t r).ne') using 1
  unfold e
  simp only [inv_div]
  by_cases ht : t = 0
  · simp [ht]
  have hf := p.F_pos t r
  field_simp
  ring

lemma A_time (t r : ℝ) :
    HasDerivAt (fun u => p.A u r) (-(p.e t r / t) * p.A t r) t := by
  convert! ((p.F_time t r).const_mul 2).sub (((hasDerivAt_id' t).const_mul 4).mul
    ((glue (2*t / p.F t r)).comp t (((hasDerivAt_id' t).const_mul 2).div (p.F_time t r)
      (p.F_pos t r).ne'))) using 1
  unfold A e
  simp only [inv_div, Function.comp_apply, Pi.div_apply]
  by_cases ht : t = 0
  · simp [ht, expNegInvGlue.zero]
  have hf := p.F_pos t r
  field_simp
  ring

lemma A_space (t r : ℝ) :
    HasDerivAt (p.A t) (2 * p.A t r * (1 + p.e t r)) r := by
  convert! ((p.F_space t r).const_mul 2).sub ((p.e_space t r).const_mul (4*t)) using 1
  by_cases ht : t = 0
  · simp [ht,e]
  field_simp
  ring

lemma A_pos (t r : ℝ) : 0 < p.A t r := by
  have hF := p.F_smooth.continuous.uncurry_right r
  have h0 (x) := (p.F_pos x r).ne'
  have hb : Continuous fun x => p.e x r / x := by
    rw [show (fun x => p.e x r / x) = fun x =>
        2 / p.F x r * ((2*x/p.F x r)⁻¹ * expNegInvGlue (2*x/p.F x r)) by
      ext x
      unfold e
      have := h0 x
      by_cases hx : x = 0
      · simp [hx]
      field_simp]
    exact (continuous_const.div hF h0).mul ((by simpa using
      expNegInvGlue.continuous_polynomial_eval_inv_mul .X :
        Continuous fun x => x⁻¹ * expNegInvGlue x).comp ((continuous_const_mul 2).div hF h0))
  have hd (x) : HasDerivAt (fun x => p.A x r * exp (∫ y in (0:ℝ)..x, p.e y r / y)) 0 x := by
    convert! (p.A_time x r).mul (hb.integral_hasStrictDerivAt 0 x).hasDerivAt.exp using 1
    ring
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simp [p.A_zero] at this
  rw [eq_div_of_mul_eq (exp_pos _).ne' this]
  positivity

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
  cases c
  · rw [funext (p.gamma_eq t k i j)]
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
  by_cases h : i = j <;> simp only [metric, h, if_true, if_false, mul_zero]
  · convert! p.A_time t r using 1
    ring
  · exact hasDerivAt_const _ _

lemma lost (t : ℝ) (ht : 0 < t) (r : ℝ) : nablaRic p.A t false false false r < 0 := by
  have he : ric p.A t false false = fun x => p.e t x * p.A t x / (2*t) :=
    funext fun x => by rw [p.ric_eq, if_pos rfl]
  have hp := p.A_pos t r
  have hf := p.F_pos t r
  have : 0 < p.e t r := expNegInvGlue.pos_of_pos (by positivity)
  rw [show nablaRic p.A t false false false r = -(p.e t r * p.A t r ^ 2 / (4*t^2)) by
    simp only [nablaRic, partialD, Bool.false_eq_true, if_false, he, Fintype.sum_bool,
      (((p.e_space t r).fun_mul (p.A_space t r)).div_const (2*t)).deriv,
      p.gamma_eq, p.ric_eq, symbolSign, if_true, Bool.true_eq_false]
    ring]
  exact neg_neg_of_pos (by positivity)

lemma escape (R : ℝ) (_hR : 0 ≤ R) : (∫ x in (0:ℝ)..R, √(p.A 0 (-x))) ≤ √2 := by
  have he (x : ℝ) : √(p.A 0 (-x)) = √2 * exp (-x) := by
    rw [p.A_zero, Real.sqrt_mul zero_le_two, ← Real.exp_half]
    ring_nf
  simp only [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
    integral_exp, neg_zero, exp_zero]
  nlinarith [Real.sqrt_nonneg 2, exp_pos (-R)]

end Profile
end PlaneFlow
open PlaneFlow

theorem OMA.solution : type_of% @OMA.S_mo_326311.main := by
  obtain ⟨f,hf,h0,hl,hd⟩ := scalar
  let p : Profile := ⟨f,hf,h0,hl,hd⟩
  exact ⟨p.A,p.A_smooth,p.A_pos,p.flow_eq,p.A_zero,p.escape,p.initially_flat,p.lost⟩
