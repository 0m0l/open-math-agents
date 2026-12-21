import OMAStatements.S_mo_335223
import Mathlib

/-!
# Spherical monotonicity of the simplicial packing density

Source: https://mathoverflow.net/questions/335223
Credit: @Cameron-Lyons

The hyperbolic result of T. H. Marshall (Ann. Acad. Sci. Fenn. Math.
24 (1999), Theorem 2) does not by analytic continuation determine
the sign in the spherical range. Here is a separate uniform proof.

We work with the exact Fourier first variation in the statement. Take
a hypothetical sequence of exceptions with convergent scaled parameter
and center. The two Gaussian integrals have the same leading limit.
In the difference, the cubic Fourier terms common to the two integrals
cancel. The normalized slope tends to (M E X³ - (E X²)²) / E X²,
strictly positive by the integral of a square. At the singular endpoint
this limit is 1, while the normalized cost is at most 1/2 in the limit.
-/

namespace OMA.S_mo_335223

open Filter Set Function MeasureTheory
open scoped Topology BigOperators Real

noncomputable section

/-! ## Polynomial integrability uniform in the tilt -/

section

def good (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ 1/8 ≤ a+b

def dom (k : ℕ) (x : ℝ) := x^k * Real.exp (1/2 - x/8)

lemma dom_int (k : ℕ) : IntegrableOn (dom k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(k:ℝ)) (p:=1) (b:=1/8)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -1 < (k:ℝ)) one_pos (by norm_num)
  simp only [Real.rpow_natCast,Real.rpow_one] at h
  refine (h.const_mul (Real.exp (1/2))).congr (ae_of_all _ fun x => ?_)
  unfold dom
  rw [show (1:ℝ)/2 - x/8 = 1/2 + -(1/8)*x by ring,Real.exp_add]
  ring

variable {a b : ℝ}

lemma weight_bound (h : good a b) {x : ℝ} (hx : 0 ≤ x) :
    wt a b x ≤ Real.exp (1/2 - x/8) := by
  obtain ⟨ha,ha',_,hb⟩ := h
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha (sq_nonneg (x-1)),mul_le_mul_of_nonneg_right hb hx]

lemma dom_bound (h : good a b) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖x^k * wt a b x‖ ≤ dom k x := by
  unfold wt
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (weight_bound h hx) (pow_nonneg hx _)

lemma int_mom (h : good a b) (k : ℕ) :
    IntegrableOn (fun x => x^k * wt a b x) (Ioi 0) :=
  (dom_int k).mono' (by unfold wt; fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx => dom_bound h k hx.le)

lemma int_wt (h : good a b) : IntegrableOn (wt a b) (Ioi 0) := by
  simpa using int_mom h 0

end

section

variable {a b : ℝ}

def raw (a b : ℝ) (k : ℕ) := ∫ x in Ioi (0:ℝ), x^k * wt a b x

lemma raw_zero (a b : ℝ) : raw a b 0 = mass a b := by simp [raw,mass]

lemma wt_pos (a b x : ℝ) : 0 < wt a b x := Real.exp_pos _

lemma pos_on_ray {f : ℝ → ℝ} (hf : Continuous f) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ x, 0 < x → 0 ≤ f x) {x : ℝ} (hx : 0 < x) (hp : 0 < f x) :
    0 < ∫ y in Ioi (0:ℝ), f y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hn) hi]
  exact ((isOpen_ne_fun hf (continuous_const (y:=(0:ℝ)))).inter isOpen_Ioi).measure_pos
    volume ⟨x,hp.ne',hx⟩

lemma raw_pos (h : good a b) (k : ℕ) : 0 < raw a b k :=
  pos_on_ray (by unfold wt; fun_prop) (int_mom h k)
    (fun x hx => (mul_pos (pow_pos hx _) (wt_pos _ _ _)).le)
    one_pos (mul_pos (pow_pos one_pos _) (wt_pos _ _ _))

lemma mass_pos (h : good a b) : 0 < mass a b := raw_zero a b ▸ raw_pos h 0

lemma moment_pos (h : good a b) (k : ℕ) : 0 < moment a b k :=
  div_pos (raw_pos h k) (mass_pos h)

lemma raw_eq (h : good a b) (k : ℕ) :
    raw a b k = moment a b k * mass a b :=
  (div_mul_cancel₀ _ (mass_pos h).ne').symm

lemma moment_zero (h : good a b) : moment a b 0 = 1 := by
  change raw a b 0 / _ = _
  rw [raw_zero,div_self (mass_pos h).ne']

lemma raw_cont {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {A B : T → ℝ} {s : Set T} (ha : ContinuousOn A s) (hb : ContinuousOn B s)
    (h : ∀ x ∈ s, good (A x) (B x)) (k : ℕ) :
    ContinuousOn (fun x => raw (A x) (B x) k) s := by
  refine continuousOn_of_dominated
    (F:=fun x y => y^k * wt (A x) (B x) y)
    (fun x hx => (int_mom (h x hx) k).1) (fun x hx => ?_) (dom_int k)
    (ae_of_all _ (fun y => ?_))
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hy => dom_bound (h x hx) k hy.le
  · unfold wt
    fun_prop

end

/-! ## Moment recurrences on the positive ray -/

section

variable {a b : ℝ}

lemma deriv_wt (a b x : ℝ) : HasDerivAt (wt a b) ((-a*x-b)*wt a b x) x := by
  have h := (((((hasDerivAt_id' x).pow 2).const_mul (-a)).div_const 2).sub
    ((hasDerivAt_id' x).const_mul b)).exp
  convert h using 1 <;> first | rfl | (norm_num [wt]; ring)

lemma recurrence_raw (h : good a b) (k : ℕ) :
    (k:ℝ) * raw a b (k-1) - a * raw a b (k+1) - b * raw a b k = -(0:ℝ)^k := by
  let f (x : ℝ) := x^k * wt a b x
  let g (x : ℝ) := (k:ℝ) * (x^(k-1) * wt a b x) - a*(x^(k+1)*wt a b x) -
    b*(x^k * wt a b x)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((hasDerivAt_id' x).pow k).mul (deriv_wt a b x) using 1 <;>
      first | rfl | (simp only [g,Pi.pow_apply]; ring)
  have hi : IntegrableOn g (Ioi 0) :=
    (((int_mom h _).const_mul _).sub ((int_mom h _).const_mul _)).sub
      ((int_mom h _).const_mul _)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (f:=f) (fun x _ => hd x) hi (int_mom h k)
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi ht
  unfold g at key
  rw [integral_sub (((int_mom h _).const_mul _).sub' ((int_mom h _).const_mul _))
          ((int_mom h _).const_mul _),
    integral_sub ((int_mom h _).const_mul _) ((int_mom h _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at key
  simpa only [raw,f,wt,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    sub_zero,zero_sub,Real.exp_zero,mul_one] using key

lemma recurrence (h : good a b) (k : ℕ) :
    a * moment a b (k+2) + b * moment a b (k+1) = ((k:ℝ)+1) * moment a b k := by
  have e := recurrence_raw h (k+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,zero_pow (Nat.succ_ne_zero _),
    raw_eq h,raw_eq h,raw_eq h] at e
  apply mul_right_cancel₀ (mass_pos h).ne'
  linear_combination -e

lemma first_mass (h : good a b) :
    (a * moment a b 1 + b) * mass a b = 1 := by
  have e := recurrence_raw h 0
  norm_num [raw_zero,raw_eq h 1] at e
  linarith

end

/-! ## Strict moment inequalities and existence of the saddle -/

section

variable {a b : ℝ}

lemma square_pos (h : good a b) (k : ℕ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    0 < r^2 * moment a b (k+2) - (2*r*s) * moment a b (k+1) + s^2 * moment a b k := by
  let f (x : ℝ) := r^2*(x^(k+2)*wt a b x)-(2*r*s)*(x^(k+1)*wt a b x)+s^2*(x^k*wt a b x)
  have hi : IntegrableOn f (Ioi 0) :=
    (((int_mom h _).const_mul _).sub ((int_mom h _).const_mul _)).add
      ((int_mom h _).const_mul _)
  have hf (x : ℝ) : f x = x^k * wt a b x * (r*x-s)^2 := by unfold f; ring
  obtain ⟨x,hx,hne⟩ : ∃ x : ℝ, 0 < x ∧ r*x-s ≠ 0 := by
    by_cases hc : r*1-s = 0
    · exact ⟨2, by norm_num, by linarith⟩
    · exact ⟨1, one_pos, hc⟩
  have key := pos_on_ray (by unfold f wt; fun_prop) hi
    (fun x hx => (hf x) ▸ mul_nonneg (mul_nonneg (pow_nonneg hx.le _)
      (wt_pos a b x).le) (sq_nonneg _)) hx
    ((hf x).symm ▸ mul_pos (mul_pos (pow_pos hx k) (wt_pos a b x))
      (sq_pos_of_ne_zero hne))
  unfold f at key
  rw [integral_add (((int_mom h _).const_mul _).sub' ((int_mom h _).const_mul _))
          ((int_mom h _).const_mul _),
    integral_sub ((int_mom h _).const_mul _) ((int_mom h _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at key
  change 0 < r^2 * raw a b (k+2) - (2*r*s) * raw a b (k+1) + s^2 * raw a b k at key
  rw [raw_eq h,raw_eq h,raw_eq h] at key
  apply pos_of_mul_pos_left _ (mass_pos h).le
  linarith only [key]

lemma variance_pos (h : good a b) :
    0 < moment a b 2 - (moment a b 1)^2 := by
  have p := square_pos h 0 one_pos (moment a b 1)
  rw [moment_zero h] at p
  linarith only [p]

lemma ratio_pos (h : good a b) :
    0 < moment a b 1 * moment a b 3 - (moment a b 2)^2 := by
  have p := square_pos h 1 (moment_pos h 1) (moment a b 2)
  apply pos_of_mul_pos_left _ (moment_pos h 1).le
  linarith only [p]

end

lemma saddle_good {u m : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (1/4:ℝ) 1) :
    good (1-u) (u*m) := by
  obtain ⟨h0,h1⟩ := hu
  obtain ⟨hl,hr⟩ := hm
  exact ⟨by linarith,by linarith,by nlinarith,by nlinarith⟩

lemma mass_le {a b : ℝ} (h : good a b) : mass a b ≤ 1 + raw a b 1 := by
  let i := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))
  have hi : IntegrableOn i (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioc |>.mpr
      (integrableOn_const (by simp))).integrableOn
  have he : ∫ x in Ioi (0:ℝ), i x = 1 := by
    unfold i
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
    simp
  rw [← he]
  unfold mass raw
  rw [← integral_add hi (int_mom h 1)]
  refine integral_mono_ae (int_wt h) (hi.add (int_mom h 1))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  change wt a b x ≤ i x + x^1 * wt a b x
  rw [pow_one]
  have h0 : 0 < x := hx
  by_cases hx1 : x ≤ 1
  · unfold i
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx,hx1⟩)]
    have hb : wt a b x ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg h.1 (sq_nonneg x),mul_nonneg h.2.2.1 hx.le]
    exact le_add_of_le_of_nonneg hb (mul_pos h0 (wt_pos _ _ _)).le
  · unfold i
    rw [indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun hh => hx1 hh.2),zero_add]
    exact le_mul_of_one_le_left (wt_pos _ _ _).le (le_of_not_ge hx1)

lemma saddle {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ m ∈ Icc (1/4:ℝ) 1, moment (1-u) (u*m) 1 = m := by
  let F (m : ℝ) := moment (1-u) (u*m) 1 - m
  have hc : ContinuousOn F (Icc (1/4:ℝ) 1) := by
    have cr (k : ℕ) := raw_cont (A:=fun _ => 1-u) (B:=fun m => u*m)
      continuousOn_const (by fun_prop) (fun _ hx => saddle_good hu hx) k
    have cm := cr 0
    simp_rw [raw_zero] at cm
    exact ((cr 1).div cm (fun m hm => (mass_pos (saddle_good hu hm)).ne')).sub continuousOn_id
  have hl : 0 ≤ F (1/4) := by
    have h := saddle_good hu (m:=1/4) (by constructor <;> norm_num)
    have p := mass_le h
    rw [raw_eq h] at p
    have r := first_mass h
    unfold F
    by_contra! he
    have ha : (1-u) * moment (1-u) (u*(1/4)) 1 + u*(1/4) ≤ 1/4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (neg_nonneg.mpr he.le)]
    nlinarith [mul_le_mul_of_nonneg_right ha (mass_pos h).le,
      mul_nonpos_of_nonpos_of_nonneg he.le (mass_pos h).le]
  have hr : F 1 ≤ 0 := by
    have h := saddle_good hu (m:=1) (by constructor <;> norm_num)
    have r := recurrence h 0
    rw [moment_zero h] at r
    norm_num only [Nat.cast_zero,zero_add,one_mul] at r
    have eq := square_pos h 0 one_pos 1
    rw [moment_zero h] at eq
    unfold F
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) eq.le,mul_nonneg
      (sub_nonneg.mpr hu.2) he.le]
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc' (by norm_num : (1/4:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Icc (F 1) (F (1/4)) from ⟨hr,hl⟩)
  exact ⟨m,hm,sub_eq_zero.mp he⟩

/-! ## Expansion under the diagonal shift -/

lemma neg_exp_error {x : ℝ} (hx : 0 ≤ x) :
    |(1-Real.exp (-x))-x| ≤ x^2 := by
  have hh := Real.add_one_le_exp (-x)
  rw [abs_of_nonpos (by linarith)]
  have hu : Real.exp (-x) ≤ 1/(x+1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by linarith) (Real.add_one_le_exp x)
  have hbound : 1/(x+1) ≤ 1-x+x^2 := by
    rw [div_le_iff₀ (by linarith : 0 < x+1)]
    linarith [pow_nonneg hx 3]
  linarith

lemma shift_raw {a b t : ℝ} {d : ℕ} (ha : good a b) (hd : d ≤ 1)
    (hc : good (a-d*t^2) b) (k : ℕ) :
    |(raw (a-d*t^2) b k - raw a b k) - d*t^2/2 * raw (a-d*t^2) b (k+2)| ≤
      t^4 * raw (a-d*t^2) b (k+4) := by
  unfold raw
  rw [← integral_const_mul,← integral_sub (int_mom hc _) (int_mom ha _),
    ← integral_sub ((int_mom hc _).sub' (int_mom ha _)) ((int_mom hc _).const_mul _),
    ← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((int_mom hc _).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have hx0 : 0 < x := hx
  let y := (d:ℝ)*t^2*x^2/2
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y^2 ≤ t^4*x^4 := by
    have h : (d:ℝ) ≤ 1 := by exact_mod_cast hd
    apply le_trans (pow_le_pow_left₀ hy (b:=t^2*x^2) (by
      unfold y
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ t^2*x^2 by positivity)]) 2)
    exact le_of_eq (by ring)
  have hw : wt a b x = wt (a-d*t^2) b x * Real.exp (-y) := by
    unfold wt y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hw,Real.norm_eq_abs]
  calc
    _ = |(1-Real.exp (-y))-y| * (x^k * wt (a-d*t^2) b x) := by
      conv_rhs => rw [← abs_of_pos (mul_pos (pow_pos hx0 k) (wt_pos (a-d*t^2) b x))]
      rw [← abs_mul]
      congr 1
      unfold y
      ring
    _ ≤ (t^4*x^4) * (x^k * wt (a-d*t^2) b x) :=
      mul_le_mul_of_nonneg_right ((neg_exp_error hy).trans hy')
        (mul_pos (pow_pos hx0 k) (wt_pos _ _ _)).le
    _ = _ := by ring

/-! ## Centered moments and cubic characteristic-function expansion -/

section

def cm (a b m : ℝ) (k j : ℕ) : ℝ :=
  (∫ x in Ioi (0:ℝ), (x^k * wt a b x) * (x-m)^j) / mass a b

variable {a b : ℝ}

lemma int_cm (h : good a b) (m : ℝ) (k j : ℕ) :
    IntegrableOn (fun x => (x^k * wt a b x) * (x-m)^j) (Ioi 0) := by
  induction j generalizing k with
  | zero => simpa using int_mom h k
  | succ j ih =>
    refine ((ih (k+1)).sub' ((ih k).const_mul m)).congr (ae_of_all _ fun x => ?_)
    ring

lemma cm_zero (a b m : ℝ) (k : ℕ) : cm a b m k 0 = moment a b k := by
  simp [cm,moment]

lemma cm_succ (h : good a b) (m : ℝ) (k j : ℕ) :
    cm a b m k (j+1) = cm a b m (k+1) j - m * cm a b m k j := by
  unfold cm
  rw [← mul_div_assoc,← sub_div,← integral_const_mul,
    ← integral_sub (int_cm h _ _ _) ((int_cm h _ _ _).const_mul _)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by ring)

lemma cm_one (h : good a b) (m : ℝ) (k : ℕ) :
    cm a b m k 1 = moment a b (k+1) - m * moment a b k := by
  rw [cm_succ h m k 0,cm_zero,cm_zero]

lemma cm_nonneg_four (h : good a b) (m : ℝ) (k : ℕ) : 0 ≤ cm a b m k 4 := by
  apply div_nonneg _ (mass_pos h).le
  exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
    mul_nonneg (mul_nonneg (pow_nonneg hx.le _) (wt_pos _ _ _).le) (by positivity))

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma phase_cont : Continuous phase := by unfold phase; fun_prop

lemma phi_int (h : good a b) (m t w : ℝ) (k : ℕ) :
    IntegrableOn (fun x => (↑(x^k * wt a b x) : ℂ) * phase (t*w*(x-m))) (Ioi 0) := by
  refine (int_mom h k).mono' (by unfold wt phase; fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (wt_pos _ _ _).le)]

lemma phi_norm (h : good a b) (m t w : ℝ) (k : ℕ) :
    ‖phi a b m t w k‖ ≤ moment a b k := by
  unfold phi moment
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (mass_pos h).le]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le (int_mom h k)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)) (mass_pos h).le
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (wt_pos _ _ _).le)]

end

def cubic (x : ℝ) : ℂ :=
  1 + ↑x * Complex.I - (↑x:ℂ)^2 / 2 - (↑x:ℂ)^3 * Complex.I / 6

lemma phase_error (x : ℝ) :
    ‖phase x - cubic x‖ ≤ 5 * x^4 := by
  have ap : |x|^4 = x^4 := by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^4)]
  by_cases h : |x| ≤ 1
  · have hn : ‖(x:ℂ) * Complex.I‖ = |x| := by simp
    have h' := Complex.exp_bound (hn.trans_le h) (by decide : 0 < 4)
    rw [hn] at h'
    have e : (∑ j ∈ Finset.range 4, ((x:ℂ) * Complex.I)^j /
        (j.factorial:ℂ)) = cubic x := by
      norm_num [Finset.sum_range_succ,Nat.factorial,cubic]
      apply Complex.ext <;> simp [Complex.mul_re,
        Complex.mul_im,pow_succ] <;> ring
    rw [e,ap] at h'
    unfold phase
    norm_num [Nat.factorial] at h'
    linarith [pow_nonneg (sq_nonneg x) 2]
  · have hx := le_of_not_ge h
    have h1 : 1 ≤ |x|^4 := one_le_pow₀ hx
    have h2 : |x|^2 ≤ |x|^4 := pow_le_pow_right₀ hx (by decide)
    have h3 : |x|^3 ≤ |x|^4 := pow_le_pow_right₀ hx (by decide)
    have h4 : |x| ≤ |x|^4 := by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ 4)
    unfold cubic
    refine (norm_sub_le ..).trans (add_le_add le_rfl
      ((norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)) |>.trans ?_)
    simp only [phase_norm,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,norm_div,norm_pow,Complex.norm_ofNat]
    rw [← ap]
    linarith

section

def pol (a b m z : ℝ) (k : ℕ) : ℂ :=
  Complex.ofReal (moment a b k - z^2/2 * cm a b m k 2) +
  Complex.ofReal (z * cm a b m k 1 - z^3/6 * cm a b m k 3) * Complex.I

variable {a b : ℝ}

lemma cubic_int (h : good a b) (m z : ℝ) (k : ℕ) :
    IntegrableOn (fun x => (↑(x^k * wt a b x) : ℂ) * cubic (z*(x-m))) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), (↑(x^k * wt a b x) : ℂ) * cubic (z*(x-m))) / ↑(mass a b)
      = pol a b m z k := by
  let g (j : ℕ) (x : ℝ) := (↑(x^k * wt a b x * (x-m)^j) : ℂ)
  have hg (j : ℕ) : IntegrableOn (g j) (Ioi 0) := (int_cm h m k j).ofReal
  have he : (fun x => (↑(x^k * wt a b x) : ℂ) * cubic (z*(x-m))) =
      fun x => g 0 x - (z:ℂ)^2/2 * g 2 x +
        ((z:ℂ) * g 1 x - (z:ℂ)^3/6 * g 3 x) * Complex.I := by
    funext x
    unfold g cubic
    push_cast
    ring
  rw [he]
  have h₁ := (hg 0).sub' ((hg 2).const_mul ((z:ℂ)^2/2))
  have h₂ := ((hg 1).const_mul (z:ℂ)).sub' ((hg 3).const_mul ((z:ℂ)^3/6))
  refine ⟨h₁.add (h₂.mul_const _),?_⟩
  rw [integral_add h₁ (h₂.mul_const _),integral_mul_const,
    integral_sub (hg 0) ((hg 2).const_mul _),
    integral_sub ((hg 1).const_mul _) ((hg 3).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have hj (j : ℕ) : (∫ x in Ioi (0:ℝ), g j x) / ↑(mass a b) = ↑(cm a b m k j) := by
    unfold g cm
    rw [integral_complex_ofReal,Complex.ofReal_div]
  unfold pol
  rw [← cm_zero a b m k]
  push_cast
  rw [← hj,← hj,← hj,← hj]
  ring

end

section

variable {a b : ℝ}

lemma phi_bound (h : good a b) (m t w : ℝ) (k : ℕ) :
    ‖phi a b m t w k - pol a b m (t*w) k‖ ≤
      5 * (t*w)^4 * cm a b m k 4 := by
  unfold phi
  rw [← (cubic_int h m (t*w) k).2,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (mass_pos h).le,← integral_sub (phi_int h m t w k) (cubic_int h m _ k).1]
  unfold cm
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right
    (norm_integral_le_of_norm_le ((int_cm h m k 4).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)) (mass_pos h).le
  have hn := mul_nonneg (pow_nonneg hx.le k) (wt_pos a b x).le
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (phase_error _) hn).trans (le_of_eq (by ring))

lemma phi_real_bound (h : good a b) (m t w : ℝ) (k : ℕ) :
    |(phi a b m t w k).re - (moment a b k - (t*w)^2/2 * cm a b m k 2)| ≤
      5 * (t*w)^4 * cm a b m k 4 := by
  simpa only [pol,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,add_zero,zero_add] using (Complex.abs_re_le_norm _).trans (phi_bound h m t w k)

lemma phi_im_bound (h : good a b) (m t w : ℝ) (k : ℕ) :
    |(phi a b m t w k).im - (t*w*cm a b m k 1 - (t*w)^3/6 * cm a b m k 3)| ≤
      5 * (t*w)^4 * cm a b m k 4 := by
  simpa only [pol,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,add_zero,zero_add] using (Complex.abs_im_le_norm _).trans (phi_bound h m t w k)

end

/-! ## A convergent sequence of scaled parameters -/

section

structure Sampling where
  n : ℕ → ℕ
  u : ℕ → ℝ
  t : ℕ → ℝ
  m : ℕ → ℝ
  r : ℝ
  M : ℝ
  many : ∀ i, 8 ≤ n i
  pos : ∀ i, 0 < t i
  scale : ∀ i, (n i:ℝ)*(t i)^2 = u i
  sphere : ∀ i, (t i)^2 ≤ 1-u i
  bounded : ∀ i, m i ∈ Icc (1/4:ℝ) 1
  center : ∀ i, moment (1-u i) (u i*m i) 1 = m i
  growth : Tendsto n atTop atTop
  angle : Tendsto u atTop (𝓝 r)
  location : Tendsto m atTop (𝓝 M)

namespace Sampling

variable (p : Sampling)

abbrev a (i : ℕ) := 1-p.u i
abbrev b (i : ℕ) := p.u i*p.m i
abbrev c (i d : ℕ) := coef (p.u i) (p.t i) d
abbrev A := 1-p.r
abbrev B := p.r*p.M
abbrev val (k : ℕ) := moment p.A p.B k
abbrev mom (i d k : ℕ) := moment (p.c i d) (p.b i) k
abbrev base (i k : ℕ) := moment (p.a i) (p.b i) k

lemma n_real : Tendsto (fun i => (p.n i:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp p.growth

lemma n_pos (i : ℕ) : 0 < (p.n i : ℝ) := by
  exact_mod_cast (show 0 < p.n i from lt_of_lt_of_le (by decide) (p.many i))

lemma u_pos (i : ℕ) : 0 < p.u i := p.scale i ▸ mul_pos (p.n_pos i) (sq_pos_of_pos (p.pos i))

lemma u_mem (i : ℕ) : p.u i ∈ Icc (0:ℝ) 1 :=
  ⟨(p.u_pos i).le,by linarith [p.sphere i,sq_nonneg (p.t i)]⟩

lemma r_mem : p.r ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto p.angle (Eventually.of_forall p.u_mem)

lemma M_mem : p.M ∈ Icc (1/4:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto p.location (Eventually.of_forall p.bounded)

lemma limit_good : good p.A p.B := saddle_good p.r_mem p.M_mem
lemma base_good (i : ℕ) : good (p.a i) (p.b i) := saddle_good (p.u_mem i) (p.bounded i)

lemma t_small (i : ℕ) : p.t i ^ 2 ≤ 1/8 := by
  have h : (8:ℝ) ≤ p.n i := by exact_mod_cast p.many i
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (p.t i)),p.scale i,(p.u_mem i).2]

lemma coeff_good {d : ℕ} (hd : d ≤ 1) (i : ℕ) : good (p.c i d) (p.b i) := by
  have h : (d:ℝ) ≤ 1 := by exact_mod_cast hd
  have hu := p.u_mem i
  have h₀ := p.u_pos i
  have hb := (p.bounded i).1
  have ht : 0 ≤ (d:ℝ)*p.t i^2 := by positivity
  have he : (d:ℝ)*p.t i^2 ≤ p.t i^2 := mul_le_of_le_one_left (sq_nonneg _) h
  unfold c coef b
  exact ⟨by linarith [p.sphere i],by linarith,by nlinarith,by
    nlinarith [hu.2,p.t_small i,mul_le_mul_of_nonneg_left hb h₀.le]⟩

lemma t_zero : Tendsto p.t atTop (𝓝 0) := by
  have ht := (p.angle.div_atTop p.n_real).sqrt
  rw [Real.sqrt_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i => by
    rw [← p.scale i,mul_div_cancel_left₀ _ (p.n_pos i).ne',Real.sqrt_sq (p.pos i).le])

lemma b_lim : Tendsto p.b atTop (𝓝 p.B) := p.angle.mul p.location
lemma a_lim : Tendsto p.a atTop (𝓝 p.A) := tendsto_const_nhds.sub p.angle

lemma c_lim (d : ℕ) : Tendsto (fun i => p.c i d) atTop (𝓝 p.A) := by
  simpa [c,coef] using p.a_lim.sub ((p.t_zero.pow 2).const_mul (d:ℝ))

end Sampling

end

section

lemma raw_lim {a b : ℕ → ℝ} {A B : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (h : ∀ i, good (a i) (b i))
    (hg : good A B) (k : ℕ) :
    Tendsto (fun i => raw (a i) (b i) k) atTop (𝓝 (raw A B k)) := by
  have hc := raw_cont (s:={z : ℝ × ℝ | good z.1 z.2})
    continuous_fst.continuousOn continuous_snd.continuousOn (fun _ hz => hz) k
  have ht : Tendsto (fun i => (a i,b i)) atTop
      (𝓝[{z : ℝ × ℝ | good z.1 z.2}] (A,B)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.prodMk_nhds hb,Eventually.of_forall h⟩
  have H := (hc (A,B) hg).tendsto.comp ht
  exact H

lemma mom_limit {a b : ℕ → ℝ} {A B : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (h : ∀ i, good (a i) (b i))
    (hg : good A B) (k : ℕ) :
    Tendsto (fun i => moment (a i) (b i) k) atTop (𝓝 (moment A B k)) := by
  have hl := raw_lim ha hb h hg 0
  simp_rw [raw_zero] at hl
  exact (raw_lim ha hb h hg k).div hl (mass_pos hg).ne'

lemma approx_limit {f g E : ℕ → ℝ} {a : ℝ}
    (h : ∀ i, |f i - g i| ≤ E i) (hg : Tendsto g atTop (𝓝 a))
    (he : Tendsto E atTop (𝓝 0)) : Tendsto f atTop (𝓝 a) := by
  have h₁ := hg.sub he
  have h₂ := hg.add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    (fun i => by linarith [(abs_le.mp (h i)).1])
    (fun i => by linarith [(abs_le.mp (h i)).2])

namespace Sampling

variable (p : Sampling) {d : ℕ}

lemma base_lim (k : ℕ) : Tendsto (fun i => p.base i k) atTop (𝓝 (p.val k)) :=
  mom_limit p.a_lim p.b_lim p.base_good p.limit_good k

lemma centered : p.val 1 = p.M :=
  tendsto_nhds_unique (p.base_lim 1) (p.location.congr' (Eventually.of_forall fun i =>
    (p.center i).symm))

lemma mom_lim (hd : d ≤ 1) (k : ℕ) :
    Tendsto (fun i => p.mom i d k) atTop (𝓝 (p.val k)) :=
  mom_limit (p.c_lim d) p.b_lim (p.coeff_good hd) p.limit_good k

lemma mc_lim (hd : d ≤ 1) (k j : ℕ) :
    Tendsto (fun i => cm (p.c i d) (p.b i) (p.m i) k j)
      atTop (𝓝 (cm p.A p.B p.M k j)) := by
  induction j generalizing k with
  | zero => simp_rw [cm_zero]; exact p.mom_lim hd k
  | succ j ih =>
    simp_rw [cm_succ p.limit_good, fun i => cm_succ (p.coeff_good hd i)]
    exact (ih (k+1)).sub (p.location.mul (ih k))

end Sampling

end

/-! ## First variation of the tilted moments -/

section

namespace Sampling

variable (p : Sampling) {d : ℕ}

lemma raw_shift_lim (hd : d ≤ 1) (k : ℕ) :
    Tendsto (fun i => (raw (p.c i d) (p.b i) k - raw (p.a i) (p.b i) k) / p.t i^2)
      atTop (𝓝 ((d:ℝ)/2 * raw p.A p.B (k+2))) := by
  have hl := raw_lim (p.c_lim d) p.b_lim (p.coeff_good hd) p.limit_good
  have he := (p.t_zero.pow 2).mul (hl (k+4))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  refine approx_limit (fun i => ?_) ((hl (k+2)).const_mul ((d:ℝ)/2)) he
  have ht := sq_pos_of_pos (p.pos i)
  have hx := shift_raw (p.base_good i) hd (p.coeff_good hd i) k
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  unfold c coef a at *
  convert hx using 1 <;> first | rfl | ring_nf

lemma mom_shift (hd : d ≤ 1) (k : ℕ) :
    Tendsto (fun i => (p.mom i d k - p.base i k)/p.t i^2)
      atTop (𝓝 ((d:ℝ)/2 * (p.val (k+2) - p.val k * p.val 2))) := by
  have hM := raw_lim (p.c_lim d) p.b_lim (p.coeff_good hd) p.limit_good 0
  have h := ((p.raw_shift_lim hd k).sub ((p.base_lim k).mul
    (p.raw_shift_lim hd 0))).div hM (raw_pos p.limit_good 0).ne'
  have h' := mass_pos p.limit_good
  simp only [zero_add,raw_zero,raw_eq p.limit_good,moment_zero p.limit_good,one_mul] at h
  rw [show ((d:ℝ)/2 * (moment p.A p.B (k+2) * mass p.A p.B) - p.val k *
      ((d:ℝ)/2 * (moment p.A p.B 2 * mass p.A p.B))) / mass p.A p.B =
      (d:ℝ)/2 * (p.val (k+2) - p.val k*p.val 2) by
        unfold val
        field_simp] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have hc := p.coeff_good hd i
  have ha := p.base_good i
  have hp := mass_pos hc
  have ht := p.pos i
  change ((raw (p.c i d) (p.b i) k - raw (p.a i) (p.b i) k) / p.t i^2 -
    p.base i k * ((mass (p.c i d) (p.b i) - mass (p.a i) (p.b i))/p.t i^2)) /
      mass (p.c i d) (p.b i) = _
  rw [raw_eq hc,raw_eq ha]
  unfold base mom
  field_simp
  ring

end Sampling

end

/-! ## Pointwise convergence with uniform polynomial bounds -/

section

/-- Convergence with eventual domination by one polynomial in |w|. -/
def controlled (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ i in atTop, ∀ w, |f i w| ≤ C * (1+|w|)^k

def reg (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ w, Tendsto (fun i => f i w) atTop (𝓝 (g w))) ∧ controlled f

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}

lemma controlled_add (hf : controlled f) (hg : controlled g) :
    controlled (fun i w => f i w + g i w) := by
  obtain ⟨a,ha,k,hk⟩ := hf
  obtain ⟨b,hb,l,hl⟩ := hg
  refine ⟨a+b,add_nonneg ha hb,k+l,?_⟩
  filter_upwards [hk,hl] with i hi hj w
  have hh : 1 ≤ 1+|w| := le_add_of_nonneg_right (abs_nonneg _)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hi w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (Nat.le_add_right k l)) ha))
    ((hj w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (Nat.le_add_left l k)) hb)))

lemma reg.add (hf : reg f F) (hg : reg g G) :
    reg (fun i w => f i w + g i w) (fun w => F w + G w) :=
  ⟨fun w => (hf.1 w).add (hg.1 w),controlled_add hf.2 hg.2⟩

lemma reg.mul (hf : reg f F) (hg : reg g G) :
    reg (fun i w => f i w * g i w) (fun w => F w * G w) := by
  refine ⟨fun w => (hf.1 w).mul (hg.1 w),?_⟩
  obtain ⟨a,ha,k,hk⟩ := hf.2
  obtain ⟨b,hb,l,hl⟩ := hg.2
  refine ⟨a*b,mul_nonneg ha hb,k+l,?_⟩
  filter_upwards [hk,hl] with i hi hj w
  rw [abs_mul,pow_add,mul_mul_mul_comm a b]
  exact mul_le_mul (hi w) (hj w) (abs_nonneg _) (by positivity)

lemma reg.neg (hf : reg f F) : reg (fun i w => -f i w) (fun w => -F w) := by
  refine ⟨fun w => (hf.1 w).neg,?_⟩
  simpa [controlled] using hf.2

lemma reg.sub (hf : reg f F) (hg : reg g G) :
    reg (fun i w => f i w - g i w) (fun w => F w - G w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma reg.scalar {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    reg (fun i _ => a i) (fun _ => b) := by
  refine ⟨fun _ => ha, |b|+1,by positivity,0,?_⟩
  filter_upwards [ha.abs.eventually (gt_mem_nhds (show |b| < |b|+1 by linarith))] with i hi w
  simpa using (show |a i| ≤ |b|+1 from hi.le)

lemma reg.const (a : ℝ) : reg (fun _ _ => a) (fun _ => a) := reg.scalar tendsto_const_nhds

lemma reg.coord : reg (fun _ w => w) (fun w => w) := by
  refine ⟨fun _ => tendsto_const_nhds,1,zero_le_one,1,Eventually.of_forall fun _ w => ?_⟩
  simp

lemma reg.pow (hf : reg f F) (n : ℕ) :
    reg (fun i w => f i w ^ n) (fun w => F w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact reg.const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma reg.congr (hf : reg f F) (e : ∀ i w, f i w = g i w) (e' : ∀ w, F w = G w) :
    reg g G := by
  rw [← funext e',← funext (fun i => funext (e i))]
  exact hf

end

section

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}

lemma controlled.of_le (hf : controlled f) (h : ∀ i w, |g i w| ≤ |f i w|) : controlled g := by
  obtain ⟨a,ha,k,hk⟩ := hf
  refine ⟨a,ha,k,?_⟩
  filter_upwards [hk] with i hi w using (h i w).trans (hi w)

lemma reg.bounded (hf : reg f F) (c : ∀ w, Tendsto (fun i => g i w) atTop (𝓝 (G w)))
    (h : ∀ i w, |g i w| ≤ |f i w|) : reg g G := ⟨c,hf.2.of_le h⟩

lemma reg.near {e : ℕ → ℝ → ℝ} (hf : reg f F) (he : reg e G) (hz : ∀ w, G w = 0)
    (h : ∀ i w, |g i w - f i w| ≤ e i w) : reg g F := by
  refine ⟨fun w => approx_limit (fun i => h i w) (hf.1 w) (hz w ▸ he.1 w),?_⟩
  have hd : controlled (fun i w => g i w - f i w) :=
    he.2.of_le fun i w => (h i w).trans (le_abs_self _)
  simpa only [sub_add_cancel] using controlled_add hd hf.2

namespace Sampling

variable (p : Sampling) {d : ℕ}

abbrev P (i d k : ℕ) (w : ℝ) := phi (p.c i d) (p.b i) (p.m i) (p.t i) w k
abbrev Z (i d k j : ℕ) := cm (p.c i d) (p.b i) (p.m i) k j
abbrev C (k j : ℕ) := cm p.A p.B p.M k j

lemma rt : reg (fun i _ => p.t i) (fun _ => 0) := reg.scalar p.t_zero

lemma rc (hd : d ≤ 1) (k j : ℕ) :
    reg (fun i _ => p.Z i d k j) (fun _ => p.C k j) := reg.scalar (p.mc_lim hd k j)

lemma shift_reg (hd : d ≤ 1) (k : ℕ) :
    reg (fun i _ => (p.mom i d k - p.base i k)/p.t i^2)
      (fun _ => (d:ℝ)/2 * (p.val (k+2) - p.val k * p.val 2)) :=
  reg.scalar (p.mom_shift hd k)

lemma re_reg (hd : d ≤ 1) (k : ℕ) :
    reg (fun i w => ((p.P i d k w).re - p.mom i d k) / p.t i^2)
      (fun w => -(w^2/2)*p.C k 2) := by
  have hl := (((reg.coord.pow 2).mul (reg.const (-1/2))).mul (p.rc hd k 2))
  have he := ((((p.rt.pow 2).mul (reg.const 5)).mul (reg.coord.pow 4)).mul (p.rc hd k 4))
  refine (reg.near (g:=fun i w => ((p.P i d k w).re - p.mom i d k) / p.t i^2)
    hl he (fun w => by ring) ?_).congr (fun _ _ => rfl) (fun _ => by ring)
  intro i w
  have ht := sq_pos_of_pos (p.pos i)
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have hb := phi_real_bound (p.coeff_good hd i) (p.m i) (p.t i) w k
  unfold P mom Z
  convert hb using 1 <;> first | rfl | ring_nf

end Sampling

end

/-! ## The centered imaginary component starts at cubic order -/

section

namespace Sampling

variable (p : Sampling) {d : ℕ}

lemma im_reg (hd : d ≤ 1) (k : ℕ) :
    reg (fun i w => ((p.P i d k w).im - p.t i*w*p.Z i d k 1) / p.t i^3)
      (fun w => -(w^3/6)*p.C k 3) := by
  have hl := (((reg.coord.pow 3).mul (reg.const (-1/6))).mul (p.rc hd k 3))
  have he := (((p.rt.mul (reg.const 5)).mul (reg.coord.pow 4)).mul (p.rc hd k 4))
  refine (reg.near
    (g:=fun i w => ((p.P i d k w).im - p.t i*w*p.Z i d k 1) / p.t i^3)
    hl he (fun w => by ring) ?_).congr (fun _ _ => rfl) (fun _ => by ring)
  intro i w
  have ht := pow_pos (p.pos i) 3
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have hb := phi_im_bound (p.coeff_good hd i) (p.m i) (p.t i) w k
  unfold P Z
  convert hb using 1 <;> first | rfl | ring_nf

abbrev v := p.val 2 - p.M^2
abbrev K := p.val 3 - p.M * p.val 2
abbrev V := p.val 4 - (p.val 2)^2
abbrev L := p.C 2 2 - p.val 2 * p.C 0 2
abbrev R := p.C 0 3

def skew (d : ℕ) (w : ℝ) := (d:ℝ)*w*p.K/2 - w^3*p.R/6

lemma v_eq : p.C 0 2 = p.v := by
  unfold C v val
  rw [cm_succ p.limit_good p.M 0 1,cm_one p.limit_good,cm_one p.limit_good,
    moment_zero p.limit_good]
  have hm : moment p.A p.B 1 = p.M := p.centered
  norm_num [hm]
  ring

lemma K_eq : p.C 2 1 = p.K := by
  exact cm_one p.limit_good p.M 2

lemma re_zero (hd : d ≤ 1) :
    reg (fun i w => ((p.P i d 0 w).re - 1) / p.t i^2)
      (fun w => -(w^2/2)*p.v) := by
  refine (p.re_reg hd 0).congr ?_ ?_
  · intro i w
    unfold mom
    rw [moment_zero (p.coeff_good hd i)]
  · intro w
    rw [p.v_eq]

lemma im_zero (hd : d ≤ 1) :
    reg (fun i w => (p.P i d 0 w).im / p.t i^3) (p.skew d) := by
  refine ((p.im_reg hd 0).add (reg.coord.mul (p.shift_reg hd 1))).congr ?_ ?_
  · intro i w
    have e : p.Z i d 0 1 = p.mom i d 1 - p.base i 1 := by
      unfold Z mom base b a
      rw [cm_one (p.coeff_good hd i) (p.m i) 0,moment_zero (p.coeff_good hd i),
        mul_one,p.center]
    rw [e]
    have ht := p.pos i
    field_simp
    ring
  · intro w
    unfold skew R K
    rw [p.centered]
    ring

end Sampling

end

/-! ## The second-moment insertion -/

section

namespace Sampling

variable (p : Sampling) {d : ℕ}

def G (i d : ℕ) (w : ℝ) := p.P i d 2 w - (p.base i 2:ℂ) * p.P i d 0 w

lemma Gre (hd : d ≤ 1) :
    reg (fun i w => (p.G i d w).re / p.t i^2)
      (fun w => (d:ℝ)*p.V/2 - w^2*p.L/2) := by
  refine (((p.re_reg hd 2).add (p.shift_reg hd 2)).sub
    ((reg.scalar (p.base_lim 2)).mul (p.re_zero hd))).congr ?_ ?_
  · intro i w
    simp only [G,Complex.sub_re,Complex.re_ofReal_mul]
    ring
  · intro w
    unfold V L
    rw [p.v_eq]
    ring

lemma Gim (hd : d ≤ 1) :
    reg (fun i w => (p.G i d w).im / p.t i)
      (fun w => w*p.K) := by
  refine ((((p.rt.pow 2).mul (p.im_reg hd 2)).add (reg.coord.mul (p.rc hd 2 1))).sub
    (((p.rt.pow 2).mul (reg.scalar (p.base_lim 2))).mul (p.im_zero hd))).congr ?_ ?_
  · intro i w
    simp only [G,Complex.sub_im,Complex.im_ofReal_mul]
    have ht := p.pos i
    field_simp
    ring
  · intro w
    rw [p.K_eq]
    ring

lemma P_bound (hd : d ≤ 1) (i : ℕ) (w : ℝ) : ‖p.P i d 0 w‖ ≤ 1 := by
  have h := phi_norm (p.coeff_good hd i) (p.m i) (p.t i) w 0
  rwa [moment_zero (p.coeff_good hd i)] at h

lemma complex_one {z : ℕ → ℂ}
    (h : Tendsto (fun i => (z i).re) atTop (𝓝 1))
    (g : Tendsto (fun i => (z i).im) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 1) := by
  simpa using (h.ofReal.add (g.ofReal.mul_const Complex.I))

lemma P_lim (hd : d ≤ 1) (w : ℝ) :
    Tendsto (fun i => p.P i d 0 w) atTop (𝓝 1) := by
  apply complex_one
  · have h := ((p.re_zero hd).1 w).mul (p.t_zero.pow 2)
    have h' := h.add (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at h'
    exact h'.congr' (Eventually.of_forall fun i => by
      rw [div_mul_cancel₀ _ (sq_pos_of_pos (p.pos i)).ne',sub_add_cancel])
  · have h := ((p.im_zero hd).1 w).mul (p.t_zero.pow 3)
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero] at h
    exact h.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_pos (p.pos i) 3).ne')

end Sampling

end

/-! ## Many small factors and the imaginary correction -/

lemma many_powers {x : ℕ → ℝ} {N : ℕ → ℕ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 1))
    (ha : Tendsto (fun i => (N i:ℝ)*(x i-1)) atTop (𝓝 a)) :
    Tendsto (fun i => x i ^ N i) atTop (𝓝 (Real.exp a)) := by
  have hpos := hx.eventually (lt_mem_nhds zero_lt_one)
  have h₀ := ha.div hx one_ne_zero
  rw [div_one] at h₀
  have h : Tendsto (fun i => (N i:ℝ)*Real.log (x i)) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ ha ?_ ?_
    · filter_upwards [hpos] with i hi
      change 0 < x i at hi
      rw [Pi.div_apply,mul_div_assoc,sub_div,div_self hi.ne',one_div]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hi) (by positivity)
    · filter_upwards [hpos] with i hi
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hi) (by positivity)
  refine h.rexp.congr' ?_
  filter_upwards [hpos] with i hi
  rw [Real.exp_nat_mul,Real.exp_log hi]

lemma power_error {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z^n - (z.re:ℂ)^n‖ ≤ (n:ℝ)*|z.im| := by
  have hx : ‖(z.re:ℂ)‖ ≤ 1 := by simpa using (Complex.abs_re_le_norm z).trans hz
  have hy : ‖z - (z.re:ℂ)‖ = |z.im| := by
    rw [show z - (z.re:ℂ) = (z.im:ℂ)*Complex.I by
      apply Complex.ext <;> simp]
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show z^n*z-(z.re:ℂ)^n*z.re =
      (z^n-(z.re:ℂ)^n)*z.re + z^n*(z-z.re) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,hy,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))

lemma re_error {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |(z^n).re - z.re^n| ≤ (n:ℝ)*|z.im| := by
  simpa only [Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re] using
    (Complex.abs_re_le_norm _).trans (power_error hz n)

lemma im_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |(z^n).im| ≤ (n:ℝ)*|z.im| := by
  simpa only [Complex.sub_im,← Complex.ofReal_pow,Complex.ofReal_im,sub_zero] using
    (Complex.abs_im_le_norm _).trans (power_error hz n)

section

lemma im_error {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |(z^n).im - (n:ℝ) * z.re^(n-1) * z.im| ≤ ((n:ℝ)*|z.im|)^2 := by
  have hx := (Complex.abs_re_le_norm z).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (z^(n+1)).im - ((n+1:ℕ):ℝ)*z.re^(n+1-1)*z.im =
        ((z^n).im - (n:ℝ)*z.re^(n-1)*z.im)*z.re + ((z^n).re-z.re^n)*z.im := by
      rw [pow_succ,Complex.mul_im,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one,pow_succ]
        ring
    rw [e]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,Nat.cast_succ]
    apply le_trans (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ih)
      (mul_le_mul_of_nonneg_right (re_error hz n) (abs_nonneg _)))
    nlinarith [show 0 ≤ (n:ℝ) * |z.im|^2 by positivity]

namespace Sampling

variable (p : Sampling) {d : ℕ}

abbrev N (i d : ℕ) := p.n i - 1 + d

lemma Npos (i d : ℕ) : 1 ≤ p.N i d := by unfold N; have := p.many i; omega

lemma N_scale (d : ℕ) :
    Tendsto (fun i => (p.N i d:ℝ) * p.t i^2) atTop (𝓝 p.r) := by
  have hl := p.angle.add ((p.t_zero.pow 2).const_mul ((d:ℝ)-1))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [N]
  rw [Nat.cast_add,Nat.cast_sub (by have := p.many i; omega),Nat.cast_one,← p.scale i]
  ring

def core (w : ℝ) := Real.exp (p.r * (-(w^2/2)*p.v))

lemma realpow (hd : d ≤ 1) (w : ℝ) :
    Tendsto (fun i => (p.P i d 0 w).re ^ p.N i d) atTop (𝓝 (p.core w)) := by
  have hr : Tendsto (fun i => (p.P i d 0 w).re) atTop (𝓝 1) :=
    Complex.continuous_re.continuousAt.tendsto.comp (p.P_lim hd w)
  refine many_powers hr (((p.N_scale d).mul ((p.re_zero hd).1 w)).congr'
    (Eventually.of_forall fun i => ?_))
  have ht := p.pos i
  field_simp

end Sampling

end

section

namespace Sampling

variable (p : Sampling) {d : ℕ}

abbrev W (i d : ℕ) (w : ℝ) := p.P i d 0 w ^ p.N i d

lemma unit_power (hd : d ≤ 1) (i : ℕ) (w : ℝ) : ‖p.W i d w‖ ≤ 1 := by
  rw [W,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (p.P_bound hd i w)

lemma expand_im (hd : d ≤ 1) :
    reg (fun i w => (p.N i d:ℝ)*(p.P i d 0 w).im/p.t i)
      (fun w => p.r*p.skew d w) := by
  refine ((reg.scalar (p.N_scale d)).mul (p.im_zero hd)).congr ?_ (fun _ => rfl)
  intro i w
  have ht := p.pos i
  field_simp

lemma power_re (hd : d ≤ 1) : reg (fun i w => (p.W i d w).re) p.core := by
  refine (reg.const 1).bounded ?_
    (fun i w => ((Complex.abs_re_le_norm _).trans (p.unit_power hd i w)).trans (le_abs_self _))
  intro w
  have h := (((p.expand_im hd).1 w).mul p.t_zero).abs
  rw [mul_zero,abs_zero] at h
  refine approx_limit (fun i => ?_) (p.realpow hd w) h
  rw [div_mul_cancel₀ _ (p.pos i).ne',abs_mul,abs_of_nonneg (show 0 ≤ (p.N i d:ℝ) from Nat.cast_nonneg _)]
  exact re_error (p.P_bound hd i w) _

lemma realpow_pred (hd : d ≤ 1) (w : ℝ) :
    Tendsto (fun i => (p.P i d 0 w).re ^ (p.N i d-1)) atTop (𝓝 (p.core w)) := by
  have hr : Tendsto (fun i => (p.P i d 0 w).re) atTop (𝓝 1) :=
    Complex.continuous_re.continuousAt.tendsto.comp (p.P_lim hd w)
  have h := (p.realpow hd w).div hr one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with i hi
  rw [Pi.div_apply,div_eq_iff (ne_of_gt hi),← pow_succ,Nat.sub_add_cancel (p.Npos i d)]

lemma power_im (hd : d ≤ 1) :
    reg (fun i w => (p.W i d w).im/p.t i) (fun w => p.r*p.skew d w*p.core w) := by
  refine (p.expand_im hd).bounded ?_ ?_
  · intro w
    have h := ((((p.expand_im hd).1 w).pow 2).mul p.t_zero)
    rw [mul_zero] at h
    refine approx_limit (fun i => ?_) (((p.expand_im hd).1 w).mul (p.realpow_pred hd w)) h
    have ht := p.pos i
    unfold W
    rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    have hh := im_error (p.P_bound hd i w) (p.N i d)
    rw [mul_right_comm (p.N i d:ℝ) _ (p.P i d 0 w).im] at hh
    exact hh.trans (le_of_eq (by rw [mul_pow,sq_abs]; field_simp))
  · intro i w
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (p.N i d:ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (im_le (p.P_bound hd i w) _) (abs_nonneg _)

end Sampling

end

/-! ## The extra variable and its phase -/

section

lemma phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  rw [phase,Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,add_zero]
lemma phase_im (x : ℝ) : (phase x).im = Real.sin x := by
  rw [phase,Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]

namespace Sampling

variable (p : Sampling) {d : ℕ}

abbrev arg (i d : ℕ) (w : ℝ) := p.t i*w*((d:ℝ)*p.m i)
abbrev H (i d : ℕ) (w : ℝ) := bulk (p.n i) d (p.u i) (p.m i) (p.t i) w

lemma arg_limit (d : ℕ) (w : ℝ) : Tendsto (fun i => p.arg i d w) atTop (𝓝 0) := by
  simpa using (p.t_zero.mul_const w).mul (p.location.const_mul (d:ℝ))

lemma phase_cos (d : ℕ) : reg (fun i w => (phase (p.arg i d w)).re) (fun _ => 1) := by
  simp_rw [phase_re]
  refine (reg.const 1).bounded (fun w => ?_) (fun i w => ?_)
  · simpa [Function.comp_def] using (Real.continuous_cos.tendsto _).comp (p.arg_limit d w)
  · rw [abs_one]
    exact Real.abs_cos_le_one _

lemma phase_sin (d : ℕ) :
    reg (fun i w => (phase (p.arg i d w)).im/p.t i) (fun w => w*((d:ℝ)*p.M)) := by
  have hs : reg (fun i w => Real.sinc (p.arg i d w)) (fun _ => 1) := by
    refine (reg.const 1).bounded (fun w => ?_) (fun i w => ?_)
    · simpa [Function.comp_def] using (Real.continuous_sinc.tendsto _).comp (p.arg_limit d w)
    · rw [abs_one]
      exact Real.abs_sinc_le_one _
  refine (hs.mul (reg.coord.mul (reg.scalar (p.location.const_mul (d:ℝ))))).congr
    ?_ (fun w => by ring)
  intro i w
  rw [phase_im,eq_div_iff (p.pos i).ne']
  have h (x : ℝ) : Real.sinc x * x = Real.sin x := by
    by_cases hx : x = 0
    · simp [hx]
    · simp [Real.sinc_apply,hx]
  rw [← h]
  unfold arg
  ring

lemma H_bound (hd : d ≤ 1) (i : ℕ) (w : ℝ) : ‖p.H i d w‖ ≤ 1 := by
  unfold H bulk
  rw [norm_mul,phase_norm,mul_one]
  exact p.unit_power hd i w

lemma Hre (hd : d ≤ 1) : reg (fun i w => (p.H i d w).re) p.core := by
  refine (((p.power_re hd).mul (p.phase_cos d)).sub
    (((p.power_im hd).mul (p.phase_sin d)).mul (p.rt.pow 2))).congr ?_ (fun w => by ring)
  intro i w
  change _ = (p.W i d w * phase (p.arg i d w)).re
  rw [Complex.mul_re]
  have ht := p.pos i
  field_simp

lemma Him (hd : d ≤ 1) :
    reg (fun i w => (p.H i d w).im/p.t i)
      (fun w => p.core w*(p.r*p.skew d w+w*((d:ℝ)*p.M))) := by
  refine (((p.power_re hd).mul (p.phase_sin d)).add
    ((p.power_im hd).mul (p.phase_cos d))).congr ?_ (fun w => by ring)
  intro i w
  change _ = (p.W i d w * phase (p.arg i d w)).im / p.t i
  rw [Complex.mul_im]
  ring

end Sampling

end

/-! ## Gaussian integration and domination -/

section

def bell (a w : ℝ) := Real.exp (-a*w^2/2)
def bellMass (a : ℝ) := ∫ w, bell a w

variable {a : ℝ}

lemma bell_pos (a w : ℝ) : 0 < bell a w := Real.exp_pos _

lemma bell_power (ha : 0 < a) (k : ℕ) : Integrable (fun w => w^k * bell a w) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (half_pos ha)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -1 < (k:ℝ))
  simp only [Real.rpow_natCast] at hi
  refine hi.congr (ae_of_all _ fun w => ?_)
  dsimp only [bell]
  rw [show -(a/2)*w^2 = -a*w^2/2 by ring]

lemma bell_int (ha : 0 < a) : Integrable (bell a) := by simpa using bell_power ha 0

lemma bell_mass_pos (ha : 0 < a) : 0 < bellMass a :=
  integral_pos_of_integrable_nonneg_nonzero (by unfold bell; fun_prop)
    (bell_int ha) (fun x => (bell_pos a x).le) (bell_pos a 0).ne'

lemma second_bell (ha : 0 < a) : (∫ w : ℝ, w^2*bell a w) = bellMass a / a := by
  have hd (w : ℝ) :
      HasDerivAt (fun w => w * bell a w) (bell a w - a * (w^2 * bell a w)) w := by
    have h := (hasDerivAt_id' w).mul (((((hasDerivAt_id' w).pow 2).const_mul
      (-a)).div_const 2)).exp
    convert h using 1 <;> first | rfl | (norm_num [bell]; ring)
  have hk := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((bell_int ha).sub' ((bell_power ha 2).const_mul a)) (by simpa using bell_power ha 1)
  rw [integral_sub (bell_int ha) ((bell_power ha _).const_mul _),integral_const_mul] at hk
  rw [eq_div_iff ha.ne']
  unfold bellMass
  linarith

lemma weight_int (k : ℕ) :
    Integrable (fun w : ℝ => bell 1 w * (1+|w|)^k) := by
  have hi := ((bell_int one_pos).add (bell_power one_pos k).abs).const_mul ((2:ℝ)^k)
  refine Integrable.mono' hi (by unfold bell; fun_prop) (ae_of_all _ fun w => ?_)
  have hp := bell_pos 1 w
  have hh : (1+|w|)^k ≤ 2^k*(1+|w|^k) := by
    rcases le_total |w| 1 with hw|hw
    · exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1+|w|) (by linarith : 1+|w| ≤ 2) k).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|w|) (by linarith : 1+|w| ≤ 2*|w|) k
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by simp) (by positivity))
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ bell 1 w*(1+|w|)^k),abs_mul,abs_pow,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hh hp.le).trans (le_of_eq (by ring))

end

section

lemma reg.integrate {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (h : reg f F) (hf : ∀ i, Continuous (f i)) :
    Tendsto (fun i => ∫ w, bell 1 w * f i w) atTop (𝓝 (∫ w, bell 1 w * F w)) := by
  obtain ⟨hc,C,_,k,hk⟩ := h
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun i w => bell 1 w * f i w) (f:=fun w => bell 1 w * F w)
    (fun w => C*(bell 1 w*(1+|w|)^k))
    (Eventually.of_forall fun i => (Continuous.aestronglyMeasurable (by
      have := hf i
      unfold bell
      fun_prop))) ?_ ((weight_int k).const_mul C)
      (ae_of_all _ fun w => (hc w).const_mul _)
  filter_upwards [hk] with i hi
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (bell_pos 1 w)]
  exact (mul_le_mul_of_nonneg_left (hi w) (bell_pos 1 w).le).trans (le_of_eq (by ring))

lemma phi_cont {a b : ℝ} (h : good a b) (m t : ℝ) (k : ℕ) :
    Continuous (fun w => phi a b m t w k) := by
  refine Continuous.div_const ?_ _
  refine continuousOn_univ.mp (continuousOn_of_dominated
    (F:=fun w x => (↑(x^k * wt a b x) : ℂ) * phase (t*w*(x-m)))
    (fun w _ => (phi_int h m t w k).1) (fun w _ => ?_) (int_mom h k)
    (ae_of_all _ fun x => by unfold phase; fun_prop))
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (wt_pos _ _ _).le)]

namespace Sampling

variable (p : Sampling) {d : ℕ}

def obs (i d k : ℕ) (w : ℝ) := (p.H i d w * p.P i d k w).re

lemma H_cont (hd : d ≤ 1) (i : ℕ) : Continuous (p.H i d) := by
  exact ((phi_cont (p.coeff_good hd i) _ _ _).pow _).mul (phase_cont.comp
    (show Continuous (p.arg i d) by unfold arg; fun_prop))

lemma obs_cont (hd : d ≤ 1) (i k : ℕ) : Continuous (p.obs i d k) :=
  Complex.continuous_re.comp ((p.H_cont hd i).mul
    (phi_cont (p.coeff_good hd i) (p.m i) (p.t i) k))

lemma obs_bound (hd : d ≤ 1) (i k : ℕ) (w : ℝ) : |p.obs i d k w| ≤ p.mom i d k := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (p.H_bound hd i w)).trans
    (phi_norm (p.coeff_good hd i) (p.m i) (p.t i) w k)

lemma obs_int (hd : d ≤ 1) (i k : ℕ) :
    Integrable (fun w => bell 1 w * p.obs i d k w) := by
  refine ((bell_int one_pos).mul_const (p.mom i d k)).mono'
    (((show Continuous (bell 1) by unfold bell; fun_prop).mul (p.obs_cont hd i k)).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (bell_pos 1 w)]
  exact mul_le_mul_of_nonneg_left (p.obs_bound hd i k w) (bell_pos 1 w).le

end Sampling

end

/-! ## Convergence of the two quadratures -/

section

namespace Sampling

variable (p : Sampling) {d : ℕ}

def corr (d : ℕ) (w : ℝ) :=
  (d:ℝ)*p.V/2 - w^2*p.L/2 - (p.r*p.skew d w + w*((d:ℝ)*p.M))*(w*p.K)

def diff (i d : ℕ) (w : ℝ) :=
  (p.obs i d 2 w - p.base i 2 * p.obs i d 0 w) / p.t i^2

lemma diff_reg (hd : d ≤ 1) :
    reg (fun i => p.diff i d) (fun w => p.core w*p.corr d w) := by
  refine (((p.Hre hd).mul (p.Gre hd)).sub ((p.Him hd).mul (p.Gim hd))).congr ?_ ?_
  · intro i w
    unfold diff obs G
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,
      Complex.im_ofReal_mul,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · intro w
    unfold corr
    ring

lemma obs_zero_reg (hd : d ≤ 1) : reg (fun i => p.obs i d 0) p.core := by
  refine (reg.const 1).bounded ?_ ?_
  · intro w
    have hi := ((p.Him hd).1 w).mul p.t_zero
    rw [mul_zero] at hi
    have ht : Tendsto (fun i => (p.H i d w).im) atTop (𝓝 0) :=
      hi.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (p.pos i).ne')
    have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (p.P_lim hd w)
    have h₂ := Complex.continuous_im.continuousAt.tendsto.comp (p.P_lim hd w)
    have h := (((p.Hre hd).1 w).mul h₁).sub (ht.mul h₂)
    simp only [Complex.one_re,Complex.one_im,mul_one,zero_mul,sub_zero] at h
    exact h.congr' (Eventually.of_forall fun i => (Complex.mul_re ..).symm)
  · intro i w
    rw [abs_one]
    exact (p.obs_bound hd i 0 w).trans_eq (moment_zero (p.coeff_good hd i))

lemma norm_eq : (1-p.r)*p.val 2 + p.r*p.M^2 = 1 := by
  have h := recurrence p.limit_good 0
  rw [moment_zero p.limit_good] at h
  change (1-p.r)*p.val 2+p.r*p.M*p.val 1 = (((0:ℕ):ℝ) + 1) * 1 at h
  rw [p.centered,Nat.cast_zero] at h
  linarith only [h]

lemma nu_eq : p.val 2 = 1 + p.r*p.v := by
  unfold v
  linarith only [p.norm_eq]

lemma combine (w : ℝ) : bell 1 w * p.core w = bell (p.val 2) w := by
  unfold bell core
  rw [← Real.exp_add,p.nu_eq]
  congr 1
  ring

end Sampling

end

section

namespace Sampling

variable (p : Sampling) {d : ℕ}

abbrev Q (i d k : ℕ) := quadrature (p.n i) d (p.u i) (p.m i) (p.t i) k

def delta (i d : ℕ) :=
  (p.Q i d 2 - p.base i 2*p.Q i d 0)/p.t i^2

def limNum (d : ℕ) := ∫ w, bell (p.val 2) w * p.corr d w

lemma quad_eq (i d k : ℕ) : p.Q i d k = ∫ w, bell 1 w * p.obs i d k w := by
  unfold Q quadrature bell obs H P c b
  simp only [neg_mul,one_mul]

lemma denom_lim (hd : d ≤ 1) :
    Tendsto (fun i => p.Q i d 0) atTop (𝓝 (bellMass (p.val 2))) := by
  have h := (p.obs_zero_reg hd).integrate (fun i => p.obs_cont hd i 0)
  simp_rw [p.combine] at h
  simp_rw [p.quad_eq]
  exact h

lemma Dpos : 0 < bellMass (p.val 2) := bell_mass_pos (moment_pos p.limit_good 2)

lemma qpos (hd : d ≤ 1) : ∀ᶠ i in atTop, 0 < p.Q i d 0 :=
  (p.denom_lim hd).eventually (lt_mem_nhds p.Dpos)

lemma delta_eq (hd : d ≤ 1) (i : ℕ) : p.delta i d = ∫ w, bell 1 w * p.diff i d w := by
  unfold delta
  rw [p.quad_eq,p.quad_eq,← integral_const_mul,
    ← integral_sub (p.obs_int hd i 2) ((p.obs_int hd i 0).const_mul _),← integral_div]
  exact integral_congr_ae (ae_of_all _ fun w => by dsimp only [diff]; ring)

lemma num_lim (hd : d ≤ 1) :
    Tendsto (fun i => p.delta i d) atTop (𝓝 (p.limNum d)) := by
  have h := (p.diff_reg hd).integrate (fun i =>
    ((p.obs_cont hd i 2).sub (continuous_const.mul (p.obs_cont hd i 0))).div_const (p.t i^2))
  have he (w : ℝ) : bell 1 w * (p.core w * p.corr d w) = bell (p.val 2) w * p.corr d w :=
    by rw [← mul_assoc,p.combine]
  simp_rw [he] at h
  simp_rw [p.delta_eq hd]
  exact h

def changeMoment (i d : ℕ) := (p.Q i d 2 / p.Q i d 0 - p.base i 2) / p.t i^2
def limMoment (d : ℕ) := p.limNum d / bellMass (p.val 2)

lemma change_lim (hd : d ≤ 1) :
    Tendsto (fun i => p.changeMoment i d) atTop (𝓝 (p.limMoment d)) := by
  refine ((p.num_lim hd).div (p.denom_lim hd) p.Dpos.ne').congr' ?_
  filter_upwards [p.qpos hd] with i hi
  simp only [Pi.div_apply,delta,changeMoment]
  have ht := p.pos i
  field_simp

end Sampling

end

/-! ## The common terms cancel -/

section

namespace Sampling

variable (p : Sampling)

lemma corr_int (d : ℕ) :
    Integrable (fun w => bell (p.val 2) w * p.corr d w) := by
  have hp : 0 < p.val 2 := moment_pos p.limit_good 2
  refine ((((bell_int hp).const_mul ((d:ℝ)*p.V/2)).add
    ((bell_power hp 2).const_mul (-p.L/2 - p.r*(d:ℝ)*p.K^2/2 - (d:ℝ)*p.M*p.K))).add
    ((bell_power hp 4).const_mul (p.r*p.R*p.K/6))).congr
      (ae_of_all _ fun w => ?_)
  simp only [Pi.add_apply,corr,skew]
  ring

lemma diff_num :
    p.limNum 1 - p.limNum 0 = p.V/2*bellMass (p.val 2) -
      ((p.M+p.r*p.K/2)*p.K)*(bellMass (p.val 2)/p.val 2) := by
  have hp : 0 < p.val 2 := moment_pos p.limit_good 2
  unfold limNum
  rw [← integral_sub (p.corr_int 1) (p.corr_int 0),← second_bell hp]
  unfold bellMass
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((bell_int hp).const_mul _) ((bell_power hp 2).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [corr,skew,Nat.cast_one,Nat.cast_zero]
  ring

lemma diff_moment :
    p.limMoment 1 - p.limMoment 0 =
      p.V/2 - (p.M+p.r*p.K/2)*p.K / p.val 2 := by
  unfold limMoment
  rw [← sub_div,p.diff_num]
  have hp := p.Dpos
  have hq : 0 < p.val 2 := moment_pos p.limit_good 2
  field_simp

lemma algebraK : (1-p.r)*p.K = p.M*(1-p.r*p.v) := by
  have h := recurrence p.limit_good 1
  change (1-p.r)*p.val 3+p.r*p.M*p.val 2 = (((1:ℕ):ℝ)+1)*p.val 1 at h
  rw [Nat.cast_one,p.centered] at h
  unfold K
  linear_combination h - p.M*p.nu_eq

lemma algebraV : (1-p.r)*p.V = 2*p.val 2-p.r*p.M*p.K := by
  have h := recurrence p.limit_good 2
  change (1-p.r)*p.val 4+p.r*p.M*p.val 3 = (((2:ℕ):ℝ)+1)*p.val 2 at h
  rw [Nat.cast_ofNat] at h
  unfold K V
  linear_combination h - p.val 2*p.norm_eq

def gap := p.M^2 - (1-p.r)*(p.limMoment 1-p.limMoment 0)

lemma gap_formula : p.gap = (p.M*p.val 3-p.val 2^2)/p.val 2 := by
  unfold gap
  rw [p.diff_moment,mul_sub,← mul_div_assoc,← mul_div_assoc,p.algebraV]
  have h : 0 < p.val 2 := moment_pos p.limit_good 2
  field_simp
  have k := p.algebraK
  have hn := p.nu_eq
  have hv : p.v = p.val 2 - p.M^2 := rfl
  have hd : p.K = p.val 3 - p.M*p.val 2 := rfl
  grind

lemma gap_pos : 0 < p.gap := by
  rw [p.gap_formula,← p.centered]
  exact div_pos (ratio_pos p.limit_good) (moment_pos p.limit_good _)

lemma gap_end (he : p.r = 1) : p.gap = 1 := by
  have h := p.norm_eq
  unfold gap
  rw [he] at h ⊢
  linarith

end Sampling

end

/-! ## Normalized logarithmic slope -/

section

namespace Sampling

variable (p : Sampling)

abbrev U (i d : ℕ) := meanNorm (p.n i) d (p.u i) (p.m i) (p.t i)

def slope (i : ℕ) := (1 + p.U i 0 - p.U i 1) / p.u i

lemma finite_norm (i : ℕ) :
    (1-p.u i)*p.base i 2 + p.u i * (p.m i)^2 = 1 := by
  have h := recurrence (p.base_good i) 0
  rw [moment_zero (p.base_good i),Nat.cast_zero] at h
  change (1-p.u i)*p.base i 2+p.u i*p.m i*p.base i 1 = _ at h
  have hc : p.base i 1 = p.m i := p.center i
  rw [hc] at h
  linarith

lemma U_eq (i d : ℕ) :
    p.U i d = ((p.n i:ℝ)+d)*(1-p.u i) *
      (p.base i 2 + p.t i^2 * p.changeMoment i d) := by
  change ((p.n i:ℝ)+d)*(1-p.u i)*(p.Q i d 2 / p.Q i d 0) = _
  unfold changeMoment
  rw [mul_div_cancel₀ _ (sq_pos_of_pos (p.pos i)).ne',add_sub_cancel]

lemma slope_eq (i : ℕ) :
    p.slope i = (p.m i)^2 - (1-p.u i) *
      ((1+1/(p.n i:ℝ))*p.changeMoment i 1 - p.changeMoment i 0) := by
  unfold slope
  rw [div_eq_iff (p.u_pos i).ne',p.U_eq,p.U_eq,Nat.cast_zero,Nat.cast_one]
  have hp := p.n_pos i
  have hn : (1+1/(p.n i:ℝ))*p.u i = p.u i + p.t i^2 := by
    rw [← p.scale i]
    field_simp
  linear_combination -p.finite_norm i +
    (1-p.u i)*(p.changeMoment i 0 - p.changeMoment i 1) * p.scale i +
    (1-p.u i)*p.changeMoment i 1*hn

lemma slope_lim : Tendsto p.slope atTop (𝓝 p.gap) := by
  have h := (p.location.pow 2).sub (p.a_lim.mul
    (((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop p.n_real)).mul
      (p.change_lim (d:=1) le_rfl) |>.sub (p.change_lim (d:=0) (by decide))))
  rw [add_zero,one_mul] at h
  exact h.congr' (Eventually.of_forall fun i => (p.slope_eq i).symm)

end Sampling

end

/-! ## Both endpoints and the uniform sign -/

section

namespace Sampling

variable (p : Sampling)

lemma eventually_spherical : ∀ᶠ i in atTop,
    p.t i^2/(1-p.u i+p.t i^2) < 1 + p.U i 0 - p.U i 1 := by
  have he (i : ℕ) : p.slope i * p.u i = 1+p.U i 0-p.U i 1 :=
    div_mul_cancel₀ _ (p.u_pos i).ne'
  rcases lt_or_eq_of_le p.r_mem.2 with h|h
  · have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop p.n_real
    have hc := p.slope_lim.mul (p.a_lim.add (p.t_zero.pow 2))
    have hp : 0 < p.gap*(p.A+0^2) := by
      have ha : 0 < p.A := sub_pos.mpr h
      exact mul_pos p.gap_pos (by positivity)
    filter_upwards [ht.eventually_lt hc hp] with i hi
    have hd := p.sphere i
    have hm := sq_pos_of_pos (p.pos i)
    rw [div_lt_iff₀ (by linarith : 0 < 1-p.u i+p.t i^2),← he]
    have hx := mul_lt_mul_of_pos_right hi (p.u_pos i)
    have hu : 1/(p.n i:ℝ)*p.u i = p.t i^2 := by
      rw [← p.scale i,← mul_assoc,one_div,inv_mul_cancel₀ (p.n_pos i).ne',one_mul]
    rw [hu] at hx
    unfold a at hx
    linarith only [hx]
  · have hs := p.slope_lim.mul p.angle
    rw [p.gap_end h,h,one_mul] at hs
    filter_upwards [hs.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hi
    have hd := p.sphere i
    have hm := sq_pos_of_pos (p.pos i)
    rw [← he]
    refine lt_of_le_of_lt ?_ hi
    rw [div_le_iff₀ (by linarith : 0 < 1-p.u i+p.t i^2)]
    linarith

end Sampling

end

end

end OMA.S_mo_335223

open OMA.S_mo_335223 Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_335223.main := by
  rw [eventually_atTop]
  by_contra! hbad
  choose n hn u t ht he hs hno using fun i => hbad (i+8)
  have hn' (i : ℕ) : 8 ≤ n i := by have := hn i; omega
  have hg : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => i) (fun i => by have := hn i; omega) tendsto_id
  have hu (i : ℕ) : u i ∈ Icc (0:ℝ) 1 := by
    constructor
    · rw [← he i]
      positivity
    · linarith [hs i, sq_nonneg (t i)]
  choose m hm hc using fun i => saddle (hu i)
  obtain ⟨r,_,f,hf,hr⟩ := isCompact_Icc.tendsto_subseq hu
  obtain ⟨M,_,g,hg',hM⟩ :=
    isCompact_Icc.tendsto_subseq (x:=m ∘ f) (fun i => hm (f i))
  let l := f ∘ g
  let p : Sampling := {
    n := n ∘ l, u := u ∘ l, t := t ∘ l, m := m ∘ l, r := r, M := M
    many := fun i => hn' (l i)
    pos := fun i => ht (l i)
    scale := fun i => he (l i)
    sphere := fun i => hs (l i)
    bounded := fun i => hm (l i)
    center := fun i => hc (l i)
    growth := hg.comp (hf.tendsto_atTop.comp hg'.tendsto_atTop)
    angle := hr.comp hg'.tendsto_atTop
    location := hM }
  obtain ⟨i,hi,h₀,h₁⟩ := (p.eventually_spherical.and
    ((p.qpos (d:=0) (by decide)).and (p.qpos (d:=1) le_rfl))).exists
  exact hi.not_ge (hno (l i) (m (l i)) (hm (l i)) (hc (l i)) h₀ h₁)
