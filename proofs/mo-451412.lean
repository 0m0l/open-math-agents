import OMAStatements.S_mo_451412
import Mathlib

/-!
We first evaluate the square of the Fourier integral with exponential
damping. Differentiate under the integral along a ray and also under
a dilation. Integration by parts in the direction of x closes the
differential equation, since the factor (1 + z r) cancels the singular
derivative of exp(-z r) at r = 0.

Fourier inversion then allows an arbitrary Schwartz factor. Averaging
the damping parameter against Gamma densities gives the result for
amplitudes divided by high powers of 1 + r. A two-step recurrence
removes all these powers while preserving smoothness at the origin.
-/

open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace SchwartzMap FourierTransform
open Complex (I)
open OMA.S_mo_451412
noncomputable section
namespace OMA.Wave
variable {d : ℕ}

def phi (t : ℝ) (x y : Space d) := t * ‖y‖ + ⟪x,y⟫_ℝ
def F (t : ℝ) (x : Space d) (s : ℝ) (y : Space d) : ℂ :=
  Complex.exp (- (‖y‖ : ℂ) + s * I * phi t x y)

lemma normF (t : ℝ) (x : Space d) (s : ℝ) (y : Space d) :
    ‖F t x s y‖ = Real.exp (-‖y‖) := by
  simp [F, Complex.norm_exp]

lemma iexp (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : Space d => (1 + ‖y‖) * Real.exp (-(a * ‖y‖))) := by
  let N := d+2
  have h : Integrable (fun y : Space d => (1 + ‖y‖) ^ (-((d+1 : ℕ) : ℝ))) := by
    apply integrable_one_add_norm
    simp
  apply (h.const_mul (Real.exp a * (N.factorial : ℝ) / a ^ N)).mono'
    (by fun_prop)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_natCast] 
  have H := Real.pow_div_factorial_le_exp (a*(1+‖y‖)) (by positivity) N
  rw [mul_pow, mul_add, mul_one, Real.exp_add, div_le_iff₀ (by positivity)] at H
  rw [Real.exp_neg]
  field_simp
  unfold N at *
  rw [mul_comm ‖y‖ a]
  rw [mul_comm (Real.exp (a * ‖y‖)) (Real.exp a)]
  rw [show (1+‖y‖)*a^(d+2)*(1+‖y‖)^(d+1)=a^(d+2)*(1+‖y‖)^(d+2) by ring]
  exact H

lemma i0 (d : ℕ) : Integrable (fun y : Space d => Real.exp (-‖y‖)) := by
  apply (iexp d zero_lt_one).mono' (by fun_prop)
  filter_upwards with y
  simp only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_left (by positivity) (by simp)

lemma ir (d : ℕ) : Integrable (fun y : Space d => ‖y‖ * Real.exp (-‖y‖)) := by
  simpa only [Pi.sub_def, one_mul, add_mul, add_sub_cancel_left] using (iexp d zero_lt_one).sub (i0 d)

lemma iF (t : ℝ) (x : Space d) (s : ℝ) : Integrable (F t x s) := by
  apply (i0 d).mono' (by unfold F phi; fun_prop)
  exact Eventually.of_forall fun y => (normF _ _ _ _).le

lemma iR (t : ℝ) (x : Space d) (s : ℝ) :
    Integrable (fun y => (‖y‖ : ℂ) * F t x s y) := by
  apply (ir d).mono' (by unfold F phi; fun_prop)
  filter_upwards with y
  simp [normF]

lemma iX (t : ℝ) (x : Space d) (s : ℝ) :
    Integrable (fun y => (⟪x,y⟫_ℝ : ℂ) * F t x s y) := by
  apply ((ir d).const_mul ‖x‖).mono' (by unfold F phi; fun_prop)
  filter_upwards with y
  rw [norm_mul, Complex.norm_real, normF, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (by positivity)

def J (t : ℝ) (x : Space d) (s : ℝ) := ∫ y, F t x s y
def R (t : ℝ) (x : Space d) (s : ℝ) := ∫ y, (‖y‖ : ℂ) * F t x s y
def X (t : ℝ) (x : Space d) (s : ℝ) := ∫ y, (⟪x,y⟫_ℝ : ℂ) * F t x s y
def D (t : ℝ) (x : Space d) (s : ℝ) := I * (t * R t x s + X t x s)

lemma phi_bound (t : ℝ) (x y : Space d) :
    ‖(phi t x y : ℂ)‖ ≤ (|t| + ‖x‖) * ‖y‖ := by
  rw [Complex.norm_real, phi, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul]; simp) (norm_inner_le_norm _ _))

lemma diff (t : ℝ) (x : Space d) (s a b : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ y : Space d,
        Complex.exp (-((1+u*a : ℝ) : ℂ) * ‖y‖ + ((s+u*b : ℝ) : ℂ) * I * phi t x y))
      (-(a : ℂ) * R t x s + b * D t x s) 0 := by
  let G (u : ℝ) (y : Space d) :=
    Complex.exp (-((1+u*a : ℝ) : ℂ) * ‖y‖ + ((s+u*b : ℝ) : ℂ) * I * phi t x y)
  let W (y : Space d) := -(a : ℂ) * ‖y‖ + b * I * phi t x y
  have hG : G 0 = F t x s := by ext1 y; simp [G,F]
  have hn : ∀ y, ‖W y‖ ≤ (|a| + |b| * (|t| + ‖x‖)) * ‖y‖ := by
    intro y
    unfold W
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (phi_bound _ _ _) (abs_nonneg _))
  have hp : {u : ℝ | (1:ℝ)/2 < 1+u*a} ∈ 𝓝 (0:ℝ) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1 + (0:ℝ)*a))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G)
    (μ := volume) (F' := fun u y => G u y * W y)
    hp (Eventually.of_forall fun _ => by unfold G phi; fun_prop)
    (hG.symm ▸ iF t x s : Integrable (G 0))
    (by unfold G W phi; fun_prop) ?_
    ((iexp d (by norm_num : (0:ℝ)<1/2)).const_mul (|a| + |b| * (|t| + ‖x‖))) ?_
  · rw [hG] at h
    have he : (∫ y, F t x s y * W y) = -(a : ℂ) * R t x s + b * D t x s := by
      unfold D R X
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((iR t x s).const_mul t) (iX t x s), ← integral_const_mul,
        ← integral_const_mul, ← integral_add ((iR t x s).const_mul _) (by
          exact ((((iR t x s).const_mul t).add (iX t x s)).const_mul I).const_mul b)]
      apply integral_congr_ae
      filter_upwards with y
      unfold W phi
      push_cast
      ring
    rw [he] at h
    exact h.2
  · filter_upwards with y u hu
    change (1:ℝ)/2 < 1+u*a at hu
    rw [norm_mul, mul_comm ‖G u y‖, ← mul_assoc]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · exact (hn y).trans (by gcongr; linarith)
    · unfold G
      rw [Complex.norm_exp, Real.exp_le_exp]
      simp
      nlinarith [norm_nonneg y]
  · filter_upwards with y u _
    unfold G W
    convert! (((((hasDerivAt_id' u).mul_const a).const_add 1).ofReal_comp.neg.mul_const
      (‖y‖ : ℂ)).add (((((hasDerivAt_id' u).mul_const b).const_add s).ofReal_comp.mul_const I).mul_const
      (phi t x y : ℂ))).cexp using 1
    simp

lemma dJ (t : ℝ) (x : Space d) (s : ℝ) : HasDerivAt (J t x) (D t x s) s := by
  have h := diff t x s 0 1
  simp only [mul_zero,add_zero,mul_one,Complex.ofReal_one,Complex.ofReal_zero,
    neg_one_mul,neg_zero,zero_mul,zero_add,one_mul] at h
  have hh := ((hasDerivAt_id' s).sub_const s)
  have h' : HasDerivAt (fun u => J t x (s + u)) (D t x s) (s - s) := by
    rw [sub_self]; exact h
  simpa [Function.comp_def] using HasDerivAt.scomp (h := fun u => u-s) s h' hh

lemma scaling (t : ℝ) (x : Space d) (s : ℝ) :
    R t x s = d * J t x s + s * D t x s := by
  have h := diff t x s 1 s
  have h' := ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow d).inv
    (by simp)).ofReal_comp.mul_const (J t x s)
  have eq : HasDerivAt (fun u : ℝ => (((1 + u)^d)⁻¹ : ℝ) * J t x s)
      (-(1:ℂ) * R t x s + s * D t x s) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq (by simpa only [Complex.ofReal_one] using h)
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ)<0)] with u hu
    have hu' : 0 ≤ 1 + u := by linarith
    have he := Measure.integral_comp_smul_of_nonneg volume (F t x s) (1+u) (hR := hu')
    rw [finrank_euclideanSpace_fin, Complex.real_smul] at he
    rw [J, ← he]
    apply integral_congr_ae
    filter_upwards with y
    unfold F phi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu',real_inner_smul_right]
    push_cast
    congr 1
    ring
  have E := eq.unique h'
  simp at E
  linear_combination -E

def z (t s : ℝ) : ℂ := 1 - s * I * t
def B (t : ℝ) (x : Space d) (s : ℝ) (y : Space d) :=
  (1 + z t s * (‖y‖ : ℂ)) * F t x s y
def Bd (t : ℝ) (x : Space d) (s : ℝ) (y : Space d) :=
  -(z t s)^2 * ((⟪x,y⟫_ℝ : ℂ) * F t x s y) +
    s * I * (‖x‖ : ℂ)^2 * B t x s y

lemma derB (t : ℝ) (x : Space d) (s : ℝ) (y : Space d) (u : ℝ)
    (h : y + u • x ≠ 0) :
    HasDerivAt (fun v => B t x s (y + v • x)) (Bd t x s (y + u • x)) u := by
  have hy := ((hasDerivAt_id' u).smul_const x).const_add y
  rw [one_smul] at hy
  have hn := hy.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hn
  have hi := (hasDerivAt_const u x).inner ℝ hy
  simp only [inner_zero_left, add_zero, real_inner_self_eq_norm_sq] at hi
  have hh := (((hn.ofReal_comp.neg).add
    ((((hn.const_mul t).add hi).ofReal_comp).const_mul ((s:ℂ) * I)))).cexp
  have hh' := ((hn.ofReal_comp.const_mul (z t s)).const_add 1).fun_mul hh
  unfold Bd B F phi
  convert! hh' using 1
  simp only [Pi.add_apply, Pi.neg_apply, real_inner_comm (y + u • x) x]
  push_cast
  unfold z
  have hne : (‖y + u • x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
  field_simp
  ring

lemma lineB (t : ℝ) (x : Space d) (s : ℝ) (y : Space d) :
    HasLineDerivAt ℝ (B t x s) (Bd t x s y) y x := by
  by_cases hx : x = 0
  · subst x; simp [HasLineDerivAt,Bd,hasDerivAt_const]
  change HasDerivAt (fun v : ℝ => B t x s (y + v • x)) _ 0
  have h : HasDerivAt (fun v : ℝ => B t x s (y + v • x))
      (Bd t x s (y + (0:ℝ) • x)) 0 := by
    by_cases hy : y = 0
    · subst y
      apply hasDerivAt_of_hasDerivAt_of_ne (g := fun v => Bd t x s (0 + v • x))
      · intro u hu
        apply derB
        simpa using smul_ne_zero hu hx
      · unfold B F phi; fun_prop
      · unfold Bd B F phi; fun_prop
    · apply derB; simpa using hy
  simpa only [zero_smul,add_zero] using h

lemma parts (t : ℝ) (x : Space d) (s : ℝ) :
    z t s ^ 2 * X t x s =
      s * I * (‖x‖ : ℂ)^2 * (J t x s + z t s * R t x s) := by
  have hb : B t x s = fun y => F t x s y + z t s * ((‖y‖ : ℂ) * F t x s y) := by
    funext y; unfold B; ring
  have ib : Integrable (B t x s) := by
    rw [hb]
    exact (iF _ _ _).add ((iR _ _ _).const_mul _)
  have id : Integrable (Bd t x s) :=
    ((iX t x s).const_mul _).add (ib.const_mul _)
  have h : (∫ y, Bd t x s y) = 0 := by
    have eq := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ)
      (f := fun _ : Space d => (1:ℂ)) (f' := fun _ => (0:ℂ))
      (g := B t x s) (g' := Bd t x s) (v := x)
      (by simp) (by simpa using id) (by simpa using ib)
      (fun y _ => hasDerivAt_const 0 _) (fun y _ => lineB t x s y)
    simpa using eq
  unfold Bd at h
  rw [integral_add ((iX t x s).const_mul _) (ib.const_mul _), integral_const_mul,
    integral_const_mul,hb,integral_add (iF t x s) ((iR t x s).const_mul _),
    integral_const_mul] at h
  unfold X J R
  linear_combination -h

def Q (t : ℝ) (x : Space d) (s : ℝ) : ℂ := z t s ^ 2 + (s:ℂ)^2 * (‖x‖:ℂ)^2

lemma ode (t : ℝ) (x : Space d) (s : ℝ) :
    z t s * Q t x s * D t x s =
      ((-I*t) * Q t x s - (d+1 : ℂ) * z t s * ((-I*t) * z t s + s * (‖x‖:ℂ)^2)) *
        J t x s := by
  have h1 : D t x s = I*t*R t x s + I*X t x s := by unfold D; ring
  have h2 : z t s ^ 2 * (I*X t x s) = -s * (‖x‖:ℂ)^2 * (J t x s + z t s * R t x s) := by
    rw [mul_left_comm, parts]
    linear_combination s * (‖x‖:ℂ)^2 * (J t x s + z t s * R t x s) * Complex.I_sq
  have h3 := scaling t x s
  unfold Q
  unfold z at *
  linear_combination (1-s*I*t)^2 * h1 + h2 +
    (I*t*(1-s*I*t)^2 - s*(‖x‖:ℂ)^2*(1-s*I*t))*h3

lemma zne (t s : ℝ) : z t s ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [z] at this

lemma invariant (t : ℝ) (x : Space d) :
    (J t x 1)^2 * (Q t x 1)^(d+1) = (J 0 (0 : Space d) 0)^2 * (z t 1)^2 := by
  let K := fun s => J t x s ^ 2 * Q t x s ^ (d+1) / z t s ^ 2
  have h (s : ℝ) : HasDerivAt K 0 s := by
    have hs := (hasDerivAt_id' s).ofReal_comp
    have hz : HasDerivAt (z t) (-I*t) s := by
      simpa [z,Pi.neg_def,Pi.sub_def] using! (((hs.mul_const I).mul_const (t:ℂ)).const_sub 1)
    have hq : HasDerivAt (Q t x) (2*((-I*t)*z t s + s*(‖x‖:ℂ)^2)) s := by
      convert! (hz.fun_pow 2).add ((hs.fun_pow 2).mul_const ((‖x‖:ℂ)^2)) using 1
      simp
      ring
    have hk := (((dJ t x s).fun_pow 2).fun_mul (hq.fun_pow (d+1))).div
      (hz.fun_pow 2) (pow_ne_zero 2 (zne t s))
    convert! hk using 1
    symm
    apply div_eq_zero_iff.mpr
    left
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
      show 2-1=1 by rfl, pow_one, pow_succ (Q t x s) d]
    linear_combination 2 * J t x s * Q t x s ^ d * z t s * ode t x s
  have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) 1 0
  have h0 : J t x 0 = J 0 (0 : Space d) 0 := by simp [J,F]
  apply (div_eq_iff (pow_ne_zero 2 (zne t 1))).mp
  change K 1 = _
  rw [e]
  simp [K,h0,Q,z]

def wt (d : ℕ) (t : ℝ) := (1+t^2) ^ (((d:ℝ)-1)/4)
lemma wp (d : ℕ) (t : ℝ) : 0 < wt d t := by unfold wt; positivity

lemma zn (t : ℝ) : ‖z t 1‖ ^ 2 = 1 + t^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [z]
  ring

lemma Qle (t : ℝ) (x : Space d) : ‖z t 1‖ ≤ ‖Q t x 1‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [zn, ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Q,z,pow_two]
  by_cases h : 1 ≤ t^2
  · nlinarith [sq_nonneg (1-t^2 + ‖x‖^2)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t^2) (sq_nonneg ‖x‖),sq_nonneg (‖x‖^2),
      sq_nonneg (t^2)]

lemma wpow (hd : 1 ≤ d) (t : ℝ) : wt d t ^ 2 = ‖z t 1‖ ^ (d-1) := by
  unfold wt
  rw [← zn, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  rw [show ((2:ℕ):ℝ) * (((d:ℝ)-1)/4 * (2:ℕ)) = ((d-1:ℕ):ℝ) by rw [Nat.cast_sub hd]; push_cast; ring]
  simp

def C (d : ℕ) := ‖J 0 (0 : Space d) 0‖

lemma kernel (hd : 1 ≤ d) (t : ℝ) (x : Space d) :
    ‖J t x 1‖ * wt d t ≤ C d := by
  have e := congrArg norm (invariant t x)
  simp only [norm_mul,norm_pow] at e
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,wpow hd]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr (zne t 1)) 2)
  rw [mul_assoc,← pow_add,show d-1+2=d+1 by omega]
  rw [← e]
  gcongr
  exact Qle _ _

lemma wscale (hd : 1 ≤ d) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    wt d t ≤ (1+s^d) * wt d (t/s) := by
  have h : 0 ≤ ((d:ℝ)-1)/4 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  by_cases h1 : s ≤ 1
  · refine le_trans ?_ (le_mul_of_one_le_left (wp d (t/s)).le (by simp; positivity))
    unfold wt
    apply Real.rpow_le_rpow (by positivity) _ h
    rw [div_pow]
    gcongr
    exact le_div_self (sq_nonneg _) (by positivity) (by nlinarith)
  · unfold wt
    calc
      _ ≤ (s^2 * (1+(t/s)^2)) ^ (((d:ℝ)-1)/4) := by
        apply Real.rpow_le_rpow (by positivity) _ h
        rw [mul_add,mul_one,div_pow,mul_div_cancel₀ _ (by positivity)]
        nlinarith
      _ ≤ _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hs.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        push_cast
        linarith

def E (t : ℝ) (x y : Space d) : ℂ := Complex.exp (I * (phi t x y : ℂ))

lemma normE (t : ℝ) (x y : Space d) : ‖E t x y‖ = 1 := by
  simp [E,Complex.norm_exp]

def L (s t : ℝ) (x y : Space d) : ℂ :=
  E t x y * (Real.exp (-(s * ‖y‖)) : ℂ)

lemma normL (s t : ℝ) (x y : Space d) :
    ‖L s t x y‖ = Real.exp (-(s * ‖y‖)) := by
  rw [L, norm_mul, normE, one_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]

lemma Lscale {s : ℝ} (hs : 0 < s) (t : ℝ) (x y : Space d) :
    L s t x y = F (t/s) (s⁻¹ • x) 1 (s • y) := by
  unfold L E F phi
  rw [Complex.ofReal_exp,← Complex.exp_add,norm_smul,Real.norm_eq_abs,
    abs_of_pos hs,real_inner_smul_left,real_inner_smul_right]
  congr 1
  push_cast
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  ring

lemma iL {s : ℝ} (hs : 0 < s) (t : ℝ) (x : Space d) :
    Integrable (L s t x) := by
  rw [show L s t x = fun y => F (t/s) (s⁻¹ • x) 1 (s • y) from funext (Lscale hs t x)]
  exact (iF _ _ _).comp_smul hs.ne'

lemma Lbound (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (t : ℝ) (x : Space d) :
    ‖∫ y, L s t x y‖ * wt d t ≤ (s^d)⁻¹ * (1+s^d) * C d := by
  simp_rw [Lscale hs]
  rw [Measure.integral_comp_smul_of_nonneg volume _ s (hR := hs.le),
    finrank_euclideanSpace_fin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change (s^d)⁻¹ * ‖J (t/s) (s⁻¹ • x) 1‖ * wt d t ≤ _
  calc
    _ ≤ (s^d)⁻¹ * ‖J (t/s) (s⁻¹ • x) 1‖ * ((1+s^d) * wt d (t/s)) :=
      mul_le_mul_of_nonneg_left (wscale hd t hs) (by positivity)
    _ = (s^d)⁻¹ * (1+s^d) * (‖J (t/s) (s⁻¹ • x) 1‖ * wt d (t/s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel hd _ _) (by positivity)

def damp (a : 𝓢(Space d,ℂ)) (s t : ℝ) (x : Space d) :=
  ∫ y, L s t x y * a y

lemma convolution (a : 𝓢(Space d,ℂ)) {s : ℝ} (hs : 0 < s) (t : ℝ) (x : Space d) :
    damp a s t x =
      ∫ w, (∫ y, L s t (x + (-2*Real.pi) • w) y) * (𝓕⁻ a) w := by
  let b : 𝓢(Space d,ℂ) := 𝓕⁻ a
  have hb : 𝓕 b = a := FourierInvPair.fourier_fourierInv_eq a
  let H := fun (y w : Space d) =>
    L s t x y * (Complex.exp (((-2*Real.pi*⟪w,y⟫_ℝ : ℝ) : ℂ)*I) * b w)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply ((iL hs t x).norm.mul_prod b.integrable.norm).mono'
    · unfold Function.uncurry H L E phi
      fun_prop
    filter_upwards with p
    simp [Function.uncurry,H,Complex.norm_exp]
  calc
    _ = ∫ y, ∫ w, H y w := by
      unfold damp
      apply integral_congr_ae
      filter_upwards with y
      rw [← hb, SchwartzMap.fourier_coe,Real.fourier_eq']
      unfold H
      simp_rw [smul_eq_mul,integral_const_mul]
    _ = ∫ w, ∫ y, H y w := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      change H y w = _ * b w
      unfold H L E phi
      rw [inner_add_left,real_inner_smul_left]
      have e : I * ((↑(t * ‖y‖ + (⟪x,y⟫_ℝ + -2*Real.pi*⟪w,y⟫_ℝ)) : ℂ)) =
          I * ↑(t*‖y‖ + ⟪x,y⟫_ℝ) + ↑(-2*Real.pi*⟪w,y⟫_ℝ)*I := by
        push_cast; ring
      rw [e,Complex.exp_add]
      ring

lemma damp_bound (hd : 1 ≤ d) (a : 𝓢(Space d,ℂ)) :
    ∃ A : ℝ, ∀ s : ℝ, 0 < s → ∀ (t : ℝ) (x : Space d),
      ‖damp a s t x‖ * wt d t ≤ (s^d)⁻¹ * (1+s^d) * A := by
  let b : 𝓢(Space d,ℂ) := 𝓕⁻ a
  refine ⟨C d * ∫ w, ‖b w‖, ?_⟩
  intro s hs t x
  rw [convolution a hs, ← mul_assoc, ← integral_const_mul,
    mul_comm _ (wt d t), ← show ‖wt d t‖ = wt d t by exact Real.norm_of_nonneg (wp d t).le,← norm_smul,← integral_smul]
  apply norm_integral_le_of_norm_le (b.integrable.norm.const_mul _)
  filter_upwards with w
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wp d t),norm_mul,← mul_assoc,mul_comm (wt d t)]
  exact mul_le_mul_of_nonneg_right (Lbound hd hs _ _) (norm_nonneg _)

def ga (n : ℕ) (s : ℝ) := s^n * Real.exp (-s)

lemma ga_int (n : ℕ) : IntegrableOn (ga n) (Set.Ioi 0) := by
  simpa [ga] using! integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n:ℝ)) (p := 1) (b := 1) (by linarith) zero_lt_one zero_lt_one

lemma ga_pos (n : ℕ) {s : ℝ} (h : 0 < s) : 0 ≤ ga n s := by
  unfold ga; positivity

lemma laplace (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in Set.Ioi (0:ℝ), ga n s * Real.exp (-(s*r))) =
      (n.factorial : ℝ) * ((1+r)^(n+1))⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n:ℝ)+1) (r := 1+r) (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial, one_div, ← Nat.cast_succ, Real.rpow_natCast,
    inv_pow, mul_comm _ (n.factorial:ℝ)] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [ga]
  rw [mul_assoc,← Real.exp_add]
  simp only [Nat.cast_succ,add_sub_cancel_right, Real.rpow_natCast]
  congr 2
  ring

def W (n : ℕ) (a : 𝓢(Space d,ℂ)) (t : ℝ) (x : Space d) : ℂ :=
  ∫ y, (((1+‖y‖)^n)⁻¹ : ℝ) • (E t x y * a y)

lemma resolve (n : ℕ) (a : 𝓢(Space d,ℂ)) (t : ℝ) (x : Space d) :
    (n.factorial : ℝ) • W (n+1) a t x =
      ∫ s in Set.Ioi (0:ℝ), ga n s • damp a s t x := by
  let H (s : ℝ) (y : Space d) := ga n s • (L s t x y * a y)
  have hi : Integrable (Function.uncurry H) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    apply (Integrable.mul_prod (ga_int n) a.integrable.norm).mono'
    · unfold Function.uncurry H L E phi ga
      fun_prop
    have hp : ∀ᵐ p : ℝ × Space d ∂((volume.restrict (Set.Ioi 0)).prod volume), 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hp] with ⟨s,y⟩ hs
    change 0 < s at hs
    change ‖ga n s • (L s t x y * a y)‖ ≤ ga n s * ‖a y‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ga_pos n hs),norm_mul,normL]
    apply mul_le_mul_of_nonneg_left _ (ga_pos n hs)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
  have h := integral_integral_swap (f := H) hi
  unfold damp
  simp_rw [← integral_smul]
  rw [h]
  unfold W
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_smul, ← laplace n (norm_nonneg y), ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with s
  unfold H L
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

def Good (d n : ℕ) := ∀ a : 𝓢(Space d,ℂ),
  ∃ A : ℝ, ∀ (t : ℝ) (x : Space d), ‖W n a t x‖ * wt d t ≤ A

lemma large (hd : 1 ≤ d) (n : ℕ) (hn : d ≤ n) : Good d (n+1) := by
  intro a
  obtain ⟨A,hA⟩ := damp_bound hd a
  refine ⟨(∫ s in Set.Ioi (0:ℝ), (ga (n-d) s + ga n s) * A) / (n.factorial : ℝ), ?_⟩
  intro t x
  rw [le_div_iff₀ (by positivity), mul_right_comm, mul_comm ‖W _ _ _ _‖,
    ← show ‖(n.factorial : ℝ)‖ = (n.factorial:ℝ) from Real.norm_of_nonneg (by positivity),
    ← norm_smul, resolve, mul_comm, ← show ‖wt d t‖ = wt d t from
      Real.norm_of_nonneg (wp d t).le, ← norm_smul, ← integral_smul]
  apply norm_integral_le_of_norm_le
    ((Integrable.add (ga_int (n-d)) (ga_int n)).mul_const A)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (wp d t), abs_of_nonneg (ga_pos n hs)]
  calc
    _ = ga n s * (‖damp a s t x‖ * wt d t) := by ring
    _ ≤ ga n s * ((s^d)⁻¹ * (1+s^d) * A) :=
      mul_le_mul_of_nonneg_left (hA s hs t x) (ga_pos n hs)
    _ = _ := by
      simp only [Pi.add_apply,ga]
      rw [pow_sub₀ _ hs.ne' hn]
      field_simp

lemma iw (n : ℕ) (a : 𝓢(Space d,ℂ)) (t : ℝ) (x : Space d) :
    Integrable (fun y => (((1+‖y‖)^n)⁻¹ : ℝ) • (E t x y * a y)) := by
  apply a.integrable.norm.mono'
  · unfold E phi; fun_prop (disch := positivity)
  filter_upwards with y
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity), norm_mul,normE,one_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

/-- The identity (1+r)² = 2(1+r) + (r²-1) lets us lower the power of
the resolvent without ever multiplying a Schwartz function by the norm. -/
lemma lower (n : ℕ) (h : Good d (n+1)) (k : Good d (n+2)) : Good d n := by
  intro a
  let f := fun y : Space d => ‖y‖ ^ 2 - 1
  have hf : Function.HasTemperateGrowth f :=
    (Function.hasTemperateGrowth_norm_sq (Space d)).sub (Function.HasTemperateGrowth.const 1)
  let b := SchwartzMap.smulLeftCLM ℂ f a
  have hb (y : Space d) : b y = (‖y‖ ^ 2 - 1) • a y := by
    unfold b
    rw [SchwartzMap.smulLeftCLM_apply hf]
  obtain ⟨A,hA⟩ := h a
  obtain ⟨B,hB⟩ := k b
  refine ⟨A+A+B,fun t x => ?_⟩
  have e : W n a t x = W (n+1) a t x + W (n+1) a t x + W (n+2) b t x := by
    unfold W
    rw [← integral_add (iw (n+1) a t x) (iw (n+1) a t x),
      ← integral_add (f := fun y => (((1+‖y‖)^(n+1))⁻¹ : ℝ) • (E t x y * a y) +
        (((1+‖y‖)^(n+1))⁻¹ : ℝ) • (E t x y * a y))
        ((iw (n+1) a t x).add (iw (n+1) a t x)) (iw (n+2) b t x)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [hb, mul_smul_comm, smul_smul, ← add_smul]
    congr 1
    rw [pow_add,pow_succ]
    field_simp
    ring
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) (wp d t).le) ?_
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (hA t x) (hA t x)) (hB t x)

lemma all_good (hd : 1 ≤ d) (k n : ℕ) (hk : d+1 ≤ n+k) : Good d n := by
  induction k generalizing n with
  | zero =>
    obtain _ | n := n
    · omega
    · exact large hd n (by omega)
  | succ k ih => exact lower n (ih _ (by omega)) (ih _ (by omega))

lemma scale (a : 𝓢(Space d,ℂ)) (t : ℝ) (x : Space d) {s : ℝ} (hs : 0 < s) :
    wave d a s t x = (s^d : ℝ) • W 0 a (s*t) (s • x) := by
  unfold W
  simp only [pow_zero,inv_one,one_smul]
  have h := Measure.integral_comp_inv_smul volume
    (fun y => E (s*t) (s • x) y * a y) s
  rw [finrank_euclideanSpace_fin,abs_of_pos (by positivity)] at h
  rw [← h]
  unfold wave
  apply integral_congr_ae
  filter_upwards with y
  unfold E phi
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    real_inner_smul_left, real_inner_smul_right]
  have e : s*t * (s⁻¹ * ‖y‖) + s*(s⁻¹ * ⟪x,y⟫_ℝ) = t*‖y‖ + ⟪x,y⟫_ℝ := by
    field_simp
  rw [e]

end OMA.Wave
open OMA.Wave

theorem OMA.solution : type_of% @OMA.S_mo_451412.main := by
  intro d hd a
  obtain ⟨A,hA⟩ := all_good hd (d+1) 0 (by omega) a
  refine ⟨|A|+1,by positivity,?_⟩
  intro s t x hs
  rw [scale a t x hs,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    neg_div,Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_assoc,mul_comm (|A|+1)]
  exact mul_le_mul_of_nonneg_left ((hA _ _).trans (by linarith [le_abs_self A])) (by positivity)
